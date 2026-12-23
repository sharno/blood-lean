import Blood.LLVM.Specialize

/-! Simulation from the symbolic state to the concrete LLVM interpreter.
No theorem assumes that a register use has the correct type or that an
arithmetic operation is defined. -/
namespace Blood.LLVM.Residual

private theorem map_lookup {α β : Type} (f : α → β) (xs : List (Reg × α)) (key : Reg) :
    (xs.map fun (r, v) => (r, f v)).lookup key = (xs.lookup key).map f := by
  induction xs with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨r, v⟩ := p
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp [ih]

variable {s : Shadow} {r : Reg} {v : Symbol} {step : Effect} {cond : Test} {e : Num}

theorem reg_correct (args : Args) (read : s.regs.lookup r = some v) :
    (s.realize args).regs.lookup r = some (v.realize args) := by
  simp only [Shadow.realize, map_lookup, read, Option.map_some]

theorem slot_correct (args : Args) (read : s.slots.lookup r = some e) :
    (s.realize args).slots.lookup r = some (e.eval args) := by
  simp only [Shadow.realize, map_lookup, read, Option.map_some]

theorem word_correct (args : Args) {w : Word} (read : s.word w = some e) :
    (s.realize args).word w = some (e.eval args) := by
  cases w with
  | lit n =>
    rw [Shadow.word] at read
    split at read
    · cases read
      simp [Frame.word, Num.eval, *]
    · contradiction
  | reg name =>
    obtain ⟨v, lookup, eq⟩ := Option.bind_eq_some_iff.mp read
    cases v with
    | word value =>
      cases eq
      simp [Frame.word, reg_correct args lookup, Symbol.realize]
    | flag | pair | index | stack => contradiction

theorem flag_correct (args : Args) (read : s.flag r = some cond) :
    (s.realize args).flag r = some (cond.eval args) := by
  obtain ⟨v, lookup, eq⟩ := Option.bind_eq_some_iff.mp read
  cases v with
  | flag c =>
    cases eq
    simp [Frame.flag, reg_correct args lookup, Symbol.realize]
  | word | pair | index | stack => contradiction

/-- A failed guard denotes an undefined operation, never a handler. -/
def Effect.realize (args : Args) (eff : Effect) : Option Frame :=
  if eff.test.eval args then some (eff.out.realize args) else none

private theorem define_correct (args : Args) (h : s.define r v cond = some step) :
    (if cond.eval args then (s.realize args).define r (v.realize args) else none) =
      step.realize args := by
  rw [Shadow.define] at h
  split at h
  · contradiction
  · rename_i fresh
    cases h
    simp [Effect.realize, Frame.define, Shadow.realize, map_lookup, fresh]

private theorem define_total (args : Args) (h : s.define r v = some step) :
    (s.realize args).define r (v.realize args) = step.realize args :=
  define_correct args h

private theorem load_correct (args : Args) {ptr : Reg} (read : s.regs.lookup ptr = some (.index e)) :
    (s.realize args).load ptr = args.read (e.eval args) := by
  simp only [Frame.load, reg_correct args read, Option.bind_eq_bind, Option.bind_some, Symbol.realize]
  rfl

private theorem read_bind (value : Option Nat) (f : Nat → Option Frame) :
    value.bind f = if value.isSome then f (value.getD 0) else none := by cases value <;> rfl

private theorem pointer_bind (data : Option Scalar.Slice) (n : Nat) (result : Option Frame) :
    (data.bind fun xs => if n ≤ xs.size then result else none) =
      (if data.any (fun xs => decide (n ≤ xs.size)) then result else none) := by
  cases data <;> simp

theorem specialize_correct (args : Args) {i : Inst} (ok : specialize s i = some step) :
    exec (s.realize args) i = step.realize args := by
  cases i with
  | alloca => exact define_total args ok
  | store value ptr =>
    obtain ⟨v, lookup, rest⟩ := Option.bind_eq_some_iff.mp ok
    cases v with
    | word | flag | index | pair => contradiction
    | stack name =>
      obtain ⟨e, rhs, eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      simp only [exec, reg_correct args lookup, Symbol.realize, word_correct args rhs,
        Option.bind_eq_bind, Option.bind_some]
      rfl
  | load dst ptr =>
    obtain ⟨v, lookup, rest⟩ := Option.bind_eq_some_iff.mp ok
    cases v with
    | word | flag | pair => contradiction
    | stack name =>
      obtain ⟨e, found, defined⟩ := Option.bind_eq_some_iff.mp rest
      simp only [exec, Frame.load, reg_correct args lookup, Symbol.realize,
        slot_correct args found, Option.bind_eq_bind, Option.bind_some]
      exact define_total args defined
    | index pos =>
      rw [← define_correct args rest]
      simp only [exec, load_correct args lookup, Test.eval, Symbol.realize, Num.eval]
      exact read_bind _ (fun n => (s.realize args).define dst (.word n))
  | binary dst op lhs rhs =>
    obtain ⟨a, left, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, right, defined⟩ := Option.bind_eq_some_iff.mp rest
    rw [← define_correct args defined]
    simp only [exec, word_correct args left, word_correct args right, Option.bind_eq_bind,
      Option.bind_some, Test.eval, Symbol.realize, Num.eval, Bin.eval]
    rw [apply_ite (fun z : Option Nat => z.bind _)]
    rfl
  | compare | checked =>
    obtain ⟨a, left, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, right, defined⟩ := Option.bind_eq_some_iff.mp rest
    simp only [exec, word_correct args left, word_correct args right, Option.bind_eq_bind,
      Option.bind_some]
    exact define_total args defined
  | extract dst pair part =>
    obtain ⟨v, lookup, defined⟩ := Option.bind_eq_some_iff.mp ok
    cases v with
    | word | flag | stack | index => contradiction
    | pair op a b =>
      simp only [exec, reg_correct args lookup, Symbol.realize, Option.bind_eq_bind, Option.bind_some]
      cases part <;> exact define_total args defined
  | assume cond =>
    obtain ⟨test, read, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simp only [exec, flag_correct args read, Option.bind_eq_bind, Option.bind_some, Effect.realize]
  | element dst base idx =>
    obtain ⟨v, lookup, rest⟩ := Option.bind_eq_some_iff.mp ok
    cases v with
    | word | flag | pair | stack => contradiction
    | index start =>
      obtain ⟨delta, read, defined⟩ := Option.bind_eq_some_iff.mp rest
      rw [← define_correct args defined]
      simp only [exec, reg_correct args lookup, Symbol.realize, word_correct args read,
        Option.bind_eq_bind, Option.bind_some, Test.eval, Num.eval]
      exact pointer_bind args.data (start.eval args + delta.eval args)
        ((s.realize args).define dst (.index (start.eval args + delta.eval args)))

end Blood.LLVM.Residual
