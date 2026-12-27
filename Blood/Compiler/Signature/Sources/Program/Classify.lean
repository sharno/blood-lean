import Blood.Compiler.Signature.Sources.Program.Batch

namespace Blood.Compiler.Signature.Sources.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Routine Alternatives unbind forList resume thenDo)
open Prove.Source.Typed (prepend)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

/-- The five returned buffers in declaration order, including the
unchanged input. -/
abbrev arguments (o : Origin) (g : Groups) : Env classifier :=
  (o, g.args.storage, g.args.held, g.slots, g.captures, g.services, ())

variable {lib : Code.Calls} {imp : Imports}

theorem exec_classify (o : Origin) (g : Groups) (cap : g.size + 1 < 2^64) :
    classify.exec (runtime lib imp) 0 (arguments o g) =
      some (arguments o (g.add (Groups.one o))) := by
  unfold Groups.size at cap
  have bit : g.args.storage.length + 1 < 2^64 := by omega
  have held : g.args.held.length + 1 < 2^64 := by omega
  have slot : g.slots.length + 1 < 2^64 := by omega
  have capture : g.captures.length + 1 < 2^64 := by omega
  have service : g.services.length + 1 < 2^64 := by omega
  cases o <;>
    simp [classify, Routine.exec, Stmt.run, Alternatives.run, select, prepend,
      Prove.Source.Typed.Control.dropBindings, boundPath, fields, Tag.field,
      Prove.Source.Typed.Term.eval, read, ref, Ref.get, Ref.set, resolve, runtime,
      meaning, mutate, append, Vector.appendOne, arguments, Groups.one, Groups.add,
      Origins.add, Groups.empty, bit, held, slot, capture, service]

/-- Three contracts, all discharged by interpreted declarations. -/
structure Linked (imp : Imports) : Prop where
  /-- Each successful append routes just one source. -/
  distribute : ∀ o g, g.size + 1 < 2^64 →
    imp.distribute o g = some (g.add (Groups.one o))
  /-- Prefix reduction and promotion into the current held buffer. -/
  storage : ∀ a, a.held.length + a.storage.length < 2^64 →
    imp.storage a = some ⟨(Compact.normalize .plain a.storage).kept,
      a.held ++ (Compact.normalize .plain a.storage).moved⟩
  /-- Mono-mode compaction of the other buffers. -/
  paths : ∀ m ps, ps.length < 2^64 →
    imp.paths m ps = some (Compact.normalize m ps).kept

end Blood.Compiler.Signature.Sources.Program
