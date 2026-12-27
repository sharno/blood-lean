import Tests.BIR.Ownership.Routes
import Blood.Compiler.BIR.Wire.Transport

namespace Blood.Compiler.BIR.Ownership.Tests
open Compiler.Ownership (Duties)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Observations from the checked CFG, in the same order as the modules. -/
abbrev Rows := List (String × Body)

/-- A matching outer name is insufficient if a different function was linked. -/
def accepts (spec : String × Duties × Routes) (pair : (String × Body) × Wire.Artifact) : Bool :=
  let ((name, graph), a) := pair
  name == spec.1 && a.name == spec.1 &&
    (link a.bytes graph spec.2.1 64).any fun v =>
      v.wire.program.target == "x86_64-unknown-linux-gnu" &&
      v.wire.program.names == [(v.wire.program.entry, spec.1)] &&
      spec.2.2.realized v.program

/-- Neither collection may contain an unpaired observation. -/
def validate (graphs : Rows) (input : String) : Bool :=
  (Wire.artifacts input).any fun rows =>
    graphs.length == rows.length && Wire.Layout.aligned accepts contracts (graphs.zip rows)

/-- Byte-level certificates for every input pair with exact names,
declarations, target and independently supplied cleanup requirements. -/
structure Certified (gs : Rows) (input : String) : Prop where
  /-- The graph collection has exactly the required length. -/
  count : gs.length = contracts.length
  /-- The wire collection and the corresponding certificates. -/
  linked : ∃ rows, Wire.artifacts input = some rows ∧ rows.length = contracts.length ∧
    ∀ {i : Nat} {name duty paths}, contracts[i]? = some (name, duty, paths) →
      ∃ (g : Body) (a : Wire.Artifact), gs[i]? = some (name, g) ∧ rows[i]? = some a ∧ a.name = name ∧
        ∃ v : Linked a.bytes g duty, v.wire.program.target = "x86_64-unknown-linux-gnu" ∧
          v.wire.program.names = [(v.wire.program.entry, name)] ∧ Witnesses v paths

theorem certified {gs : Rows} {input : String} (ok : validate gs input = true) :
    Certified gs input := by
  simp only [validate, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨rows, parsed, length, checked⟩ := ok
  have size := Wire.Layout.aligned_length checked
  simp only [List.length_zip, length, Nat.min_self] at size
  refine ⟨length.trans size.symm, rows, parsed, size.symm, ?_⟩
  intro i name duty paths listed
  obtain ⟨⟨⟨key, graph⟩, a⟩, found, accepted⟩ := Wire.Layout.aligned_get checked listed
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at accepted
  obtain ⟨⟨rfl, same⟩, v, _, ⟨target, symbol⟩, pathsOk⟩ := accepted
  obtain ⟨_, _, g, w, eq⟩ :=
    List.getElem?_zipWith_eq_some.mp (show (List.zipWith Prod.mk gs rows)[i]? = _ from found)
  cases eq
  exact ⟨graph, _, g, w, same, v, target, symbol, witnessed pathsOk⟩

end Blood.Compiler.BIR.Ownership.Tests
