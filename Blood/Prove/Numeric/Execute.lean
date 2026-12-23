import Blood.Prove.Numeric.Elab

namespace Blood.Prove.Numeric

/-- Run an entry point of a closed group of source definitions. An unknown
name or a mismatched signature leaves the invocation undefined. -/
def execute (texts : List String) (h : Header) (frame : Frame h.params) :
    Option h.result.Value := do
  let lib ← build texts
  let proc ← lib.find? (·.header.name == h.name)
  if same : proc.header = h then
    let body : h.Body := same ▸ proc.body
    body frame
  else none

/-- Reduction to the verified implementation of a particular entry point. -/
theorem execute_eq {texts : List String} {lib : Library} {proc : Procedure}
    (linked : build texts = some lib)
    (entry : lib.find? (·.header.name == proc.header.name) = some proc)
    (args : Frame proc.header.params) :
    execute texts proc.header args = proc.body args := by
  simp [execute, linked, entry]

end Blood.Prove.Numeric
