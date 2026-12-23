import Blood.Model

namespace Blood

variable {n : Nat}

/-- Compute the writes of straight-line code and both alternatives. At a call,
use the supplied summary, rebased to the receiver, without unfolding recursion. -/
def writes (s : Summary n) : Cmd n → List Path
  | .write target => [target]
  | .seq a b | .choice a b => writes s a ++ writes s b
  | .call f receiver => (s f).map (receiver ++ ·)

/-- An ancestor in the summary covers all writes below it. -/
def validate (p : Program n) (s : Summary n) : Bool :=
  (List.finRange n).all fun f =>
    (writes s (p f)).all fun target =>
      (s f).any fun claimed => decide (claimed <+: target)

/-- Every potential write must avoid the entire protected subtree and its ancestors. -/
def avoids (view : Path) (targets : List Path) : Bool :=
  targets.all fun target => decide (¬ Overlap view target)

/-- The caller supplies a view that must stay live for the entire command. -/
def accepts (p : Program n) (s : Summary n) (entry : Cmd n) (view : Path) : Bool :=
  validate p s && avoids view (writes s entry)

end Blood
