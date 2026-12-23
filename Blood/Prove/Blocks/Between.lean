import Blood.Prove.Blocks.Body

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

namespace Between

/-- The last argument is the only mutable parameter. -/
abbrev params : Context := [("n", .size), ("pred_off", .buffer), ("pred_from", .buffer),
  ("stop", .stop), ("target", .size), ("sc", .scratch)]

/-- Outer scope after reserving one stamp. -/
abbrev marked : Context := ("mark", .word) :: params

/-- Inner scope after looking up the last pending block. -/
abbrev popped : Context := ("cur", .size) :: ("top", .size) :: marked

/-- The same code occurs in two different scopes. Expand at each site
so each occurrence of a name gets its own lexical resolution proof. -/
scoped macro "visit_entry%" : term =>
  `(Effect.localValue "p" (.widen (.get (read "pred_from") (read "pi")))
      (.localValue "is_stop"
        (.whenSome "s" (read "stop") (.test .eq (read "p") (read "s")))
        (.whenTrue (.both (.negate (read "is_stop"))
            (.ne (.mark (read "sc") (read "p")) (read "mark")))
          (.seq (.stamp (localRef "sc") (read "p") (read "mark"))
            (.seq (.push (localRef "sc") .stack (read "p"))
                  (.push (localRef "sc") .nodes (read "p")))))))

/-- Entry body in the outer scope. -/
def seedStep : Effect (("pi", .size) :: marked) := visit_entry%

/-- Entry body in the scope of the while loop. -/
def exploreStep : Effect (("pi", .size) :: popped) := visit_entry%

/-- The upper offset uses the checked increment of the same block id. -/
scoped macro "scan_predecessors% " key:str action:term : term =>
  `(Effect.range "pi"
    (.widen (.get (read "pred_off") (read $key)))
    (.widen (.get (read "pred_off") (.add (read $key) (.num 1))))
    $action)

/-- The initial predecessor loop deliberately does not mark target. -/
def seed : Effect marked := scan_predecessors% "target" seedStep

/-- Predecessor loop inside the stack traversal. -/
def explore : Effect popped := scan_predecessors% "cur" exploreStep

/-- Test the pending vector before subtracting one. -/
def nonempty : Term marked .bool :=
  .test .gt (.len (.list (read "sc") .stack)) (.num 0)

/-- Read the last element before reducing the vector length. -/
def iteration : Effect marked :=
  .localValue "top" (.sub (.len (.list (read "sc") .stack)) (.num 1)) <|
  .localValue "cur" (.index (.list (read "sc") .stack) (read "top")) <|
  .seq (.truncate (localRef "sc") .stack (read "top")) explore

/-- Once the stamp is available, both exit paths clear the work lists. -/
def clearAndScan : Body .word marked :=
  .perform (.clear (localRef "sc") .stack) <|
  .perform (.clear (localRef "sc") .nodes) <|
  .early (.test .ge (read "target") (read "n")) (read "mark") <|
  .perform seed <|
  .perform (.loop nonempty iteration) <|
  .value (read "mark")

/-- The complete dom_between_with program. An out-of-graph target
still allocates a mark and clears both vectors before returning. -/
def program : Body .word params :=
  .reserve "mark" (localRef "sc") (read "n") clearAndScan

end Between

end Blood.Prove.Blocks
