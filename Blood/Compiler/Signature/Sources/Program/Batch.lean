import Blood.Compiler.Signature.Sources.Program.Dispatch

namespace Blood.Compiler.Signature.Sources.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Overlap (Key)
open Surface (Expr)

set_option maxRecDepth 8192

/-- Batch update parameters. -/
abbrev batch : Scope := [("srcs", .origins), ("more", .origins)]

/-- Buffer locals in declaration stack order. -/
abbrev groups : Scope :=
  ("read_only", .bool) :: ("services", .services) :: ("call_envs", .paths) :: ("type_slots", .paths) ::
  ("held", .paths) :: ("storage", .paths) :: batch

/-- Output vector after capacity calculation. -/
abbrev output : Scope := ("out", .origins) :: groups

/-- The calls in both input loops target the very same five buffers. -/
def distribute : Body (("x", .origin) :: groups) :=
  .act (.distribute (read "x")
    ⟨ref "storage", ref "held", ref "type_slots", ref "call_envs", ref "services"⟩)

/-- Service slots have no associated steps. -/
def emitService : Body (("sl", .service) :: output) :=
  .act (.push .origin (ref "out") (.one .service (read "sl")))

/-- Append in canonical order then replace the original vector. -/
def emit : Body output :=
  .seq (.each "p" .path (read "storage") (emitPath .storage)) <|
  .seq (.each "p" .path (read "held") (emitPath .held)) <|
  .seq (.each "p" .path (read "type_slots") (emitPath .slot)) <|
  .seq (.each "p" .path (read "call_envs") (emitPath .capture)) <|
  .seq (.each "sl" .service (read "services") emitService) <|
  .seq (.whenTrue (read "read_only") (.act (.push .origin (ref "out") (.lit .copied)))) <|
  .assign (ref "srcs") (read (k := .origins) "out")

/-- Left-associated sums with an overflow check at each addition. -/
def capacity : Term groups .size :=
  .two .add (.two .add (.two .add
    (.two .add (.one (.count .path) (read "storage")) (.one (.count .path) (read "held")))
    (.one (.count .path) (read "type_slots"))) (.one (.count .path) (read "call_envs")))
    (.one (.count .service) (read "services"))

/-- Normalize storage first, so the promoted paths participate in the
subsequent held compaction. Then reduce the other three partitions. -/
def reduce : Body groups :=
  .seq (.act (.storage (ref "storage") (ref "held"))) <|
  .seq (.act (.paths (ref "held") .through)) <|
  .seq (.act (.paths (ref "type_slots") .plain)) <|
  .seq (.act (.paths (ref "call_envs") .plain)) <|
  .seq (.act (.sort (ref "services"))) <|
  .seq (.act (.dedup (ref "services"))) <|
  .bind "out" .explicit (.one .reserve capacity) emit

/-- Iterate over both input rows in the source order. -/
def collect : Body groups :=
  .seq (.each "x" .origin (read "srcs") distribute) <|
  .seq (.each "x" .origin (read "more") distribute) reduce

/-- Empty incoming batches return immediately. -/
def merge : Proc batch where
  visibility := .priv
  name := "sg_note_sources"
  passing
    | "srcs" => .mutable
    | _ => .value
  body :=
    .leaveIf rfl (.two .eq (.one (.count .origin) (read "more")) (.lit .zero)) <|
    .bind "storage" .explicit (.lit .paths) <|
    .bind "held" .explicit (.lit .paths) <|
    .bind "type_slots" .explicit (.lit .paths) <|
    .bind "call_envs" .explicit (.lit .paths) <|
    .bind "services" .explicit (.lit .services) <|
    .bind "read_only" .infer (.either (.two .contains (read "srcs") (.lit .copied))
      (.two .contains (read "more") (.lit .copied))) collect

/-- The singleton path has two independent early returns. -/
def add : Proc [("srcs", .origins), ("s", .origin)] where
  visibility := .priv
  name := "sg_note_source"
  passing
    | "srcs" => .mutable
    | _ => .value
  body :=
    .seq (.whenTrue (.two .eq (.one (.count .origin) (read "srcs")) (.lit .zero))
      (.seq (.act (.push .origin (ref "srcs") (.one .clone (read "s")))) (.leave rfl))) <|
    .leaveIf rfl (.two .contains (read "srcs") (read "s")) <|
    .act (.merge (ref "srcs") (.one .single (.one .clone (read "s"))))

end Blood.Compiler.Signature.Sources.Program
