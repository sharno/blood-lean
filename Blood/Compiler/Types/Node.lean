import Blood.Compiler.Schema

/-! A type node decomposes into a local label and ordered child IDs.
A definition's identity depends on where its slot path is resolved. -/
namespace Blood.Compiler.Types

/-- A path through the dependency graph, including the forwarding bit. -/
structure Path where
  /-- Indices relative to each successive dependency. -/
  slots : List Nat
  /-- An unresolved forward marker has a distinct identity. -/
  forwarded : Bool
deriving DecidableEq

/-- Exactly the childless nodes compared by direct equality in `ty_step`. -/
inductive Leaf where
  /-- Unit. -/
  | unit
  /-- Bottom. -/
  | never
  /-- Boolean. -/
  | bool
  /-- Signedness and width are both significant. -/
  | int (signed : Bool) (bits : Nat)
  /-- Floating-point width. -/
  | float (bits : Nat)
  /-- String. -/
  | text
  /-- Generic parameter. -/
  | param (id : Nat)
deriving DecidableEq

/-- Constructors with one child compared exactly even in a read context. -/
inductive Unary where
  /-- Borrowed sequence. -/
  | slice
  /-- Fixed number of elements. -/
  | array (length : Nat)
  /-- Fixed number of lanes. -/
  | simd (width : Nat)
  /-- Owned sequence. -/
  | buf
  /-- Exclusive reference. -/
  | mut
deriving DecidableEq

/-- Children reached by ordinal. Return types follow all parameter types. -/
inductive Group where
  /-- Structural product. -/
  | tuple
  /-- Function with these parameter conventions. -/
  | fn (modes : List Binder)
  /-- Closure with these conventions and failure behavior. -/
  | closure (modes : List Binder) (forwards : Bool)
deriving DecidableEq

/-- Nominal families that require an environment lookup. -/
inductive Nominal where
  /-- A named declaration. -/
  | named
  /-- A particular variant. -/
  | variant (index : Nat)
deriving DecidableEq

/-- One layer of the type graph, grouped by the child access protocol. -/
inductive Layer where
  /-- No recursive obligation. -/
  | atom (value : Leaf)
  /-- Single exact child. -/
  | single (kind : Unary) (child : Nat)
  /-- Shared reference, transparent only under Collapse. -/
  | view (child : Nat)
  /-- Signature or tuple. -/
  | group (kind : Group) (children : List Nat)
  /-- Environment-dependent head and arguments. -/
  | nominal (kind : Nominal) (path : Path) (args : List Nat)
  /-- Unification variables cannot be compared across tables by index. -/
  | infer (id : Nat)
deriving DecidableEq

/-- Child IDs and their order are independent of nominal resolution. -/
def Layer.children : Layer → List Nat
  | .atom _ | .infer _ => []
  | .view x | .single _ x => [x]
  | .nominal _ _ args | .group _ args => args

/-- The observable data at one node, with names interpreted in its own table. -/
inductive Label (δ : Type) where
  /-- Constructor and payload of a leaf. -/
  | atom (value : Leaf)
  /-- Constructor and payload of an exact unary node. -/
  | single (kind : Unary)
  /-- One shared reference. -/
  | view
  /-- Signature metadata or tuple. -/
  | group (kind : Group)
  /-- Nominal metadata and resolved identity. -/
  | nominal (kind : Nominal) (name : δ)
  /-- A local inference variable. -/
  | infer (id : Nat)
deriving DecidableEq

/-- Resolve just the nominal identity. Arity is checked separately. -/
def Layer.label {δ : Type} (resolve : Path → δ) : Layer → Label δ
  | .atom a => .atom a
  | .single c _ => .single c
  | .view _ => .view
  | .group k _ => .group k
  | .nominal k p _ => .nominal k (resolve p)
  | .infer i => .infer i

/-- The child accessor for `Kids` and `Nominal` steps. A unary step already
carries its children in the answer and has no entry in this accessor. -/
def Layer.indexed : Layer → List Nat
  | .atom _ | .single .. | .view _ | .infer _ => []
  | .group _ xs | .nominal _ _ xs => xs

/-- Inference variables do not occur in sealed signatures or CFGs. -/
def Layer.resolved : Layer → Bool
  | .infer _ => false
  | .atom _ | .single .. | .view _ | .group .. | .nominal .. => true

end Blood.Compiler.Types

namespace Blood.Compiler.Ty
open Types

/-- The exact fields contributing to one comparison step. -/
def layer : Ty → Layer
  | .unit => .atom .unit
  | .never => .atom .never
  | .bool => .atom .bool
  | .int s b => .atom (.int s b)
  | .float b => .atom (.float b)
  | .text => .atom .text
  | .param p => .atom (.param p)
  | .named slots f args => .nominal .named ⟨slots, f⟩ args
  | .slice x => .single .slice x
  | .array n x => .single (.array n) x
  | .tuple xs => .group .tuple xs
  | .simd x n => .single (.simd n) x
  | .buf x => .single .buf x
  | .fn ps r => .group (.fn (ps.map Prod.fst)) (ps.map Prod.snd ++ [r])
  | .closure ps r f => .group (.closure (ps.map Prod.fst) f) (ps.map Prod.snd ++ [r])
  | .view x => .view x
  | .mut x => .single .mut x
  | .variant slots f i => .nominal (.variant i) ⟨slots, f⟩ []
  | .infer v => .infer v

/-- Type references in declaration order, with the result last. -/
def children (t : Ty) : List Nat := t.layer.children

/-- Immediate parts stored by value according to `ty_stored`.
Nominal definitions need their own field lookup. -/
def stored (t : Ty) : List Nat :=
  match t with
  | .tuple _ | .array .. | .buf _ | .simd .. => t.children
  | .unit | .never | .bool | .int .. | .float _ | .text | .param _ | .named .. | .slice _ |
    .fn .. | .closure .. | .view _ | .mut _ | .variant .. | .infer _ => []

/-- Re-indexing a type table affects child references only. -/
def remap (f : Nat → Nat) (t : Ty) : Ty := match t with
  | .named slots mark args => .named slots mark (args.map f)
  | .slice x => .slice (f x)
  | .array n x => .array n (f x)
  | .tuple xs => .tuple (xs.map f)
  | .simd x n => .simd (f x) n
  | .buf x => .buf (f x)
  | .fn ps r => .fn (ps.map (Prod.map id f)) (f r)
  | .closure ps r m => .closure (ps.map (Prod.map id f)) (f r) m
  | .view x => .view (f x)
  | .mut x => .mut (f x)
  | .unit | .never | .bool | .int .. | .float _ | .text | .param _ | .variant .. | .infer _ => t

/-- Table re-indexing preserves every head label, including parameter binders. -/
theorem remap_label {δ : Type} (t : Ty) (f : Nat → Nat) (resolve : Path → δ) :
    (t.remap f).layer.label resolve = t.layer.label resolve := by
  cases t <;> simp [remap, layer, Layer.label, List.map_map, Function.comp_def]

/-- Table re-indexing preserves arity, repetitions and the position of every child. -/
theorem remap_children (t : Ty) (f : Nat → Nat) :
    (t.remap f).children = t.children.map f := by
  cases t <;> simp [remap, children, layer, Layer.children, List.map_map, Function.comp_def]

/-- Re-indexing preserves the by-value containment edges. -/
theorem remap_stored (t : Ty) (f : Nat → Nat) :
    (t.remap f).stored = t.stored.map f := by
  cases t <;> simp [remap, stored, children, layer, Layer.children]

end Blood.Compiler.Ty
