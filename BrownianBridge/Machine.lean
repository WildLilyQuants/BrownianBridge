/-
The first formulation in notes/InitialProposal.md, written the way production code
would run it:
 ① a frame records what a node pointer would give access to: `T(n)` and `R(n)`;
 ② `Z` is a pre-allocated array of `H` slots, each holding a value in `V` (one
   number, or one per path of a SIMD batch). A frame's slot is its position on the
   stack (the number of frames below it), so the parent `p` of a call is always the
   top frame, and a popped frame's slot is reused by the next call;
 ③ the recursion is a small-step machine with an explicit stack of activation
   records, and each step may emit one increment (a coroutine yield);
 ④ the call on the right sub-tree is a tail call: its caller's frame is popped first.
-/
import BrownianBridge.Defs

namespace BrownianBridge

universe u v w

/-- Height of a sub-tree: the number of nodes on its longest root-to-leaf path. -/
def Tree.height {K : Type u} {ι : Type v} : Tree K ι → ℕ
  | .nil => 0
  | .node l _ _ r => max l.height r.height + 1

/-- The most frames that a call on this sub-tree has on the stack at once. A node's
frame stays while its left sub-tree runs; its right sub-tree runs after it is popped. -/
def Tree.slots {K : Type u} {ι : Type v} : Tree K ι → ℕ
  | .nil => 0
  | .node l _ _ r => max (l.slots + 1) r.slots

/-- Height of a plan, counting the root. -/
def Plan.height {K : Type u} {ι : Type v} (plan : Plan K ι) : ℕ := plan.left.height + 1

/-- Slots (and frames) the machine needs for a plan, counting the root. At most
`plan.height` (see `Plan.slots_le_height`), and smaller for right-leaning trees. -/
def Plan.slots {K : Type u} {ι : Type v} (plan : Plan K ι) : ℕ := plan.left.slots + 1

/-! ### Slots: an array of `H` values -/

section Slots
variable {V : Type w} [Zero V] {H : ℕ}

/-- Read slot `j`. Out of range reads give 0; the proofs show they never happen. -/
def rd (Z : Fin H → V) (j : ℕ) : V := if h : j < H then Z ⟨j, h⟩ else 0

/-- Write slot `j`. Out of range writes do nothing; the proofs show they never happen. -/
def wr (Z : Fin H → V) (j : ℕ) (x : V) : Fin H → V := fun k => if k.val = j then x else Z k

end Slots

/-- Activation record of `Generate(n, t, p)` while it waits for its left sub-tree.
On return it emits `Z(n)` and tail-calls `Generate(R(n), T(n), p)`, where `p` is the
frame below this one.

Note that `n`, i.e. the current node, and `t`, i.e. the start time,
is not stored in `Frame` because it is in `Ctrl` instead.
-/
structure Frame (K : Type u) (ι : Type v) where
  T : K           -- T(n)
  r : Tree K ι    -- R(n)

/-- What the machine does next: call `Generate(n, t, p)`, where `p` is the top
frame, or return to the top frame.

`Ctrl` corresponds roughly to what the quant author would call the
‘instruction pointer’ for the current invocation of `Generate(n, t, p)`.
`ret` means to yield (emit) the Brownian motion increment (`Z(n)`),
while `call(…)` refers to just before entering a new invocation
of `Generate(n, t, p)`.

The parameters are encoded in `call(…)` because they are omitted
from `Frame`.  They are actually not needed after yielding the Brownian
motion increment, so are not stored in `Frame` in this theoretical model
of the algorithm.

In the case of `call(…)`, the top of `stack` has the activation record
for the parent `p`, not for the current node `n`.  But in the case of
`ret`, the top of `stack` is the activation record for `n`.
-/
inductive Ctrl (K : Type u) (ι : Type v) where
  | call (n : Tree K ι) (t : K)
  | ret

structure State (K : Type u) (V : Type w) (ι : Type v) (H : ℕ) where
  Z : Fin H → V
  ctrl : Ctrl K ι
  stack : List (Frame K ι)   -- top first

variable {K : Type u} {V : Type w} {ι : Type v} [Field K] [AddCommGroup V] [Module K V] {H : ℕ}

/-- One step. Returns `none` when finished, otherwise the emitted value (if any)
and the next state. A call on an empty sub-tree returns at once; that is the same
as the pseudo-code's "if L(n) exists" checks. -/
def step (W : Noise K V ι) : State K V ι H → Option (Option V × State K V ι H)
  | ⟨Z, .call .nil _, stk⟩ => some (none, ⟨Z, .ret, stk⟩)
  | ⟨Z, .call (.node l T i r) t, p :: stk⟩ =>
    -- p's slot is stk.length; n's slot is the next one up.
    let d := stk.length + 1
    -- Z(n) ← sample with mean Z(p)·(T(n)-t)/(T(p)-t)
    let Z := wr Z d (((T - t) / (p.T - t)) • rd Z stk.length + W.bridge t T p.T i)
    -- Z(p) ← Z(p) - Z(n)
    let Z := wr Z stk.length (rd Z stk.length - rd Z d)
    -- Generate(L(n), t, n): push n's frame, which now owns slot d
    some (none, ⟨Z, .call l t, ⟨T, r⟩ :: p :: stk⟩)
  | ⟨_, .call (.node ..) _, []⟩ => none   -- unreachable: a parent frame is always present
  | ⟨Z, .ret, n :: stk⟩ =>
    -- emit Z(n), pop n's frame, tail-call Generate(R(n), T(n), p) in n's old slot
    some (some (rd Z stk.length), ⟨Z, .call n.r n.T, stk⟩)
  | ⟨_, .ret, []⟩ => none

/-- Run up to `k` steps, collecting the emitted values. -/
def stepN (W : Noise K V ι) : ℕ → State K V ι H → List V × State K V ι H
  | 0, s => ([], s)
  | k + 1, s =>
    match step W s with
    | none => ([], s)
    | some (e, s') =>
      let (es, s'') := stepN W k s'
      (e.toList ++ es, s'')

/-- Initial state: slot 0 holds the root's draw `Z(nT)`, the root's frame (which has
no right sub-tree) waits to emit it, and the machine calls `Generate(L(nT), t0, nT)`. -/
def init (W : Noise K V ι) (plan : Plan K ι) : State K V ι plan.slots where
  Z := wr (fun _ => 0) 0 (W.root plan.T plan.i)
  ctrl := .call plan.left 0
  stack := [⟨plan.T, .nil⟩]

/-- Exact number of steps taken by a call on a sub-tree, including its return. -/
def cost {K : Type u} {ι : Type v} : Tree K ι → ℕ
  | .nil => 1
  | .node l _ _ r => 1 + (cost l + (1 + cost r))

end BrownianBridge
