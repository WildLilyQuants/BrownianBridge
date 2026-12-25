/-
The first formulation in notes/InitialProposal.md, written the way production code
would run it:
 ① a frame records what a node pointer would give access to (time, right sub-tree, slot);
 ② `Z` is a pre-allocated array of `H` slots, indexed by node depth;
 ③ the recursion is a small-step machine with an explicit stack of activation
   records, and each step may emit one increment (a coroutine yield);
 ④ the call on the right sub-tree is a tail call: its caller's frame is popped first.
-/
import BrownianBridge.Defs

namespace BrownianBridge

universe u v

/-- Height of a sub-tree: the number of nodes on its longest root-to-leaf path. -/
def Tree.height {K : Type u} {ι : Type v} : Tree K ι → ℕ
  | .nil => 0
  | .node l _ _ r => max l.height r.height + 1

/-- Height of a plan, counting the root. A plan needs exactly this many `Z` slots. -/
def Plan.height {K : Type u} {ι : Type v} (plan : Plan K ι) : ℕ := plan.left.height + 1

/-! ### Slots: an array of `H` values indexed by depth -/

section Slots
variable {K : Type u} [Zero K] {H : ℕ}

/-- Read slot `j`. Out of range reads give 0; the proofs show they never happen. -/
def rd (Z : Fin H → K) (j : ℕ) : K := if h : j < H then Z ⟨j, h⟩ else 0

/-- Write slot `j`. Out of range writes do nothing; the proofs show they never happen. -/
def wr (Z : Fin H → K) (j : ℕ) (x : K) : Fin H → K := fun k => if k.val = j then x else Z k

end Slots

/-- Activation record of `Generate(n, t, p)` while it waits for its left sub-tree.
On return it emits `Z(n)` and tail-calls `Generate(R(n), T(n), p)`. Here `p` is the
‘parent’ in the call stack: the frame below this one (an ancestor node, not
necessarily the tree parent, because right calls are tail calls). -/
structure Frame (K : Type u) (ι : Type v) where
  T : K           -- T(n)
  r : Tree K ι    -- R(n)
  d : ℕ           -- slot of n (its depth)
  pT : K          -- T(p)
  pd : ℕ          -- slot of p

/-- What the machine does next: call `Generate(n, t, p)` (the node `n` sits at
depth `d`, and `p` has time `pT` and slot `pd`), or return to the top frame. -/
inductive Ctrl (K : Type u) (ι : Type v) where
  | call (n : Tree K ι) (d : ℕ) (t pT : K) (pd : ℕ)
  | ret

structure State (K : Type u) (ι : Type v) (H : ℕ) where
  Z : Fin H → K
  ctrl : Ctrl K ι
  stack : List (Frame K ι)

variable {K : Type u} {ι : Type v} [Field K] {H : ℕ}

/-- One step. Returns `none` when finished, otherwise the emitted value (if any)
and the next state. A call on an empty sub-tree returns at once; that is the same
as the pseudo-code's "if L(n) exists" checks. -/
def step (N : Noise K ι) : State K ι H → Option (Option K × State K ι H)
  | ⟨Z, .call .nil _ _ _ _, stk⟩ => some (none, ⟨Z, .ret, stk⟩)
  | ⟨Z, .call (.node l T i r) d t pT pd, stk⟩ =>
    -- Z(n) ← sample with mean Z(p)·(T(n)-t)/(T(p)-t)
    let Z := wr Z d (rd Z pd * (T - t) / (pT - t) + N.bridge t T pT i)
    -- Z(p) ← Z(p) - Z(n)
    let Z := wr Z pd (rd Z pd - rd Z d)
    -- Generate(L(n), t, n), keeping this frame to finish afterwards
    some (none, ⟨Z, .call l (d + 1) t T d, ⟨T, r, d, pT, pd⟩ :: stk⟩)
  | ⟨Z, .ret, f :: stk⟩ =>
    -- emit Z(n), pop the frame, tail-call Generate(R(n), T(n), p)
    some (some (rd Z f.d), ⟨Z, .call f.r (f.d + 1) f.T f.pT f.pd, stk⟩)
  | ⟨_, .ret, []⟩ => none

/-- Run up to `k` steps, collecting the emitted values. -/
def stepN (N : Noise K ι) : ℕ → State K ι H → List K × State K ι H
  | 0, s => ([], s)
  | k + 1, s =>
    match step N s with
    | none => ([], s)
    | some (e, s') =>
      let (es, s'') := stepN N k s'
      (e.toList ++ es, s'')

/-- Initial state: `Z(nT)` holds the root's draw, the root's frame (which has no
right sub-tree) waits to emit it, and the machine calls `Generate(L(nT), t0, nT)`. -/
def init (N : Noise K ι) (plan : Plan K ι) : State K ι plan.height where
  Z := wr (fun _ => 0) 0 (N.root plan.T plan.i)
  ctrl := .call plan.left 1 0 plan.T 0
  stack := [⟨plan.T, .nil, 0, plan.T, 0⟩]

/-- Exact number of steps taken by a call on a sub-tree, including its return. -/
def cost {K : Type u} {ι : Type v} : Tree K ι → ℕ
  | .nil => 1
  | .node l _ _ r => 1 + (cost l + (1 + cost r))

end BrownianBridge
