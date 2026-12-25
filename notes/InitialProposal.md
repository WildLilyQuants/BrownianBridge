# Algorithm for generating incremental steps of Brownian Motion using Brownian Bridge

## Introduction

Basically I'm trying to learn how to program with AI-assisted formal methods,
for the purpose of pitching AI-driven development of a ‘quant library’ to an investment bank.
I myself had helped design and implement a quant library at another firm for more than 10 years
in the pre-AI era.  The formal methods are one way to put governance around AI-driven
development — obviously important for a risk-taking institution.

Quant libraries often have a need to simulate Brownian motion. If quasi-random numbers are used
then the usual recommendation is to generate the Brownian motion with the recursive Brownian
Bridge construction, so that the lowest dimensions of the quasi-random sequence (of vectors)
can be assigned to the “most important parts” of the path. Yet, if one is simulating a
stochastic process like local volatility, we still need to access the increments of
Brownian motion, forward through time, as if one were simulating the Brownian motion as a
random walk (independent increments).

When I was working for my old firm, I had figured out a way to re-formulate the Brownian Bridge
simulation “incrementally”. A critical aspect of the simulation is that it only needs
intermediate storage of size `O(h)`, where `h` is the height of the binary tree that 
represents the Brownian-Bridge plan.  When the simulation is vectorized, as it must for reasonable
performance, buffering only `O(h)` results saves significant amounts of memory and
thus is more cache-friendly.

I do not have the source code of the proprietary quant library that I had worked on, or the
rough proof/argument that I made on the correctness of my formulation.  It is usually not found
in textbooks, e.g. Paul Glasserman's *Monte Carlo Methods in Financial Engineering*.

Below is a reproduction of the algorithm I wrote down in an afternoon.  I would like to 
investigate what formal methods can be used to prove it correct.

## Problem set-up and notation

Let the distinct time points to use in the Brownian bridge, represented as positive numbers, be
arranged in a binary tree, such that in-order traversal of the tree gives the time points in
increasing order.  The tree is not necessarily a full tree; it is constructed based on
heuristics regarding what the important time points of the Brownian path are.

Assume the initial condition for the Brownian motion is 0 at time `t0 = 0`.

 - `L(n)`, `R(n)` means the left child node and right child node of node `n`, respectively.
 - `T(n)` means the time point associated with the node `n`.
 - `nT` refers to the root node, with the maximal `T(·)`.
   - It possesses no right node `R(nT)`.
 - `Z(n)` is a variable associated with node `n`,
   which holds the current computed value of the next increment of Brownian motion.
   - You may consider it scalar-valued (for simplicity); or
   - Vector-valued (e.g. when generating many samples at once, or for 
     multiple spatial dimensions)

## The algorithm in pseudo-code

Define the following recursive procedure that runs on the nodes of the binary tree
(for the Brownian-Bridge plan).

```
proc Generate(n, t, p):
  # n, p refer to nodes.
  #   n is the target node to process; it must not be nT.
  #   p is the ‘parent’ node that invoked this procedure recursively.
  #     (Note: p is actually an ancestor node when processing a right branch.
  #      But p does refer to the parent in the call stack if the invocation
  #      for the right branch is implemented as a tail call.)
  #
  # [t, T(p)] bracket the current sub-interval in the Brownian bridge, 
  #   with t0 ≤ t < T(n) < T(p).

  # Brownian bridge with "interpolated" conditional variance and mean
  Z(n) ← Gaussian sample (for n's QMC dimension) 
         with variance
           (T(n)-t) * (T(p)-T(n)) / (T(p)-t)
         and mean
           ((T(n)-t) / (T(p)-t)) * Z(p)

  # Deduct current increment from node at right bracket
  Z(p) ← Z(p) - Z(n)

  if L(n) exists:
    Generate(L(n), t, n)

  Emit Z(n) as the next increment of Brownian motion

  If R(n) exists:
    # tail call
    Generate(R(n), T(n), p)
```

To generate all steps of the Brownian motion in order,
we run:

```
Z(nT) ← Gaussian sample (for nT's QMC dimension) 
        with variance T(nT) 
        and mean 0

if L(nT) exists:
  Generate(L(nT), t0, nT)

Emit Z(nT)
```

## The algorithm in pseudo-code, alternate formulation

The following re-formulation makes the updates to the increments more explicit,
which might help in formal proofs.

```
proc Generate(n, t, u, y):
  # n is the target node, or nil.
  #
  # If n is nil, this procedure returns 0 immediately and does nothing else.
  # This case is used to handle empty sub-trees.
  #
  # Otherwise, when n is not nil:
  #
  # [t, u] brackets the current sub-interval in the Brownian bridge, 
  #   with t0 ≤ t < T(n) ≤ u.
  #
  # y is the initial value of Z(p) from the first formulation, i.e. the increment
  # of Brownian motion from t to u.
  #
  # This procedure returns the accumulated increment of the Brownian motion from t, 
  # to the latest time reachable from the sub-tree rooted at n.  If u is T(p)
  # from the first formulation, then “the latest time reachable…” is the
  # predecessor of u in the tree.

  if n is nil:
    return 0

  # Increment over the interval [t, T(n)] conditional on parent's bridge over [t, u].
  # This formula collapses to z = y when n = nT, 
  #   which may be handled as a special case instead.
  z := Gaussian sample (for n's QMC dimension) 
       with variance
         (T(n)-t) * (u-T(n)) / (u-t)
       and mean
         ((T(n)-t) / (u-t)) * y

  # wL is the accumulated increment on [t, pred T(n)].
  # wL = 0 and pred T(n) = t if L(n) is nil.
  wL := Generate(L(n), t, T(n), z)

  Emit (z-wL) as the next increment, over [pred T(n), T(n)]

  # wR is the accumulated increment over [T(n), pred u].
  # R(n) being nil means pred u = T(n), for n ≠ nT.
  # If n = nT, then wR = 0 and pred u is replaced by u = nT = T(n).
  wR := Generate(R(n), T(n), u, y-z)

  # Return the accumulated increment over [t, last time point]
  return z+wR
```

To generate all steps of the Brownian motion in order,
we run:

```
z := Gaussian sample (for nT's QMC dimension) 
     with variance T(nT) 
     and mean 0

Generate(nT, t0, T(nT), z)
```

## More details about the implementation

The C++ implementation that I had worked on hews closely to the first formulation.  Some additional color:

1. Nodes were represented as pointers from which the associated time point, QMC index, etc. were looked up.
2. The array Z was pre-allocated and indexed by depth.  
3. The pseudo-code is written as if one Gaussian sample is generated at a time, but the real code
   generated many samples of a multi-dimensional Brownian path.  So `Z` is realized as a 
   3-dimensional array.
4. The equivalent of `Generate` was written as an iterative procedure that reified the activation records
   of the recursion, because it needs to act as a coroutine when it ‘emits’ a Brownian motion increment.
5. The reification did implement the recursive call for the right branch as a tail call;
   the current activation record gets erased.

## Why do tail recursion for the right branch?

The tail recursion seems like a minor optimization, but has several desirable consequences:

1. That the value slots `Z(·)` cannot collide when indexed by the *depth of the call stack*
   becomes intuitively obvious.  Each invocation of `Generate` (first formulation) only
   manipulates `Z(n)` (the current slot) and `Z(p)` (the slot of the parent in the call stack).

   The value slots will also not collide when indexed by the *depth in the tree*, but that
   is a little harder to see.  

   The depth of a node in the tree, of course, is always greater or equal to the depth of
   its activation record in the call stack.
   
2. With `Z(·)` being indexed by the depth of the call stack, when it is viewed as an array
   in a debugger, there will not be garbage values left over from the previous invocations
   in the middle of the array.

3. Keeping the active/live part of the `Z(·)` array compact improves cache locality.

4. The proofs are simplified:
   - A slot corresponds exactly to the frame's position on the stack.  
   - The parent's slot always come from the frame below.  The parent,
     and the current depth, do not need to be passed in as separate
     arguments inside some portions of the proof.

5. The code for the reifying the call stack simplifies.  
   - The current activation record can be unconditionally removed after
     emitting `Z(n)`. 
   - There does not need to be a third ‘return address’ or ‘instruction pointer’
     that needs to be recorded on the activation record, corresponding to when
     the recursive invocation for the right branch returns.
