# Algorithm for generating incremental steps of Brownian Motion using Brownian Bridge

## Introduction

Basically I'm trying to learn how to program with AI-assisted formal methods,
for the purpose of pitching AI-driven development of a ‘quant library’ to an investment bank.
I myself had helped design and implement a quant library at another firm for more than 10 years.
The formal methods are one way to put governance around AI-driven development — obviously important
for a risk-taking institution.

Quant libraries often have a need to simulate Brownian motion. If quasi-random numbers are used
then the usual recommendation is to generate the Brownian motion with the recursive Brownian
Bridge construction so that the lowest dimensions of the quasi-random sequence (of vectors)
can be assigned to the “most important part” of the path. Yet, if one is simulating a
stochastic process like local volatility, we still need to access the increments of
Brownian motion, forward through time, as if one were simulating the Brownian motion as a
random walk (independent increments).

So all the way back when I was working in the quant library for my old firm, I figured out a
way to re-formulate the Brownian Bridge simulation “incrementally”. The most important aspect
of the algorithm is that it only needs to store a number of intermediate values equal to
the maximum depth of the tree that represents the Brownian-Bridge plan.  When the simulation is
vectorized, as it must for reasonable performance, the scheme saves significant amounts of
memory and thus is more cache-friendly.

I do not have the source code of the proprietary quant library that I had worked on, or the
rough proof/argument that I made on the correctness of my formulation.  It is usually not found
in textbooks, e.g. Glasserman's Monte Carlo Methods in Financial Engineering.

Below is a reproduction of the algorithm.  I would like to investigate the formal methods
that can be used to prove it correct.

## Problem set-up and notation

Let the distinct time points (represented as positive numbers) to use in the Brownian bridge be arranged
in a binary tree (not necessarily a full tree), such that in-order traversal of the tree gives
the time points in increasing order.

Assume the initial condition for the Brownian motion is 0 at time `t0 = 0`.

 - `L(n)`, `R(n)` means the left child node and right child node of node `n`, respectively
 - `T(n)` means the time point associated with the node `n`
 - `nT` refers to the root node, with the maximal `T(·)`
   - It possesses no right node `R(nT)`
 - `Z(n)` is a variable associated with node `n`,
   which holds the current computed value of the next increment of Brownian motion

## The algorithm in pseudo-code

Define the following recursive procedure that runs on the nodes of the binary tree:

```
proc Generate(n, t, q):
  # n, q are nodes
  # n is not nT
  # [t, T(q)] bracket the current sub-interval in the Brownian bridge, with t0 ≤ t < T(q)

  # Brownian bridge with "interpolated" conditional variance and mean
  Z(n) ← random normal sample (for n's QMC dimension) 
         with variance
           (T(n)-t) * (T(q)-T(n)) / (T(q)-t)
         and mean
           Z(q) * (T(n)-t) / (T(q)-t)

  # Deduct current increment from node at right bracket
  Z(q) ← Z(q) - Z(n)

  if L(n) exists:
    Generate(L(n), t, n)

  Emit Z(n) as the next increment of Brownian motion

  If R(n) exists:
    # tail call
    Generate(R(n), T(n), q)
```

To generate all steps of the Brownian motion in order,
we run:

```
Z(nT) ← random normal sample (for nT's QMC dimension) 
        with variance T(nT) 
        and mean 0

if L(nT) exists:
  Generate(L(nT), t0, nT)

Emit Z(nT)
```
