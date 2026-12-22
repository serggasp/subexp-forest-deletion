module

public import SubexpDeletion.Basic
public import Algolean.QueryModel

@[expose] public section

/-!
# `thm:fvs` with running time, in Algolean's query model

Deterministic Feedback Vertex Set in time `2^k · 2^{O(g(k))} · |I|^{O(1)}`,
`g(k) = k (log log k)^2 / √(log k)`, as a corollary of Cao–Chen–Liu
(`thm:ccl`) and Wu–Wang (`thm:wuwang`).

## Cost model (Algolean `Prog` / `Model`)

An algorithm is a `Prog FVSOps α`: a program built from the queries of
`FVSOps` with ordinary Lean control flow. A `Model` interprets each query
(`evalQuery`) and gives it a cost (`cost`); `Prog.eval` runs a program and
`Prog.time` adds up the costs of the queries it makes. Pure Lean
computation between queries costs nothing, so every step that costs time
must be a query:

* `wuWang`, `kernel`, `lift` are the cited algorithms (`thm:wuwang`,
  `thm:ccl`);
* `step G` stands for one round of our own polynomial-time bookkeeping on an
  instance built from `G` (forming a guess and its instance, comparing
  sizes, set unions); its result is `()` and it only carries a cost.

`Admissible M` says that the model `M` meets the cited specifications
(correct answers and the cited cost bounds) and charges `step G` at most a
polynomial in `|I|`. The main theorem holds for *every* admissible model,
so the cited results are explicit hypotheses, not `axiom`s.

## Instances as vertex sets

As in `Basic.lean`, an instance is a graph `G` together with a vertex set
`U`; it stands for the induced subgraph `G[U]`. Deleting `Y` is passing
`U \ Y`. This avoids renumbering vertices.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

namespace Graph

end Graph

namespace FVSAlg

end FVSAlg

end SubexpDeletion
