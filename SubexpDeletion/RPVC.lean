module

public import SubexpDeletion.PVC

@[expose] public section

/-!
# `cor:rpvc`: `r`-Path Vertex Cover in time `2^{O_r(k λ(k) log log k)} · |I|^{O(1)}`

`λ(k) = log log k / √(log k)` as in `PVC.lean` (`satExp k = k λ(k)`, shifted by
16 inside the logarithms). Following the paper: the paths on `r` vertices
form an `r`-uniform hypergraph, computable in `n^{O(r)}` time, whose hitting
sets of size at most `k` are exactly the solutions; apply the `d`-Hitting Set
algorithm of Kundu et al. \cite{Kundu2026aftereth} with `d = r`.

## Cost model

As in `FVS.lean` and `PVC.lean` (Algolean `Prog`/`Model`):

* `hs d N F k` is the cited `d`-Hitting Set algorithm of Kundu et al.,
  used as a *decision* query (`cor:rpvc` states the decision problem, and
  the paper does not say that the cited algorithm returns a hitting set);
* `step G` is one round of our own polynomial-time work on `G`. The
  algorithm makes one `step G` per candidate sequence `p : Fin r → Fin G.n`
  (checking whether `p` is a path and recording its vertex set), so the
  `n^{O(r)}` construction cost of the hypergraph comes from the program,
  not from an `r`-dependent hypothesis.

The cited result is a hypothesis field of `RPVCAdmissible`, never an
`axiom`; `rpvcAdmissible_exists` shows that the fields can be met.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

/-! ## `r`-paths -/

namespace Graph

end Graph

/-! ## `d`-Hitting Set -/

namespace RPVCAlg

end RPVCAlg

end SubexpDeletion
