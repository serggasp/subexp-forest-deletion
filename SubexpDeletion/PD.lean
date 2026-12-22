module

public import SubexpDeletion.Randomized

@[expose] public section

/-!
# `thm:pd`: Pseudoforest Deletion, randomized, one-sided error

Statement of `thm:pd` of `outputs/subexp-deletion/main.tex`, with the
randomness and cost model of `SubexpDeletion.Randomized`, and the two steps
it is built from: the structural trial (`prop:pd-trial`, `pd_trial`) and the
compression step (`pd_compress_spec`), which feeds `lem:itercomp`
(`itercomp_random`).

## The algorithm (`pd`)

Iterative compression (`iterComp`) over the vertices; the compression step
`pdCompress G U A₀ k r` on `G[U]` with `|A₀| = k + 1`, `G[U \ A₀] ∈ Π_1` runs
`τ = ⌈e^{6k/q} ln(3n)⌉` independent trials (tape addresses `[r, t, …]`), each:

1. the structural trial with `r = 1`, threshold `q (k + |A_D|)` and the test
   `H ∈ Π_1` (`structTrial`); a returned solution `D` is output;
2. on a tuple `(D, B)`: shorten `H = G[U \ D]` with respect to `B`
   (`shortenOf`), form `F(Ĥ, B)` (`MGraph.family`), `h = ℓ + |B|` with
   `ℓ = k - |D|`, sparsify with `ε = q^{-2}` (`j = 2 log₂ q`), discard the
   families with more than `Δ h` sets, `Δ = 6^8 q^{16}`;
3. for each remaining family `F'`, form `(G', Q')` (`lem:family`(b),
   renumbered by `MGraph.toGraph`), build `pdGamma G' Q'` (`lem:pd-cnf`), pad
   it with unit clauses to `max(n*, n' + 3m')` variables
   (`n* = 3m* + 2Δ·8kq`, `m* = 7kq + 152·6^8 k q^{18}`; the maximum is `n*`
   by the size bounds, and is taken so that the algorithm does not depend on
   them), compute the numbers `N_j` of `thm:ringcsp` for the form `Σ_v d_v`,
   and if `N_j > 0` for some `j ≤ ℓ`, find a satisfying assignment with
   `Σ_v d_v = j` by self-reduction (one `count` query per vertex, with unit
   clauses), and output `S ∪ D` after verifying it.

`q` is the largest power of two with `q ≥ 32` and `q^{19} ≤ s(k)`, or `32`.

Polynomial work (marking, shortening, building families and formulas,
verifying) is charged by `step G` once per trial-loop round, once per trial
and twice per branch.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

end SubexpDeletion
