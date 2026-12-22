module

public import SubexpDeletion.Randomized

@[expose] public section

/-!
# `thm:afd`: Almost Forest Deletion, randomized, one-sided error

Statement of `thm:afd` of `outputs/subexp-deletion/main.tex`, with the
randomness and cost model of `SubexpDeletion.Randomized`. A solution of
`(G, k, ℓ)` is `S` with `|S| ≤ k` and `ex(G - S) ≤ ℓ`.

## The algorithm (`afd`)

With `κ = k + ℓ`:

0. if `ex(G) ≤ ℓ` output `∅`; if `k ≥ n` output `V(G)`; if `k = 0` output NO;
1. forest modulator: subdivide every edge (`FVSAlg.subdivide`; the paper
   subdivides only parallel classes, which gives the same minimum feedback
   vertex set sizes), run the 2-approximation on the simple graph obtained by
   removing the vertices with loops, and map back (`FVSAlg.project`), adding
   the vertices with loops: `A₀`. If `|A₀| > 2κ` output NO; if `|A₀| ≤ k`
   output `A₀`;
2. run `⌈4 e^{6k/q}⌉` trials (tape addresses `[t, …]`), each:
   the structural trial with `r = 0`, threshold `q (k + |A_D| + ℓ)` and the
   test `ex(H) ≤ ℓ`; on a tuple `(D, B)`: shorten, form `F(Ĥ, B)`, sparsify
   with `h = k' + |B| + ℓ` (`k' = k - |D|`) and `ε = q^{-2}`, discard
   families with more than `Δ h` sets; for each branch `(J, Q, k')`
   (`lem:family`(b)): draw the weights `w^s_v, w^μ_v ∈ {1, …, 4|V(J)|}`,
   build `afdGamma J Q` (`lem:afd-count`), pad it with unit clauses to
   `max(n*, 3n + m)` variables, compute all numbers `N_v` for the three forms
   of `afdForms` (`thm:ringcsp`); at the first bin `(j, t)` with
   `j ≤ min(ℓ, |E(J)|)` and `t ≤ 2|V(J)| · 4|V(J)|` whose sum
   `Σ_{a ≥ |V| - k'} N_{(a, a+j, t)}` is odd, extract `(X, M)` by `2|V(J)|`
   further `count` queries on restrictions (unit clauses), and output
   `(V(J) \ X) ∪ D` after verifying it in `G`.

`q` is the largest power of two with `q ≥ 32` and `q^{19} ≤ s(κ)` (or `32`),
and `n* = 3σκq^{18} + 2·6^8 q^{16} · 8qκ` with `σ = 7 + 72·6^8`. The maximum
in the padding is `n*` by the size bounds; it is taken so that the algorithm
does not depend on them.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

/-! ## Cited results -/

/-! ## The algorithm -/

/-! ## Statements -/

end SubexpDeletion
