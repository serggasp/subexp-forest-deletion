# Subexponential parameterized algorithms for vertex deletion problems, in Lean 4

This repository is a Lean 4 formalisation of the algorithmic results of the
manuscript *Subexponential Parameterized Algorithms for Pseudoforest Deletion
and Almost Forest Deletion* by Serge Gaspers, which is included in
[`paper/`](paper/) (`main.pdf`, with its LaTeX source `main.tex` and
`references.bib`). It is laid out for
[Palomar](https://palomar-registry.org/) following the official
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate), as
three entries, one per Comparator configuration:

| Entry | Challenge | Comparator configuration | Compared theorems |
|---|---|---|---|
| Pseudoforest Deletion | `ChallengePD.lean` | `comparator-pd.json` | `pd_correct_and_time`, `coreAdmissible_exists` |
| Almost Forest Deletion | `ChallengeAFD.lean` | `comparator-afd.json` | `afd_correct_and_time`, `afdAdmissible_exists` |
| Feedback Vertex Set, 3- and r-Path Vertex Cover | `ChallengeFVSPVC.lean` | `comparator-fvs-pvc.json` | `fvs_correct_and_time`, `admissible_exists`, `pvc_correct_and_time`, `pvcSearch_correct_and_time`, `pvcAdmissible_exists`, `rpvc_correct_and_time`, `rpvcAdmissible_exists` |

All compared theorems are in the namespace `SubexpDeletion.Main`. The three
entries share `Solution.lean`, `formalization.yaml` and this README.

## The results

Graphs are finite multigraphs (`Graph`: vertices `Fin n`, edges `Fin m`, each
edge an unordered pair of vertices, so loops and parallel edges are allowed);
`G.size` is `n + m`.

* **Pseudoforest Deletion** (`pd_correct_and_time`). A pseudoforest is a
  graph in which every connected component has at most as many edges as
  vertices, that is, at most one cycle (`InPi 1`). The randomized algorithm
  `pd` decides whether at most `k` vertex deletions leave a pseudoforest. On
  every random tape an output `some S` is a solution, so the error is
  one-sided; on a YES instance it outputs a solution on at least `2/3` of the
  tapes (for all long enough tapes); and it runs in time at most
  `2^{C k / s(k)^{1/19}} (G.size + 2)^C` on every tape, where
  `s(k) = √(log₂(k + 2))`. This is `2^{O(k / (log k)^{1/38})} n^{O(1)}`.
* **Almost Forest Deletion** (`afd_correct_and_time`). Delete at most `k`
  vertices so that the remaining graph has excess at most `ℓ`, that is,
  becomes a forest after deleting at most `ℓ` more edges (`IsAFDSol`). Same
  guarantees as above, in time `2^{C κ / s(κ)^{1/19}} (G.size + 2)^C` with
  `κ = k + ℓ`.
* **Feedback Vertex Set** (`fvs_correct_and_time`). A deterministic algorithm
  that outputs a feedback vertex set of size at most `k` or reports that none
  exists, in time `2^k · 2^{C · gWW k} (G.size + 2)^C`, where `gWW` is the
  exponent of the cited algorithm of Wu and Wang. With their bound this is
  `2^{k + o(k)} n^{O(1)}`.
* **3-Path Vertex Cover** (`pvc_correct_and_time`, `pvcSearch_correct_and_time`).
  Decide, and find, a set of at most `k` vertices meeting every path on three
  vertices, in time `2^{C · satExp k} (G.size + 2)^C`, where `satExp` is the
  exponent of the cited counting algorithm.
* **r-Path Vertex Cover** (`rpvc_correct_and_time`). For every fixed `r`,
  decide whether at most `k` vertices meet every path on `r` vertices, in time
  `2^{C · hsExp k} (G.size + 2)^C`, where `hsExp` is the exponent of the cited
  d-Hitting Set algorithm.

## The cost model

Running times are stated in the query model of the
[Algolean](https://github.com/Shreyas4991/Algolean) library (commit
`990b18b`). An algorithm is a program in a free monad over a type of query
operations (`Prog Q α`, built on CSLib's `FreeM`). A query model
`M : Model Q ℕ` gives every query a result (`evalQuery`) and a cost (`cost`).
`Prog.eval P M` runs `P` with every query answered by `M`, and
`Prog.time P M` is the sum of the costs of the queries that `P` makes.

* Each cited algorithm is a query, and its cost is the bound of its citation.
* The polynomial bookkeeping of the algorithms (building graphs, families and
  formulas, verifying candidate solutions) is charged as a query `step G`
  whose cost is assumed to be at most `(G.size + 2)^C` for a fixed `C`.
* Pure Lean code inside a program is free. A reader should therefore check,
  in the Challenge files, that the programs charge a `step` query for their
  bookkeeping, as described in the docstrings.

Randomness is a random tape: `Tape T` gives independent uniform cells, the
randomized programs read it through `withTape`, and `tapeProb T E` is the
proportion of tapes of length `T` on which `E` holds.

## Cited results as hypotheses

The cited algorithms are not axioms. Each compared theorem takes a query model
`M` and a proof that `M` satisfies a structure of hypotheses:

* `CoreAdmissible` (Pseudoforest Deletion): the counting algorithm for sparse
  constraint systems by linear forms from the Ring CSP paper (Gaspers,
  arXiv:2612.34699), and the sparsification theorem of Kundu,
  Panolan, Saurabh, Xue and Zehavi (arXiv:2612.03668, Theorem 6.1 and
  Corollary 6.2), each correct and within its cited cost, and a polynomial
  `step`;
* `AFDAdmissible` (Almost Forest Deletion): `CoreAdmissible` and the
  2-approximation for Feedback Vertex Set of Bafna, Berman and Fujito;
* `Admissible` (Feedback Vertex Set): the kernel of Cao, Chen and Liu
  (Algorithmica 2015, Theorem 2.6) and the algorithm of Wu and Wang
  (arXiv:2611.02548);
* `PVCAdmissible` (3-Path Vertex Cover): a kernel with at most `5k` vertices
  (Xiao and Kou) and the Ring CSP counting algorithm;
* `RPVCAdmissible` (r-Path Vertex Cover): the deterministic d-Hitting Set
  algorithm of Kundu et al. (arXiv:2612.03668, Theorem 2.2).

For each structure, a compared `*_exists` theorem shows that some query model
satisfies it, so the hypotheses are consistent and the correctness parts of
the theorems are not vacuous. The witness models charge cost 0 for every
query, so these theorems say nothing about whether the cited running times
are achievable; the cost hypotheses are upper bounds taken from the cited
papers. The time bounds still constrain our algorithms, because every
expensive operation is a query to a cited algorithm or a charged step. For the sparsification theorem this
includes a Lean proof that families with the stated number and frequency
exist, following the measure argument of Appendix B of Kundu et al.; the
running time of their algorithm stays a hypothesis. The Ring CSP counting
algorithm is proved in Lean in its own development
([serggasp/ring-csp](https://github.com/serggasp/ring-csp)), in another Lean
version and cost model, so it enters here as a hypothesis. The isolation lemma
used for Almost Forest Deletion is proved here (`Proved.isolationLemma_holds`,
in Ta-Shma's form), not assumed.

## What is not formalised

* Polynomial space (for Feedback Vertex Set and 3-Path Vertex Cover): the
  cost model measures time only.
* The polynomial running time of the constructions of the marking lemma, the
  shortening rules, the hitting-set family and the formulas. In the programs,
  their outputs are chosen with `Classical.epsilon` among the outputs that
  meet their specifications (for example `markOf` and `MarkValid`), which the
  development proves exist; their cost is charged as `step` queries.
* Proposition `prop:cover` of the manuscript, a barrier for local encodings.

## Repository map

* `ChallengePD.lean`, `ChallengeAFD.lean`, `ChallengeFVSPVC.lean`: the
  statements. Each imports only Mathlib and CSLib and repeats, verbatim, the
  definitions its theorems use from `SubexpDeletion/Defs.lean` and from two
  Algolean modules. Lean shares the auxiliary `match` functions and proofs
  of definitions elaborated in one module, so a few definitions that the
  theorems do not mention are repeated too (marked `(aux)`), to give those
  auxiliaries the same names as in the development.
* `Solution.lean`: imports `SubexpDeletion.Main`, which proves the compared
  theorems from the results of the development.
* `SubexpDeletion/Defs.lean`: every definition the compared theorems use, in
  one module, ordered so that the definitions shared by the three entries come
  first.
* `SubexpDeletion/`: the development. The statement files (`PD.lean`,
  `AFD.lean`, `FVS.lean`, ...) hold the remaining definitions; the proofs are
  in `SubexpDeletion/Proofs/` and in the helper modules `Forest`,
  `Subdivide`, `Compress`, `Cost`, `CnfBasic`, `PvcEncode` and `PvcMain`.
  The proved results are in namespaces `Proved`; the table below maps the
  paper's labels to them.
* `paper/`: the manuscript (PDF and LaTeX source). Build it with
  `latexmk -pdf main.tex`.
* `comparator-*.json`, `formalization.yaml`, `LICENSE` (Apache-2.0),
  `scripts/` and `docbuild/`, as in the template.

| Paper | Proved declaration(s) |
|---|---|
| Lemma `lem:orientation` | `MGraph.orientation` |
| Lemma `lem:markers` | `MGraph.markers_parity`, `MGraph.markers_exists` |
| Lemma `lem:sampling` | `MGraph.sampling_sum`, `MGraph.sampling_sum_pf`, `sampling_prob` |
| Isolation lemma | `Proved.isolationLemma_holds` |
| Lemma `lem:itercomp` (randomized form) | `Proved.itercomp_random` |
| Corollary `thm:fvs` | `Proved.fvs_correct_and_time` |
| Lemma `lem:marking` | `MGraph.Proved.marking` |
| Proposition `prop:pd-trial` | `Proved.pd_trial`, `trial_prob`, `trial_size` |
| Lemma `lem:shortening` | `ShortState.Proved.*` |
| Lemma `lem:family` | `MGraph.Proved.family_*` |
| Lemma `lem:pd-cnf` | `Proved.pdGamma_size`, `Proved.pdGamma_correct` |
| Theorem `thm:pd` | `Proved.pd_compress_spec`, `Proved.pd_correct_and_time` |
| Structural trial of the AFD section | `Proved.afd_trial` |
| Lemma `lem:afd-count` | `Proved.afdGamma_size`, `Proved.afdGamma_count`, `Proved.afdGamma_restrict_odd` |
| Theorem `thm:afd` | `Proved.afd_correct_and_time` |
| Theorem `thm:pvc` | `Proved.pvc_correct_and_time`, `Proved.pvcSearch_correct_and_time` |
| Corollary `cor:rpvc` | `Proved.rpvc_correct_and_time` |
| Hypotheses are consistent (zero-cost witness models) | `Proved.admissible_exists`, `coreAdmissible_exists`, `afdAdmissible_exists`, `pvcAdmissible_exists`, `rpvcAdmissible_exists` |

All names are in the namespace `SubexpDeletion`.

## Relation to the reviewed statements

The development was written with frozen formal statements that were reviewed
before any proof was attempted, and proved under the namespace `Proved`. The
compared theorems in `SubexpDeletion/Main.lean` restate them with three
changes, each derived in `Main.lean` from the `Proved` theorem: a `match` on
the algorithm's output is written as implications; the Almost Forest Deletion
theorem no longer takes the isolation lemma as a hypothesis, since it is
proved; and the namespace is `SubexpDeletion.Main`. For this repository the
development was also ported to Lean's module system, the sorry-only statement
copies were removed (so the development has no `sorry`), the definitions used
by the compared theorems were moved to `SubexpDeletion/Defs.lean`, and four
index-bound proofs inside definitions were written as terms instead of
`omega`, so that no definition depends on a module-private auxiliary lemma.

## Building and checking

You need [elan](https://github.com/leanprover/elan), and for Comparator Linux
with `bwrap` (bubblewrap), Ruby and Python 3. The project pins Lean v4.35.0,
Mathlib v4.35.0, CSLib v4.35.0 and Algolean `990b18b`.

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh comparator-pd.json
./scripts/verify-comparator.sh comparator-afd.json
./scripts/verify-comparator.sh comparator-fvs-pvc.json
```

`scripts/verify-comparator.sh` runs `lake comparator` from the pinned
toolchain with Lean's kernel and the bundled NanoDa and con-ron kernels,
as Palomar does. Every compared theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`.

## Authorship and AI use

Author and maintainer: Serge Gaspers. The manuscript and this formalisation
were generated by Anthropic's Claude (Opus 5.5, Fable 5.2, Sonnet 5.5,
Haiku 5.5) in a research project directed by the author, who gave feedback,
asked for changes, and reviewed and approved the formal statements. Every
formal statement was also back-translated and compared with the manuscript by
an independent AI agent before proof search. Most proofs were written by
Claude agents; two small lemmas (`Proofs/TrialSize.lean`,
`Proofs/ShorteningCount.lean`) were found by the open model
pythagoras-prover:4b. All proofs are checked by Lean. See
`formalization.yaml` for the structured disclosure.

## Submitting

Submissions go through the [Palomar submission
form](https://submit.palomar-registry.org/), one per Comparator
configuration, with the full 40-character commit SHA. Read the
[Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
first.

## Licence

Apache License 2.0 (`LICENSE`). Mathlib, CSLib and Algolean keep their own
licences, and so do the cited papers.
