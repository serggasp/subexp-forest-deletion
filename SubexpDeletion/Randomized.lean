module

public import SubexpDeletion.FVS
public import SubexpDeletion.PdCNF
public import SubexpDeletion.AfdCount
public import SubexpDeletion.Marking
public import SubexpDeletion.Shortening
public import SubexpDeletion.Family

@[expose] public section

/-!
# Randomness, iterative compression and the structural trial

Shared machinery for `thm:pd` (`SubexpDeletion.PD`) and `thm:afd`
(`SubexpDeletion.AFD`) of `outputs/subexp-deletion/main.tex`.

## Randomness model

A randomized algorithm is a `Prog (WithCoins Q) α`: a program over the
deterministic queries `Q` (cited algorithms and our `step`) and one random
query `sample p n`, which asks for a uniform element of
`Fin (n + 1) = {0, …, n}` and names the *address* `p` of the tape cell it
reads. The algorithm chooses the addresses itself; ours are `addr l` for
lists `l` that record where the draw happens (round, trial, step, …), and
distinct draws use distinct addresses.

The random answers come from a *tape* `ρ : Tape T`, which holds an element of
`Fin (n + 1)` for every address `p < T` and every range `n < T`; a draw outside
these bounds returns `0`. `withTape M ρ` is the model that answers the
deterministic queries as `M` does and the draws from `ρ`. The success
probability of an event is the fraction of tapes (`tapeProb`, uniform on the
finite type `Tape T`). Since the cells are independent and uniform, a run in
which no two draws share an address sees independent uniform draws. Nothing
in this model depends on the algorithm using fresh addresses: a probability is
always just a fraction of tapes, so the model is sound for every program.

One-sided error is stated as

* soundness for **every** `T` and every tape (in particular, on a NO instance
  the output is NO for every tape);
* on a YES instance, for every long enough tape (`∃ T₀, ∀ T ≥ T₀`) at least
  `2/3` of the tapes give an answer (which is then a solution by soundness);
  for `T ≥ T₀` every draw of the run lies inside the tape, so the fraction
  does not depend on `T`;
* the time bound for **every** `T` and every tape.

A draw `sample p n` costs `n + 1` (the model does not charge it; it is fixed
here). Everything else is as in `FVS.lean`: pure Lean code between queries
is free, our own polynomial work is charged by `step G` queries.

## Queries

`DelOps` holds the queries of both algorithms: the counting algorithm of
`thm:ringcsp`(b) (all numbers `N_v(Γ)` for clauses and at-most-one
constraints with at most `A·N + A` literal occurrences on `N` variables), the
sparsification of
`thm:sparsify`, the 2-approximation of Bafna–Berman–Fujito (only `thm:afd`
uses it) and `step`. `CoreAdmissible` states the specifications used by
`thm:pd`; `AFDAdmissible` (in `AFD.lean`) adds the rest.

## Abstractions

* `lem:marking` and the shortening rules are used through *some* output that
  meets their specification (`markOf`, `shortenOf`, chosen with
  `Classical.epsilon`); their polynomial running time is charged as `step`.
  The analysis of the paper uses only the specified properties.
* Graph renumbering (`MGraph.toGraph`) is pure Lean code.
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

universe v

/-! ## Random draws and tapes -/

/-! ## `lem:itercomp` -/

section IterComp

variable {Q : Type → Type v}

/-- The input of a compression step for the hereditary class `Pi`
(`Pi G X` means `G[X] ∈ Π`): `A₀ ⊆ U`, `|A₀| = k + 1` and `G[U \ A₀] ∈ Π`. -/
def CompPre (Pi : (G : Graph) → Finset (Fin G.n) → Prop) (G : Graph)
    (U A0 : Finset (Fin G.n)) (k : ℕ) : Prop :=
  A0 ⊆ U ∧ A0.card = k + 1 ∧ Pi G (U \ A0)

/-- `S` is a solution of `Π`-Deletion on `(G[U], k)`. -/
def IsSolOn (Pi : (G : Graph) → Finset (Fin G.n) → Prop) (G : Graph)
    (U S : Finset (Fin G.n)) (k : ℕ) : Prop :=
  S ⊆ U ∧ S.card ≤ k ∧ Pi G (U \ S)

end IterComp

/-! ## Queries and cited specifications -/

/-! ## Renumbering a vertex set -/

/-! ## Self-reduction with counts -/

/-! ## Marking and shortening as specified outputs -/

/-! ## The structural trial -/

end SubexpDeletion
