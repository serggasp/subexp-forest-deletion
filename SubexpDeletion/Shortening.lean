module

public import SubexpDeletion.Basic

@[expose] public section

/-!
# `lem:shortening`

Statement of `lem:shortening` of `outputs/subexp-deletion/main.tex`.

## Representation

Contraction (rule (R3)) changes the ends of edges, so the graphs met while
shortening are not induced subgraphs of one fixed `MGraph`. A shortening
*state* `s : ShortState V E` keeps the vertex type `V` and edge type `E`
fixed and records

* `s.ends : E → Sym2 V`, the current ends of every edge,
* `s.verts : Finset V`, the live vertices, and
* `s.edges : Finset E`, the live edges.

Its multigraph is `s.toM : MGraph V {e // e ∈ s.edges}` (only live edges),
and the graph itself is `s.toM[s.verts]`; so `H - S` is
`s.toM[s.verts \ S]`, and every notion of `SubexpDeletion.Basic` applies.
A state is well formed (`WF`) when the ends of live edges are live.
Vertices keep their names: deleting vertices removes them from `verts`
(and their edges from `edges`); contracting the edge `e` with ends `u, v`
keeps the name `u`, removes `v` and `e`, and redirects every other end at
`v` to `u` (`Sym2.map`), keeping the loops and parallel edges that arise.
The paper's proof of (c) uses exactly this naming (`Ŝ = S \ {v} ∪ {u}`).

"Apply (R1)–(R3) exhaustively" is modelled by the one-step relation
`ShortStep B`, its reflexive–transitive closure, and the predicate
`Reduced B` (no rule applies). Statements (a)–(c) are stated for *every*
state reachable by `ShortStep B` (not only reduced ones), which is
stronger; (d) needs only that the state is reduced.

The initial state for `H = G[U]` is `ofSet G U`, and the `ofSet_*`
statements say that it has the same induced subgraphs as `G[U]`.

The paper's "polynomial time" (the number of rule applications is at most
`|V(H)|`, which is `exists_reduced`'s termination argument) is not
formalised beyond the existence of a reduced state.
-/

open Finset

namespace SubexpDeletion

namespace ShortState

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Well formed: the ends of live edges are live vertices. -/
def WF (s : ShortState V E) : Prop := ∀ e ∈ s.edges, ∀ x ∈ s.ends e, x ∈ s.verts

/-! ### The initial state -/

section OfSet

variable {E' : Type*} [Fintype E'] (G : MGraph V E') (U : Finset V)

variable [DecidableEq E']

end OfSet

/-! ### Invariants and termination -/

/-! ### `lem:shortening` -/

end ShortState

end SubexpDeletion
