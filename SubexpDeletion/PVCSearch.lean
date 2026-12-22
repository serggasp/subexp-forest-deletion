module

public import SubexpDeletion.PVC

@[expose] public section

/-!
# `thm:pvc`, search version: a 3-path vertex cover of size `≤ k`, or NO

The paper's proof of `thm:pvc` decides the instance by counting the covers of
each size (`thm:ringcsp`) and finds a solution by self-reduction. We formalise the search version by
self-reduction *on the graph*, with the decision algorithm `pvc` of
`PVC.lean` as the subroutine, in the same cost model (`PVCOps`) and under
the same hypotheses (`PVCAdmissible`): no new query and no new cited result.

Forcing a vertex `v` into the solution is modelled by *isolating* it:
`G.isolate D` replaces every edge with an end in `D` by a loop at one of its
ends. Loops create no adjacency (`Graph.Adj` asks for distinct ends), so the
vertices of `D` lie on no path of `G.isolate D`; and `G.isolate D` has the
same vertices and the same number of edges as `G`, hence the same size. So
`S` covers `G.isolate D` iff `S ∪ D` covers `G` (`isP3Cover_isolate_iff`),
and no renumbering of vertices is needed.

Self-reduction (`PVCSearch.selfReduce`): go through the vertices in order,
keeping a set `D` of chosen vertices and a budget `b` (`|D| + b = k`). For
the next vertex `v`, if `b > 0` and `pvc (G.isolate (insert v D)) (b - 1)`
answers yes, choose `v`. This makes at most `n + 1` calls of `pvc`, each on
an instance of size `|I|` with parameter at most `k`, so the time bound of
`pvc_correct_and_time` survives up to a polynomial factor.

Why self-reduction on the graph and not on the formula: assigning the
variables of `pvcCNF K.G'` one at a time (the `count` query on the formula
plus unit clauses) yields a solution of the Xiao–Kou *kernel* `(G', k')`, and
mapping it back to `G` needs a solution-lifting property of the kernel,
which neither the paper nor `PVCAdmissible` states.

The polynomial-space claim is not formalised (the model charges time only).
-/

open Finset Algolean.Algorithms Cslib

namespace SubexpDeletion

namespace Graph

/-- Isolating keeps the input size: `rfl`. -/
theorem isolate_size (G : Graph) (D : Finset (Fin G.n)) : (G.isolate D).size = G.size := by
  rfl

end Graph

namespace PVCSearch

end PVCSearch

end SubexpDeletion
