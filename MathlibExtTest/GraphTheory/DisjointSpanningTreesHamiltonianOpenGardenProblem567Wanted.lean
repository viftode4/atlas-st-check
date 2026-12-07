/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.DisjointSpanningTreesHamiltonianOpenGardenProblem567Wanted

namespace MathlibExt.GraphTheory.DisjointSpanningTreesHamiltonianOpenGardenProblem567Wanted

/-- The Hamiltonian path statement for spanning trees is proved and available under its name. -/
example : ¬ spanningTreesGiveHamiltonianPath := spanningTreesGiveHamiltonianPath_refuted

/-- The shortest-path statement for spanning trees is proved and available under its name. -/
example : ¬ spanningTreesGiveShortestHamiltonianPath :=
  spanningTreesGiveShortestHamiltonianPath_refuted

/-- The Hamiltonian cycle statement for 1-trees is proved and available under its name. -/
example : ¬ oneTreesGiveHamiltonianCycle := oneTreesGiveHamiltonianCycle_refuted

/-- The shortest-cycle statement for 1-trees is proved and available under its name. -/
example : ¬ oneTreesGiveShortestHamiltonianCycle := oneTreesGiveShortestHamiltonianCycle_refuted

/-- Spelled out for spanning trees: for every `k` there are `n`, positive weights and `k` successive
shortest spanning trees whose union has no Hamiltonian path. -/
example : ∀ k : ℕ, ∃ (n : ℕ) (w : Sym2 (Fin n) → ℝ), (∀ e, 0 < w e) ∧
    ∃ T : Fin k → Finset (Sym2 (Fin n)), IsSuccessiveShortest IsSpanningTreeIn w T ∧
      ¬ HasHamiltonianPath (unionGraph T) := by
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ := h
  exact spanningTreesGiveHamiltonianPath_refuted ⟨k, hk⟩

end MathlibExt.GraphTheory.DisjointSpanningTreesHamiltonianOpenGardenProblem567Wanted
