import MathlibExt.Combinatorics.WeightedUnionSetConjecture

open MathlibExt.Combinatorics.WeightedUnionSet

/-- The weighted union-set conjecture is false and available under its name. -/
example : ¬ WeightedUnionSetConjecture := weightedUnionSetConjecture_refuted

/-- For every `ε > 0` there is an admissible weight in which every element carries less than an
`ε`-fraction of the total weight. -/
example (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (w : Finset V → ℝ),
      Admissible w ∧
        ∀ x : V, ∑ A ∈ Finset.univ.filter (fun A : Finset V => x ∈ A), w A < ε * ∑ A, w A :=
  weighted_union_set_false ε hε

#print axioms weighted_union_set_false
#print axioms weightedUnionSetConjecture_refuted
