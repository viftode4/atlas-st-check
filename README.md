# The weighted union-set conjecture is false: a Lean 4 proof

`MathlibExt/Combinatorics/WeightedUnionSetConjecture.lean` proves, in Lean 4 with Mathlib and **no `sorry`, no `native_decide`, no new axioms**, that the weighted union-set conjecture (asked by Gowers in Polymath11) is false.

Call a weight `w : Finset V → ℝ` on the subsets of a finite set *admissible* if it is nonnegative, `w ∅ = 0`, `w (A ∪ B) ≥ min (w A) (w B)` for all `A B`, and `w` is not identically zero. The question is whether some element `x` must carry at least a fixed fraction `c > 0` of the total weight, `p_x(w) = (∑_{A ∋ x} w A) / (∑_A w A) ≥ c`. Yimeng Wang, *The weighted union-set conjecture is false* (arXiv:2609.25101), shows that no such constant exists. The file states the question (`WeightedUnionSetConjecture`) and proves `weightedUnionSetConjecture_refuted : ¬ WeightedUnionSetConjecture`. The statement is the general one, for every finite set and every admissible weight, not a single example. It does not touch Frankl's union-closed sets conjecture itself (indicator weights).

## What is proved

For every `ε > 0` there are a finite type `V` and an admissible `w` with `∑_{A ∋ x} w A < ε * ∑_A w A` for all `x : V` (`weighted_union_set_false`). The proof follows the preprint: a chain of union-closed families `F₁ ⊆ ⋯ ⊆ F_k` gives a mixture weight, and each new family is built from the previous one by cloning its points and adding "principal classes" on auxiliary blocks so that every cloned point appears in at most about a `1/(2r)` fraction of the sets. Every counting step (the sizes of the block-state families, the number of unions with cloned old sets, and the final inequality) is checked in Lean.

## Check it yourself

    lake exe cache get
    lake build            # builds the module and AxiomCheck, which prints the axioms

`#print axioms weightedUnionSetConjecture_refuted` reports only `propext`, `Classical.choice`, `Quot.sound`.

The GitHub workflow `check` in this repository does the same on a clean runner. Toolchain `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Credit

The theorem, the construction and the proof idea are Yimeng Wang's (arXiv:2609.25101, unrefereed preprint). The question is from Gowers's Polymath11 discussion of Frankl's union-closed sets conjecture. This repository only checks the result in Lean.

Made by SLIME
