/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Ported from plby/lean-proofs (`Util/IncidenceGeometry/UnitCircleCyclicSuccessorArcs.lean`, no licence file upstream, used with attribution, by Codex and Boris
Alexeev) to this repository's Lean version and module system.
-/

module

public import Mathlib
public import MathlibExt.Combinatorics.UnitDistance.UnitCircle
public import MathlibExt.Combinatorics.UnitDistance.UnitCircleCyclicAngleArcRealization
public import MathlibExt.Combinatorics.UnitDistance.UnitCircleCyclicAngleOrder

@[expose] public section

noncomputable section

namespace MathlibExt.Combinatorics.UnitDistance


lemma UnitCircleCyclicSuccessorArcs
    (p : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : (↑S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ UnitCircle p)
    (hcard : 3 ≤ S.card) :
    ∃ (succ :
        {x : EuclideanSpace ℝ (Fin 2) // x ∈ S} →
          {x : EuclideanSpace ℝ (Fin 2) // x ∈ S})
      (carrier arcInterior :
        {x : EuclideanSpace ℝ (Fin 2) // x ∈ S} →
          Set (EuclideanSpace ℝ (Fin 2)))
      (γ :
        (x : {x : EuclideanSpace ℝ (Fin 2) // x ∈ S}) →
          Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2)),
      Function.Bijective succ ∧
        (∀ x, x.1 ≠ (succ x).1) ∧
          (∀ x,
            Continuous (γ x) ∧
              Function.Injective (γ x) ∧
                (∀ t, γ x t ∈ UnitCircle p) ∧
                  γ x ⟨0, by simp⟩ = x.1 ∧
                    γ x ⟨1, by simp⟩ = (succ x).1 ∧
                      carrier x = Set.range (γ x) ∧
                        arcInterior x =
                          Set.range
                            (fun t : {t : ℝ // 0 < t ∧ t < 1} =>
                              γ x ⟨t.1, ⟨le_of_lt t.2.1, le_of_lt t.2.2⟩⟩)) ∧
            (∀ x y : {y : EuclideanSpace ℝ (Fin 2) // y ∈ S},
              y.1 ∉ arcInterior x) ∧
              (∀ x y,
                x ≠ y → arcInterior x ∩ arcInterior y = ∅) ∧
                (∀ x y,
                  (Sym2.mk x.1 (succ x).1 :
                      Sym2 (EuclideanSpace ℝ (Fin 2))) =
                    Sym2.mk y.1 (succ y).1 →
                    x = y) := by
  classical
  rcases UnitCircleCyclicAngleOrder p S hS hcard with ⟨D⟩
  rcases UnitCircleCyclicAngleArcRealization p S D with
    ⟨carrier, arcInterior, γ, hArc, hNoS, hDisjoint⟩
  exact ⟨D.succ, carrier, arcInterior, γ, D.succ_bijective, D.succ_ne, hArc,
    hNoS, hDisjoint, D.endpoint_unique⟩

end MathlibExt.Combinatorics.UnitDistance
