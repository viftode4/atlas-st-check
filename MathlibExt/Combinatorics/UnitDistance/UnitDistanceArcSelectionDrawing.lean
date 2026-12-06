/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Ported from plby/lean-proofs (`Util/IncidenceGeometry/UnitDistanceArcSelectionDrawing.lean`, no licence file upstream, used with attribution, by Codex and Boris
Alexeev) to this repository's Lean version and module system.
-/

module

public import Mathlib
public import MathlibExt.Combinatorics.UnitDistance.GeometricArcDrawing
public import MathlibExt.Combinatorics.UnitDistance.EndpointPairMultiplicitySimpleGraph
public import MathlibExt.Combinatorics.UnitDistance.UnitCircle
public import MathlibExt.Combinatorics.UnitDistance.UnitCircleIncidenceCount
public import MathlibExt.Combinatorics.UnitDistance.UnitCircleIncidenceDoubleCount
public import MathlibExt.Combinatorics.UnitDistance.UnitCircleRetainedIncidenceLowerBound
public import MathlibExt.Combinatorics.UnitDistance.UnitCircleRetainedArcQuotientDrawing
public import MathlibExt.Combinatorics.UnitDistance.UnitCirclesIntersectionsAtMostTwo
public import MathlibExt.Combinatorics.UnitDistance.UnitDistanceCount

@[expose] public section

noncomputable section

namespace MathlibExt.Combinatorics.UnitDistance

open scoped BigOperators
open scoped Real

lemma UnitDistanceArcSelectionDrawing (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ G : SimpleGraph P, ∃ (_ : Fintype G.edgeSet), ∃ D : GeometricArcDrawing G,
      (IncidenceGeometry.unitDistanceCount P : ℝ) - (P.card : ℝ) ≤ (G.edgeFinset.card : ℝ) ∧
        (D.localPairCount : ℝ) ≤ 2 * (P.card : ℝ) ^ 2 := by
  classical
  have hretained := UnitCircleRetainedIncidenceLowerBound P
  rcases UnitCircleRetainedArcQuotientDrawing P with
    ⟨ι, instF, instD, A, endpoint, hAcard, h_nondiag, h_multiplicity, hdraw⟩
  let : Fintype ι := instF
  let : DecidableEq ι := instD
  rcases EndpointPairMultiplicitySimpleGraph A endpoint h_nondiag h_multiplicity with
    ⟨G, hGfin, hhalf, hEdgeFinset⟩
  let : Fintype G.edgeSet := hGfin
  rcases hdraw G hEdgeFinset with ⟨D, hlocal⟩
  refine ⟨G, hGfin, D, ?_, hlocal⟩
  have htwice :
      2 * ((IncidenceGeometry.unitDistanceCount P : ℝ) - (P.card : ℝ)) ≤ (A.card : ℝ) := by
    rw [hAcard]
    linarith [hretained]
  have htoHalf :
      (IncidenceGeometry.unitDistanceCount P : ℝ) - (P.card : ℝ) ≤ (A.card : ℝ) / 2 := by
    linarith
  exact htoHalf.trans hhalf

end MathlibExt.Combinatorics.UnitDistance
