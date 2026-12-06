/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# From geometric arc drawings to `GraphDrawing`

Bridge between the arc drawings built in the unit-distance argument (ported from plby/lean-proofs,
Apache 2.0, by Codex and Boris Alexeev) and `SzemerediTrotter.GraphDrawing`.
-/

module

public import Mathlib
public import MathlibExt.Geometry.SzemerediTrotter.Drawing
public import MathlibExt.Combinatorics.UnitDistance.GeometricArcDrawing

@[expose] public section

noncomputable section

namespace MathlibExt.Combinatorics.UnitDistance

open MathlibExt.Geometry.SzemerediTrotter Set

/-- The standard identification of the Euclidean plane with `ℝ × ℝ`. -/
def toProd (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (x 0, x 1)

lemma toProd_injective : Function.Injective toProd := by
  intro x y h
  simp only [toProd, Prod.mk.injEq] at h
  ext i; fin_cases i <;> simp [h.1, h.2]

lemma continuous_toProd : Continuous toProd := by
  unfold toProd
  fun_prop

/-- Every edge of a geometric arc drawing has a parametrisation, as a path in the plane from the
placement of `u` to that of `v`, that is injective and has the carrier as its range. -/
theorem GeometricArcDrawing.exists_edgePath {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (D : GeometricArcDrawing G) (u v : V) (h : G.Adj u v) :
    ∃ γ : Path (D.vertexPlacement u) (D.vertexPlacement v), Function.Injective γ.toFun ∧
      range γ.toFun = D.edgeCarrier ⟨s(u, v), by simpa using h⟩ := by
  sorry

/-- A geometric arc drawing yields a `GraphDrawing` whose crossings are the `localPairCount`
recorded ones. -/
theorem GeometricArcDrawing.exists_graphDrawing {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (D : GeometricArcDrawing G) :
    ∃ D' : GraphDrawing G, D'.numCrossings ≤ D.localPairCount := by
  sorry

end MathlibExt.Combinatorics.UnitDistance
