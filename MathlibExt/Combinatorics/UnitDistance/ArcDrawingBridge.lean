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

/-- Every edge has an injective path from its source to its target whose range is its carrier. -/
theorem GeometricArcDrawing.exists_srcTgtPath {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (D : GeometricArcDrawing G) (e : G.edgeFinset) :
    ∃ γ : Path (D.edgeSource e) (D.edgeTarget e), Function.Injective γ.toFun ∧
      range γ.toFun = D.edgeCarrier e := by
  rcases D.edge_is_simple_lineSegment_or_circularArc e with
    ⟨hne, hcar, -⟩ | ⟨c, r, γ, hr, hcont, hinj, -, h0, h1, hcar, -⟩
  · refine ⟨
      { toFun := fun t => AffineMap.lineMap (D.edgeSource e) (D.edgeTarget e) (t : ℝ)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }, ?_, ?_⟩
    · intro s t hst
      have := AffineMap.lineMap_injective ℝ hne hst
      exact Subtype.ext this
    · rw [hcar, segment_eq_image_lineMap]
      ext x
      simp only [mem_range, mem_image, mem_Icc]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t, ⟨t.2.1, t.2.2⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, rfl⟩
  · refine ⟨
      { toFun := γ
        continuous_toFun := hcont
        source' := h0
        target' := h1 }, hinj, hcar.symm⟩

/-- Every edge of a geometric arc drawing has a parametrisation, as a path in the plane from the
placement of `u` to that of `v`, that is injective and has the carrier as its range. -/
theorem GeometricArcDrawing.exists_edgePath {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (D : GeometricArcDrawing G) (u v : V) (h : G.Adj u v) :
    ∃ γ : Path (D.vertexPlacement u) (D.vertexPlacement v), Function.Injective γ.toFun ∧
      range γ.toFun = D.edgeCarrier ⟨s(u, v), by simpa using h⟩ := by
  set e : G.edgeFinset := ⟨s(u, v), by simpa using h⟩ with he
  obtain ⟨γ, hinj, hrange⟩ := D.exists_srcTgtPath e
  obtain ⟨u', v', -, hs, hends⟩ := D.edgeArc_endpoints e
  have hs' : s(u, v) = s(u', v') := hs
  rw [Sym2.eq_iff] at hs'
  rcases hends with ⟨hsrc, htgt⟩ | ⟨hsrc, htgt⟩ <;> rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨γ.cast hsrc.symm htgt.symm, hinj, hrange⟩
  · refine ⟨(γ.cast hsrc.symm htgt.symm).symm, ?_, ?_⟩
    · intro a b hab
      have h2 : γ (unitInterval.symm a) = γ (unitInterval.symm b) := by
        simpa [Path.symm] using hab
      have h3 := hinj h2
      simpa using congrArg unitInterval.symm h3
    · show range ⇑(γ.cast hsrc.symm htgt.symm).symm = _
      rw [Path.symm_range]
      simpa using hrange
  · refine ⟨(γ.cast hsrc.symm htgt.symm).symm, ?_, ?_⟩
    · intro a b hab
      have h2 : γ (unitInterval.symm a) = γ (unitInterval.symm b) := by
        simpa [Path.symm] using hab
      have h3 := hinj h2
      simpa using congrArg unitInterval.symm h3
    · show range ⇑(γ.cast hsrc.symm htgt.symm).symm = _
      rw [Path.symm_range]
      simpa using hrange
  · exact ⟨γ.cast hsrc.symm htgt.symm, hinj, hrange⟩

/-- A geometric arc drawing yields a `GraphDrawing` whose crossings are the `localPairCount`
recorded ones. -/
theorem GeometricArcDrawing.exists_graphDrawing {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (D : GeometricArcDrawing G) :
    ∃ D' : GraphDrawing G, D'.numCrossings ≤ D.localPairCount := by
  sorry

end MathlibExt.Combinatorics.UnitDistance
