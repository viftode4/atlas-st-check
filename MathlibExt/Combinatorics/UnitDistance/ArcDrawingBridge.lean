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

lemma range_open_eq {E : Type*} [TopologicalSpace E] {a b : E} (P : Path a b)
    (hinj : Function.Injective P.toFun) :
    range (fun t : {t : ℝ // 0 < t ∧ t < 1} =>
      P.toFun ⟨t.1, ⟨le_of_lt t.2.1, le_of_lt t.2.2⟩⟩) = range P.toFun \ {a, b} := by
  ext x
  simp only [mem_range, mem_diff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_, ?_⟩
    · intro h
      have h0 : P.toFun ⟨t.1, ⟨le_of_lt t.2.1, le_of_lt t.2.2⟩⟩ = P.toFun 0 := by
        rw [h]; simp
      have := congrArg Subtype.val (hinj h0)
      exact absurd this (ne_of_gt t.2.1)
    · intro h
      have h1 : P.toFun ⟨t.1, ⟨le_of_lt t.2.1, le_of_lt t.2.2⟩⟩ = P.toFun 1 := by
        rw [h]; simp
      have := congrArg Subtype.val (hinj h1)
      exact absurd this (ne_of_lt t.2.2)
  · rintro ⟨⟨s, rfl⟩, h0, h1⟩
    have hs0 : s.1 ≠ 0 := by
      intro h; apply h0; have : s = 0 := Subtype.ext h
      rw [this]; simp
    have hs1 : s.1 ≠ 1 := by
      intro h; apply h1; have : s = 1 := Subtype.ext h
      rw [this]; simp
    exact ⟨⟨s.1, lt_of_le_of_ne s.2.1 (Ne.symm hs0), lt_of_le_of_ne s.2.2 hs1⟩, rfl⟩

/-- Every edge has an injective path from its source to its target whose range is its carrier,
and whose interior points are the relative interior. -/
theorem GeometricArcDrawing.exists_srcTgtPath {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (D : GeometricArcDrawing G) (e : G.edgeFinset) :
    ∃ γ : Path (D.edgeSource e) (D.edgeTarget e), Function.Injective γ.toFun ∧
      range γ.toFun = D.edgeCarrier e ∧
      D.edgeRelativeInterior e = range γ.toFun \ {D.edgeSource e, D.edgeTarget e} := by
  rcases D.edge_is_simple_lineSegment_or_circularArc e with
    ⟨hne, hcar, hint⟩ | ⟨c, r, γ, hr, hcont, hinj, -, h0, h1, hcar, hint⟩
  · let P : Path (D.edgeSource e) (D.edgeTarget e) :=
      { toFun := fun t => AffineMap.lineMap (D.edgeSource e) (D.edgeTarget e) (t : ℝ)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hPinj : Function.Injective P.toFun := by
      intro s t hst
      have := AffineMap.lineMap_injective ℝ hne hst
      exact Subtype.ext this
    refine ⟨P, hPinj, ?_, ?_⟩
    · rw [hcar, segment_eq_image_lineMap]
      ext x
      simp only [mem_range, mem_image, mem_Icc]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t, ⟨t.2.1, t.2.2⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, rfl⟩
    · rw [← range_open_eq P hPinj, hint, openSegment_eq_image_lineMap]
      ext x
      simp only [mem_image, mem_Ioo, mem_range]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨⟨t, ht0, ht1⟩, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t.1, t.2, rfl⟩
  · let P : Path (D.edgeSource e) (D.edgeTarget e) :=
      { toFun := γ
        continuous_toFun := hcont
        source' := h0
        target' := h1 }
    refine ⟨P, hinj, hcar.symm, ?_⟩
    rw [← range_open_eq P hinj, hint]

/-- Every edge of a geometric arc drawing has a parametrisation, as a path in the plane from the
placement of `u` to that of `v`, that is injective and has the carrier as its range. -/
theorem GeometricArcDrawing.exists_edgePath {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (D : GeometricArcDrawing G) (u v : V) (h : G.Adj u v) :
    ∃ γ : Path (D.vertexPlacement u) (D.vertexPlacement v), Function.Injective γ.toFun ∧
      range γ.toFun = D.edgeCarrier ⟨s(u, v), by simpa using h⟩ := by
  set e : G.edgeFinset := ⟨s(u, v), by simpa using h⟩ with he
  obtain ⟨γ, hinj, hrange, -⟩ := D.exists_srcTgtPath e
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
    · change range ⇑(γ.cast hsrc.symm htgt.symm).symm = _
      rw [Path.symm_range]
      simpa using hrange
  · refine ⟨(γ.cast hsrc.symm htgt.symm).symm, ?_, ?_⟩
    · intro a b hab
      have h2 : γ (unitInterval.symm a) = γ (unitInterval.symm b) := by
        simpa [Path.symm] using hab
      have h3 := hinj h2
      simpa using congrArg unitInterval.symm h3
    · change range ⇑(γ.cast hsrc.symm htgt.symm).symm = _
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
