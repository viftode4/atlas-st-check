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

/-- The edge of the graph given by an adjacent pair. -/
abbrev arcEdge {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] {u v : V} (h : G.Adj u v) :
    G.edgeFinset :=
  ⟨s(u, v), by simpa using h⟩

lemma pairSet_eq_of_sym2 {V : Type*} {a b c d : V} (h : s(a, b) = s(c, d)) :
    ({a, b} : Set V) = {c, d} := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Set.pair_comm _ _

lemma arcEdge_ne {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hne : ({u₁, v₁} : Set V) ≠ {u₂, v₂}) :
    arcEdge h₁ ≠ arcEdge h₂ := fun h =>
  hne (pairSet_eq_of_sym2 (congrArg Subtype.val h))

lemma orient_eq {V : Type*} (ind : V → ℕ) {a b c d : V} (h : s(a, b) = s(c, d))
    (hab : ind a < ind b) (hcd : ind c < ind d) : a = c ∧ b = d := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exfalso
    rw [h1, h2] at hab
    omega

theorem GeometricArcDrawing.endpoints_set {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (D : GeometricArcDrawing G) (u v : V) (h : G.Adj u v) :
    ({D.edgeSource (arcEdge h), D.edgeTarget (arcEdge h)} : Set (EuclideanSpace ℝ (Fin 2))) =
      {D.vertexPlacement u, D.vertexPlacement v} := by
  obtain ⟨u', v', -, hs, hends⟩ := D.edgeArc_endpoints (arcEdge h)
  have hs' : s(u, v) = s(u', v') := hs
  rw [Sym2.eq_iff] at hs'
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rw [h1, h2]; try (first | rfl | exact Set.pair_comm _ _))

theorem GeometricArcDrawing.interior_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (D : GeometricArcDrawing G) (u v : V) (h : G.Adj u v) :
    D.edgeRelativeInterior (arcEdge h) =
      D.edgeCarrier (arcEdge h) \ {D.vertexPlacement u, D.vertexPlacement v} := by
  obtain ⟨γ, -, hr, hi⟩ := D.exists_srcTgtPath (arcEdge h)
  rw [hi, hr, D.endpoints_set u v h]

theorem GeometricArcDrawing.carrier_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (D : GeometricArcDrawing G) (u v : V) (h : G.Adj u v) :
    D.edgeCarrier (arcEdge h) =
      D.edgeRelativeInterior (arcEdge h) ∪ {D.vertexPlacement u, D.vertexPlacement v} := by
  obtain ⟨γ, -, hr⟩ := D.exists_edgePath u v h
  rw [D.interior_eq u v h, Set.diff_union_of_subset]
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · rw [← hr]; exact ⟨0, by simp⟩
  · rw [← hr]; exact ⟨1, by simp⟩

/-- A geometric arc drawing yields a `GraphDrawing` whose crossings are the `localPairCount`
recorded ones. -/
theorem GeometricArcDrawing.exists_graphDrawing {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (D : GeometricArcDrawing G) :
    ∃ D' : GraphDrawing G, D'.numCrossings ≤ D.localPairCount := by
  classical
  choose γ hγinj hγrange using fun (u v : V) (h : G.Adj u v) => D.exists_edgePath u v h
  obtain ⟨indF, hindF⟩ : ∃ f : V → ℕ, Function.Injective f :=
    ⟨fun v => (Fintype.equivFin V v : ℕ),
      Fin.val_injective.comp (Fintype.equivFin V).injective⟩
  obtain ⟨arcF, harcF⟩ : ∃ arcF : ∀ ⦃u v : V⦄, G.Adj u v →
      Path (toProd (D.vertexPlacement u)) (toProd (D.vertexPlacement v)),
      ∀ u v (h : G.Adj u v), arcF h = (γ u v h).map continuous_toProd :=
    ⟨fun _ _ h => (γ _ _ h).map continuous_toProd, fun _ _ _ => rfl⟩
  have hrange : ∀ u v (h : G.Adj u v),
      range (arcF h).toFun = toProd '' D.edgeCarrier (arcEdge h) := by
    intro u v h
    have h0 : range (γ u v h).toFun = D.edgeCarrier (arcEdge h) := hγrange u v h
    rw [harcF u v h, ← h0]
    show range (toProd ∘ (γ u v h).toFun) = _
    rw [range_comp]
  have hinj : ∀ u v (h : G.Adj u v), Function.Injective (arcF h).toFun := by
    intro u v h
    rw [harcF u v h]
    show Function.Injective (toProd ∘ (γ u v h).toFun)
    exact toProd_injective.comp (hγinj u v h)
  have hfin : ∀ u₁ v₁ u₂ v₂ : V, ∀ h₁ : G.Adj u₁ v₁, ∀ h₂ : G.Adj u₂ v₂,
      ({u₁, v₁} : Set V) ≠ {u₂, v₂} →
      (range (arcF h₁).toFun ∩ range (arcF h₂).toFun).Finite := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    rw [hrange, hrange, ← Set.image_inter toProd_injective]
    apply Set.Finite.image
    have hne' := arcEdge_ne h₁ h₂ hne
    have hsub : D.edgeCarrier (arcEdge h₁) ∩ D.edgeCarrier (arcEdge h₂) ⊆
        (↑D.intersectionPoints : Set (EuclideanSpace ℝ (Fin 2))) ∪
          ({D.vertexPlacement u₁, D.vertexPlacement v₁, D.vertexPlacement u₂,
            D.vertexPlacement v₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rintro x ⟨hx1, hx2⟩
      rw [D.carrier_eq u₁ v₁ h₁] at hx1
      rw [D.carrier_eq u₂ v₂ h₂] at hx2
      rcases hx1 with hx1 | hx1
      · rcases hx2 with hx2 | hx2
        · left
          exact Finset.mem_coe.2 ((D.intersectionPoints_spec x).2 ⟨_, _, hne', hx1, hx2⟩)
        · right
          simp only [mem_insert_iff, mem_singleton_iff] at hx2 ⊢
          tauto
      · right
        simp only [mem_insert_iff, mem_singleton_iff] at hx1 ⊢
        tauto
    exact ((D.intersectionPoints.finite_toSet).union (Set.toFinite _)).subset hsub
  obtain ⟨S, hS⟩ : ∃ S : Set ((ℝ × ℝ) × V × V × V × V), ∀ p u₁ v₁ u₂ v₂,
      (p, u₁, v₁, u₂, v₂) ∈ S ↔
        ∃ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
          indF u₁ < indF v₁ ∧
          indF u₂ < indF v₂ ∧
          (indF u₁ < indF u₂ ∨ (indF u₁ = indF u₂ ∧ indF v₁ < indF v₂)) ∧
          ({u₁, v₁} : Set V) ≠ {u₂, v₂} ∧
          p ∈ range (arcF h₁).toFun ∧
          p ∈ range (arcF h₂).toFun ∧
          p ∉ range (fun v => toProd (D.vertexPlacement v)) :=
    ⟨{r | ∃ (h₁ : G.Adj r.2.1 r.2.2.1) (h₂ : G.Adj r.2.2.2.1 r.2.2.2.2),
          indF r.2.1 < indF r.2.2.1 ∧
          indF r.2.2.2.1 < indF r.2.2.2.2 ∧
          (indF r.2.1 < indF r.2.2.2.1 ∨
            (indF r.2.1 = indF r.2.2.2.1 ∧ indF r.2.2.1 < indF r.2.2.2.2)) ∧
          ({r.2.1, r.2.2.1} : Set V) ≠ {r.2.2.2.1, r.2.2.2.2} ∧
          r.1 ∈ range (arcF h₁).toFun ∧
          r.1 ∈ range (arcF h₂).toFun ∧
          r.1 ∉ range (fun v => toProd (D.vertexPlacement v))},
      fun _ _ _ _ _ => Iff.rfl⟩
  have hSfin : S.Finite := by
    have hsub : S ⊆ ⋃ w : V × V × V × V, (fun p => (p, w)) '' {p | (p, w) ∈ S} := by
      rintro ⟨p, w⟩ hr
      exact Set.mem_iUnion.2 ⟨w, p, hr, rfl⟩
    refine Set.Finite.subset (Set.finite_iUnion fun w => Set.Finite.image _ ?_) hsub
    rcases w with ⟨u₁, v₁, u₂, v₂⟩
    by_cases hex : ∃ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂), ({u₁, v₁} : Set V) ≠ {u₂, v₂}
    · obtain ⟨h₁, h₂, hne⟩ := hex
      refine (hfin u₁ v₁ u₂ v₂ h₁ h₂ hne).subset ?_
      intro p hp
      obtain ⟨h₁', h₂', -, -, -, -, hp1, hp2, -⟩ := (hS p u₁ v₁ u₂ v₂).1 hp
      exact ⟨hp1, hp2⟩
    · refine Set.Finite.subset Set.finite_empty ?_
      intro p hp
      obtain ⟨h₁, h₂, -, -, -, hne, -⟩ := (hS p u₁ v₁ u₂ v₂).1 hp
      exact absurd ⟨h₁, h₂, hne⟩ hex
  have hint : ∀ u v (h : G.Adj u v) p, p ∈ range (arcF h).toFun →
      p ∉ range (fun v => toProd (D.vertexPlacement v)) →
      ∃ x ∈ D.edgeRelativeInterior (arcEdge h), toProd x = p := by
    intro u v h p hp hnv
    rw [hrange] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    refine ⟨x, ?_, rfl⟩
    rw [D.carrier_eq u v h] at hx
    rcases hx with hx | hx
    · exact hx
    · exfalso
      apply hnv
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨u, rfl⟩
      · exact ⟨v, rfl⟩
  refine ⟨{ ind := indF
            ind_injective := hindF
            vertexMap := fun v => toProd (D.vertexPlacement v)
            vertexMap_injective := toProd_injective.comp D.vertexPlacement_injective
            edgeArc := arcF
            no_self_cross := fun u v h => hinj u v h
            no_vertex_on_edge := ?_
            no_double_edge := ?_
            finite_crossings := hfin
            crossings := hSfin.toFinset
            crossings_spec := ?_ }, ?_⟩
  · intro u v w h hwu hwv hmem
    rw [hrange] at hmem
    obtain ⟨x, hx, hxe⟩ := hmem
    have hxw : x = D.vertexPlacement w := toProd_injective hxe
    rw [D.carrier_eq u v h, hxw] at hx
    rcases hx with hx | hx
    · exact D.no_vertex_in_edge_interior w _ hx
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with hx | hx
      · exact hwu (D.vertexPlacement_injective hx)
      · exact hwv (D.vertexPlacement_injective hx)
  · intro u v h
    have he : arcEdge h = arcEdge (G.adj_symm h) := Subtype.ext Sym2.eq_swap
    rw [hrange u v h, hrange v u (G.adj_symm h), he]
  · intro p u₁ v₁ u₂ v₂
    rw [Set.Finite.mem_toFinset]
    exact hS p u₁ v₁ u₂ v₂
  · show hSfin.toFinset.card ≤ D.localPairCount
    have key : hSfin.toFinset.card ≤ (D.intersectionPoints.sigma fun p =>
        (Finset.univ.filter fun e : G.edgeFinset =>
          p ∈ D.edgeRelativeInterior e).powersetCard 2).card := by
      rcases hSfin.toFinset.eq_empty_or_nonempty with h0 | ⟨r0, hr0⟩
      · rw [h0]; simp
      obtain ⟨p0, a, b, c, d⟩ := r0
      obtain ⟨ha, -⟩ := (hS p0 a b c d).1 (hSfin.mem_toFinset.1 hr0)
      haveI : Nonempty G.edgeFinset := ⟨arcEdge ha⟩
      obtain ⟨eOf, heOf⟩ : ∃ eOf : V → V → G.edgeFinset,
          ∀ u v (h : G.Adj u v), eOf u v = arcEdge h :=
        ⟨fun u v => if h : G.Adj u v then arcEdge h else Classical.arbitrary _,
          fun u v h => by simp [h]⟩
      obtain ⟨qOf, hqOf⟩ : ∃ q : ℝ × ℝ → EuclideanSpace ℝ (Fin 2), ∀ x, q (toProd x) = x :=
        ⟨Function.invFun toProd, fun x => toProd_injective (Function.invFun_eq ⟨x, rfl⟩)⟩
      refine Finset.card_le_card_of_injOn
        (fun r : (ℝ × ℝ) × V × V × V × V =>
          (⟨qOf r.1, {eOf r.2.1 r.2.2.1, eOf r.2.2.2.1 r.2.2.2.2}⟩ :
            Σ _ : EuclideanSpace ℝ (Fin 2), Finset G.edgeFinset)) ?_ ?_
      · rintro ⟨p, u₁, v₁, u₂, v₂⟩ hr
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hr
        obtain ⟨h₁, h₂, -, -, -, hne, hp1, hp2, hpv⟩ := (hS p u₁ v₁ u₂ v₂).1 hr
        obtain ⟨x₁, hx₁, hpx₁⟩ := hint u₁ v₁ h₁ p hp1 hpv
        obtain ⟨x₂, hx₂, hpx₂⟩ := hint u₂ v₂ h₂ p hp2 hpv
        have hx : x₁ = x₂ := toProd_injective (hpx₁.trans hpx₂.symm)
        subst hx
        have hq : qOf p = x₁ := by rw [← hpx₁]; exact hqOf x₁
        have hne' := arcEdge_ne h₁ h₂ hne
        refine Finset.mem_sigma.2 ⟨?_, Finset.mem_powersetCard.2 ⟨?_, ?_⟩⟩
        · show qOf p ∈ D.intersectionPoints
          rw [hq]
          exact (D.intersectionPoints_spec x₁).2 ⟨_, _, hne', hx₁, hx₂⟩
        · intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          show e ∈ Finset.univ.filter fun e : G.edgeFinset => qOf p ∈ D.edgeRelativeInterior e
          rw [hq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases he with rfl | rfl
          · rw [heOf]; exact hx₁
          · rw [heOf]; exact hx₂
        · show ({eOf u₁ v₁, eOf u₂ v₂} : Finset G.edgeFinset).card = 2
          rw [heOf u₁ v₁ h₁, heOf u₂ v₂ h₂]
          exact Finset.card_pair hne'
      · rintro ⟨p, u₁, v₁, u₂, v₂⟩ hr ⟨p', u₁', v₁', u₂', v₂'⟩ hr' hf
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hr hr'
        obtain ⟨h₁, h₂, o₁, o₂, o₁₂, hne, hp1, hp2, hpv⟩ := (hS p u₁ v₁ u₂ v₂).1 hr
        obtain ⟨h₁', h₂', o₁', o₂', o₁₂', hne₀', hp1', hp2', hpv'⟩ :=
          (hS p' u₁' v₁' u₂' v₂').1 hr'
        obtain ⟨x₁, hx₁, hpx₁⟩ := hint u₁ v₁ h₁ p hp1 hpv
        obtain ⟨x₁', hx₁', hpx₁'⟩ := hint u₁' v₁' h₁' p' hp1' hpv'
        have hf' : (⟨qOf p, {eOf u₁ v₁, eOf u₂ v₂}⟩ :
            Σ _ : EuclideanSpace ℝ (Fin 2), Finset G.edgeFinset) =
            ⟨qOf p', {eOf u₁' v₁', eOf u₂' v₂'}⟩ := hf
        obtain ⟨hq, hpair⟩ := Sigma.mk.inj_iff.1 hf'
        have hpair := eq_of_heq hpair
        rw [heOf u₁ v₁ h₁, heOf u₂ v₂ h₂, heOf u₁' v₁' h₁', heOf u₂' v₂' h₂'] at hpair
        have hpp : p = p' := by
          rw [← hpx₁, ← hpx₁', hqOf, hqOf] at hq
          rw [← hpx₁, ← hpx₁', hq]
        subst hpp
        have hne' := arcEdge_ne h₁ h₂ hne
        have m1 : arcEdge h₁ = arcEdge h₁' ∨ arcEdge h₁ = arcEdge h₂' := by
          have : arcEdge h₁ ∈ ({arcEdge h₁', arcEdge h₂'} : Finset G.edgeFinset) := by
            rw [← hpair]; simp
          simpa using this
        have m2 : arcEdge h₂ = arcEdge h₁' ∨ arcEdge h₂ = arcEdge h₂' := by
          have : arcEdge h₂ ∈ ({arcEdge h₁', arcEdge h₂'} : Finset G.edgeFinset) := by
            rw [← hpair]; simp
          simpa using this
        rcases m1 with m1 | m1
        · rcases m2 with m2 | m2
          · exact absurd (m1.trans m2.symm) hne'
          · obtain ⟨rfl, rfl⟩ := orient_eq indF (congrArg Subtype.val m1) o₁ o₁'
            obtain ⟨rfl, rfl⟩ := orient_eq indF (congrArg Subtype.val m2) o₂ o₂'
            rfl
        · rcases m2 with m2 | m2
          · obtain ⟨rfl, rfl⟩ := orient_eq indF (congrArg Subtype.val m1) o₁ o₂'
            obtain ⟨rfl, rfl⟩ := orient_eq indF (congrArg Subtype.val m2) o₂ o₁'
            exfalso
            omega
          · exact absurd (m1.trans m2.symm) hne'
    refine key.trans (le_of_eq ?_)
    rw [D.localPairCount_eq, Finset.card_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_powersetCard]

end MathlibExt.Combinatorics.UnitDistance
