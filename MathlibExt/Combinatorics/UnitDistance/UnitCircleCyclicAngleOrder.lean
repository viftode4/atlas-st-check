/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Ported from plby/lean-proofs (`Util/IncidenceGeometry/UnitCircleCyclicAngleOrder.lean`, no licence file upstream, used with attribution, by Codex and Boris
Alexeev) to this repository's Lean version and module system.
-/

module

public import Mathlib
public import MathlibExt.Combinatorics.UnitDistance.UnitCircle
public import MathlibExt.Combinatorics.UnitDistance.UnitCircleCyclicAngleBasicOrder
public import MathlibExt.Combinatorics.UnitDistance.UnitCircleCyclicAngleData
public import MathlibExt.Combinatorics.UnitDistance.UnitCircleFundamentalAngles

@[expose] public section

noncomputable section

namespace MathlibExt.Combinatorics.UnitDistance


lemma UnitCircleCyclicAngleOrder
    (p : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : (↑S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ UnitCircle p)
    (hcard : 3 ≤ S.card) :
    Nonempty (UnitCircleCyclicAngleData p S) := by
  classical
  rcases UnitCircleFundamentalAngles p S hS with ⟨θ, hθ_mem, hθ_point, hθ_inj⟩
  rcases UnitCircleCyclicAngleBasicOrder p S θ hθ_mem hθ_point hθ_inj hcard with
    ⟨succ, startAngle, endAngle, hsucc_bijective, hsucc_ne, hendpoint_unique,
      hstart_mem, hstart_point, hend_point, hend_lift, hgap_pos, hgap_short,
      hno_S_in_open_gap, hopen_gaps_disjoint⟩
  refine ⟨
    { succ := succ
      startAngle := startAngle
      endAngle := endAngle
      succ_bijective := hsucc_bijective
      succ_ne := hsucc_ne
      endpoint_unique := hendpoint_unique
      start_mem_fundamental := hstart_mem
      start_point := hstart_point
      end_point := hend_point
      end_lift := hend_lift
      gap_pos := hgap_pos
      gap_short := hgap_short
      no_S_in_open_gap := hno_S_in_open_gap
      open_gaps_disjoint := hopen_gaps_disjoint }⟩

end MathlibExt.Combinatorics.UnitDistance
