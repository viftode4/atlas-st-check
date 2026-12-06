/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Ported from plby/lean-proofs (`Util/IncidenceGeometry/UnitCircleIncidenceCount.lean`, no licence file upstream, used with attribution, by Codex and Boris
Alexeev) to this repository's Lean version and module system.
-/

module

public import Mathlib
public import MathlibExt.Combinatorics.UnitDistance.UnitCircle

@[expose] public section

noncomputable section

namespace MathlibExt.Combinatorics.UnitDistance


open Classical in
noncomputable def UnitCircleIncidenceCount (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  ((P.product P).filter (fun pq => pq.2 ∈ UnitCircle pq.1)).card

end MathlibExt.Combinatorics.UnitDistance
