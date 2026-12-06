/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Ported from plby/lean-proofs (`Util/IncidenceGeometry/UnitDistanceCount.lean`, no licence file upstream, used with attribution, by Codex and Boris
Alexeev) to this repository's Lean version and module system.
-/

module

public import Mathlib

@[expose] public section

noncomputable section

namespace MathlibExt.Combinatorics.UnitDistance


noncomputable def IncidenceGeometry.unitDistanceCount (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (P.offDiag.filter (fun pq => dist pq.1 pq.2 = 1)).card / 2

end MathlibExt.Combinatorics.UnitDistance
