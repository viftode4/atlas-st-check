/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ListTotalColouring

namespace MathlibExt.GraphTheory.ListTotalColouring

/-- The conjecture is refuted and the refutation is available under its name. -/
example : ¬ ListTotalColouringConjecture := listTotalColouringConjecture_refuted

/-- Noel's graph has a total colouring with four colours. -/
example : (totalGraph Noel.M).Colorable 4 := Noel.colorable_four

/-- Its total graph is not `4`-list-colourable. -/
example : ¬ (totalGraph Noel.M).IsListColorable 4 := Noel.not_isListColorable_four

/-- Its total graph has choice number at least `5` and chromatic number at most `4`. -/
example : ∃ G : SimpleGraph (Noel.V ⊕ Noel.E), G.chromaticNumber ≤ 4 ∧ ¬ G.IsListColorable 4 :=
  ⟨totalGraph Noel.M, Noel.colorable_four.chromaticNumber_le, Noel.not_isListColorable_four⟩

end MathlibExt.GraphTheory.ListTotalColouring
