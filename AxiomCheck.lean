import MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture

open MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture

/-- The multiplier conjecture for abelian difference sets is proved false and available under its
name. -/
example : ¬ MultiplierConjecture := multiplierConjecture_refuted

/-- The `(765, 192, 48)` set of Kölsch is a difference set in `(ℤ/3)² × ℤ/85`. -/
example : IsDifferenceSet Koelsch.D 765 192 48 := Koelsch.isDifferenceSet

/-- The prime `2` is not a multiplier of that set. -/
example : ¬ IsMultiplier 2 Koelsch.D := Koelsch.not_isMultiplier_two

#print axioms Koelsch.isDifferenceSet
#print axioms Koelsch.not_isMultiplier_two
#print axioms multiplierConjecture_refuted
