# The multiplier conjecture for abelian difference sets is false: a Lean 4 check

`MathlibExt/Combinatorics/DifferenceSetMultiplierConjecture.lean` proves, in Lean 4 with Mathlib and **no `sorry`, no `native_decide`, no new axioms**, that the multiplier conjecture for abelian difference sets (Hall and Ryser, 1951; Gordon and Schmidt, Conjecture 1.2) is false.

The counterexample is the smallest member of the family in Lukas Kölsch, *A new family of abelian difference sets disproving the multiplier conjecture*, arXiv:2612.07668 (4 December 2026, unrefereed preprint): a `(765, 192, 48)` difference set `D` in `(ℤ/3)² × ℤ/85`. Its order is `144`, the prime `2` divides `144`, does not divide `765`, and is not a multiplier of `D`.

## What the Lean file states and proves

- `IsDifferenceSet D v k lam`: `|G| = v`, `|D| = k`, and every nonzero `g` is a difference `d - d'` of elements of `D` in exactly `lam` ways.
- `IsMultiplier s D`: `s` is coprime to `|G|` and `s • D = D + g` for some `g`.
- `MultiplierConjecture`: for every nontrivial (`1 < k < v - 1`) `(v, k, lam)` difference set in a finite abelian group, every prime `ℓ` with `ℓ ∣ k - lam` and `ℓ ∤ v` is a multiplier.
- `Koelsch.D`, `Koelsch.isDifferenceSet`, `Koelsch.not_isMultiplier_two`, and `multiplierConjecture_refuted : ¬ MultiplierConjecture`.

`D` is built the way the preprint builds it (the field `𝔽₂₅₆` on bit masks, the relative trace to `𝔽₁₆`, four linear forms on `𝔽₃²`). A 768-bit table `mask` of membership in `D` is checked against that definition by the kernel, and the three finite counts (|D| = 192, every nonzero difference occurs 48 times, no translate of `D` equals `2 • D`) are done by `decide +kernel`, so the proof does not depend on the preprint being right: the kernel checks the set itself.

## Check it yourself

    lake exe cache get
    lake build            # builds the module and AxiomCheck, which prints the axioms

`#print axioms multiplierConjecture_refuted` reports only `propext`, `Classical.choice`, `Quot.sound`.

The GitHub workflow `check` in this repository does the same on a clean runner. Toolchain `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Credit

The family, the construction and the disproof are Lukas Kölsch's. This repository only checks the smallest member in Lean. The conjecture goes back to Hall and Ryser (*Cyclic incidence matrices*, Canad. J. Math. 3 (1951)); see Gordon and Schmidt, *Difference sets*, and the La Jolla Difference Sets Repository.

Made by SLIME
