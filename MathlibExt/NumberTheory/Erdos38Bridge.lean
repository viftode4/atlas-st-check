import MathlibExt.NumberTheory.Erdos38Raw
import MathlibExt.Combinatorics.Additive.Basis
import Mathlib.Combinatorics.Schnirelmann

open Set Erdos38
open scoped Pointwise

namespace Erdos38Bridge

lemma hSumset_eq_nsmul (m : ℕ) (B : Set ℕ) : hSumset m B = m • B := by
  induction m with
  | zero => simp only [hSumset, zero_nsmul]; exact Set.singleton_zero
  | succ m ih => rw [hSumset, ih, succ_nsmul]

lemma nsmul_subset_succ {S : Set ℕ} (h0 : 0 ∈ S) (m : ℕ) : m • S ⊆ (m + 1) • S := by
  intro x hx
  rw [succ_nsmul]
  exact ⟨x, hx, 0, h0, by simp⟩

lemma nsmul_subset_of_le {S : Set ℕ} (h0 : 0 ∈ S) {m n : ℕ} (h : m ≤ n) :
    m • S ⊆ n • S := by
  induction n, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact ih.trans (nsmul_subset_succ h0 n)

lemma nsmul_subset_mono {S T : Set ℕ} (h : S ⊆ T) (m : ℕ) : m • S ⊆ m • T := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro x hx
    rw [succ_nsmul] at hx ⊢
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    exact ⟨y, ih hy, z, h hz, rfl⟩

lemma countIn_insert_zero (B : Set ℕ) (N : ℕ) : countIn (insert 0 B) N = countIn B N := by
  unfold countIn
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ioc, mem_insert_iff]
  constructor
  · rintro ⟨hx, h | h⟩
    · omega
    · exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, Or.inr h⟩

lemma not_weak_of_sparse {B : Set ℕ}
    (hsparse : ∀ h : ℕ, Filter.Tendsto (fun N => (countIn B N : ℝ) ^ h / N)
      Filter.atTop (nhds 0)) : ¬ B.IsWeakAddBasis := by
  rintro ⟨n, hn⟩
  have h0 : (0 : ℕ) ∈ insert 0 B := mem_insert _ _
  refine not_basis_of_sparse (B := insert 0 B) ?_ ⟨n, Filter.Eventually.of_forall fun a => ?_⟩
  · intro h
    simpa [countIn_insert_zero] using hsparse h
  · obtain ⟨m, hm, ha⟩ := hn a
    rw [hSumset_eq_nsmul]
    exact nsmul_subset_of_le h0 hm (nsmul_subset_mono (subset_insert 0 B) m ha)

lemma ncard_eq_unionTranslateCount (A : Set ℕ) (b N : ℕ) :
    (Ioc 0 N ∩ (A ∪ (A + {b}))).ncard = unionTranslateCount A b N := by
  unfold unionTranslateCount countIn translateSet
  rw [Set.add_singleton, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Finset.coe_filter, Finset.mem_Ioc, mem_inter_iff, mem_Ioc, mem_setOf_eq]
  tauto

lemma one_mem_constructB (d : ShiftApproxData) : 1 ∈ constructB d := by
  simp [constructB]

open Classical in
theorem conjecture_holds :
    ∃ B : Set ℕ, ¬ B.IsWeakAddBasis ∧ ∃ f : ℝ → ℝ, (∀ α, 0 < α → α < 1 → f α > 0) ∧
      ∀ (A : Set ℕ) (N : ℕ),
        let α := schnirelmannDensity A
        ∃ b ∈ B, (Ioc 0 N ∩ (A ∪ (A + {b}))).ncard ≥ (α + f α) * N := by
  obtain ⟨d⟩ := shift_approx_exists
  refine ⟨constructB d, not_weak_of_sparse (constructB_sparse d),
    fun α => if 0 < α ∧ α < 1 then erdos_f α else 0, ?_, ?_⟩
  · intro α h0 h1
    simp only [h0, h1, and_self, if_true]
    exact erdos_f_pos h0 h1
  · intro A N
    intro α
    refine ⟨1, one_mem_constructB d, ?_⟩
    rw [ncard_eq_unionTranslateCount]
    by_cases hin : 0 < α ∧ α < 1
    · simp only [hin, and_self, if_true]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have := density_increment d A N hN hin.1 hin.2
        sorry
    · simp only [hin, if_false, add_zero]
      have hα0 : 0 ≤ α := schnirelmannDensity_nonneg
      have hα1 : α ≤ 1 := schnirelmannDensity_le_one
      by_cases h : α = 1
      · sorry
      · have : α = 0 := by
          rcases not_and_or.1 hin with h' | h'
          · linarith
          · exact absurd (lt_of_le_of_ne hα1 h) h'
        rw [this]; simp

end Erdos38Bridge
