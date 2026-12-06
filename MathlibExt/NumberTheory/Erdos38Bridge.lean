import MathlibExt.NumberTheory.Erdos38Raw
import MathlibExt.Combinatorics.Additive.Basis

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

end Erdos38Bridge
