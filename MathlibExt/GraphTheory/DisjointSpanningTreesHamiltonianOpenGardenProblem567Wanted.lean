/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Disjoint shortest spanning trees and Hamiltonicity (Open Problem Garden 567)

Open Problem Garden, What is the smallest number of disjoint spanning trees made a graph Hamiltonian
(B. Goldengorin): in a weighted complete graph, take an arbitrary shortest spanning tree `T₁`, then
an arbitrary shortest spanning tree `T₂` of the remaining edges, and so on. What is the smallest `k`
such that `T₁ ∪ ⋯ ∪ T_k` contains a Hamiltonian path (Question 1), a shortest Hamiltonian path
(Question 2)? Questions 3 and 4 ask the same with 1-trees and a Hamiltonian cycle, a shortest
Hamiltonian cycle.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

@[expose] public section

namespace MathlibExt.GraphTheory.DisjointSpanningTreesHamiltonianOpenGardenProblem567Wanted

/-!
Source: Open Problem Garden, What is the smallest number of disjoint spanning trees made a graph
Hamiltonian (node 567; B. Goldengorin),
http://www.openproblemgarden.org/op/what_is_the_smallest_number_of_disjoint_spanning_trees_made_a_graph_hamiltonian.
UnsolvedMath record UM-00003282 (`OPG-567`), dataset ulamai/UnsolvedMath v1.8.0.

Vertices are `Fin n`, edge weights are positive reals (restricting to positive weights only weakens
the positive answers, so their refutations are stronger). `IsSuccessiveShortest` lets each `Tᵢ` be
any member of minimum weight among those avoiding `T₁, …, T_{i-1}` (the page's "arbitrary shortest"
tree). A 1-tree with special vertex `v₀` (Held-Karp, as in the travelling salesman literature the
page refers to) is a spanning tree of the other vertices plus two edges at `v₀`; the special vertex
is arbitrary. A shortest Hamiltonian path (cycle) is one of minimum weight among all Hamiltonian
paths (cycles) of the complete graph. Each question is formalized as a positive answer, the
existence of one `k` that works for every weighted complete graph, and refuted.
-/

variable {n : ℕ}

/-- The edges of the complete graph `K_n` on `Fin n`. -/
def completeEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e => ¬ e.IsDiag

/-- The total weight of a set of edges. -/
def weight (w : Sym2 (Fin n) → ℝ) (T : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ e ∈ T, w e

/-- `T` is the edge set of a spanning tree of `K_n` that uses only edges of `A`. -/
def IsSpanningTreeIn (A T : Finset (Sym2 (Fin n))) : Prop :=
  T ⊆ A ∧ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin n)))).IsTree

/-- `T` is a 1-tree with special vertex `v₀` (Held-Karp) that uses only edges of `A`: the members
of `T` not at `v₀` form a spanning tree of the other vertices, and exactly two members of `T` are
at `v₀`. The tree test goes through `SimpleGraph.fromEdgeSet`, which drops diagonal pairs
`{x, x}`, while the count at `v₀` is taken on the raw set, where `{v₀, v₀}` counts once: with
`n = 3`, `v₀ = 0` and `A = T`, the set `T = {{0, 1}, {0, 2}, {1, 2}, {1, 1}}` passes. It is a
loop-free 1-tree when `A` consists of edges of `K_n` (`A ⊆ completeEdges n`), as in
`IsSuccessiveShortest`. -/
def IsOneTreeIn (v₀ : Fin n) (A T : Finset (Sym2 (Fin n))) : Prop :=
  T ⊆ A ∧ ((SimpleGraph.fromEdgeSet {e | e ∈ T ∧ v₀ ∉ e}).induce {v | v ≠ v₀}).IsTree ∧
    (T.filter fun e => v₀ ∈ e).card = 2

/-- `T₀, …, T_{k-1}` are successive shortest members of a class `P` of edge sets (spanning trees or
1-trees) of `K_n` with edge weights `w`: each `Tᵢ` is a member of minimum weight among the members
that avoid the edges of `T₀, …, T_{i-1}`, chosen arbitrarily among those of minimum weight. -/
def IsSuccessiveShortest (P : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop)
    (w : Sym2 (Fin n) → ℝ) {k : ℕ} (T : Fin k → Finset (Sym2 (Fin n))) : Prop :=
  ∀ i : Fin k, P (completeEdges n \ (Finset.univ.filter (· < i)).biUnion T) (T i) ∧
    ∀ T', P (completeEdges n \ (Finset.univ.filter (· < i)).biUnion T) T' →
      weight w (T i) ≤ weight w T'

/-- The union `T^k = (V, E₀ ∪ ⋯ ∪ E_{k-1})` of the edge sets `T₀, …, T_{k-1}`. -/
def unionGraph {k : ℕ} (T : Fin k → Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet ((Finset.univ.biUnion T : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))

/-- The weight of a walk: the sum of the weights of its edges. -/
def walkWeight (w : Sym2 (Fin n) → ℝ) {G : SimpleGraph (Fin n)} {a b : Fin n} (p : G.Walk a b) :
    ℝ :=
  (p.edges.map w).sum

/-- `H` contains a Hamiltonian path. -/
def HasHamiltonianPath (H : SimpleGraph (Fin n)) : Prop :=
  ∃ (a b : Fin n) (p : H.Walk a b), p.IsHamiltonian

/-- `H` contains a shortest Hamiltonian path of the weighted complete graph: a Hamiltonian path of
`H` whose weight is at most that of every Hamiltonian path of `K_n`. -/
def HasShortestHamiltonianPath (w : Sym2 (Fin n) → ℝ) (H : SimpleGraph (Fin n)) : Prop :=
  ∃ (a b : Fin n) (p : H.Walk a b), p.IsHamiltonian ∧
    ∀ (a' b' : Fin n) (q : (⊤ : SimpleGraph (Fin n)).Walk a' b'), q.IsHamiltonian →
      walkWeight w p ≤ walkWeight w q

/-- `H` contains a Hamiltonian cycle (`H` is Hamiltonian). -/
def HasHamiltonianCycle (H : SimpleGraph (Fin n)) : Prop :=
  ∃ (a : Fin n) (p : H.Walk a a), p.IsHamiltonianCycle

/-- `H` contains a shortest Hamiltonian cycle of the weighted complete graph: a Hamiltonian cycle of
`H` whose weight is at most that of every Hamiltonian cycle of `K_n`. -/
def HasShortestHamiltonianCycle (w : Sym2 (Fin n) → ℝ) (H : SimpleGraph (Fin n)) : Prop :=
  ∃ (a : Fin n) (p : H.Walk a a), p.IsHamiltonianCycle ∧
    ∀ (a' : Fin n) (q : (⊤ : SimpleGraph (Fin n)).Walk a' a'), q.IsHamiltonianCycle →
      walkWeight w p ≤ walkWeight w q

/-- Question 1, with a positive answer: some fixed number `k` works, that is, for every complete
graph with positive edge weights, the union of any `k` successive shortest spanning trees contains a
Hamiltonian path. -/
def spanningTreesGiveHamiltonianPath : Prop :=
  ∃ k : ℕ, ∀ (n : ℕ) (w : Sym2 (Fin n) → ℝ), (∀ e, 0 < w e) →
    ∀ T : Fin k → Finset (Sym2 (Fin n)), IsSuccessiveShortest IsSpanningTreeIn w T →
      HasHamiltonianPath (unionGraph T)

/-- Question 2, with a positive answer: for some fixed `k`, the union of any `k` successive shortest
spanning trees contains a shortest Hamiltonian path. -/
def spanningTreesGiveShortestHamiltonianPath : Prop :=
  ∃ k : ℕ, ∀ (n : ℕ) (w : Sym2 (Fin n) → ℝ), (∀ e, 0 < w e) →
    ∀ T : Fin k → Finset (Sym2 (Fin n)), IsSuccessiveShortest IsSpanningTreeIn w T →
      HasShortestHamiltonianPath w (unionGraph T)

/-- Question 3, with a positive answer: for some fixed `k`, the union of any `k` successive shortest
1-trees (any special vertex) is Hamiltonian. -/
def oneTreesGiveHamiltonianCycle : Prop :=
  ∃ k : ℕ, ∀ (n : ℕ) (v₀ : Fin n) (w : Sym2 (Fin n) → ℝ), (∀ e, 0 < w e) →
    ∀ T : Fin k → Finset (Sym2 (Fin n)), IsSuccessiveShortest (IsOneTreeIn v₀) w T →
      HasHamiltonianCycle (unionGraph T)

/-- Question 4, with a positive answer: for some fixed `k`, the union of any `k` successive shortest
1-trees contains a shortest Hamiltonian cycle. -/
def oneTreesGiveShortestHamiltonianCycle : Prop :=
  ∃ k : ℕ, ∀ (n : ℕ) (v₀ : Fin n) (w : Sym2 (Fin n) → ℝ), (∀ e, 0 < w e) →
    ∀ T : Fin k → Finset (Sym2 (Fin n)), IsSuccessiveShortest (IsOneTreeIn v₀) w T →
      HasShortestHamiltonianCycle w (unionGraph T)

/-!
### Proof of the refutations

The witness is the same for all four questions and differs from DeVos's: unit weights on `K_n` with
`n = 4k + 2`, for which every spanning tree has weight `n - 1` and every 1-tree has weight `n`, so
any `k` edge-disjoint trees are admissible successive shortest choices. Write the vertices as `X`
(the first `2k`, in the cycle order `0, …, 2k - 1`) and `Y` (the remaining `2k + 2`). Tree `i` is
a Hamiltonian path on `X` (the `i`-th zigzag path, rooted at `i`) together with all of `Y` joined to
`i`; the `k` paths use disjoint edges of `K_{2k}`. In the 1-tree version the special vertex is the
first vertex of `Y` and the two edges at it go to `2i` and `2i + 1`. Every edge of the union has an
endpoint in `X`, so `Y` is independent with `2 |Y| = n + 2`, and a Hamiltonian path of `n` vertices
has at most `(n + 1) / 2` vertices of an independent set.
-/

namespace Ost

/-- Distance from the root `i` along the cycle of length `2m`. -/
private def dst (m i v : ℕ) : ℕ := if i ≤ v then v - i else v + 2 * m - i

/-- Parent distance in the zigzag path. -/
private def dpar (m d : ℕ) : ℕ := if d ≤ 1 then 0 else if d ≤ m then 2 * m + 1 - d else 2 * m - d

/-- The vertex at distance `d` from the root `i`. -/
private def vtx (m i d : ℕ) : ℕ := if i + d < 2 * m then i + d else i + d - 2 * m

/-- Position of the vertex at distance `d` along the zigzag path. -/
private def pos (m d : ℕ) : ℕ := if d = 0 then 0 else if d ≤ m then 2 * d - 1 else 2 * (2 * m - d)

/-- Parent of `v` in tree `i`. -/
private def par (m i v : ℕ) : ℕ := if v < 2 * m then vtx m i (dpar m (dst m i v)) else i

/-- Rank of `v` in tree `i`. -/
private def rk (m i v : ℕ) : ℕ := if v < 2 * m then pos m (dst m i v) else 2 * m

/-- Class of an edge between two vertices of the clique. -/
private def cls (m u v : ℕ) : ℕ := (if 2 * m ≤ u + v then u + v - 2 * m else u + v) / 2

private lemma dst_vtx {m i d : ℕ} (hi : i < 2 * m) (hd : d < 2 * m) : dst m i (vtx m i d) = d := by
  unfold dst vtx; split_ifs <;> omega

private lemma vtx_lt {m i d : ℕ} (hi : i < 2 * m) (hd : d < 2 * m) : vtx m i d < 2 * m := by
  unfold vtx; split_ifs <;> omega

private lemma dst_lt {m i v : ℕ} (hi : i < 2 * m) (hv : v < 2 * m) : dst m i v < 2 * m := by
  unfold dst; split_ifs <;> omega

private lemma dst_eq_zero {m i v : ℕ} (hi : i < 2 * m) (_hv : v < 2 * m) :
    dst m i v = 0 ↔ v = i := by
  unfold dst; split_ifs <;> omega

private lemma dpar_lt {m d : ℕ} (hd : d < 2 * m) : dpar m d < 2 * m := by
  unfold dpar; split_ifs <;> omega

private lemma par_lt {m i v : ℕ} (hi : i < m) : par m i v < 2 * m := by
  unfold par
  split_ifs with h
  · exact vtx_lt (by omega) (dpar_lt (dst_lt (by omega) h))
  · omega

private lemma rk_par {m i v : ℕ} (hi : i < m) (hv : v ≠ i) : rk m i (par m i v) < rk m i v := by
  have hpl := par_lt (m := m) (i := i) (v := v) hi
  unfold rk
  by_cases h : v < 2 * m
  · have hd0 : dst m i v ≠ 0 := fun h0 => hv ((dst_eq_zero (by omega) h).1 h0)
    have hdl := dst_lt (m := m) (i := i) (v := v) (by omega) h
    have hp : par m i v = vtx m i (dpar m (dst m i v)) := by simp [par, h]
    rw [ite_eq_left hpl, ite_eq_left h, hp, dst_vtx (by omega) (dpar_lt hdl)]
    unfold pos dpar
    split_ifs <;> omega
  · have hp : par m i v = i := by simp [par, h]
    rw [hp, ite_eq_left (by omega), ite_eq_right h]
    unfold dst pos
    split_ifs <;> omega

private lemma cls_par {m i v : ℕ} (hi : i < m) (hv : v < 2 * m) (hvi : v ≠ i) :
    cls m v (par m i v) = i := by
  have hdl := dst_lt (m := m) (i := i) (v := v) (by omega) hv
  have hd0 : dst m i v ≠ 0 := fun h0 => hvi ((dst_eq_zero (by omega) hv).1 h0)
  have hp : par m i v = vtx m i (dpar m (dst m i v)) := by simp [par, hv]
  rw [hp]
  unfold cls vtx dpar dst at *
  split_ifs at * <;> omega

end Ost

namespace Ost

private lemma isTree_of_parent {V : Type*} [Finite V] (G : SimpleGraph V) (r : V)
    (par : V → V) (ρ : V → ℕ) (hρ : ∀ v, v ≠ r → ρ (par v) < ρ v)
    (hadj : ∀ v, v ≠ r → G.Adj v (par v))
    (hedge : ∀ u v, G.Adj u v → (u ≠ r ∧ par u = v) ∨ (v ≠ r ∧ par v = u)) :
    G.IsTree := by
  classical
  have := Fintype.ofFinite V
  have hreach : ∀ k, ∀ v, ρ v = k → G.Reachable v r := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv
      by_cases hvr : v = r
      · subst hvr
        exact SimpleGraph.Reachable.refl _
      · exact (SimpleGraph.Adj.reachable (hadj v hvr)).trans (ih _ (hv ▸ hρ v hvr) _ rfl)
  have hconn : G.Connected := by
    have : Nonempty V := ⟨r⟩
    exact ⟨fun u v => (hreach _ u rfl).trans (hreach _ v rfl).symm⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have hsub : G.edgeSet ⊆
      ((Finset.univ.erase r).image (fun v => s(v, par v)) : Finset (Sym2 V)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rcases hedge u v he with ⟨hu, hp⟩ | ⟨hv, hp⟩
      · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨u, hu, by rw [hp]⟩
      · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨v, hv, by rw [hp, Sym2.eq_swap]⟩
  have h2 : Nat.card G.edgeSet ≤ Fintype.card V - 1 := by
    rw [Nat.card_coe_set_eq]
    calc Set.ncard G.edgeSet
        ≤ Set.ncard (((Finset.univ.erase r).image (fun v => s(v, par v)) :
            Finset (Sym2 V)) : Set (Sym2 V)) :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((Finset.univ.erase r).image (fun v => s(v, par v))).card := Set.ncard_coe_finset _
      _ ≤ (Finset.univ.erase r).card := Finset.card_image_le
      _ = Fintype.card V - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  have e : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨r⟩
  omega

end Ost

namespace Ost

private def hd {V : Type*} (q : V → Prop) [DecidablePred q] : List V → ℕ
  | [] => 0
  | a :: _ => if q a then 1 else 0

private lemma countP_chain {V : Type*} (q : V → Prop) [DecidablePred q] (R : V → V → Prop)
    (hR : ∀ u v, R u v → ¬ (q u ∧ q v)) :
    ∀ l : List V, l.IsChain R → 2 * l.countP (fun x => decide (q x)) ≤ l.length + hd q l := by
  intro l
  induction l with
  | nil => intro _; simp [hd]
  | cons a l ih =>
    intro hl
    cases l with
    | nil =>
      by_cases ha : q a <;> simp [hd, ha]
    | cons b t =>
      have hab : R a b := (List.isChain_cons_cons.1 hl).1
      have ih' := ih (List.isChain_cons_cons.1 hl).2
      by_cases ha : q a
      · have hb : ¬ q b := fun hb => hR a b hab ⟨ha, hb⟩
        simp only [hd, hb, ha, ↓reduceIte] at ih' ⊢
        simp [hb, ha] at ih' ⊢
        omega
      · simp only [hd, ha, ↓reduceIte] at ih' ⊢
        simp [ha] at ih' ⊢
        by_cases hb : q b <;> simp [hb] at ih' ⊢ <;> omega

private lemma not_hamPath {n : ℕ} (H : SimpleGraph (Fin n)) (I : Finset (Fin n))
    (hI : ∀ u v, H.Adj u v → u ∉ I ∨ v ∉ I) (hc : n + 2 ≤ 2 * I.card) :
    ¬ ∃ (a b : Fin n) (p : H.Walk a b), p.IsHamiltonian := by
  classical
  rintro ⟨a, b, p, hp⟩
  have hch : p.support.IsChain (fun u v => u ∉ I ∨ v ∉ I) :=
    p.isChain_adj_support.imp (fun u v h => hI u v h)
  have h1 := countP_chain (fun x => x ∈ I) (fun u v => u ∉ I ∨ v ∉ I)
    (fun u v h hh => by tauto) p.support hch
  have hnd : p.support.Nodup := hp.isPath.support_nodup
  have hlen : p.support.length = n := by simpa using hp.length_support
  have hcount : p.support.countP (fun x => decide (x ∈ I)) = I.card := by
    rw [List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext x
    simp [hp.mem_support]
  have h3 : hd (fun x => x ∈ I) p.support ≤ 1 := by
    unfold hd; split <;> (try split_ifs) <;> omega
  omega

private lemma not_hamCycle {n : ℕ} (H : SimpleGraph (Fin n)) (I : Finset (Fin n))
    (hI : ∀ u v, H.Adj u v → u ∉ I ∨ v ∉ I) (hc : n + 2 ≤ 2 * I.card) :
    ¬ ∃ (a : Fin n) (p : H.Walk a a), p.IsHamiltonianCycle := by
  rintro ⟨a, p, hp⟩
  exact not_hamPath H I hI hc ⟨_, _, p.tail, hp.isHamiltonian_tail⟩

end Ost

namespace Ost

variable {m : ℕ}

private abbrev VV (m : ℕ) := Fin (4 * m + 2)

private def parF (i : Fin m) (v : VV m) : VV m :=
  ⟨par m i v, lt_of_lt_of_le (par_lt i.2) (by omega)⟩

private def rootF (i : Fin m) : VV m := ⟨i, by omega⟩

private def hubV (m : ℕ) : VV m := ⟨2 * m, by omega⟩

private lemma parF_val (i : Fin m) (v : VV m) : (parF i v).val = par m i v := rfl

private lemma parF_ne (i : Fin m) (v : VV m) (hv : v ≠ rootF i) : parF i v ≠ v := by
  intro h
  have h1 : par m i v.val = v.val := congrArg Fin.val h
  have h2 := rk_par (m := m) (i := i) (v := v.val) i.2 (fun h => hv (Fin.ext h))
  rw [h1] at h2
  exact lt_irrefl _ h2

private lemma parF_lt (i : Fin m) (v : VV m) : (parF i v).val < 2 * m := par_lt i.2

private def treeE (i : Fin m) : Finset (Sym2 (VV m)) :=
  (Finset.univ.erase (rootF i)).image (fun v => s(v, parF i v))

private lemma mem_treeE (i : Fin m) (e : Sym2 (VV m)) :
    e ∈ treeE i ↔ ∃ v, v ≠ rootF i ∧ s(v, parF i v) = e := by
  simp [treeE]

private lemma treeE_isTree (i : Fin m) :
    (SimpleGraph.fromEdgeSet (treeE i : Set (Sym2 (VV m)))).IsTree := by
  refine isTree_of_parent _ (rootF i) (parF i) (fun v => rk m i v.val) ?_ ?_ ?_
  · intro v hv
    exact rk_par (m := m) (i := i.val) (v := v.val) i.2 (fun h => hv (Fin.ext h))
  · intro v hv
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨(mem_treeE i _).2 ⟨v, hv, rfl⟩, (parF_ne i v hv).symm⟩
  · intro u v h
    rw [SimpleGraph.fromEdgeSet_adj] at h
    obtain ⟨h1, -⟩ := h
    obtain ⟨w, hw, hwe⟩ := (mem_treeE i _).1 h1
    rw [Sym2.eq_iff] at hwe
    rcases hwe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hw, rfl⟩
    · exact Or.inr ⟨hw, rfl⟩

/-- Edges owned by a tree: a class function separating the trees. `z` is the vertex whose edges
are shared out by `⌊x / 2⌋`. -/
private def own (m z a b : ℕ) : ℕ :=
  if a < 2 * m ∧ b < 2 * m then cls m a b
  else if min a b < 2 * m then (if max a b = z then min a b / 2 else min a b) else 0

private lemma own_comm (m z a b : ℕ) : own m z a b = own m z b a := by
  unfold own cls
  split_ifs <;> omega

private lemma own_par {z : ℕ} (i : Fin m) (v : VV m) (hv : v ≠ rootF i) (hz : v.val ≠ z) :
    own m z v (par m i v) = i := by
  have hvi : v.val ≠ i.val := fun h => hv (Fin.ext h)
  have hp := par_lt (m := m) (i := i) (v := v.val) i.2
  have hi := i.2
  by_cases h : v.val < 2 * m
  · have := cls_par (m := m) (i := i) (v := v.val) i.2 h hvi
    unfold own
    rw [ite_eq_left ⟨h, hp⟩]
    exact this
  · have h2 : par m i v.val = i := by simp [par, h]
    unfold own
    rw [h2]
    split_ifs <;> omega

private def ownS (m z : ℕ) : Sym2 (VV m) → ℕ :=
  Sym2.lift ⟨fun a b => own m z a.val b.val, fun a b => own_comm m z a.val b.val⟩

private lemma ownS_mk (z : ℕ) (a b : VV m) : ownS m z s(a, b) = own m z a.val b.val := rfl

private lemma ownS_treeE {z : ℕ} (hz : ∀ v : VV m, v.val ≠ z) (i : Fin m) (e : Sym2 (VV m))
    (he : e ∈ treeE i) : ownS m z e = i := by
  obtain ⟨v, hv, rfl⟩ := (mem_treeE i e).1 he
  exact own_par i v hv (hz v)

end Ost

namespace Ost

variable {m : ℕ}

private lemma sub_complete {z : ℕ} (T : Fin m → Finset (Sym2 (VV m)))
    (hnd : ∀ i e, e ∈ T i → ¬ e.IsDiag) (hown : ∀ i e, e ∈ T i → ownS m z e = i) (i : Fin m) :
    T i ⊆ completeEdges (4 * m + 2) \ (Finset.univ.filter (· < i)).biUnion T := by
  intro e he
  rw [Finset.mem_sdiff]
  refine ⟨?_, ?_⟩
  · simp only [completeEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hnd i e he
  · rw [Finset.mem_biUnion]
    rintro ⟨j, hj, hje⟩
    have h1 := hown i e he
    have h2 := hown j e hje
    rw [Finset.mem_filter] at hj
    have : j = i := Fin.ext (by omega)
    exact absurd hj.2 (by rw [this]; exact lt_irrefl _)

private lemma card_le_of_tree {V : Type*} [Fintype V] (T : Finset (Sym2 V))
    (h : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).IsTree) : Fintype.card V ≤ T.card + 1 := by
  classical
  have h1 := h.connected.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).edgeSet ≤ T.card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset T]
    apply Set.ncard_le_ncard _ (Finset.finite_toSet T)
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  have e : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  omega

private lemma oneTree_card_ge {n : ℕ} (v₀ : Fin n) (A T : Finset (Sym2 (Fin n)))
    (h : IsOneTreeIn v₀ A T) : n ≤ T.card := by
  classical
  obtain ⟨-, htree, hc⟩ := h
  set G := SimpleGraph.fromEdgeSet {e | e ∈ T ∧ v₀ ∉ e} with hG
  have h1 := htree.connected.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card (G.induce {v | v ≠ v₀}).edgeSet ≤ Nat.card G.edgeSet :=
    Nat.card_le_card_of_injective _
      (SimpleGraph.Embedding.mapEdgeSet (SimpleGraph.Embedding.induce {v | v ≠ v₀})).injective
  have h3 : Nat.card G.edgeSet ≤ (T.filter fun e => v₀ ∉ e).card := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
    rw [hG, SimpleGraph.edgeSet_fromEdgeSet]
    intro e he
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at he
    simp only [Finset.coe_filter]
    exact he.1
  have h4 := Finset.card_filter_add_card_filter_not (s := T) (fun e => v₀ ∈ e)
  have h5 : Nat.card ({v : Fin n | v ≠ v₀} : Set (Fin n)) = n - 1 := by
    first
    | (have e : ({v : Fin n | v ≠ v₀} : Set (Fin n)) = Set.univ \ {v₀} := by
         ext v; simp
       rw [e, Nat.card_coe_set_eq, Set.ncard_diff_singleton_of_mem (Set.mem_univ _),
         Set.ncard_univ] <;> simp
       done)
    | (rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]; simp; done)
    | (rw [Nat.card_eq_fintype_card]; simp [Finset.filter_ne', Finset.card_erase_of_mem]; done)
    | (rw [Nat.card_eq_fintype_card]; simp [Finset.filter_not, Finset.card_sdiff]; done)
  omega

end Ost

namespace Ost

variable {m : ℕ}

private lemma treeE_nondiag (i : Fin m) (e : Sym2 (VV m)) (he : e ∈ treeE i) : ¬ e.IsDiag := by
  obtain ⟨v, hv, rfl⟩ := (mem_treeE i e).1 he
  rw [Sym2.mk_isDiag_iff]
  exact (parF_ne i v hv).symm

private lemma treeE_card (i : Fin m) : (treeE i).card ≤ 4 * m + 1 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private lemma treeE_succ (m : ℕ) :
    IsSuccessiveShortest IsSpanningTreeIn (fun _ => (1 : ℝ)) (treeE : Fin m → _) := by
  intro i
  refine ⟨⟨sub_complete (z := 4 * m + 2) treeE treeE_nondiag
    (fun j e he => ownS_treeE (fun v => by have := v.2; omega) j e he) i, treeE_isTree i⟩, ?_⟩
  rintro T' ⟨-, hT'⟩
  have h1 := card_le_of_tree T' hT'
  have h2 := treeE_card i
  rw [Fintype.card_fin] at h1
  have key : (treeE i).card ≤ T'.card := by omega
  simp only [weight, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast key

private def subE (i : Fin m) : Finset (Sym2 (VV m)) :=
  ((Finset.univ.erase (rootF i)).erase (hubV m)).image (fun v => s(v, parF i v))

private def hubE (i : Fin m) : Finset (Sym2 (VV m)) :=
  {s((⟨2 * i, by have := i.2; omega⟩ : VV m), hubV m),
    s((⟨2 * i + 1, by have := i.2; omega⟩ : VV m), hubV m)}

private def oneE (i : Fin m) : Finset (Sym2 (VV m)) := subE i ∪ hubE i

private lemma mem_subE (i : Fin m) (e : Sym2 (VV m)) :
    e ∈ subE i ↔ ∃ v, v ≠ rootF i ∧ v ≠ hubV m ∧ s(v, parF i v) = e := by
  simp only [subE, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, h3⟩
    exact ⟨v, h2, h1, h3⟩
  · rintro ⟨v, h1, h2, h3⟩
    exact ⟨v, ⟨h2, h1⟩, h3⟩

private lemma mem_hubE (i : Fin m) (e : Sym2 (VV m)) :
    e ∈ hubE i ↔ e = s((⟨2 * i, by have := i.2; omega⟩ : VV m), hubV m) ∨
      e = s((⟨2 * i + 1, by have := i.2; omega⟩ : VV m), hubV m) := by
  simp [hubE]

private lemma hub_ne_root (i : Fin m) : hubV m ≠ rootF i := by
  intro h
  have h' : 2 * m = i.val := congrArg Fin.val h
  have := i.2
  omega

private lemma hub_not_mem_sub (i : Fin m) (e : Sym2 (VV m)) (he : e ∈ subE i) : hubV m ∉ e := by
  obtain ⟨v, -, hv, rfl⟩ := (mem_subE i e).1 he
  rw [Sym2.mem_iff]
  rintro (h | h)
  · exact hv h.symm
  · have h1 : 2 * m = par m i.val v.val := congrArg Fin.val h
    have h2 : par m i.val v.val < 2 * m := parF_lt i v
    omega

private lemma oneE_nondiag (i : Fin m) (e : Sym2 (VV m)) (he : e ∈ oneE i) : ¬ e.IsDiag := by
  rcases Finset.mem_union.1 he with h | h
  · obtain ⟨v, hv, -, rfl⟩ := (mem_subE i e).1 h
    rw [Sym2.mk_isDiag_iff]
    exact (parF_ne i v hv).symm
  · have := i.2
    rcases (mem_hubE i e).1 h with rfl | rfl
    · rw [Sym2.mk_isDiag_iff]
      intro h
      have h' : 2 * i.val = 2 * m := congrArg Fin.val h
      omega
    · rw [Sym2.mk_isDiag_iff]
      intro h
      have h' : 2 * i.val + 1 = 2 * m := congrArg Fin.val h
      omega

private lemma ownS_oneE (i : Fin m) (e : Sym2 (VV m)) (he : e ∈ oneE i) : ownS m (2 * m) e = i := by
  rcases Finset.mem_union.1 he with h | h
  · obtain ⟨v, hv, hh, rfl⟩ := (mem_subE i e).1 h
    exact own_par i v hv (fun h => hh (Fin.ext h))
  · have := i.2
    rcases (mem_hubE i e).1 h with rfl | rfl <;>
    · rw [ownS_mk]
      simp only [hubV]
      unfold own
      split_ifs <;> omega

private lemma oneE_card (i : Fin m) : (oneE i).card ≤ 4 * m + 2 := by
  have h1 : (subE i).card ≤ 4 * m := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hub_ne_root i, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have h2 : (hubE i).card ≤ 2 := Finset.card_le_two
  exact (Finset.card_union_le _ _).trans (by omega)

private lemma oneE_filter (i : Fin m) : (oneE i).filter (fun e => hubV m ∈ e) = hubE i := by
  ext e
  rw [Finset.mem_filter, oneE, Finset.mem_union]
  constructor
  · rintro ⟨h | h, h2⟩
    · exact absurd h2 (hub_not_mem_sub i e h)
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rcases (mem_hubE i e).1 h with rfl | rfl <;> simp

private lemma hubE_card (i : Fin m) : (hubE i).card = 2 := by
  rw [hubE, Finset.card_pair]
  intro h
  rw [Sym2.eq_iff] at h
  have := i.2
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · have h' : 2 * i.val = 2 * i.val + 1 := congrArg Fin.val h
    omega
  · have h' : 2 * i.val = 2 * m := congrArg Fin.val h
    omega

end Ost

namespace Ost

variable {m : ℕ}

private lemma parF_ne_hub (i : Fin m) (v : VV m) : parF i v ≠ hubV m := by
  intro h
  have h1 := congrArg Fin.val h
  have h2 := parF_lt i v
  change (parF i v).val = 2 * m at h1
  omega

private lemma oneE_isOneTree (i : Fin m) (A : Finset (Sym2 (VV m))) (hA : oneE i ⊆ A) :
    IsOneTreeIn (hubV m) A (oneE i) := by
  refine ⟨hA, ?_, by rw [oneE_filter, hubE_card]⟩
  refine isTree_of_parent _ ⟨rootF i, (hub_ne_root i).symm⟩
    (fun x => ⟨parF i x.1, parF_ne_hub i x.1⟩) (fun x => rk m i x.1.val) ?_ ?_ ?_
  · intro x hx
    exact rk_par (m := m) (i := i.val) (v := x.1.val) i.2
      (fun h => hx (Subtype.ext (Fin.ext h)))
  · intro x hx
    have hx1 : x.1 ≠ rootF i := fun h => hx (Subtype.ext h)
    have hx2 : x.1 ≠ hubV m := x.2
    change (SimpleGraph.fromEdgeSet {e | e ∈ oneE i ∧ hubV m ∉ e}).Adj x.1 (parF i x.1)
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨⟨Finset.mem_union_left _ ((mem_subE i _).2 ⟨x.1, hx1, hx2, rfl⟩), ?_⟩,
      (parF_ne i x.1 hx1).symm⟩
    exact hub_not_mem_sub i _ ((mem_subE i _).2 ⟨x.1, hx1, hx2, rfl⟩)
  · intro u v h
    change (SimpleGraph.fromEdgeSet {e | e ∈ oneE i ∧ hubV m ∉ e}).Adj u.1 v.1 at h
    rw [SimpleGraph.fromEdgeSet_adj] at h
    obtain ⟨⟨h1, h2⟩, -⟩ := h
    rcases Finset.mem_union.1 h1 with h3 | h3
    · obtain ⟨w, hw, -, hwe⟩ := (mem_subE i _).1 h3
      rw [Sym2.eq_iff] at hwe
      rcases hwe with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · left
        refine ⟨?_, Subtype.ext ?_⟩
        · intro h
          exact hw (hu.trans (congrArg Subtype.val h))
        · change parF i u.1 = v.1
          rw [← hu]
          exact hv
      · right
        refine ⟨?_, Subtype.ext ?_⟩
        · intro h
          exact hw (hu.trans (congrArg Subtype.val h))
        · change parF i v.1 = u.1
          rw [← hu]
          exact hv
    · obtain ⟨a, ha⟩ : ∃ a : VV m, s(u.1, v.1) = s(a, hubV m) := by
        rcases (mem_hubE i _).1 h3 with h | h
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      exact (h2 (by rw [ha]; exact Sym2.mem_mk_right _ _)).elim

private lemma oneE_succ (m : ℕ) :
    IsSuccessiveShortest (IsOneTreeIn (hubV m)) (fun _ => (1 : ℝ)) (oneE : Fin m → _) := by
  intro i
  refine ⟨oneE_isOneTree i _ (sub_complete (z := 2 * m) oneE oneE_nondiag ownS_oneE i), ?_⟩
  intro T' hT'
  have h1 := oneTree_card_ge _ _ _ hT'
  have h2 := oneE_card i
  have key : (oneE i).card ≤ T'.card := by omega
  simp only [weight, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast key

/-- The vertices outside the clique part: the independent set `Y`. -/
private def Yset (m : ℕ) : Finset (VV m) := Finset.univ.filter (fun u => 2 * m ≤ u.val)

private lemma mem_Yset (u : VV m) : u ∈ Yset m ↔ 2 * m ≤ u.val := by
  simp [Yset]

private lemma card_Yset (m : ℕ) : (Yset m).card = 2 * m + 2 := by
  have h : Yset m = (Finset.univ : Finset (Fin (2 * m + 2))).image
      (fun j => (⟨2 * m + j.val, by have := j.isLt; omega⟩ : VV m)) := by
    ext u
    rw [mem_Yset, Finset.mem_image]
    constructor
    · intro hu
      refine ⟨⟨u.val - 2 * m, by have := u.isLt; omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change 2 * m + (u.val - 2 * m) = u.val
      omega
    · rintro ⟨j, -, rfl⟩
      change 2 * m ≤ 2 * m + j.val
      omega
  rw [h, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a b hab
  have h' := congrArg Fin.val hab
  change 2 * m + a.val = 2 * m + b.val at h'
  exact Fin.ext (by omega)

private lemma not_ham_union (T : Fin m → Finset (Sym2 (VV m)))
    (hT : ∀ i e, e ∈ T i → ∃ a b : VV m, e = s(a, b) ∧ (a.val < 2 * m ∨ b.val < 2 * m)) :
    ¬ HasHamiltonianPath (unionGraph T) ∧ ¬ HasHamiltonianCycle (unionGraph T) := by
  have hI : ∀ u v, (unionGraph T).Adj u v →
      u ∉ Yset m ∨ v ∉ Yset m := by
    intro u v h
    rw [unionGraph, SimpleGraph.fromEdgeSet_adj] at h
    obtain ⟨h1, -⟩ := h
    rw [Finset.mem_coe, Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    obtain ⟨a, b, hab, hlt⟩ := hT i _ hi
    rw [Sym2.eq_iff] at hab
    rw [mem_Yset, mem_Yset]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  exact ⟨not_hamPath _ _ hI (by rw [card_Yset]; omega),
    not_hamCycle _ _ hI (by rw [card_Yset]; omega)⟩

private lemma treeE_hT (i : Fin m) (e : Sym2 (VV m)) (he : e ∈ treeE i) :
    ∃ a b : VV m, e = s(a, b) ∧ (a.val < 2 * m ∨ b.val < 2 * m) := by
  obtain ⟨v, -, rfl⟩ := (mem_treeE i e).1 he
  exact ⟨v, parF i v, rfl, Or.inr (parF_lt i v)⟩

private lemma oneE_hT (i : Fin m) (e : Sym2 (VV m)) (he : e ∈ oneE i) :
    ∃ a b : VV m, e = s(a, b) ∧ (a.val < 2 * m ∨ b.val < 2 * m) := by
  have := i.2
  rcases Finset.mem_union.1 he with h | h
  · obtain ⟨v, -, -, rfl⟩ := (mem_subE i e).1 h
    exact ⟨v, parF i v, rfl, Or.inr (parF_lt i v)⟩
  · rcases (mem_hubE i e).1 h with rfl | rfl
    · exact ⟨_, _, rfl, Or.inl (by change 2 * (i : ℕ) < 2 * m; omega)⟩
    · exact ⟨_, _, rfl, Or.inl (by change 2 * (i : ℕ) + 1 < 2 * m; omega)⟩

end Ost

/--
For every `k` there are `n = 4k + 2` vertices, unit weights on the edges of `K_n` and `k`
successive shortest spanning trees whose union has no Hamiltonian path. So no `k` works for every
weighted complete graph: the first question has a negative answer.

DeVos's comment on the problem page reaches this conclusion for all four questions with a
different example, quoted below. The Lean proof uses another witness, described in the section on
the proof above: its trees are Hamiltonian paths of `K_{2k}` plus stars onto the other vertices,
and those other vertices (there are `2k + 2` of them) form an independent set of the union.

Source: Open Problem Garden, What is the smallest number
of disjoint spanning trees made a graph Hamiltonian (node 567; B. Goldengorin),
http://www.openproblemgarden.org/op/what_is_the_smallest_number_of_disjoint_spanning_trees_made_a_graph_hamiltonian;
resolution: M. DeVos, comment 'Is this statement correct?' (September 10th, 2007) on the Open
Problem Garden page of problem 567, no k works for any of the four questions: in K_{6k}, weight 1 on
the edges between {1, ..., 2k} and {2k+1, ..., 6k} (a K_{2k,4k}, which has k edge-disjoint spanning
trees by Nash-Williams' theorem) and weight 2 on the other edges; the procedure may choose all k
trees inside the K_{2k,4k}, whose union has no Hamiltonian path,
http://www.openproblemgarden.org/op/what_is_the_smallest_number_of_disjoint_spanning_trees_made_a_graph_hamiltonian.
-/
theorem spanningTreesGiveHamiltonianPath_refuted :
    ¬ spanningTreesGiveHamiltonianPath := by
  rintro ⟨k, h⟩
  exact (Ost.not_ham_union (Ost.treeE : Fin k → _) Ost.treeE_hT).1
    (h (4 * k + 2) (fun _ => 1) (fun _ => one_pos) _ (Ost.treeE_succ k))

/--
For every `k` there are `n = 4k + 2` vertices, unit weights on the edges of `K_n` and `k`
successive shortest spanning trees whose union has no Hamiltonian path at all, shortest or not. So
no `k` works for every weighted complete graph: the second question has a negative answer.

DeVos's comment on the problem page reaches this conclusion for all four questions with a
different example, quoted below. The Lean proof uses another witness, described in the section on
the proof above: its trees are Hamiltonian paths of `K_{2k}` plus stars onto the other vertices,
and those other vertices (there are `2k + 2` of them) form an independent set of the union.

Source: Open Problem Garden, What is
the smallest number of disjoint spanning trees made a graph Hamiltonian (node 567; B. Goldengorin),
http://www.openproblemgarden.org/op/what_is_the_smallest_number_of_disjoint_spanning_trees_made_a_graph_hamiltonian;
resolution: M. DeVos, comment 'Is this statement correct?' (September 10th, 2007) on the Open
Problem Garden page of problem 567, no k works for any of the four questions: in K_{6k}, weight 1 on
the edges between {1, ..., 2k} and {2k+1, ..., 6k} (a K_{2k,4k}, which has k edge-disjoint spanning
trees by Nash-Williams' theorem) and weight 2 on the other edges; the procedure may choose all k
trees inside the K_{2k,4k}, whose union has no Hamiltonian path,
http://www.openproblemgarden.org/op/what_is_the_smallest_number_of_disjoint_spanning_trees_made_a_graph_hamiltonian.
-/
theorem spanningTreesGiveShortestHamiltonianPath_refuted :
    ¬ spanningTreesGiveShortestHamiltonianPath := by
  rintro ⟨k, h⟩
  obtain ⟨a, b, p, hp, -⟩ := h (4 * k + 2) (fun _ => 1) (fun _ => one_pos) _ (Ost.treeE_succ k)
  exact (Ost.not_ham_union (Ost.treeE : Fin k → _) Ost.treeE_hT).1 ⟨a, b, p, hp⟩

/--
For every `k` there are `n = 4k + 2` vertices, a special vertex `v₀`, unit weights on the edges of
`K_n` and `k` successive shortest 1-trees with special vertex `v₀` whose union has no Hamiltonian
cycle. So no `k` works for every weighted complete graph: the third question has a negative
answer.

DeVos's comment on the problem page reaches this conclusion for all four questions with a
different example, quoted below. The Lean proof uses another witness, described in the section on
the proof above: its trees are Hamiltonian paths of `K_{2k}` plus stars onto the other vertices,
and those other vertices (there are `2k + 2` of them) form an independent set of the union.

Source: Open Problem Garden, What is the smallest
number of disjoint spanning trees made a graph Hamiltonian (node 567; B. Goldengorin),
http://www.openproblemgarden.org/op/what_is_the_smallest_number_of_disjoint_spanning_trees_made_a_graph_hamiltonian;
resolution: M. DeVos, comment 'Is this statement correct?' (September 10th, 2007) on the Open
Problem Garden page of problem 567, no k works for any of the four questions: in K_{6k}, weight 1 on
the edges between {1, ..., 2k} and {2k+1, ..., 6k} (a K_{2k,4k}, which has k edge-disjoint spanning
trees by Nash-Williams' theorem) and weight 2 on the other edges; the procedure may choose all k
trees inside the K_{2k,4k}, whose union has no Hamiltonian path,
http://www.openproblemgarden.org/op/what_is_the_smallest_number_of_disjoint_spanning_trees_made_a_graph_hamiltonian.
-/
theorem oneTreesGiveHamiltonianCycle_refuted :
    ¬ oneTreesGiveHamiltonianCycle := by
  rintro ⟨k, h⟩
  exact (Ost.not_ham_union (Ost.oneE : Fin k → _) Ost.oneE_hT).2
    (h (4 * k + 2) (Ost.hubV k) (fun _ => 1) (fun _ => one_pos) _ (Ost.oneE_succ k))

/--
For every `k` there are `n = 4k + 2` vertices, a special vertex `v₀`, unit weights on the edges of
`K_n` and `k` successive shortest 1-trees with special vertex `v₀` whose union has no Hamiltonian
cycle at all, shortest or not. So no `k` works for every weighted complete graph: the fourth
question has a negative answer.

DeVos's comment on the problem page reaches this conclusion for all four questions with a
different example, quoted below. The Lean proof uses another witness, described in the section on
the proof above: its trees are Hamiltonian paths of `K_{2k}` plus stars onto the other vertices,
and those other vertices (there are `2k + 2` of them) form an independent set of the union.

Source: Open Problem Garden,
What is the smallest number of disjoint spanning trees made a graph Hamiltonian (node 567; B.
Goldengorin),
http://www.openproblemgarden.org/op/what_is_the_smallest_number_of_disjoint_spanning_trees_made_a_graph_hamiltonian;
resolution: M. DeVos, comment 'Is this statement correct?' (September 10th, 2007) on the Open
Problem Garden page of problem 567, no k works for any of the four questions: in K_{6k}, weight 1 on
the edges between {1, ..., 2k} and {2k+1, ..., 6k} (a K_{2k,4k}, which has k edge-disjoint spanning
trees by Nash-Williams' theorem) and weight 2 on the other edges; the procedure may choose all k
trees inside the K_{2k,4k}, whose union has no Hamiltonian path,
http://www.openproblemgarden.org/op/what_is_the_smallest_number_of_disjoint_spanning_trees_made_a_graph_hamiltonian.
-/
theorem oneTreesGiveShortestHamiltonianCycle_refuted :
    ¬ oneTreesGiveShortestHamiltonianCycle := by
  rintro ⟨k, h⟩
  obtain ⟨a, p, hp, -⟩ :=
    h (4 * k + 2) (Ost.hubV k) (fun _ => 1) (fun _ => one_pos) _ (Ost.oneE_succ k)
  exact (Ost.not_ham_union (Ost.oneE : Fin k → _) Ost.oneE_hT).2 ⟨a, p, hp⟩

end MathlibExt.GraphTheory.DisjointSpanningTreesHamiltonianOpenGardenProblem567Wanted
