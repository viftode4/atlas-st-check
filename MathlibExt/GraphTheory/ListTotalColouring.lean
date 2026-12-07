/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Sym.Sym2
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
public import MathlibExt.Combinatorics.SimpleGraph.ListColoring

/-!
# The List Total Colouring Conjecture is false

The *total graph* `T(G)` of a multigraph `G` has the vertices and the edges of `G` as its vertices.
Two vertices of `G` are adjacent in `T(G)` when an edge joins them, two edges when they share an
endpoint, and a vertex and an edge when they are incident. A total colouring of `G` is a proper
colouring of `T(G)`, so the total chromatic number `χ''(G)` is `χ(T(G))`, and the list total
chromatic number `χ''_ℓ(G)` is the choice number of `T(G)`.

The List Total Colouring Conjecture (Borodin, Kostochka and Woodall; Juvan, Mohar and Škrekovski;
Hilton and Johnson, late 1990s; Open Problem Garden, "List Total Coloring Conjecture") says that
`χ''_ℓ(G) = χ''(G)` for every multigraph. J. A. Noel, "The List Total Colouring Conjecture is
False" (arXiv:2609.38417, September 2026), gives a simple cubic graph on `20` vertices with
`χ'' = 4` and `χ''_ℓ = 5`: four disjoint copies of `K₂,₃`, with one edge between the three-vertex
sides of every two copies.

This file states the conjecture (`ListTotalColouringConjecture`) and proves it false
(`listTotalColouringConjecture_refuted`), by a total colouring of Noel's graph with four colours
(`Noel.colorable_four`) and by a list assignment of four colours to every vertex and edge, from the
palette `{0, …, 4}`, that admits no total colouring (`Noel.not_isListColorable_four`).

## Proof of the list assignment

Every vertex and edge of block `i` is given the list `{0, …, 4} ∖ {i}`, and every cross edge a list
omitting one other colour (`Noel.omitC`). In a block, the two private vertices must receive the
same colour, because the three internal edges at each private vertex use up three of the four
colours of the lists; the remaining colour constraints are then checked on the six cross edges at
once. Both steps are finite statements about `Fin 5` and are closed by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ListTotalColouring


section TotalGraph

variable {V E : Type*}

/-- **Total graph of an edge-indexed multigraph.** Its vertices are the vertices and the edge
identities of the multigraph. Two vertices are adjacent when some edge joins them, two edges are
adjacent when they are distinct and share an endpoint (so parallel edges are adjacent), and a
vertex is adjacent to an edge when it is incident with it. -/
def totalGraph (M : SimpleGraph.EdgeIndexedMultigraph V E) : SimpleGraph (V ⊕ E) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => u ≠ v ∧ ∃ e, M.ends e = s(u, v)
    | .inl v, .inr e => M.Inc v e
    | .inr e, .inl v => M.Inc v e
    | .inr e, .inr f => e ≠ f ∧ ∃ v, M.Inc v e ∧ M.Inc v f
  symm := ⟨by
    rintro (u | e) (v | f) h
    · exact ⟨Ne.symm h.1, h.2.imp fun e he => he.trans Sym2.eq_swap⟩
    · exact h
    · exact h
    · exact ⟨Ne.symm h.1, h.2.imp fun v hv => ⟨hv.2, hv.1⟩⟩⟩
  loopless := ⟨by
    rintro (u | e) h
    · exact h.1 rfl
    · exact h.1 rfl⟩

/-- Adjacency in the total graph is decidable when the multigraph is finite with decidable
equality. -/
instance totalGraphDecidableAdj [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (M : SimpleGraph.EdgeIndexedMultigraph V E) : DecidableRel (totalGraph M).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (u ≠ v ∧ ∃ e, M.ends e = s(u, v)))
  | .inl v, .inr e => inferInstanceAs (Decidable (v ∈ M.ends e))
  | .inr e, .inl v => inferInstanceAs (Decidable (v ∈ M.ends e))
  | .inr e, .inr f =>
    inferInstanceAs (Decidable (e ≠ f ∧ ∃ v, v ∈ M.ends e ∧ v ∈ M.ends f))

end TotalGraph

/-- **List Total Colouring Conjecture** (Borodin, Kostochka and Woodall; Juvan, Mohar and
Škrekovski; Hilton and Johnson): for the total graph `T(G)` of every finite multigraph `G`, the
choice number of `T(G)` equals its chromatic number. -/
def ListTotalColouringConjecture : Prop :=
  ∀ (V E : Type) [Finite V] [Finite E] (M : SimpleGraph.EdgeIndexedMultigraph V E),
    ∃ k : ℕ, (totalGraph M).IsChoiceNumber k ∧ (totalGraph M).chromaticNumber = k

namespace Noel

/-- Vertices: `(i, p)` is position `p` of block `i`, where positions `0, 1` are the two private
vertices `aᵢ, bᵢ` of the `K₂,₃` and positions `2, 3, 4` its three terminals. -/
abbrev V := Fin 4 × Fin 5

/-- Edges: `(i, s, k)` joins the private vertex `s` of block `i` to its terminal `k`; the six
remaining edges join the terminals of different blocks. -/
abbrev E := (Fin 4 × Fin 2 × Fin 3) ⊕ Fin 6

/-- The endpoints of the six cross edges, in the order `01, 02, 03, 12, 13, 23`. -/
def crossEnds : Fin 6 → Sym2 V :=
  ![s((0, 2), (1, 2)), s((0, 3), (2, 2)), s((0, 4), (3, 2)), s((1, 3), (2, 3)), s((1, 4), (3, 3)),
    s((2, 4), (3, 4))]

/-- The endpoints of an edge of Noel's graph. -/
def ends : E → Sym2 V
  | .inl (i, s, k) => s((i, Fin.castLE (by decide) s), (i, k.succ.succ))
  | .inr c => crossEnds c

/-- **Noel's cubic graph** on `20` vertices: four disjoint copies of `K₂,₃`, one edge between the
terminals of every two copies. -/
def M : SimpleGraph.EdgeIndexedMultigraph V E :=
  ⟨ends, by decide +kernel⟩

/-- The total graph of Noel's graph. -/
abbrev T : SimpleGraph (V ⊕ E) := totalGraph M

/-- The private vertex `aᵢ`. -/
private abbrev A (i : Fin 4) : V ⊕ E := .inl (i, 0)
/-- The private vertex `bᵢ`. -/
private abbrev B (i : Fin 4) : V ⊕ E := .inl (i, 1)
/-- The terminal `k` of block `i`. -/
private abbrev Tm (i : Fin 4) (k : Fin 3) : V ⊕ E := .inl (i, k.succ.succ)
/-- The edge from `aᵢ` to terminal `k`. -/
private abbrev eA (i : Fin 4) (k : Fin 3) : V ⊕ E := .inr (.inl (i, 0, k))
/-- The edge from `bᵢ` to terminal `k`. -/
private abbrev eB (i : Fin 4) (k : Fin 3) : V ⊕ E := .inr (.inl (i, 1, k))
/-- The cross edge `c`. -/
private abbrev cr (c : Fin 6) : V ⊕ E := .inr (.inr c)

/-- The cross edge at terminal `k` of block `i`. -/
private def cx : Fin 4 → Fin 3 → Fin 6 := ![![0, 1, 2], ![0, 3, 4], ![1, 3, 5], ![2, 4, 5]]

/-! ### The proper `4`-colouring -/

/-- Colours of the vertices: private vertices get `3`, terminals the table of the paper. -/
private def vcol : Fin 4 → Fin 5 → Fin 4 :=
  ![![3, 3, 1, 2, 0],
    ![3, 3, 0, 2, 1],
    ![3, 3, 0, 1, 2],
    ![3, 3, 1, 2, 0]]

/-- Colours of the edges between a private vertex and a terminal. -/
private def ecol : Fin 4 → Fin 2 → Fin 3 → Fin 4 :=
  ![![![2, 0, 1], ![0, 1, 2]],
    ![![1, 0, 2], ![2, 1, 0]],
    ![![1, 2, 0], ![2, 0, 1]],
    ![![2, 0, 1], ![0, 1, 2]]]

/-- The total colouring with four colours. -/
private def col4 : V ⊕ E → Fin 4
  | .inl (i, p) => vcol i p
  | .inr (.inl (i, s, k)) => ecol i s k
  | .inr (.inr _) => 3

theorem colorable_four : T.Colorable 4 :=
  ⟨SimpleGraph.Coloring.mk col4 (by
    have h : ∀ x y : V ⊕ E, T.Adj x y → col4 x ≠ col4 y := by decide +kernel
    exact fun {x y} hxy => h x y hxy)⟩

/-! ### The list assignment -/

/-- The colour omitted from the list of an element: block `i` omits `i`, and the cross edges omit
the colours of the list assignment of the paper. -/
private def omitC : V ⊕ E → Fin 5
  | .inl (i, _) => i.castSucc
  | .inr (.inl (i, _, _)) => i.castSucc
  | .inr (.inr c) => (![2, 4, 1, 3, 4, 0] : Fin 6 → Fin 5) c

/-- The list assignment: every list has the four colours other than the omitted one. -/
private def lists (x : V ⊕ E) : Finset (Fin 5) := Finset.univ.erase (omitC x)

private theorem card_lists (x : V ⊕ E) : (lists x).card = 4 := by
  simp [lists]

/-! ### Adjacencies in the total graph -/

private theorem AT : ∀ (i : Fin 4) (k : Fin 3), T.Adj (A i) (Tm i k) := by decide +kernel
private theorem BT : ∀ (i : Fin 4) (k : Fin 3), T.Adj (B i) (Tm i k) := by decide +kernel
private theorem AeA : ∀ (i : Fin 4) (k : Fin 3), T.Adj (A i) (eA i k) := by decide +kernel
private theorem BeB : ∀ (i : Fin 4) (k : Fin 3), T.Adj (B i) (eB i k) := by decide +kernel
private theorem TeA : ∀ (i : Fin 4) (k : Fin 3), T.Adj (Tm i k) (eA i k) := by decide +kernel
private theorem TeB : ∀ (i : Fin 4) (k : Fin 3), T.Adj (Tm i k) (eB i k) := by decide +kernel
private theorem eAeA :
    ∀ (i : Fin 4) (k l : Fin 3), k ≠ l → T.Adj (eA i k) (eA i l) := by decide +kernel
private theorem eBeB :
    ∀ (i : Fin 4) (k l : Fin 3), k ≠ l → T.Adj (eB i k) (eB i l) := by decide +kernel
private theorem eAeB : ∀ (i : Fin 4) (k : Fin 3), T.Adj (eA i k) (eB i k) := by decide +kernel
private theorem TX : ∀ (i : Fin 4) (k : Fin 3), T.Adj (Tm i k) (cr (cx i k)) := by decide +kernel
private theorem eAX : ∀ (i : Fin 4) (k : Fin 3), T.Adj (eA i k) (cr (cx i k)) := by decide +kernel
private theorem eBX : ∀ (i : Fin 4) (k : Fin 3), T.Adj (eB i k) (cr (cx i k)) := by decide +kernel

/-! ### Finite colour arguments -/

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
-- The decidability instance of the statement has one nested binder per colour variable.
/-- In a block, a proper colouring from the lists `{0, …, 4} ∖ {i}` gives the two private vertices
the same colour. -/
private theorem sameColour : ∀ i ca cb : Fin 5, ca ≠ i → cb ≠ i → ca ≠ cb → ∀
    v0 : Fin 5, v0 ≠ i → v0 ≠ ca → v0 ≠ cb → ∀ v1 : Fin 5, v1 ≠ i → v1 ≠ ca →
    v1 ≠ cb → ∀ v2 : Fin 5, v2 ≠ i → v2 ≠ ca → v2 ≠ cb → ∀ a0 : Fin 5, a0 ≠ i
    → a0 ≠ ca → a0 ≠ v0 → ∀ a1 : Fin 5, a1 ≠ i → a1 ≠ ca → a1 ≠ v1 → a1 ≠ a0 →
    ∀ a2 : Fin 5, a2 ≠ i → a2 ≠ ca → a2 ≠ v2 → a2 ≠ a0 → a2 ≠ a1 → ∀ b0 : Fin
    5, b0 ≠ i → b0 ≠ cb → b0 ≠ v0 → b0 ≠ a0 → ∀ b1 : Fin 5, b1 ≠ i → b1 ≠ cb →
    b1 ≠ v1 → b1 ≠ a1 → b1 ≠ b0 → ∀ b2 : Fin 5, b2 ≠ i → b2 ≠ cb → b2 ≠ v2 →
    b2 ≠ a2 → b2 ≠ b0 → b2 ≠ b1 → False := by decide +kernel

/-- In a block whose private vertices have the colour `ca`, every cross edge has colour `i` or
`ca`: the three colours at its terminal fill the three colours other than `i` and `ca`. -/
private theorem crossColour : ∀ i ca v a b x : Fin 5, ca ≠ i → v ≠ i → v ≠ ca → a ≠ i → a ≠ ca →
    a ≠ v → b ≠ i → b ≠ ca → b ≠ v → b ≠ a → x ≠ v → x ≠ a → x ≠ b → x = i ∨ x = ca := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
-- The decidability instance of the statement has one nested binder per colour variable.
/-- The six cross edges cannot all be coloured: no choice of the private colours `s₀, …, s₃`
leaves a colour for every cross edge. -/
private theorem glue : ∀ s0 s1 s2 s3 : Fin 5, s0 ≠ 0 → s1 ≠ 1 → s2 ≠ 2 → s3 ≠ 3 →
    ∀ x01 : Fin 5, (x01 = 0 ∨ x01 = s0) → (x01 = 1 ∨ x01 = s1) → x01 ≠ 2 →
    ∀ x02 : Fin 5, (x02 = 0 ∨ x02 = s0) → (x02 = 2 ∨ x02 = s2) → x02 ≠ 4 →
    ∀ x03 : Fin 5, (x03 = 0 ∨ x03 = s0) → (x03 = 3 ∨ x03 = s3) → x03 ≠ 1 →
    ∀ x12 : Fin 5, (x12 = 1 ∨ x12 = s1) → (x12 = 2 ∨ x12 = s2) → x12 ≠ 3 →
    ∀ x13 : Fin 5, (x13 = 1 ∨ x13 = s1) → (x13 = 3 ∨ x13 = s3) → x13 ≠ 4 →
    ∀ x23 : Fin 5, (x23 = 2 ∨ x23 = s2) → (x23 = 3 ∨ x23 = s3) → x23 ≠ 0 → False := by
  decide +kernel

/-- **Noel's list assignment has no total colouring**: `T(G)` is not `4`-list-colourable. -/
theorem not_isListColorable_four : ¬ T.IsListColorable 4 := by
  intro h
  obtain ⟨col, hcol⟩ := h (Fin 5) lists (fun x => (card_lists x).ge)
  have lst : ∀ x, col x ≠ omitC x := fun x hx => by
    have := hcol x
    simp [lists, hx] at this
  have hs : ∀ i : Fin 4, col (A i) = col (B i) := by
    intro i
    by_contra hne
    exact sameColour i.castSucc (col (A i)) (col (B i)) (lst (A i)) (lst (B i)) hne (col (Tm i 0))
      (lst (Tm i 0)) (col.valid (AT i 0)).symm (col.valid (BT i 0)).symm (col (Tm i 1)) (lst (Tm i
      1)) (col.valid (AT i 1)).symm (col.valid (BT i 1)).symm (col (Tm i 2)) (lst (Tm i 2))
      (col.valid (AT i 2)).symm (col.valid (BT i 2)).symm (col (eA i 0)) (lst (eA i 0)) (col.valid
      (AeA i 0)).symm (col.valid (TeA i 0)).symm (col (eA i 1)) (lst (eA i 1)) (col.valid (AeA i
      1)).symm (col.valid (TeA i 1)).symm (col.valid (eAeA i 1 0 (by decide))) (col (eA i 2)) (lst
      (eA i 2)) (col.valid (AeA i 2)).symm (col.valid (TeA i 2)).symm (col.valid (eAeA i 2 0 (by
      decide))) (col.valid (eAeA i 2 1 (by decide))) (col (eB i 0)) (lst (eB i 0)) (col.valid (BeB i
      0)).symm (col.valid (TeB i 0)).symm (col.valid (eAeB i 0)).symm (col (eB i 1)) (lst (eB i 1))
      (col.valid (BeB i 1)).symm (col.valid (TeB i 1)).symm (col.valid (eAeB i 1)).symm (col.valid
      (eBeB i 1 0 (by decide))) (col (eB i 2)) (lst (eB i 2)) (col.valid (BeB i 2)).symm (col.valid
      (TeB i 2)).symm (col.valid (eAeB i 2)).symm (col.valid (eBeB i 2 0 (by decide))) (col.valid
      (eBeB i 2 1 (by decide)))
  have cross : ∀ (i : Fin 4) (k : Fin 3), col (cr (cx i k)) = i.castSucc ∨
      col (cr (cx i k)) = col (A i) := by
    intro i k
    exact crossColour i.castSucc (col (A i)) (col (Tm i k)) (col (eA i k)) (col (eB i k)) (col (cr
      (cx i k))) (lst (A i)) (lst (Tm i k)) (col.valid (AT i k)).symm (lst (eA i k)) (col.valid (AeA
      i k)).symm (col.valid (TeA i k)).symm (lst (eB i k)) (by rw [hs i]; exact (col.valid (BeB i
      k)).symm) (col.valid (TeB i k)).symm (col.valid (eAeB i k)).symm (col.valid (TX i k)).symm
      (col.valid (eAX i k)).symm (col.valid (eBX i k)).symm
  have g01 : (col (cr 0) = 0 ∨ col (cr 0) = col (A 0)) ∧
      (col (cr 0) = 1 ∨ col (cr 0) = col (A 1)) :=
    ⟨cross 0 0, cross 1 0⟩
  have g02 : (col (cr 1) = 0 ∨ col (cr 1) = col (A 0)) ∧
      (col (cr 1) = 2 ∨ col (cr 1) = col (A 2)) :=
    ⟨cross 0 1, cross 2 0⟩
  have g03 : (col (cr 2) = 0 ∨ col (cr 2) = col (A 0)) ∧
      (col (cr 2) = 3 ∨ col (cr 2) = col (A 3)) :=
    ⟨cross 0 2, cross 3 0⟩
  have g12 : (col (cr 3) = 1 ∨ col (cr 3) = col (A 1)) ∧
      (col (cr 3) = 2 ∨ col (cr 3) = col (A 2)) :=
    ⟨cross 1 1, cross 2 1⟩
  have g13 : (col (cr 4) = 1 ∨ col (cr 4) = col (A 1)) ∧
      (col (cr 4) = 3 ∨ col (cr 4) = col (A 3)) :=
    ⟨cross 1 2, cross 3 1⟩
  have g23 : (col (cr 5) = 2 ∨ col (cr 5) = col (A 2)) ∧
      (col (cr 5) = 3 ∨ col (cr 5) = col (A 3)) :=
    ⟨cross 2 2, cross 3 2⟩
  exact glue (col (A 0)) (col (A 1)) (col (A 2)) (col (A 3)) (lst (A 0)) (lst (A 1)) (lst (A 2))
    (lst (A 3)) (col (cr 0)) g01.1 g01.2 (lst (cr 0)) (col (cr 1)) g02.1 g02.2 (lst (cr 1))
    (col (cr 2)) g03.1 g03.2 (lst (cr 2)) (col (cr 3)) g12.1 g12.2 (lst (cr 3)) (col (cr 4))
    g13.1 g13.2 (lst (cr 4)) (col (cr 5)) g23.1 g23.2 (lst (cr 5))

end Noel

/-- **The List Total Colouring Conjecture is false.** Noel's cubic graph on `20` vertices has total
chromatic number `4` (it has a total colouring with four colours), but its total graph is not
`4`-list-colourable, so its list total chromatic number is at least `5`. -/
theorem listTotalColouringConjecture_refuted : ¬ ListTotalColouringConjecture := by
  intro h
  obtain ⟨k, hk, hχ⟩ := h Noel.V Noel.E Noel.M
  have hle : Noel.T.chromaticNumber ≤ 4 := Noel.colorable_four.chromaticNumber_le
  rw [hχ] at hle
  exact Noel.not_isListColorable_four (hk.1.mono (by exact_mod_cast hle))

end MathlibExt.GraphTheory.ListTotalColouring
