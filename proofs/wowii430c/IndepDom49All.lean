import Mathlib
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination

/-!
Lower bound for the 49-vertex witness (work/wowii430c/proof/lower-bound-25.md).

Structure used (checked by script on ce49.edges):
* `M` (7 vertices) is a clique,
* `O` (42 vertices) is independent,
* each `m ∈ M` has exactly 18 neighbours in `O`.

Conclusion: every independent dominating set has at least 25 vertices.
Only the hypotheses above are used; no search over subsets.
-/

open Finset

namespace IndepDom49

variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `D` is an independent dominating set of `G`. -/
def IsIndepDom (D : Finset V) : Prop :=
  (∀ a ∈ D, ∀ b ∈ D, a ≠ b → ¬ G.Adj a b) ∧
  (∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w)

theorem lower_bound (M O : Finset V)
    (hcover : ∀ v, v ∈ M ∨ v ∈ O)
    (hdisj : ∀ v, v ∈ M → v ∉ O)
    (hMclique : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → G.Adj a b)
    (hOindep : ∀ a ∈ O, ∀ b ∈ O, ¬ G.Adj a b)
    (hOcard : O.card = 42)
    (hcount : ∀ m ∈ M, (O.filter (G.Adj m)).card = 18)
    {D : Finset V} (hD : IsIndepDom G D) :
    25 ≤ D.card := by
  obtain ⟨hind, hdom⟩ := hD
  have nbrM : ∀ v ∈ O, ∀ w, G.Adj v w → w ∈ M := by
    intro v hv w hvw
    rcases hcover w with h | h
    · exact h
    · exact absurd hvw (hOindep v hv w h)
  by_cases hm : ∃ m ∈ D, m ∈ M
  · obtain ⟨m, hmD, hmM⟩ := hm
    have uniq : ∀ w ∈ D, w ∈ M → w = m := by
      intro w hwD hwM
      by_contra hne
      exact hind w hwD m hmD hne (hMclique w hwM m hmM hne)
    set S := O.filter (fun v => ¬ G.Adj m v) with hS
    have hScard : S.card = 24 := by
      have h : (O.filter (G.Adj m)).card + (O.filter (fun v => ¬ G.Adj m v)).card = O.card :=
        Finset.card_filter_add_card_filter_not (s := O) (G.Adj m)
      rw [hcount m hmM, hOcard] at h
      rw [hS]
      omega
    have hSD : S ⊆ D := by
      intro v hv
      rw [hS, Finset.mem_filter] at hv
      obtain ⟨hvO, hvn⟩ := hv
      rcases hdom v with h | ⟨w, hwD, hvw⟩
      · exact h
      · have hwM : w ∈ M := nbrM v hvO w hvw
        have hwm : w = m := uniq w hwD hwM
        subst hwm
        exact absurd hvw.symm hvn
    have hmS : m ∉ S := by
      intro h
      rw [hS, Finset.mem_filter] at h
      exact hdisj m hmM h.1
    have hsub : insert m S ⊆ D := Finset.insert_subset hmD hSD
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hmS, hScard] at this
    omega
  · push_neg at hm
    have hOD : O ⊆ D := by
      intro v hv
      rcases hdom v with h | ⟨w, hwD, hvw⟩
      · exact h
      · exact absurd (nbrM v hv w hvw) (hm w hwD)
    have := Finset.card_le_card hOD
    omega


/-- Bridge to Mathlib's `IsIndepSet` / `IsDominating` on the coerced finset (the statement of
`indepDominating_card_ge_25` in the FC file). -/
theorem fc_bridge (M O : Finset V)
    (hcover : ∀ v, v ∈ M ∨ v ∈ O)
    (hdisj : ∀ v, v ∈ M → v ∉ O)
    (hMclique : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → G.Adj a b)
    (hOindep : ∀ a ∈ O, ∀ b ∈ O, ¬ G.Adj a b)
    (hOcard : O.card = 42)
    (hcount : ∀ m ∈ M, (O.filter (G.Adj m)).card = 18)
    (D : Finset V) (hind : G.IsIndepSet (D : Set V)) (hdom : G.IsDominating (D : Set V)) :
    25 ≤ D.card :=
  lower_bound G M O hcover hdisj hMclique hOindep hOcard hcount
    ⟨fun a ha b hb hab => hind ha hb hab, fun v => hdom v⟩

end IndepDom49

/-!
Concrete instance: the 49-vertex witness for WOWII 430c (work/wowii430c/bin/ce49.edges).
Vertices 0..6 (M) form a clique; vertices 7..48 (O) are independent.
Uses `IndepDom49.lean` for the lower bound i(G) >= 25.
-/

open Finset

namespace IndepDom49Instance

/-- The 147 edges of the witness. -/
def edgeList : List (Nat × Nat) := [
  (0, 1),
  (0, 2),
  (0, 3),
  (0, 4),
  (0, 5),
  (0, 6),
  (0, 7),
  (0, 8),
  (0, 9),
  (0, 10),
  (0, 11),
  (0, 12),
  (0, 31),
  (0, 32),
  (0, 33),
  (0, 34),
  (0, 35),
  (0, 36),
  (0, 43),
  (0, 44),
  (0, 45),
  (0, 46),
  (0, 47),
  (0, 48),
  (1, 2),
  (1, 3),
  (1, 4),
  (1, 5),
  (1, 6),
  (1, 7),
  (1, 8),
  (1, 9),
  (1, 10),
  (1, 11),
  (1, 12),
  (1, 13),
  (1, 14),
  (1, 15),
  (1, 16),
  (1, 17),
  (1, 18),
  (1, 37),
  (1, 38),
  (1, 39),
  (1, 40),
  (1, 41),
  (1, 42),
  (2, 3),
  (2, 4),
  (2, 5),
  (2, 6),
  (2, 13),
  (2, 14),
  (2, 15),
  (2, 16),
  (2, 17),
  (2, 18),
  (2, 19),
  (2, 20),
  (2, 21),
  (2, 22),
  (2, 23),
  (2, 24),
  (2, 43),
  (2, 44),
  (2, 45),
  (2, 46),
  (2, 47),
  (2, 48),
  (3, 4),
  (3, 5),
  (3, 6),
  (3, 7),
  (3, 8),
  (3, 9),
  (3, 10),
  (3, 11),
  (3, 12),
  (3, 19),
  (3, 20),
  (3, 21),
  (3, 22),
  (3, 23),
  (3, 24),
  (3, 25),
  (3, 26),
  (3, 27),
  (3, 28),
  (3, 29),
  (3, 30),
  (4, 5),
  (4, 6),
  (4, 13),
  (4, 14),
  (4, 15),
  (4, 16),
  (4, 17),
  (4, 18),
  (4, 25),
  (4, 26),
  (4, 27),
  (4, 28),
  (4, 29),
  (4, 30),
  (4, 31),
  (4, 32),
  (4, 33),
  (4, 34),
  (4, 35),
  (4, 36),
  (5, 6),
  (5, 19),
  (5, 20),
  (5, 21),
  (5, 22),
  (5, 23),
  (5, 24),
  (5, 31),
  (5, 32),
  (5, 33),
  (5, 34),
  (5, 35),
  (5, 36),
  (5, 37),
  (5, 38),
  (5, 39),
  (5, 40),
  (5, 41),
  (5, 42),
  (6, 25),
  (6, 26),
  (6, 27),
  (6, 28),
  (6, 29),
  (6, 30),
  (6, 37),
  (6, 38),
  (6, 39),
  (6, 40),
  (6, 41),
  (6, 42),
  (6, 43),
  (6, 44),
  (6, 45),
  (6, 46),
  (6, 47),
  (6, 48)]

/-- Adjacency relation on the vertices, given by the edge list (symmetrised by `fromRel`). -/
def G : SimpleGraph (Fin 49) :=
  SimpleGraph.fromRel (fun a b => edgeList.contains (a.val, b.val) = true)

instance : DecidableRel G.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ (edgeList.contains (a.val, b.val) = true ∨
    edgeList.contains (b.val, a.val) = true)) (by simp [G, SimpleGraph.fromRel_adj])

/-- The clique part M = (0, Ellipsis, 6). -/
def M : Finset (Fin 49) := univ.filter (fun v => v.val < 7)

/-- The independent part O = (7, Ellipsis, 48). -/
def O : Finset (Fin 49) := univ.filter (fun v => 7 ≤ v.val)

theorem hcover : ∀ v : Fin 49, v ∈ M ∨ v ∈ O := by
  intro v
  simp only [M, O, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem hdisj : ∀ v : Fin 49, v ∈ M → v ∉ O := by
  intro v h1 h2
  simp only [M, O, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  omega

theorem hMclique : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → G.Adj a b := by
  decide +kernel

theorem hOindep : ∀ a ∈ O, ∀ b ∈ O, ¬ G.Adj a b := by
  decide +kernel

theorem hOcard : O.card = 42 := by
  decide

theorem hcount : ∀ m ∈ M, (O.filter (G.Adj m)).card = 18 := by
  decide +kernel

/-- Every independent dominating set of the 49-vertex witness has at least 25 vertices. -/
theorem indep_dom_ge_25 {D : Finset (Fin 49)} (hD : IndepDom49.IsIndepDom G D) :
    25 ≤ D.card :=
  IndepDom49.lower_bound G M O hcover hdisj hMclique hOindep hOcard hcount hD

end IndepDom49Instance
