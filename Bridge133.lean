import Mathlib

open SimpleGraph

namespace Bridge133

def HasDiameterTwo' {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y

lemma hd2_comap {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) :
    HasDiameterTwo' (G.comap e) ↔ HasDiameterTwo' G := by
  constructor
  · intro h x y hxy
    have h' := h (e.symm x) (e.symm y) (fun h0 => hxy (by simpa using congrArg e h0))
    rcases h' with h1 | ⟨z, h1, h2⟩
    · left; simpa [comap_adj] using h1
    · right; exact ⟨e z, by simpa [comap_adj] using h1, by simpa [comap_adj] using h2⟩
  · intro h x y hxy
    have h' := h (e x) (e y) (fun h0 => hxy (e.injective h0))
    rcases h' with h1 | ⟨z, h1, h2⟩
    · left; simpa [comap_adj] using h1
    · right; exact ⟨e.symm z, by simpa [comap_adj] using h1, by simpa [comap_adj] using h2⟩

lemma cf_comap {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) (k : ℕ) :
    (G.comap e).CliqueFree k ↔ G.CliqueFree k := by
  constructor
  · intro h t ht
    apply h (t.map e.symm.toEmbedding)
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      have hne : a' ≠ b' := fun h0 => hab (by simp [h0])
      have := ht.1 ha' hb' hne
      simpa [comap_adj] using this
    · simp [ht.2]
  · intro h t ht
    apply h (t.map e.toEmbedding)
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      have hne : a' ≠ b' := fun h0 => hab (by simp [h0])
      have := ht.1 ha' hb' hne
      simpa [comap_adj] using this
    · simp [ht.2]

/-- Transfer from `Type` with `card = n` to `Fin n`: both properties are invariant under
isomorphism, so a graph on `Fin n` has both exactly when `G` does. -/
theorem transfer_card {V : Type} [Fintype V] (n : ℕ) (h : Fintype.card V = n)
    (G : SimpleGraph V) :
    ∃ H : SimpleGraph (Fin n),
      (H.CliqueFree 3 ↔ G.CliqueFree 3) ∧ (HasDiameterTwo' H ↔ HasDiameterTwo' G) := by
  subst h
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFinOfCardEq rfl
  refine ⟨G.comap e.symm, cf_comap e.symm G 3, hd2_comap e.symm G⟩

/-- For triangle-free graphs on at least 3 vertices, plby's property is exactly `diam = 2`. -/
theorem diam_two_iff {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (ht : G.CliqueFree 3) :
    HasDiameterTwo' G ↔ G.diam = 2 := by
  have h0 : (0 : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  constructor
  · intro h
    have hconn : G.Connected := by
      haveI : Nonempty (Fin n) := ⟨0⟩
      refine ⟨fun u v => ?_⟩
      by_cases huv : u = v
      · subst huv; rfl
      · rcases h u v huv with h1 | ⟨z, h1, h2⟩
        · exact h1.reachable
        · exact h1.reachable.trans h2.reachable
    obtain ⟨a, b, hab, hnab⟩ : ∃ a b : Fin n, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra hc
      push_neg at hc
      let p : Fin n := ⟨0, by omega⟩
      let q : Fin n := ⟨1, by omega⟩
      let r : Fin n := ⟨2, by omega⟩
      have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
      have hpr : p ≠ r := by simp [p, r, Fin.ext_iff]
      have hqr : q ≠ r := by simp [q, r, Fin.ext_iff]
      apply ht {p, q, r}
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact absurd rfl hxy | exact hc _ _ hxy
      · rw [Finset.card_eq_three]; exact ⟨p, q, r, hpq, hpr, hqr, rfl⟩
    have hd : ∀ u v, G.dist u v ≤ 2 := by
      intro u v
      sorry
    have hpos : 2 ≤ G.dist a b := by
      sorry
    sorry
  · intro h x y hxy
    sorry

end Bridge133
