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
  sorry

end Bridge133
