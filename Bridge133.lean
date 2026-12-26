import Mathlib

/-!
Bridge stub for Erdős 133: connects plby's `HasDiameterTwo` (on `V : Type`) with
formal-conjectures' `G.diam = 2` (on `Fin n`). Statements only; proofs are `sorry`
until they compile.
-/

open SimpleGraph

namespace Bridge133

/-- plby's definition, copied verbatim from Erdos133.lean. -/
def HasDiameterTwo' {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y

/-- Transfer from `Type` with `card = n` to `Fin n`: the two properties are invariant under
isomorphism, so some graph on `Fin n` has both properties exactly when `G` does. -/
theorem transfer_card {V : Type} [Fintype V] (n : ℕ) (h : Fintype.card V = n)
    (G : SimpleGraph V) :
    ∃ H : SimpleGraph (Fin n),
      (H.CliqueFree 3 ↔ G.CliqueFree 3) ∧ (HasDiameterTwo' H ↔ HasDiameterTwo' G) := by
  sorry

/-- For triangle-free graphs on at least 3 vertices, plby's property is exactly `diam = 2`. -/
theorem diam_two_iff {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (ht : G.CliqueFree 3) :
    HasDiameterTwo' G ↔ G.diam = 2 := by
  sorry

end Bridge133
