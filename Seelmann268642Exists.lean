import Mathlib

/-!
Existence of a sequence satisfying Seelmann's recurrence (OEIS A268642).
Scratch check for the statement in FormalConjectures/OEIS/268642.lean.
-/

namespace SeelmannExists

/-- The next term after the list `l`: `1` for the empty list, otherwise the recurrence. -/
def nxt (l : List ℕ) : ℕ :=
  match l.getLast? with
  | none => 1
  | some x => if (x + 1) / 2 ∈ l then 3 * x else (x + 1) / 2

/-- The first `n` terms. -/
def T : ℕ → List ℕ
  | 0 => []
  | n + 1 => T n ++ [nxt (T n)]

/-- The sequence indexed from `1`; `a 0` is junk. -/
def a (n : ℕ) : ℕ := ((T n).getLast?).getD 0

/-- Seelmann's recurrence, as in the formal statement. -/
def IsSeelmann (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧
    ∀ n ≥ 1, a (n + 1) =
      if (a n + 1) / 2 ∈ Finset.image a (Finset.Icc 1 n) then 3 * a n else (a n + 1) / 2

#eval (List.range 18).map (fun j => a (j + 1))

theorem a_succ (n : ℕ) : a (n + 1) = nxt (T n) := by
  simp [a, T]

theorem T_eq (n : ℕ) : T n = (List.range n).map (fun j => a (j + 1)) := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [T, List.range_succ, List.map_append, ← ih, ← a_succ]
    simp

theorem last_T (m : ℕ) : (T (m + 1)).getLast? = some (a (m + 1)) := by
  rw [a_succ m]
  simp [T]

theorem mem_T_iff (m : ℕ) (x : ℕ) :
    x ∈ T (m + 1) ↔ x ∈ Finset.image a (Finset.Icc 1 (m + 1)) := by
  rw [T_eq, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [List.mem_range] at hj
    exact ⟨j + 1, by simp only [Finset.mem_Icc]; omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    simp only [Finset.mem_Icc] at hi
    refine ⟨i - 1, by simp only [List.mem_range]; omega, ?_⟩
    show a (i - 1 + 1) = a i
    congr 1
    omega

theorem rec_step (m : ℕ) :
    a (m + 1 + 1) = if (a (m + 1) + 1) / 2 ∈ Finset.image a (Finset.Icc 1 (m + 1))
      then 3 * a (m + 1) else (a (m + 1) + 1) / 2 := by
  rw [a_succ (m + 1)]
  simp only [nxt, last_T m]
  simp only [mem_T_iff m]

theorem exists_seelmann : ∃ b : ℕ → ℕ, IsSeelmann b := by
  refine ⟨a, ?_, ?_⟩
  · simp [a, T, nxt]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact rec_step m

end SeelmannExists
