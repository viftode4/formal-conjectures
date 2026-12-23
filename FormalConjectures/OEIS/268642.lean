/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Seelmann's sequence is a permutation of the positive integers

Seelmann's sequence (OEIS A268642) starts with $a(1) = 1$ and, for $n \ge 1$,
$a(n+1) = \lceil a(n)/2 \rceil$ if $\lceil a(n)/2 \rceil \notin \{a(1), \dots, a(n)\}$,
and $a(n+1) = 3 a(n)$ otherwise.

The conjecture is that every positive integer appears in the sequence exactly once.

*References:*
- [A268642](https://oeis.org/A268642)
-/

@[expose] public section

namespace OeisA268642

/-- Any sequence `a : ℕ → ℕ` (indexed from `1`) satisfying Seelmann's recurrence. -/
def IsSeelmann (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧
    ∀ n ≥ 1, a (n + 1) =
      if (a n + 1) / 2 ∈ Finset.image a (Finset.Icc 1 n) then 3 * a n else (a n + 1) / 2

/-- Seelmann's sequence is a permutation of the positive integers: every positive integer
appears in it exactly once. -/
@[category research open, AMS 11]
theorem seelmann_permutation (a : ℕ → ℕ) (ha : IsSeelmann a) :
    Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OeisA268642

end
