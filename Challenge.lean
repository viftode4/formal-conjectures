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

public import Definitions

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture66

open SimpleGraph Finset

/-- Graffiti.pc Conjecture 66 as printed (ceiling, first reading of the even mode) is false. -/
theorem conjecture66 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenMode Gᶜ d →
      2 * ⌈ratio G d⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  sorry

/-- The ceiling version with the second reading of the even mode is false. -/
theorem conjecture66_global :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenModeGlobal Gᶜ d →
      2 * ⌈ratio G d⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  sorry

/-- The floor version with the first reading of the even mode is false. -/
theorem conjecture66_floor :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenMode Gᶜ d →
      2 * ⌊ratio G d⌋ ≤ (G.largestInducedForestSize : ℤ) := by
  sorry

/-- The floor version with the second reading of the even mode is false. All four readings
fail simultaneously at the 37-vertex graph above. -/
theorem conjecture66_floor_global :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenModeGlobal Gᶜ d →
      2 * ⌊ratio G d⌋ ≤ (G.largestInducedForestSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture66
