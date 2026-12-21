/-
Copyright 2026 Skyler Niedzielski.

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

public import POVM10C4

/-!
# Solution: Pure-State Informationally Complete 10-Outcome POVM and 11-Vector Phase Retrieval in `ℂ⁴`

Proves both statements in `Palomar.Challenge` by delegating to the verified constructions in
`POVM10C4.GeneralPOVM10C4` and `POVM10C4.VinzantPhaseRetrievalC4`.
-/

set_option autoImplicit false

@[expose] public section

namespace POVM10C4Challenge

open POVM10C4.VinzantPhaseRetrievalC4
open POVM10C4.GeneralPOVM10C4

theorem exists_strict_pure_state_IC_povm_10_C4 :
    ∃ E : Fin 10 → Mat4,
      IsStrictPOVM E ∧
      IsPOVMPhaseRetrievable E ∧
      IsPureStateIC E ∧
      (∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ Q : Mat4, IsHerm4 Q → sumMinorSq Q = 0 →
          c₀ * froNorm Q ≤ measNorm (povmMeas E Q)) ∧
      (∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ F : Fin 10 → Mat4, (∀ r, IsHerm4 (F r)) →
          (∀ r : Fin 10, froNorm (fun j k => F r j k - E r j k) < r₀) →
          (∀ r : Fin 10, IsPosDef4 (F r)) ∧ IsPOVMPhaseRetrievable F) := by
  have h := general_povm_10_C4_capstone
  exact ⟨povm10, h.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    ⟨cPOVM10, cPOVM10_pos, h.2.2.2.1⟩,
    ⟨rPOVM10, rPOVM10_pos, h.2.2.2.2.2.2⟩⟩

theorem exists_phase_retrievable_11_vectors_C4 :
    ∃ Φ : Fin 11 → C4,
      IsPhaseRetrievable Φ ∧
      (∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ Q : Mat4, IsHerm4 Q → sumMinorSq Q = 0 →
          c₀ * froNorm Q ≤ measNorm (matMeas Φ Q)) ∧
      (∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ Ψ : Fin 11 → C4,
          (∀ r : Fin 11, vecNorm (fun j => Ψ r j - Φ r j) < r₀) →
          IsPhaseRetrievable Ψ) := by
  have h := vinzant_phase_retrieval_C4_capstone
  exact ⟨vinzantVec, h.2.2.2.1,
    ⟨cVinzant, cVinzant_pos, h.2.2.1⟩,
    ⟨rVinzant, rVinzant_pos, h.2.2.2.2⟩⟩

end POVM10C4Challenge
