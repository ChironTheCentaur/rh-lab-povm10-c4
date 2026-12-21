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

public import Mathlib

/-!
# Challenge: Pure-State Informationally Complete 10-Outcome POVM and 11-Vector Phase Retrieval in `ℂ⁴`

Self-contained Mathlib-only definitions and challenge statements for:
1. `POVM10C4Challenge.exists_strict_pure_state_IC_povm_10_C4`: existence of a strictly
   positive-definite 10-outcome POVM on `ℂ⁴` that is generalized phase-retrievable, pure-state
   informationally complete, satisfies a uniform quantitative lower bound relative to zero on all
   Hermitian matrices of rank ≤ 2 (vanishing `3 × 3` minors) — yielding pairwise Frobenius
   stability on rank-one outer products — and remains strictly positive-definite and
   phase-retrievable on an open Frobenius perturbation ball.
2. `POVM10C4Challenge.exists_phase_retrievable_11_vectors_C4`: Vinzant's theorem (SampTA 2015),
   existence of an 11-vector phase-retrievable frame in `ℂ⁴` with a uniform quantitative lower
   bound relative to zero on all Hermitian matrices of rank ≤ 2 (yielding pairwise Frobenius
   stability on rank-one outer products) and an open perturbation ball of phase-retrievable
   11-vector frames.
-/

set_option autoImplicit false

@[expose] public section

namespace POVM10C4.VinzantPhaseRetrievalC4

/-- Complex vector space `ℂ⁴`. -/
abbrev C4 := Fin 4 → ℂ

/-- Complex `4 × 4` matrix type. -/
abbrev Mat4 := Fin 4 → Fin 4 → ℂ

/-- Standard Hermitian inner product `⟨u, v⟩ = ∑ conj(u j) * v j` on `ℂ⁴`. -/
def hinner (u v : C4) : ℂ := ∑ j : Fin 4, star (u j) * v j

/-- Squared Euclidean norm on `ℂ⁴`. -/
noncomputable def vecNormSq (u : C4) : ℝ := ∑ j : Fin 4, ‖u j‖ ^ 2

/-- Euclidean norm on `ℂ⁴`. -/
noncomputable def vecNorm (u : C4) : ℝ := Real.sqrt (vecNormSq u)

/-- Phaseless squared-magnitude measurement map `x ↦ (|⟨Φ r, x⟩|²)`. -/
noncomputable def phaseMeas {m : ℕ} (Φ : Fin m → C4) (x : C4) : Fin m → ℝ :=
  fun r => ‖hinner (Φ r) x‖ ^ 2

/-- A frame `Φ` is phase-retrievable on `ℂ⁴` if equal phaseless measurements imply
equality up to a unit-modulus global phase. -/
def IsPhaseRetrievable {m : ℕ} (Φ : Fin m → C4) : Prop :=
  ∀ x y : C4, phaseMeas Φ x = phaseMeas Φ y → ∃ θ : ℂ, ‖θ‖ = 1 ∧ y = fun j => θ * x j

/-- Hermitian predicate `Q j k = conj (Q k j)`. -/
def IsHerm4 (Q : Mat4) : Prop := ∀ j k : Fin 4, Q j k = star (Q k j)

/-- Rank-one Hermitian outer product `x x*`. -/
def outer4 (x : C4) : Mat4 := fun j k => x j * star (x k)

/-- Linear Hermitian measurement form `Q ↦ Re(v* Q v)`. -/
def quadForm (v : C4) (Q : Mat4) : ℝ :=
  (∑ j : Fin 4, ∑ k : Fin 4, star (v j) * Q j k * v k).re

/-- Measurement vector `Φ(Q) = (Re((Φ r)* Q (Φ r)))` on `4 × 4` matrices. -/
def matMeas {m : ℕ} (Φ : Fin m → C4) (Q : Mat4) : Fin m → ℝ :=
  fun r => quadForm (Φ r) Q

/-- Squared Frobenius norm `∑_{j,k} ‖Q j k‖²`. -/
noncomputable def froNormSq (Q : Mat4) : ℝ := ∑ j : Fin 4, ∑ k : Fin 4, ‖Q j k‖ ^ 2

/-- Frobenius norm `√(∑_{j,k} ‖Q j k‖²)`. -/
noncomputable def froNorm (Q : Mat4) : ℝ := Real.sqrt (froNormSq Q)

/-- Squared `ℓ²` norm on `ℝ^m`. -/
def measNormSq {m : ℕ} (z : Fin m → ℝ) : ℝ := ∑ r : Fin m, z r ^ 2

/-- `ℓ²` norm on `ℝ^m`. -/
noncomputable def measNorm {m : ℕ} (z : Fin m → ℝ) : ℝ := Real.sqrt (measNormSq z)

/-- Determinant of a `3 × 3` submatrix of `Q` with rows `(r₀, r₁, r₂)` and cols `(c₀, c₁, c₂)`. -/
def det3 (Q : Mat4) (r0 r1 r2 c0 c1 c2 : Fin 4) : ℂ :=
  Q r0 c0 * (Q r1 c1 * Q r2 c2 - Q r1 c2 * Q r2 c1) -
  Q r0 c1 * (Q r1 c0 * Q r2 c2 - Q r1 c2 * Q r2 c0) +
  Q r0 c2 * (Q r1 c0 * Q r2 c1 - Q r1 c1 * Q r2 c0)

/-- The `3`-element index triple obtained by omitting `i : Fin 4`. -/
def omitIdx : Fin 4 → Fin 4 × Fin 4 × Fin 4
  | 0 => (1, 2, 3)
  | 1 => (0, 2, 3)
  | 2 => (0, 1, 3)
  | 3 => (0, 1, 2)

/-- The `(r, c)`-th `3 × 3` minor of `Q`. -/
def minor3 (Q : Mat4) (r c : Fin 4) : ℂ :=
  let rt := omitIdx r
  let ct := omitIdx c
  det3 Q rt.1 rt.2.1 rt.2.2 ct.1 ct.2.1 ct.2.2

/-- Sum of squared norms of all 16 `3 × 3` minors of `Q`. -/
noncomputable def sumMinorSq (Q : Mat4) : ℝ := ∑ r : Fin 4, ∑ c : Fin 4, ‖minor3 Q r c‖ ^ 2

end POVM10C4.VinzantPhaseRetrievalC4

namespace POVM10C4.GeneralPOVM10C4

open POVM10C4.VinzantPhaseRetrievalC4

/-- The `4 × 4` complex identity matrix. -/
def idMat4 : Mat4 := fun j k => if j = k then 1 else 0

/-- Real Hilbert–Schmidt / Frobenius inner product
`∑_{j,k} (Re A_{jk} Re B_{jk} + Im A_{jk} Im B_{jk})`. -/
def trInner (A B : Mat4) : ℝ :=
  ∑ j : Fin 4, ∑ k : Fin 4, ((A j k).re * (B j k).re + (A j k).im * (B j k).im)

/-- Strict positive definiteness of a `4 × 4` Hermitian matrix. -/
def IsPosDef4 (E : Mat4) : Prop :=
  IsHerm4 E ∧ ∀ v : C4, (∃ i : Fin 4, v i ≠ 0) → 0 < quadForm v E

/-- A strictly positive-definite `m`-outcome POVM on `ℂ⁴`. -/
def IsStrictPOVM {m : ℕ} (E : Fin m → Mat4) : Prop :=
  (∀ r : Fin m, IsPosDef4 (E r)) ∧ (∀ j k : Fin 4, ∑ r : Fin m, E r j k = idMat4 j k)

/-- Outcome probability / quadratic measurement vector `x ↦ (Re ⟨x, Eᵣ x⟩)` for a POVM `E`. -/
def povmProb {m : ℕ} (E : Fin m → Mat4) (x : C4) : Fin m → ℝ :=
  fun r => quadForm x (E r)

/-- Linear Hilbert–Schmidt measurement map `Q ↦ (trInner (Eᵣ) Q)` on `4 × 4` matrices. -/
def povmMeas {m : ℕ} (E : Fin m → Mat4) (Q : Mat4) : Fin m → ℝ :=
  fun r => trInner (E r) Q

/-- Generalized phase retrievability on all of `ℂ⁴` for a family of Hermitian effects `E`. -/
def IsPOVMPhaseRetrievable {m : ℕ} (E : Fin m → Mat4) : Prop :=
  ∀ x y : C4, povmProb E x = povmProb E y → ∃ θ : ℂ, ‖θ‖ = 1 ∧ y = fun j => θ * x j

/-- Pure-state informational completeness on `ℂ⁴` for a family of Hermitian effects `E`. -/
def IsPureStateIC {m : ℕ} (E : Fin m → Mat4) : Prop :=
  ∀ x y : C4, vecNormSq x = 1 → vecNormSq y = 1 →
    povmProb E x = povmProb E y → outer4 x = outer4 y

end POVM10C4.GeneralPOVM10C4

namespace POVM10C4Challenge

open POVM10C4.VinzantPhaseRetrievalC4
open POVM10C4.GeneralPOVM10C4

/-- **Ten Outcomes Suffice in `ℂ⁴`:** there exists a strictly positive-definite 10-outcome POVM
`E` on `ℂ⁴` that is generalized phase-retrievable, pure-state informationally complete, satisfies
a uniform lower bound relative to zero `c₀ * ‖Q‖_F ≤ ‖Φ_E(Q)‖₂` for all Hermitian matrices `Q`
with vanishing `3 × 3` minors (rank ≤ 2) — yielding pairwise stability
`c₀ * ‖x x* - y y*‖_F ≤ ‖Φ_E(x x*) - Φ_E(y y*)‖₂` on rank-one outer products in Frobenius distance
— and preserves strict positive definiteness and phase retrievability on an open Frobenius
perturbation ball of positive radius `r₀`.

This compared challenge statement quantifies existentially over `E`, `c₀ > 0`, and `r₀ > 0`,
leaving their numerical values unspecified in the type; the project's named construction
`POVM10C4.GeneralPOVM10C4.povm10` and explicit verified constants `cPOVM10 = 1 / 36,000,000` and
`rPOVM10 = 1 / 288,000,000` are proved in `POVM10C4.GeneralPOVM10C4.general_povm_10_C4_capstone`. -/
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
  sorry

/-- **Vinzant's Theorem (SampTA 2015):** there exists an 11-vector frame `Φ` in `ℂ⁴` that is
phase-retrievable, satisfies a uniform lower bound relative to zero
`c₀ * ‖Q‖_F ≤ ‖matMeas Φ Q‖₂` on all Hermitian matrices `Q` of rank ≤ 2 (yielding pairwise
stability `c₀ * ‖x x* - y y*‖_F ≤ ‖phaseMeas Φ x - phaseMeas Φ y‖₂` on rank-one outer products in
Frobenius distance), and remains phase-retrievable on an open perturbation ball of positive
radius `r₀`.

This compared challenge statement quantifies existentially over `Φ`, `c₀ > 0`, and `r₀ > 0`,
leaving their numerical values unspecified in the type; the named construction
`POVM10C4.VinzantPhaseRetrievalC4.vinzantVec` and explicit verified constants `cVinzant` and
`rVinzant = cVinzant / 240` are proved in
`POVM10C4.VinzantPhaseRetrievalC4.vinzant_phase_retrieval_C4_capstone`. -/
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
  sorry

end POVM10C4Challenge
