/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vinzant's 11-vector phase-retrievable frame in `ℂ⁴` (AH23)

Formalizes Cynthia Vinzant's 2015 counterexample (arXiv:1502.04656) to the Bandeira–Cahill–
Mixon–Nelson conjecture (`4d - 4 = 12` for `d = 4`): an explicit frame of `11 = 4 · 4 - 5`
vectors in `ℂ⁴` defining injective phaseless measurements, together with:

1. Elementary `3 × 3` minor vanishing for `x x* - y y*` and rank-one phase equivalence.
2. Exact integer `5`-dimensional kernel parametrization of `L_Φ` and exact `7 × 7` pivot inverse
   `C₇ * A₇ = 13359224 · I₇` giving `‖Q_err‖_F ≤ 270 · ‖Φ(Q)‖₂`.
3. Kernel-checked exact integer degree-6 Sum-of-Squares certificate (`NO native_decide`,
   `NO maxHeartbeats`):
   `1000 * ∑ |m_jk(Q(t))|² - 10⁹ * (∑ tᵢ²)³ = m₃(t)ᵀ (L Lᵀ + E) m₃(t)`
   with lower-triangular `L` and symmetric diagonally dominant `E`.
4. Explicit quantitative lower bound `∑ |m_jk(Q(t))|² ≥ (1 / 2·10¹¹) · ‖Q(t)‖_F⁶`,
   injectivity `vinzant_11_vectors_phase_retrievable_C4`, explicit stability constant
   `cVinzant = 1 / 270000000000 > 0`, and explicit open perturbation ball
   `rVinzant = 1 / 64800000000000 > 0` on which phase retrievability and stability persist.
-/

set_option autoImplicit false

@[expose] public section

namespace POVM10C4.VinzantPhaseRetrievalC4

/-! ## Section 1: Basic definitions, Hermitian matrices, and 3×3 minors -/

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

/-- Difference `x x* - y y*` of two rank-one Hermitian outer products. -/
def outerDiff (x y : C4) : Mat4 := fun j k => outer4 x j k - outer4 y j k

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

theorem isHerm4_outerDiff (x y : C4) : IsHerm4 (outerDiff x y) := by
  intro j k; simp [outerDiff, outer4, mul_comm]

theorem quadForm_outer4 (v x : C4) : quadForm v (outer4 x) = ‖hinner v x‖ ^ 2 := by
  unfold quadForm outer4 hinner
  have h : (∑ j : Fin 4, ∑ k : Fin 4, star (v j) * (x j * star (x k)) * v k) =
      (∑ j : Fin 4, star (v j) * x j) * star (∑ k : Fin 4, star (v k) * x k) := by
    simp only [star_sum, star_mul, star_star, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem matMeas_outerDiff {m : ℕ} (Φ : Fin m → C4) (x y : C4) :
    matMeas Φ (outerDiff x y) = fun r => phaseMeas Φ x r - phaseMeas Φ y r := by
  ext r
  have : quadForm (Φ r) (outerDiff x y) =
      quadForm (Φ r) (outer4 x) - quadForm (Φ r) (outer4 y) := by
    unfold quadForm outerDiff
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Complex.sub_re]
  rw [matMeas, this, quadForm_outer4, quadForm_outer4]; rfl

theorem det3_outerDiff_eq_zero (x y : C4) (r0 r1 r2 c0 c1 c2 : Fin 4) :
    det3 (outerDiff x y) r0 r1 r2 c0 c1 c2 = 0 := by
  unfold det3 outerDiff outer4; ring

theorem sumMinorSq_outerDiff_eq_zero (x y : C4) : sumMinorSq (outerDiff x y) = 0 := by
  unfold sumMinorSq minor3
  simp [det3_outerDiff_eq_zero]

theorem outer4_eq_iff_phase (x y : C4) :
    outer4 x = outer4 y ↔ ∃ θ : ℂ, ‖θ‖ = 1 ∧ y = fun j => θ * x j := by
  constructor
  · intro h
    by_cases hx : ∀ i : Fin 4, x i = 0
    · refine ⟨1, by simp, funext fun j => ?_⟩
      have hjj := congrFun (congrFun h j) j
      simp only [outer4, hx j, zero_mul] at hjj
      have hnorm : ‖y j‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re hjj
        rw [Complex.zero_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq] at hre
        exact hre.symm
      have hyj : y j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
      simp [hyj, hx j]
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      refine ⟨y i / x i, ?_, funext fun j => ?_⟩
      · have hii := congrFun (congrFun h i) i
        have hre := congrArg Complex.re hii
        simp only [outer4, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq] at hre
        have hn : ‖y i‖ = ‖x i‖ := by nlinarith [norm_nonneg (y i), norm_nonneg (x i)]
        rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr hi)]
      · have hji := congrFun (congrFun h j) i
        simp only [outer4] at hji
        have hsc : star (x i) ≠ 0 := star_ne_zero.mpr hi
        have hsq : x i * star (x i) = y i * star (y i) := congrFun (congrFun h i) i
        have hyi : star (y i) ≠ 0 := by
          intro hz; exact mul_ne_zero hi hsc (by rw [hsq, hz, mul_zero])
        have hstep : y j * x i * star (y i) = y i * x j * star (y i) := by
          calc y j * x i * star (y i)
              = (y j * star (y i)) * x i := by ring
            _ = (x j * star (x i)) * x i := by rw [← hji]
            _ = x j * (x i * star (x i)) := by ring
            _ = x j * (y i * star (y i)) := by rw [hsq]
            _ = y i * x j * star (y i) := by ring
        have hcancel : y j * x i = y i * x j := mul_right_cancel₀ hyi hstep
        rw [div_mul_eq_mul_div, eq_div_iff hi, hcancel]
  · rintro ⟨θ, hθ, rfl⟩
    ext j k
    simp only [outer4, star_mul]
    have h1 : θ * star θ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ]; norm_num
    linear_combination -(x j * star (x k)) * h1

theorem minor3_herm_conj (Q : Mat4) (hQ : IsHerm4 Q) (r c : Fin 4) :
    minor3 Q c r = star (minor3 Q r c) := by
  unfold minor3 det3
  have hst : ∀ j k : Fin 4, star (Q j k) = Q k j := fun j k => (hQ k j).symm
  simp only [star_add, star_sub, star_mul, hst]
  ring

theorem norm_minor3_herm_eq (Q : Mat4) (hQ : IsHerm4 Q) (r c : Fin 4) :
    ‖minor3 Q c r‖ = ‖minor3 Q r c‖ := by
  rw [minor3_herm_conj Q hQ r c, norm_star]

theorem sumMinorSq_herm_eq (Q : Mat4) (hQ : IsHerm4 Q) :
    sumMinorSq Q =
      ‖minor3 Q 0 0‖ ^ 2 + ‖minor3 Q 1 1‖ ^ 2 + ‖minor3 Q 2 2‖ ^ 2 + ‖minor3 Q 3 3‖ ^ 2 +
      2 * (‖minor3 Q 0 1‖ ^ 2 + ‖minor3 Q 0 2‖ ^ 2 + ‖minor3 Q 0 3‖ ^ 2 +
           ‖minor3 Q 1 2‖ ^ 2 + ‖minor3 Q 1 3‖ ^ 2 + ‖minor3 Q 2 3‖ ^ 2) := by
  unfold sumMinorSq
  simp only [Fin.sum_univ_four]
  rw [norm_minor3_herm_eq Q hQ 0 1, norm_minor3_herm_eq Q hQ 0 2, norm_minor3_herm_eq Q hQ 0 3,
      norm_minor3_herm_eq Q hQ 1 2, norm_minor3_herm_eq Q hQ 1 3, norm_minor3_herm_eq Q hQ 2 3]
  ring

/-! ## Section 2: Elementary perturbation and minor-Lipschitz inequalities -/

private theorem fin_sum_12 {α : Type*} [AddCommMonoid α] (f : Fin 12 → α) :
    ∑ i : Fin 12, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 +
      f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

private theorem fin_sum_11 {α : Type*} [AddCommMonoid α] (f : Fin 11 → α) :
    ∑ i : Fin 11, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 +
      f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

theorem norm_entry_le_froNorm (Q : Mat4) (j k : Fin 4) : ‖Q j k‖ ≤ froNorm Q := by
  have hsq : ‖Q j k‖ ^ 2 ≤ froNormSq Q := by
    unfold froNormSq
    calc ‖Q j k‖ ^ 2
        ≤ ∑ c : Fin 4, ‖Q j c‖ ^ 2 :=
          Finset.single_le_sum (f := fun c => ‖Q j c‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      _ ≤ ∑ r : Fin 4, ∑ c : Fin 4, ‖Q r c‖ ^ 2 :=
          Finset.single_le_sum (f := fun r => ∑ c : Fin 4, ‖Q r c‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact Real.le_sqrt_of_sq_le hsq

theorem froNorm_nonneg (Q : Mat4) : 0 ≤ froNorm Q := Real.sqrt_nonneg _

theorem froNorm_sq (Q : Mat4) : froNorm Q ^ 2 = froNormSq Q :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem vecNorm_nonneg (u : C4) : 0 ≤ vecNorm u := Real.sqrt_nonneg _

theorem vecNorm_sq (u : C4) : vecNorm u ^ 2 = vecNormSq u :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem measNorm_sq {m : ℕ} (z : Fin m → ℝ) : measNorm z ^ 2 = measNormSq z :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem norm_triple_sub_le (a1 a2 a3 b1 b2 b3 : ℂ) (M D : ℝ)
    (ha1 : ‖a1‖ ≤ M) (ha2 : ‖a2‖ ≤ M) (ha3 : ‖a3‖ ≤ M)
    (hb1 : ‖b1‖ ≤ M) (hb2 : ‖b2‖ ≤ M)
    (hd1 : ‖a1 - b1‖ ≤ D) (hd2 : ‖a2 - b2‖ ≤ D) (hd3 : ‖a3 - b3‖ ≤ D) :
    ‖a1 * a2 * a3 - b1 * b2 * b3‖ ≤ 3 * M ^ 2 * D := by
  have hM : 0 ≤ M := (norm_nonneg a1).trans ha1
  have hD : 0 ≤ D := (norm_nonneg (a1 - b1)).trans hd1
  have hsp : a1 * a2 * a3 - b1 * b2 * b3 =
      (a1 - b1) * a2 * a3 + b1 * (a2 - b2) * a3 + b1 * b2 * (a3 - b3) := by ring
  rw [hsp]
  calc ‖(a1 - b1) * a2 * a3 + b1 * (a2 - b2) * a3 + b1 * b2 * (a3 - b3)‖
      ≤ ‖(a1 - b1) * a2 * a3‖ + ‖b1 * (a2 - b2) * a3‖ + ‖b1 * b2 * (a3 - b3)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = ‖a1 - b1‖ * ‖a2‖ * ‖a3‖ + ‖b1‖ * ‖a2 - b2‖ * ‖a3‖ + ‖b1‖ * ‖b2‖ * ‖a3 - b3‖ := by
        simp
    _ ≤ D * M * M + M * D * M + M * M * D := by
        have h1 : ‖a1 - b1‖ * ‖a2‖ * ‖a3‖ ≤ D * M * M :=
          mul_le_mul (mul_le_mul hd1 ha2 (norm_nonneg _) hD) ha3 (norm_nonneg _) (by positivity)
        have h2 : ‖b1‖ * ‖a2 - b2‖ * ‖a3‖ ≤ M * D * M :=
          mul_le_mul (mul_le_mul hb1 hd2 (norm_nonneg _) hM) ha3 (norm_nonneg _) (by positivity)
        have h3 : ‖b1‖ * ‖b2‖ * ‖a3 - b3‖ ≤ M * M * D :=
          mul_le_mul (mul_le_mul hb1 hb2 (norm_nonneg _) hM) hd3 (norm_nonneg _) (by positivity)
        linarith
    _ = 3 * M ^ 2 * D := by ring

theorem norm_det3_sub_le (A B : Mat4) (r0 r1 r2 c0 c1 c2 : Fin 4) (M D : ℝ)
    (hA : ∀ j k, ‖A j k‖ ≤ M) (hB : ∀ j k, ‖B j k‖ ≤ M) (hD : ∀ j k, ‖A j k - B j k‖ ≤ D) :
    ‖det3 A r0 r1 r2 c0 c1 c2 - det3 B r0 r1 r2 c0 c1 c2‖ ≤ 18 * M ^ 2 * D := by
  have ht := fun p1 q1 p2 q2 p3 q3 =>
    norm_triple_sub_le (A p1 q1) (A p2 q2) (A p3 q3) (B p1 q1) (B p2 q2) (B p3 q3) M D
      (hA _ _) (hA _ _) (hA _ _) (hB _ _) (hB _ _) (hD _ _) (hD _ _) (hD _ _)
  have hsp : det3 A r0 r1 r2 c0 c1 c2 - det3 B r0 r1 r2 c0 c1 c2 =
      ((A r0 c0 * A r1 c1 * A r2 c2 - B r0 c0 * B r1 c1 * B r2 c2) -
       (A r0 c0 * A r1 c2 * A r2 c1 - B r0 c0 * B r1 c2 * B r2 c1)) -
      ((A r0 c1 * A r1 c0 * A r2 c2 - B r0 c1 * B r1 c0 * B r2 c2) -
       (A r0 c1 * A r1 c2 * A r2 c0 - B r0 c1 * B r1 c2 * B r2 c0)) +
      ((A r0 c2 * A r1 c0 * A r2 c1 - B r0 c2 * B r1 c0 * B r2 c1) -
       (A r0 c2 * A r1 c1 * A r2 c0 - B r0 c2 * B r1 c1 * B r2 c0)) := by
    unfold det3; ring
  rw [hsp]
  have h1 := ht r0 c0 r1 c1 r2 c2
  have h2 := ht r0 c0 r1 c2 r2 c1
  have h3 := ht r0 c1 r1 c0 r2 c2
  have h4 := ht r0 c1 r1 c2 r2 c0
  have h5 := ht r0 c2 r1 c0 r2 c1
  have h6 := ht r0 c2 r1 c1 r2 c0
  calc ‖_‖
      ≤ ‖(A r0 c0 * A r1 c1 * A r2 c2 - B r0 c0 * B r1 c1 * B r2 c2) -
          (A r0 c0 * A r1 c2 * A r2 c1 - B r0 c0 * B r1 c2 * B r2 c1)‖ +
        ‖(A r0 c1 * A r1 c0 * A r2 c2 - B r0 c1 * B r1 c0 * B r2 c2) -
          (A r0 c1 * A r1 c2 * A r2 c0 - B r0 c1 * B r1 c2 * B r2 c0)‖ +
        ‖(A r0 c2 * A r1 c0 * A r2 c1 - B r0 c2 * B r1 c0 * B r2 c1) -
          (A r0 c2 * A r1 c1 * A r2 c0 - B r0 c2 * B r1 c1 * B r2 c0)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ (‖A r0 c0 * A r1 c1 * A r2 c2 - B r0 c0 * B r1 c1 * B r2 c2‖ +
         ‖A r0 c0 * A r1 c2 * A r2 c1 - B r0 c0 * B r1 c2 * B r2 c1‖) +
        (‖A r0 c1 * A r1 c0 * A r2 c2 - B r0 c1 * B r1 c0 * B r2 c2‖ +
         ‖A r0 c1 * A r1 c2 * A r2 c0 - B r0 c1 * B r1 c2 * B r2 c0‖) +
        (‖A r0 c2 * A r1 c0 * A r2 c1 - B r0 c2 * B r1 c0 * B r2 c1‖ +
         ‖A r0 c2 * A r1 c1 * A r2 c0 - B r0 c2 * B r1 c1 * B r2 c0‖) := by
        linarith [norm_sub_le (A r0 c0 * A r1 c1 * A r2 c2 - B r0 c0 * B r1 c1 * B r2 c2)
            (A r0 c0 * A r1 c2 * A r2 c1 - B r0 c0 * B r1 c2 * B r2 c1),
          norm_sub_le (A r0 c1 * A r1 c0 * A r2 c2 - B r0 c1 * B r1 c0 * B r2 c2)
            (A r0 c1 * A r1 c2 * A r2 c0 - B r0 c1 * B r1 c2 * B r2 c0),
          norm_sub_le (A r0 c2 * A r1 c0 * A r2 c1 - B r0 c2 * B r1 c0 * B r2 c1)
            (A r0 c2 * A r1 c1 * A r2 c0 - B r0 c2 * B r1 c1 * B r2 c0)]
    _ ≤ 18 * M ^ 2 * D := by linarith

theorem sumMinorSq_le_of_vanish (A B : Mat4) (hB : sumMinorSq B = 0)
    (hmax : ∀ j k, max ‖A j k‖ ‖B j k‖ ≤ (3 / 2 : ℝ) * froNorm B)
    (_hdiff : froNorm (fun j k => A j k - B j k) ≤ froNorm B / 2) :
    sumMinorSq A ≤ 26896 * froNorm B ^ 4 * froNorm (fun j k => A j k - B j k) ^ 2 := by
  have hBzero : ∀ r c : Fin 4, minor3 B r c = 0 := fun r c => by
    have h1 : ‖minor3 B r c‖ ^ 2 ≤ sumMinorSq B := by
      unfold sumMinorSq
      calc ‖minor3 B r c‖ ^ 2
          ≤ ∑ c' : Fin 4, ‖minor3 B r c'‖ ^ 2 :=
            Finset.single_le_sum (f := fun c' => ‖minor3 B r c'‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
        _ ≤ ∑ r' : Fin 4, ∑ c' : Fin 4, ‖minor3 B r' c'‖ ^ 2 :=
            Finset.single_le_sum (f := fun r' => ∑ c' : Fin 4, ‖minor3 B r' c'‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ r)
    rw [hB] at h1
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _)))
  have hpt : ∀ r c : Fin 4,
      ‖minor3 A r c‖ ≤ 41 * froNorm B ^ 2 * froNorm (fun j k => A j k - B j k) := fun r c => by
    rw [show minor3 A r c = minor3 A r c - minor3 B r c by rw [hBzero r c, sub_zero]]
    have h1 := norm_det3_sub_le A B (omitIdx r).1 (omitIdx r).2.1 (omitIdx r).2.2
      (omitIdx c).1 (omitIdx c).2.1 (omitIdx c).2.2
      ((3 / 2 : ℝ) * froNorm B) (froNorm (fun j k => A j k - B j k))
      (fun j k => (le_max_left _ _).trans (hmax j k))
      (fun j k => (le_max_right _ _).trans (hmax j k))
      (fun j k => norm_entry_le_froNorm (fun j' k' => A j' k' - B j' k') j k)
    have h2 : 18 * ((3 / 2 : ℝ) * froNorm B) ^ 2 * froNorm (fun j k => A j k - B j k) ≤
        41 * froNorm B ^ 2 * froNorm (fun j k => A j k - B j k) := by
      have : 18 * ((3 / 2 : ℝ) * froNorm B) ^ 2 = (81 / 2 : ℝ) * froNorm B ^ 2 := by ring
      rw [this]
      nlinarith [mul_nonneg (sq_nonneg (froNorm B)) (froNorm_nonneg (fun j k => A j k - B j k))]
    exact h1.trans h2
  unfold sumMinorSq
  calc ∑ r : Fin 4, ∑ c : Fin 4, ‖minor3 A r c‖ ^ 2
      ≤ ∑ _r : Fin 4, ∑ _c : Fin 4,
          (41 * froNorm B ^ 2 * froNorm (fun j k => A j k - B j k)) ^ 2 :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hpt r c) 2
    _ = 26896 * froNorm B ^ 4 * froNorm (fun j k => A j k - B j k) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem froNorm_sub_le (A B : Mat4) :
    froNorm (fun j k => A j k - B j k) ≤ froNorm A + froNorm B := by
  have hsq : froNormSq (fun j k => A j k - B j k) ≤ (froNorm A + froNorm B) ^ 2 := by
    have hcs : ∑ j : Fin 4, ∑ k : Fin 4, ‖A j k‖ * ‖B j k‖ ≤ froNorm A * froNorm B := by
      have h1 : (∑ j : Fin 4, ∑ k : Fin 4, ‖A j k‖ * ‖B j k‖) ^ 2 ≤
          froNormSq A * froNormSq B := by
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 × Fin 4))
          (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
        simpa [Fintype.sum_prod_type, froNormSq] using this
      exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg (froNorm_nonneg A) (froNorm_nonneg B))).mp
        (by rw [mul_pow, froNorm_sq, froNorm_sq]; exact h1)
    unfold froNormSq
    calc ∑ j : Fin 4, ∑ k : Fin 4, ‖A j k - B j k‖ ^ 2
        ≤ ∑ j : Fin 4, ∑ k : Fin 4, (‖A j k‖ + ‖B j k‖) ^ 2 :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _ = froNormSq A + 2 * (∑ j : Fin 4, ∑ k : Fin 4, ‖A j k‖ * ‖B j k‖) + froNormSq B := by
          unfold froNormSq
          simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      _ ≤ froNorm A ^ 2 + 2 * (froNorm A * froNorm B) + froNorm B ^ 2 := by
          rw [froNorm_sq, froNorm_sq]; linarith
      _ = (froNorm A + froNorm B) ^ 2 := by ring
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (froNorm_nonneg A) (froNorm_nonneg B), hsq⟩

theorem abs_sesq_le_vecNorm_froNorm (u v : C4) (Q : Mat4) :
    ‖∑ j : Fin 4, ∑ k : Fin 4, star (u j) * Q j k * v k‖ ≤
      vecNorm u * vecNorm v * froNorm Q := by
  have h1 : ‖∑ j : Fin 4, ∑ k : Fin 4, star (u j) * Q j k * v k‖ ≤
      ∑ j : Fin 4, ∑ k : Fin 4, (‖u j‖ * ‖v k‖) * ‖Q j k‖ := by
    calc ‖∑ j : Fin 4, ∑ k : Fin 4, star (u j) * Q j k * v k‖
        ≤ ∑ j : Fin 4, ‖∑ k : Fin 4, star (u j) * Q j k * v k‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 4, ∑ k : Fin 4, ‖star (u j) * Q j k * v k‖ :=
          Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ = ∑ j : Fin 4, ∑ k : Fin 4, (‖u j‖ * ‖v k‖) * ‖Q j k‖ :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
            simp only [norm_mul, norm_star]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 × Fin 4))
    (fun p => ‖u p.1‖ * ‖v p.2‖) (fun p => ‖Q p.1 p.2‖)
  have hsum_uv : ∑ p : Fin 4 × Fin 4, (‖u p.1‖ * ‖v p.2‖) ^ 2 = vecNormSq u * vecNormSq v := by
    rw [Fintype.sum_prod_type]; unfold vecNormSq; rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hsum_uv, show ∑ p : Fin 4 × Fin 4, ‖Q p.1 p.2‖ ^ 2 = froNormSq Q by
    rw [Fintype.sum_prod_type]; rfl,
    show ∑ p : Fin 4 × Fin 4, (‖u p.1‖ * ‖v p.2‖) * ‖Q p.1 p.2‖ =
      ∑ j : Fin 4, ∑ k : Fin 4, (‖u j‖ * ‖v k‖) * ‖Q j k‖ by rw [Fintype.sum_prod_type]] at hcs
  have h2 : ∑ j : Fin 4, ∑ k : Fin 4, (‖u j‖ * ‖v k‖) * ‖Q j k‖ ≤
      vecNorm u * vecNorm v * froNorm Q :=
    (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (mul_nonneg (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)) (froNorm_nonneg Q))).mp
      (by rw [mul_pow, mul_pow, vecNorm_sq, vecNorm_sq, froNorm_sq]; exact hcs)
  exact h1.trans h2

theorem abs_quadForm_sub_le (u w : C4) (Q : Mat4) :
    |quadForm w Q - quadForm u Q| ≤
      vecNorm (fun j => w j - u j) * (vecNorm w + vecNorm u) * froNorm Q := by
  have hsp : quadForm w Q - quadForm u Q =
      (∑ j : Fin 4, ∑ k : Fin 4, star (w j - u j) * Q j k * w k).re +
      (∑ j : Fin 4, ∑ k : Fin 4, star (u j) * Q j k * (w k - u k)).re := by
    unfold quadForm
    rw [← Complex.add_re, ← Complex.sub_re]; congr 1
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, star_sub]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hsp]
  calc |(∑ j, ∑ k, star (w j - u j) * Q j k * w k).re +
          (∑ j, ∑ k, star (u j) * Q j k * (w k - u k)).re|
      ≤ |(∑ j, ∑ k, star (w j - u j) * Q j k * w k).re| +
        |(∑ j, ∑ k, star (u j) * Q j k * (w k - u k)).re| := abs_add_le _ _
    _ ≤ ‖∑ j, ∑ k, star (w j - u j) * Q j k * w k‖ +
        ‖∑ j, ∑ k, star (u j) * Q j k * (w k - u k)‖ :=
        add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
    _ ≤ vecNorm (fun j => w j - u j) * vecNorm w * froNorm Q +
        vecNorm u * vecNorm (fun j => w j - u j) * froNorm Q :=
        add_le_add (abs_sesq_le_vecNorm_froNorm (fun j => w j - u j) w Q)
          (abs_sesq_le_vecNorm_froNorm u (fun j => w j - u j) Q)
    _ = vecNorm (fun j => w j - u j) * (vecNorm w + vecNorm u) * froNorm Q := by ring

theorem vecNorm_add_le (u v : C4) :
    vecNorm (fun j => u j + v j) ≤ vecNorm u + vecNorm v := by
  have hsq : vecNormSq (fun j => u j + v j) ≤ (vecNorm u + vecNorm v) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
      (fun j => ‖u j‖) (fun j => ‖v j‖)
    have hcross : ∑ j : Fin 4, ‖u j‖ * ‖v j‖ ≤ vecNorm u * vecNorm v :=
      (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))).mp
        (by rw [mul_pow, vecNorm_sq, vecNorm_sq]; exact hcs)
    unfold vecNormSq
    calc ∑ j : Fin 4, ‖u j + v j‖ ^ 2
        ≤ ∑ j : Fin 4, (‖u j‖ + ‖v j‖) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = vecNormSq u + 2 * ∑ j : Fin 4, ‖u j‖ * ‖v j‖ + vecNormSq v := by
          unfold vecNormSq
          simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ vecNorm u ^ 2 + 2 * (vecNorm u * vecNorm v) + vecNorm v ^ 2 := by
          rw [vecNorm_sq, vecNorm_sq]; linarith
      _ = (vecNorm u + vecNorm v) ^ 2 := by ring
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v), hsq⟩

/-! ## Section 3: Generic integer SOS / diagonal-dominance and polynomial helpers -/

/-- Quadratic form of an integer matrix `M` on `x : Fin n → ℝ`. -/
def intQuadForm {n : ℕ} (M : Fin n → Fin n → ℤ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (M i j : ℝ) * x i * x j

theorem sum_sq_add_quad_eq_quad {n : ℕ} (L E G : Fin n → Fin n → ℤ)
    (hG : ∀ i j : Fin n, G i j = (∑ r : Fin n, L i r * L j r) + E i j)
    (x : Fin n → ℝ) :
    (∑ r : Fin n, (∑ i : Fin n, (L i r : ℝ) * x i) ^ 2) + intQuadForm E x =
      intQuadForm G x := by
  have hL : (∑ r : Fin n, (∑ i : Fin n, (L i r : ℝ) * x i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, ((∑ r : Fin n, L i r * L j r : ℤ) : ℝ) * x i * x j := by
    calc ∑ r : Fin n, (∑ i : Fin n, (L i r : ℝ) * x i) ^ 2
        = ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n, (L i r : ℝ) * (L j r : ℝ) * x i * x j := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin n, ∑ r : Fin n, ∑ j : Fin n, (L i r : ℝ) * (L j r : ℝ) * x i * x j :=
          Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, (L i r : ℝ) * (L j r : ℝ) * x i * x j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ((∑ r : Fin n, L i r * L j r : ℤ) : ℝ) * x i * x j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [hL]; unfold intQuadForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by push_cast [hG i j]; ring

theorem diagDom_quadForm_nonneg {n : ℕ} (E : Fin n → Fin n → ℤ)
    (hsym : ∀ i j : Fin n, E i j = E j i)
    (hdd : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| ≤ E i i)
    (x : Fin n → ℝ) :
    0 ≤ intQuadForm E x := by
  unfold intQuadForm
  have h1 : ∀ i j : Fin n,
      -(|E i j| : ℝ) * (x i ^ 2 + x j ^ 2) / 2 ≤ (E i j : ℝ) * x i * x j := fun i j => by
    have hsq : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
      rcases le_or_gt 0 (x i * x j) with h | h
      · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (x i - x j)]
      · rw [abs_of_neg h]; nlinarith [sq_nonneg (x i + x j)]
    have hmul : |(E i j : ℝ) * x i * x j| ≤ (|E i j| : ℝ) * (x i ^ 2 + x j ^ 2) / 2 := by
      rw [mul_assoc, abs_mul, ← Int.cast_abs]
      nlinarith [abs_nonneg (E i j : ℝ), Int.cast_abs (R := ℝ) (a := E i j)]
    linarith [(abs_le.mp hmul).1]
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, (E i j : ℝ) * x i * x j =
      (∑ i : Fin n, (E i i : ℝ) * x i ^ 2) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (E i j : ℝ) * x i * x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring_nf
  have hoff_ge : -(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (|E i j| : ℝ) * (x i ^ 2 + x j ^ 2) / 2) ≤
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (E i j : ℝ) * x i * x j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => by linarith [h1 i j]
  have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (|E i j| : ℝ) * x j ^ 2 =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (|E i j| : ℝ) * x i ^ 2 := by
    have hconv : ∀ f : Fin n → Fin n → ℝ,
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j =
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then f i j else 0 := fun f =>
      Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_filter]; congr 1; ext j; simp [eq_comm]
    rw [hconv, hconv, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h1' h2' h2'
    · rw [hsym j i]
    · exact absurd h1'.symm h2'
    · exact absurd h2'.symm h1'
    · rfl
  have hcomb : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (|E i j| : ℝ) * (x i ^ 2 + x j ^ 2) / 2 =
      ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, (|E i j| : ℝ)) * x i ^ 2 := by
    have hsp : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (|E i j| : ℝ) * (x i ^ 2 + x j ^ 2) / 2 =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (|E i j| : ℝ) * x i ^ 2) / 2 +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (|E i j| : ℝ) * x j ^ 2) / 2 := by
      simp only [Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsp, hswap]
    simp only [← Finset.sum_mul]; ring
  have hdiag : ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, (|E i j| : ℝ)) * x i ^ 2 ≤
      ∑ i : Fin n, (E i i : ℝ) * x i ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hdd i) (sq_nonneg _)
  linarith

/-- Exponent tuple for a 5-variable monomial. -/
structure Exp5 where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  e4 : Nat
  deriving DecidableEq, Repr

/-- Componentwise addition of exponent tuples. -/
def Exp5.add (a b : Exp5) : Exp5 :=
  ⟨a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.e3 + b.e3, a.e4 + b.e4⟩

/-- Lexicographic strict order on `Exp5` (ascending). -/
def Exp5.lt (a b : Exp5) : Bool :=
  if a.e0 != b.e0 then a.e0 < b.e0
  else if a.e1 != b.e1 then a.e1 < b.e1
  else if a.e2 != b.e2 then a.e2 < b.e2
  else if a.e3 != b.e3 then a.e3 < b.e3
  else a.e4 < b.e4

/-- Real evaluation of a 5-variable monomial at `t : Fin 5 → ℝ`. -/
def evalExp5 (e : Exp5) (t : Fin 5 → ℝ) : ℝ :=
  t 0 ^ e.e0 * t 1 ^ e.e1 * t 2 ^ e.e2 * t 3 ^ e.e3 * t 4 ^ e.e4

theorem evalExp5_add (a b : Exp5) (t : Fin 5 → ℝ) :
    evalExp5 (a.add b) t = evalExp5 a t * evalExp5 b t := by
  unfold evalExp5 Exp5.add; simp only [pow_add]; ring

/-- Sparse integer polynomial in 5 variables. -/
abbrev Poly5 := List (Exp5 × Int)

/-- Real evaluation of a sparse integer polynomial in 5 variables. -/
def evalPoly5 : Poly5 → (Fin 5 → ℝ) → ℝ
  | [], _ => 0
  | (e, c) :: rest, t => (c : ℝ) * evalExp5 e t + evalPoly5 rest t

theorem evalPoly5_append (p q : Poly5) (t : Fin 5 → ℝ) :
    evalPoly5 (p ++ q) t = evalPoly5 p t + evalPoly5 q t := by
  induction p with
  | nil => simp [evalPoly5]
  | cons hd tl ih => rcases hd with ⟨e, c⟩; simp [evalPoly5, ih]; ring

/-- Reverse-append helper (tail-recursive, structural recursion on `p`). -/
def revApp : Poly5 → Poly5 → Poly5
  | [], acc => acc
  | h :: t, acc => revApp t (h :: acc)

theorem evalPoly5_revApp (p acc : Poly5) (t : Fin 5 → ℝ) :
    evalPoly5 (revApp p acc) t = evalPoly5 p t + evalPoly5 acc t := by
  induction p generalizing acc with
  | nil => simp [revApp, evalPoly5]
  | cons h tl ih => rcases h with ⟨e, c⟩; simp [revApp, ih, evalPoly5]; ring

/-- Negate a sparse integer polynomial. -/
def pneg (p : Poly5) : Poly5 := p.map fun (e, c) => (e, -c)

theorem evalPoly5_pneg (p : Poly5) (t : Fin 5 → ℝ) :
    evalPoly5 (pneg p) t = -evalPoly5 p t := by
  induction p with
  | nil => simp [pneg, evalPoly5]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    simp only [pneg, List.map_cons, evalPoly5, Int.cast_neg]
    have htl : (tl.map fun x => (x.1, -x.2)) = pneg tl := rfl
    rw [htl, ih]; ring

/-- Structural fuel-bounded tail-recursive merge of two ascending-sorted sparse polynomials. -/
def pmergeGo : Nat → Poly5 → Poly5 → Poly5 → Poly5
  | 0, p, q, acc => revApp acc (p ++ q)
  | _ + 1, [], q, acc => revApp acc q
  | _ + 1, p, [], acc => revApp acc p
  | n + 1, (e1, c1) :: p1, (e2, c2) :: q1, acc =>
    if e1 == e2 then
      if c1 + c2 == 0 then pmergeGo n p1 q1 acc
      else pmergeGo n p1 q1 ((e1, c1 + c2) :: acc)
    else if e1.lt e2 then
      if c1 == 0 then pmergeGo n p1 ((e2, c2) :: q1) acc
      else pmergeGo n p1 ((e2, c2) :: q1) ((e1, c1) :: acc)
    else
      if c2 == 0 then pmergeGo n ((e1, c1) :: p1) q1 acc
      else pmergeGo n ((e1, c1) :: p1) q1 ((e2, c2) :: acc)

theorem evalPoly5_pmergeGo (n : Nat) (p q acc : Poly5) (t : Fin 5 → ℝ) :
    evalPoly5 (pmergeGo n p q acc) t = evalPoly5 p t + evalPoly5 q t + evalPoly5 acc t := by
  induction n generalizing p q acc with
  | zero => simp only [pmergeGo, evalPoly5_revApp, evalPoly5_append]; ring
  | succ n ih =>
    cases p with
    | nil => simp only [pmergeGo, evalPoly5_revApp, evalPoly5]; ring
    | cons h1 p1 =>
      rcases h1 with ⟨e1, c1⟩
      cases q with
      | nil => simp only [pmergeGo, evalPoly5_revApp, evalPoly5]; ring
      | cons h2 q1 =>
        rcases h2 with ⟨e2, c2⟩
        unfold pmergeGo
        by_cases he : (e1 == e2) = true
        · rw [ite_eq_left he]
          have hee : e1 = e2 := beq_iff_eq.mp he
          subst hee
          by_cases hs : (c1 + c2 == 0) = true
          · rw [ite_eq_left hs, ih]
            have hsr : (c1 : ℝ) + (c2 : ℝ) = 0 := by exact_mod_cast (beq_iff_eq.mp hs)
            simp only [evalPoly5]; linear_combination -evalExp5 e1 t * hsr
          · rw [ite_eq_right hs, ih]
            simp only [evalPoly5, Int.cast_add]; ring
        · rw [ite_eq_right he]
          by_cases hlt : e1.lt e2 = true
          · rw [ite_eq_left hlt]
            by_cases hc1 : (c1 == 0) = true
            · rw [ite_eq_left hc1, ih]
              have hc : (c1 : ℝ) = 0 := by exact_mod_cast (beq_iff_eq.mp hc1)
              simp only [evalPoly5, hc, zero_mul]; ring
            · rw [ite_eq_right hc1, ih]; simp only [evalPoly5]; ring
          · rw [ite_eq_right hlt]
            by_cases hc2 : (c2 == 0) = true
            · rw [ite_eq_left hc2, ih]
              have hc : (c2 : ℝ) = 0 := by exact_mod_cast (beq_iff_eq.mp hc2)
              simp only [evalPoly5, hc, zero_mul]; ring
            · rw [ite_eq_right hc2, ih]; simp only [evalPoly5]; ring

/-- Canonical sum of two ascending-sorted sparse polynomials. -/
def padd (p q : Poly5) : Poly5 := pmergeGo (p.length + q.length) p q []

theorem evalPoly5_padd (p q : Poly5) (t : Fin 5 → ℝ) :
    evalPoly5 (padd p q) t = evalPoly5 p t + evalPoly5 q t := by
  rw [padd, evalPoly5_pmergeGo, evalPoly5, add_zero]

/-- Canonical difference of two ascending-sorted sparse polynomials. -/
def psub (p q : Poly5) : Poly5 := pmergeGo (p.length + q.length) p (pneg q) []

theorem evalPoly5_psub (p q : Poly5) (t : Fin 5 → ℝ) :
    evalPoly5 (psub p q) t = evalPoly5 p t - evalPoly5 q t := by
  rw [psub, evalPoly5_pmergeGo, evalPoly5_pneg, evalPoly5]; ring

/-- Multiply a term by a sparse polynomial. -/
def pmulTerm (e : Exp5) (c : Int) (q : Poly5) : Poly5 :=
  q.map fun (e', c') => (e.add e', c * c')

theorem evalPoly5_pmulTerm (e : Exp5) (c : Int) (q : Poly5) (t : Fin 5 → ℝ) :
    evalPoly5 (pmulTerm e c q) t = (c : ℝ) * evalExp5 e t * evalPoly5 q t := by
  induction q with
  | nil => simp [pmulTerm, evalPoly5]
  | cons hd tl ih =>
    rcases hd with ⟨e', c'⟩
    simp only [pmulTerm, List.map_cons, evalPoly5, evalExp5_add, Int.cast_mul] at ih ⊢
    rw [ih]; ring

/-- Canonical product of two ascending-sorted sparse polynomials. -/
def pmul (p q : Poly5) : Poly5 :=
  p.foldl (fun acc (e, c) => pmergeGo (q.length + acc.length) (pmulTerm e c q) acc []) []

theorem evalPoly5_pmul_aux (p q acc : Poly5) (t : Fin 5 → ℝ) :
    evalPoly5 (p.foldl (fun a (e, c) =>
      pmergeGo (q.length + a.length) (pmulTerm e c q) a []) acc) t =
      evalPoly5 p t * evalPoly5 q t + evalPoly5 acc t := by
  induction p generalizing acc with
  | nil => simp [evalPoly5]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    simp only [List.foldl_cons, ih, evalPoly5_pmergeGo, evalPoly5_pmulTerm, evalPoly5]; ring

theorem evalPoly5_pmul (p q : Poly5) (t : Fin 5 → ℝ) :
    evalPoly5 (pmul p q) t = evalPoly5 p t * evalPoly5 q t := by
  rw [pmul, evalPoly5_pmul_aux, evalPoly5, add_zero]

/-- Complex pair of sparse 5-variable integer polynomials. -/
abbrev CPoly5 := Poly5 × Poly5

def cpeval (p : CPoly5) (t : Fin 5 → ℝ) : ℂ :=
  (evalPoly5 p.1 t : ℂ) + Complex.I * (evalPoly5 p.2 t : ℂ)

def cpadd (a b : CPoly5) : CPoly5 := (padd a.1 b.1, padd a.2 b.2)
def cpsub (a b : CPoly5) : CPoly5 := (psub a.1 b.1, psub a.2 b.2)
def cpmul (a b : CPoly5) : CPoly5 :=
  (psub (pmul a.1 b.1) (pmul a.2 b.2), padd (pmul a.1 b.2) (pmul a.2 b.1))

theorem cpeval_cpadd (a b : CPoly5) (t : Fin 5 → ℝ) :
    cpeval (cpadd a b) t = cpeval a t + cpeval b t := by
  simp only [cpeval, cpadd, evalPoly5_padd, Complex.ofReal_add]; ring

theorem cpeval_cpsub (a b : CPoly5) (t : Fin 5 → ℝ) :
    cpeval (cpsub a b) t = cpeval a t - cpeval b t := by
  simp only [cpeval, cpsub, evalPoly5_psub, Complex.ofReal_sub]; ring

theorem cpeval_cpmul (a b : CPoly5) (t : Fin 5 → ℝ) :
    cpeval (cpmul a b) t = cpeval a t * cpeval b t := by
  simp only [cpeval, cpmul, evalPoly5_psub, evalPoly5_padd, evalPoly5_pmul,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination -(evalPoly5 a.2 t : ℂ) * (evalPoly5 b.2 t : ℂ) * Complex.I_sq

/-! ## Section 4: Vinzant's 11 vectors, kernel parametrization, and coercivity -/

/-- The 11 vectors of Vinzant's (2015) phase-retrievable frame in `ℂ⁴`. -/
def vinzantVec : Fin 11 → C4
  | 0 => ![1, 0, 0, 0]
  | 1 => ![0, 1, 0, 0]
  | 2 => ![0, 0, 1, 0]
  | 3 => ![0, 0, 0, 1]
  | 4 => ![1, 9 * Complex.I, -5 - 7 * Complex.I, -6 - 7 * Complex.I]
  | 5 => ![1, 1 - Complex.I, -5 - 2 * Complex.I, -1 - 8 * Complex.I]
  | 6 => ![1, -2 + 4 * Complex.I, -4 - 2 * Complex.I, 3 + 8 * Complex.I]
  | 7 => ![1, -3 + Complex.I, 1 - 8 * Complex.I, 7 - 6 * Complex.I]
  | 8 => ![1, 3 - 3 * Complex.I, -8 + 7 * Complex.I, -6 - 2 * Complex.I]
  | 9 => ![1, -3 + 5 * Complex.I, 5 + 6 * Complex.I, 2 * Complex.I]
  | 10 => ![1, -3 + 8 * Complex.I, 5 - 5 * Complex.I, -6 - 4 * Complex.I]

theorem vecNorm_vinzantVec_le (r : Fin 11) : vecNorm (vinzantVec r) ≤ 16 := by
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  fin_cases r <;>
    simp [vecNormSq, vinzantVec, Fin.sum_univ_four, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply] <;> norm_num

/-- Integer LLL basis of the 5D real nullspace `ker(Φ)` in off-diagonal coordinates
`(x₁₂, y₁₂, x₁₃, y₁₃, x₁₄, y₁₄, x₂₃, y₂₃, x₂₄, y₂₄, x₃₄, y₃₄)`. -/
def kerBasisInt : Fin 5 → Fin 12 → ℤ
  | 0 => ![0, 17, 41, -77, 30, 37, -8, -16, 28, -10, 10, 4]
  | 1 => ![-53, -38, -94, -40, -10, -66, 12, -7, 6, -41, -17, -26]
  | 2 => ![136, -22, 0, -44, 46, -78, -4, -12, 45, -44, 9, -16]
  | 3 => ![66, -143, 103, 37, -122, 7, 9, -19, -11, 7, -28, -29]
  | 4 => ![91, -55, -83, 5, 208, 140, -7, 42, -79, 59, -16, 35]

/-- Assemble a zero-diagonal Hermitian `4 × 4` matrix from 12 real off-diagonal coordinates. -/
def hermFrom12 (x : Fin 12 → ℝ) : Mat4 := fun j k =>
  match j.val, k.val with
  | 0, 1 => (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
  | 1, 0 => (x 0 : ℂ) - Complex.I * (x 1 : ℂ)
  | 0, 2 => (x 2 : ℂ) + Complex.I * (x 3 : ℂ)
  | 2, 0 => (x 2 : ℂ) - Complex.I * (x 3 : ℂ)
  | 0, 3 => (x 4 : ℂ) + Complex.I * (x 5 : ℂ)
  | 3, 0 => (x 4 : ℂ) - Complex.I * (x 5 : ℂ)
  | 1, 2 => (x 6 : ℂ) + Complex.I * (x 7 : ℂ)
  | 2, 1 => (x 6 : ℂ) - Complex.I * (x 7 : ℂ)
  | 1, 3 => (x 8 : ℂ) + Complex.I * (x 9 : ℂ)
  | 3, 1 => (x 8 : ℂ) - Complex.I * (x 9 : ℂ)
  | 2, 3 => (x 10 : ℂ) + Complex.I * (x 11 : ℂ)
  | 3, 2 => (x 10 : ℂ) - Complex.I * (x 11 : ℂ)
  | _, _ => 0

/-- General `5`-parameter zero-diagonal Hermitian matrix `QParam t ∈ ker(Φ)`. -/
def QParam (t : Fin 5 → ℝ) : Mat4 :=
  hermFrom12 fun p => ∑ a : Fin 5, (kerBasisInt a p : ℝ) * t a

theorem isHerm4_hermFrom12 (x : Fin 12 → ℝ) : IsHerm4 (hermFrom12 x) := by
  intro j k; fin_cases j <;> fin_cases k <;> simp [hermFrom12, sub_eq_add_neg]

theorem isHerm4_QParam (t : Fin 5 → ℝ) : IsHerm4 (QParam t) := isHerm4_hermFrom12 _

theorem froNormSq_hermFrom12 (x : Fin 12 → ℝ) :
    froNormSq (hermFrom12 x) = 2 * ∑ p : Fin 12, x p ^ 2 := by
  unfold froNormSq
  simp only [Fin.sum_univ_four, fin_sum_12, hermFrom12,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring

theorem froNormSq_QParam_le (t : Fin 5 → ℝ) :
    froNormSq (QParam t) ≤ 262874 * ∑ a : Fin 5, t a ^ 2 := by
  rw [QParam, froNormSq_hermFrom12]
  have hF : 2 * ∑ p : Fin 12, (∑ a : Fin 5, (kerBasisInt a p : ℝ) * t a) ^ 2 =
      intQuadForm (fun a b : Fin 5 => 2 * ∑ p : Fin 12, kerBasisInt a p * kerBasisInt b p) t := by
    unfold intQuadForm
    calc 2 * ∑ p : Fin 12, (∑ a : Fin 5, (kerBasisInt a p : ℝ) * t a) ^ 2
        = 2 * ∑ p : Fin 12, ∑ a : Fin 5, ∑ b : Fin 5,
            (kerBasisInt a p : ℝ) * (kerBasisInt b p : ℝ) * t a * t b := by
          congr 1; refine Finset.sum_congr rfl fun p _ => ?_
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = 2 * ∑ a : Fin 5, ∑ b : Fin 5, ∑ p : Fin 12,
            (kerBasisInt a p : ℝ) * (kerBasisInt b p : ℝ) * t a * t b := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Int.cast_mul, Int.cast_sum, Finset.mul_sum]
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [hF]
  let E_up : Fin 5 → Fin 5 → ℤ := fun a b =>
    (if a = b then 262874 else 0) - 2 * ∑ p : Fin 12, kerBasisInt a p * kerBasisInt b p
  have hnn : 0 ≤ intQuadForm E_up t := diagDom_quadForm_nonneg E_up
    (by intro a b; fin_cases a <;> fin_cases b <;> decide)
    (by intro a; fin_cases a <;> decide) t
  have hsub : intQuadForm E_up t =
      262874 * ∑ a : Fin 5, t a ^ 2 -
      intQuadForm (fun a b : Fin 5 => 2 * ∑ p : Fin 12, kerBasisInt a p * kerBasisInt b p) t := by
    unfold intQuadForm
    have hdiag : ∑ a : Fin 5, ∑ b : Fin 5,
        ((if a = b then (262874 : ℤ) else 0) : ℝ) * t a * t b =
        262874 * ∑ a : Fin 5, t a ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, Int.cast_ofNat]; ring
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [← hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by dsimp only [E_up]; push_cast; ring
  linarith

def AeqInt : Fin 7 → Fin 12 → ℤ
  | 0 => ![0, -18, -10, 14, -12, 14, -126, -90, -126, -108, 158, 14]
  | 1 => ![2, 2, -10, 4, -2, 16, -6, 14, 14, 18, 42, -76]
  | 2 => ![-4, -8, -8, 4, 6, -16, 0, -40, 52, 56, -56, 52]
  | 3 => ![-6, -2, 2, 16, 14, 12, -22, -46, -54, -22, 110, -100]
  | 4 => ![6, 6, -16, -14, -12, 4, -90, 6, -24, 48, 68, -116]
  | 5 => ![-6, -10, 10, -12, 0, -4, 30, 86, 20, 12, 24, -20]
  | 6 => ![-6, -16, 10, 10, -12, 8, -110, 50, -28, -120, -20, 100]

def A7Int : Fin 7 → Fin 7 → ℤ := fun i j => AeqInt i ⟨j.val, by omega⟩

def C7Int : Fin 7 → Fin 7 → ℤ
  | 0 => ![2547540, -2849046, -1858124, 118938, -407692, -8792, -2455308]
  | 1 => ![-1227848, 773560, 384671, -33971, 291890, -632467, 959734]
  | 2 => ![257816, -897972, -686493, 131733, -156034, 12249, -141678]
  | 3 => ![-190496, 342232, 263129, -228173, -401738, -635465, 400558]
  | 4 => ![908536, -1396020, -564810, 915082, 197444, 394950, -1201388]
  | 5 => ![141208, 336518, -365531, 207497, 7602, 301547, -145582]
  | 6 => ![-43084, 169130, 41944, -95050, -91912, 14664, 16888]

def B5Int : Fin 5 → Fin 5 → ℤ := fun i j => kerBasisInt j ⟨7 + i.val, by omega⟩

def C5Int : Fin 5 → Fin 5 → ℤ
  | 0 => ![-284020, 131503, -99735, -487567, 582882]
  | 1 => ![-315688, -354582, -306526, 120998, 150512]
  | 2 => ![791024, 866476, 306464, -887680, 84124]
  | 3 => ![171916, 321362, 198538, -422674, -8840]
  | 4 => ![302004, 383942, 88294, -610406, 267172]

private theorem AeqInt_kerBasisInt (r : Fin 7) (a : Fin 5) :
    ∑ p : Fin 12, AeqInt r p * kerBasisInt a p = 0 := by
  fin_cases r <;> fin_cases a <;> decide

private theorem C7Int_mul_A7Int (i j : Fin 7) :
    ∑ k : Fin 7, C7Int i k * A7Int k j = if i = j then 13359224 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem B5Int_mul_C5Int (i j : Fin 5) :
    ∑ k : Fin 5, B5Int i k * C5Int k j = if i = j then 6679612 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem C7Int_frob_sq_le :
    4 * (∑ i : Fin 7, ∑ j : Fin 7, C7Int i j ^ 2) ≤ (13359224 : ℤ) ^ 2 := by
  decide

private theorem quadForm_vinzantVec_offdiag (r : Fin 7) (x : Fin 12 → ℝ) :
    quadForm (vinzantVec ⟨4 + r.val, by omega⟩) (hermFrom12 x) =
      ∑ p : Fin 12, (AeqInt r p : ℝ) * x p := by
  fin_cases r <;>
    simp [quadForm, vinzantVec, hermFrom12, AeqInt, Fin.sum_univ_four, fin_sum_12] <;>
    ring

private theorem quadForm_vinzantVec_diag (r : Fin 7) (Q : Mat4) :
    quadForm (vinzantVec ⟨4 + r.val, by omega⟩) Q -
      quadForm (vinzantVec ⟨4 + r.val, by omega⟩) (fun j k => if j = k then 0 else Q j k) =
      ∑ i : Fin 4, ‖vinzantVec ⟨4 + r.val, by omega⟩ i‖ ^ 2 * (Q i i).re := by
  unfold quadForm
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  have : ∀ i : Fin 4,
      (∑ k : Fin 4, (star (vinzantVec ⟨4 + r.val, by omega⟩ i) * Q i k *
          vinzantVec ⟨4 + r.val, by omega⟩ k -
        star (vinzantVec ⟨4 + r.val, by omega⟩ i) * (if i = k then 0 else Q i k) *
          vinzantVec ⟨4 + r.val, by omega⟩ k)) =
      ((‖vinzantVec ⟨4 + r.val, by omega⟩ i‖ ^ 2 : ℝ) : ℂ) * Q i i := fun i => by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_zero, zero_mul, sub_zero]
      rw [mul_right_comm, mul_comm (star (vinzantVec ⟨4 + r.val, by omega⟩ i)),
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp only [this, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private theorem quadForm_vinzantVec_basis (i : Fin 4) (Q : Mat4) :
    quadForm (vinzantVec ⟨i.val, by omega⟩) Q = (Q i i).re := by
  fin_cases i <;> simp [quadForm, vinzantVec, Fin.sum_univ_four]

private theorem herm_sub_diag_eq_hermFrom12 (Q : Mat4) (hQ : IsHerm4 Q) :
    (fun j k => if j = k then 0 else Q j k) = hermFrom12
      ![(Q 0 1).re, (Q 0 1).im, (Q 0 2).re, (Q 0 2).im, (Q 0 3).re, (Q 0 3).im,
        (Q 1 2).re, (Q 1 2).im, (Q 1 3).re, (Q 1 3).im, (Q 2 3).re, (Q 2 3).im] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    apply Complex.ext <;>
    simp [hermFrom12, hQ 1 0, hQ 2 0, hQ 3 0, hQ 2 1, hQ 3 1, hQ 3 2]

/-- For every Hermitian `Q`, decompose `Q = QParam t + Q_err` with `froNorm Q_err ≤ 270 * ‖Φ Q‖`. -/
theorem vinzant_ker_decomp (Q : Mat4) (hQ : IsHerm4 Q) :
    ∃ t : Fin 5 → ℝ,
      froNorm (fun j k => Q j k - QParam t j k) ≤ 270 * measNorm (matMeas vinzantVec Q) := by
  let x : Fin 12 → ℝ :=
    ![(Q 0 1).re, (Q 0 1).im, (Q 0 2).re, (Q 0 2).im, (Q 0 3).re, (Q 0 3).im,
      (Q 1 2).re, (Q 1 2).im, (Q 1 3).re, (Q 1 3).im, (Q 2 3).re, (Q 2 3).im]
  let t : Fin 5 → ℝ := fun a =>
    (∑ j : Fin 5, (C5Int a j : ℝ) * x ⟨7 + j.val, by omega⟩) / (6679612 : ℝ)
  refine ⟨t, ?_⟩
  let w : Fin 12 → ℝ := fun p => x p - ∑ a : Fin 5, (kerBasisInt a p : ℝ) * t a
  have hw_tail : ∀ i : Fin 5, w ⟨7 + i.val, by omega⟩ = 0 := fun i => by
    dsimp only [w, t]
    have hsum : ∑ a : Fin 5, (kerBasisInt a ⟨7 + i.val, by omega⟩ : ℝ) *
        ((∑ j : Fin 5, (C5Int a j : ℝ) * x ⟨7 + j.val, by omega⟩) / (6679612 : ℝ)) =
        x ⟨7 + i.val, by omega⟩ := by
      calc _ = (∑ j : Fin 5, ((∑ a : Fin 5, B5Int i a * C5Int a j : ℤ) : ℝ) *
              x ⟨7 + j.val, by omega⟩) / (6679612 : ℝ) := by
            simp only [mul_div_assoc', ← Finset.sum_div]; congr 1
            simp only [Finset.mul_sum, B5Int, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
        _ = ((6679612 : ℝ) * x ⟨7 + i.val, by omega⟩) / (6679612 : ℝ) := by
            simp only [B5Int_mul_C5Int]; simp
        _ = x ⟨7 + i.val, by omega⟩ := by field_simp
    linarith
  have h7 : w 7 = 0 := hw_tail 0
  have h8 : w 8 = 0 := hw_tail 1
  have h9 : w 9 = 0 := hw_tail 2
  have h10 : w 10 = 0 := hw_tail 3
  have h11 : w 11 = 0 := hw_tail 4
  let rhs : Fin 7 → ℝ := fun r =>
    matMeas vinzantVec Q ⟨4 + r.val, by omega⟩ -
      ∑ i : Fin 4, ‖vinzantVec ⟨4 + r.val, by omega⟩ i‖ ^ 2 *
        matMeas vinzantVec Q ⟨i.val, by omega⟩
  have hAw : ∀ r : Fin 7, ∑ j : Fin 7, (A7Int r j : ℝ) * w ⟨j.val, by omega⟩ = rhs r := by
    intro r
    have h1 : ∑ p : Fin 12, (AeqInt r p : ℝ) * w p = ∑ p : Fin 12, (AeqInt r p : ℝ) * x p := by
      dsimp only [w]; simp only [mul_sub, Finset.sum_sub_distrib]
      have h0 : ∑ p : Fin 12, (AeqInt r p : ℝ) * ∑ a : Fin 5, (kerBasisInt a p : ℝ) * t a = 0 := by
        calc _ = ∑ a : Fin 5, ((∑ p : Fin 12, AeqInt r p * kerBasisInt a p : ℤ) : ℝ) * t a := by
              simp only [Finset.mul_sum, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by ring
          _ = 0 := by simp [AeqInt_kerBasisInt]
      linarith
    have h2 : ∑ j : Fin 7, (A7Int r j : ℝ) * w ⟨j.val, by omega⟩ =
        ∑ p : Fin 12, (AeqInt r p : ℝ) * w p := by
      simp only [Fin.sum_univ_seven, fin_sum_12, A7Int, h7, h8, h9, h10, h11]; simp
    rw [h2, h1, ← quadForm_vinzantVec_offdiag r x, ← herm_sub_diag_eq_hermFrom12 Q hQ]
    have hd := quadForm_vinzantVec_diag r Q
    have hdiag_m : ∀ i : Fin 4, matMeas vinzantVec Q ⟨i.val, by omega⟩ = (Q i i).re :=
      fun i => quadForm_vinzantVec_basis i Q
    change matMeas vinzantVec Q ⟨4 + r.val, by omega⟩ - _ = _ at hd
    change _ = matMeas vinzantVec Q ⟨4 + r.val, by omega⟩ -
      ∑ i : Fin 4, ‖vinzantVec ⟨4 + r.val, by omega⟩ i‖ ^ 2 * matMeas vinzantVec Q ⟨i.val, by omega⟩
    simp only [hdiag_m]; linarith
  have hw_eq : ∀ j : Fin 7, w ⟨j.val, by omega⟩ =
      (∑ r : Fin 7, (C7Int j r : ℝ) * rhs r) / (13359224 : ℝ) := fun j => by
    have hmul : ∑ r : Fin 7, (C7Int j r : ℝ) * rhs r = (13359224 : ℝ) * w ⟨j.val, by omega⟩ := by
      calc _ = ∑ r : Fin 7, (C7Int j r : ℝ) *
              ∑ l : Fin 7, (A7Int r l : ℝ) * w ⟨l.val, by omega⟩ :=
            Finset.sum_congr rfl fun r _ => by rw [hAw r]
        _ = ∑ l : Fin 7, ((∑ r : Fin 7, C7Int j r * A7Int r l : ℤ) : ℝ) *
              w ⟨l.val, by omega⟩ := by
            simp only [Finset.mul_sum, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => by ring
        _ = (13359224 : ℝ) * w ⟨j.val, by omega⟩ := by simp only [C7Int_mul_A7Int]; simp
    rw [hmul]; field_simp
  have hw_sq : ∑ j : Fin 7, w ⟨j.val, by omega⟩ ^ 2 ≤ (1 / 4 : ℝ) * ∑ r : Fin 7, rhs r ^ 2 := by
    have hcs : ∀ j : Fin 7, (∑ r : Fin 7, (C7Int j r : ℝ) * rhs r) ^ 2 ≤
        (∑ r : Fin 7, (C7Int j r : ℝ) ^ 2) * ∑ r : Fin 7, rhs r ^ 2 :=
      fun j => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hcf : 4 * ∑ j : Fin 7, ∑ r : Fin 7, (C7Int j r : ℝ) ^ 2 ≤ (13359224 : ℝ) ^ 2 := by
      exact_mod_cast C7Int_frob_sq_le
    calc ∑ j : Fin 7, w ⟨j.val, by omega⟩ ^ 2
        = (∑ j : Fin 7, (∑ r : Fin 7, (C7Int j r : ℝ) * rhs r) ^ 2) / (13359224 : ℝ) ^ 2 := by
          simp only [hw_eq, div_pow, ← Finset.sum_div]
      _ ≤ ((∑ j : Fin 7, ∑ r : Fin 7, (C7Int j r : ℝ) ^ 2) * ∑ r : Fin 7, rhs r ^ 2) /
            (13359224 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right
            (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => hcs j)
            (by positivity)
      _ ≤ (1 / 4 : ℝ) * ∑ r : Fin 7, rhs r ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => sq_nonneg (rhs r)]
  have hrhs_sq : ∑ r : Fin 7, rhs r ^ 2 ≤ 2 * 72138 * measNormSq (matMeas vinzantVec Q) := by
    have hdsum : ∑ r : Fin 7, ∑ i : Fin 4, ‖vinzantVec ⟨4 + r.val, by omega⟩ i‖ ^ 4 ≤ 72137 := by
      have h4 : ∀ z : ℂ, ‖z‖ ^ 4 = (Complex.normSq z) ^ 2 := fun z => by
        rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, ← Complex.normSq_eq_norm_sq]
      simp only [Fin.sum_univ_seven, Fin.sum_univ_four, vinzantVec, h4, Complex.normSq_apply]
      norm_num
    have hpt : ∀ r : Fin 7, rhs r ^ 2 ≤
        2 * matMeas vinzantVec Q ⟨4 + r.val, by omega⟩ ^ 2 +
        2 * (∑ i : Fin 4, ‖vinzantVec ⟨4 + r.val, by omega⟩ i‖ ^ 4) *
          ∑ i : Fin 4, matMeas vinzantVec Q ⟨i.val, by omega⟩ ^ 2 := fun r => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
        (fun i => ‖vinzantVec ⟨4 + r.val, by omega⟩ i‖ ^ 2)
        (fun i => matMeas vinzantVec Q ⟨i.val, by omega⟩)
      have hsq4 : ∑ i : Fin 4, (‖vinzantVec ⟨4 + r.val, by omega⟩ i‖ ^ 2) ^ 2 =
          ∑ i : Fin 4, ‖vinzantVec ⟨4 + r.val, by omega⟩ i‖ ^ 4 :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hsq4] at hcs
      dsimp only [rhs]
      nlinarith [sq_nonneg (matMeas vinzantVec Q ⟨4 + r.val, by omega⟩ +
        ∑ i : Fin 4, ‖vinzantVec ⟨4 + r.val, by omega⟩ i‖ ^ 2 *
          matMeas vinzantVec Q ⟨i.val, by omega⟩)]
    have hpart : (∑ i : Fin 4, matMeas vinzantVec Q ⟨i.val, by omega⟩ ^ 2) +
        (∑ r : Fin 7, matMeas vinzantVec Q ⟨4 + r.val, by omega⟩ ^ 2) =
        measNormSq (matMeas vinzantVec Q) := by
      unfold measNormSq; simp only [Fin.sum_univ_four, Fin.sum_univ_seven, fin_sum_11]
      change (matMeas vinzantVec Q 0 ^ 2 + matMeas vinzantVec Q 1 ^ 2 +
          matMeas vinzantVec Q 2 ^ 2 + matMeas vinzantVec Q 3 ^ 2) +
        (matMeas vinzantVec Q 4 ^ 2 + matMeas vinzantVec Q 5 ^ 2 +
          matMeas vinzantVec Q 6 ^ 2 + matMeas vinzantVec Q 7 ^ 2 +
          matMeas vinzantVec Q 8 ^ 2 + matMeas vinzantVec Q 9 ^ 2 +
          matMeas vinzantVec Q 10 ^ 2) = _
      ring
    have hdiag_nn : 0 ≤ ∑ i : Fin 4, matMeas vinzantVec Q ⟨i.val, by omega⟩ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    have htail_nn : 0 ≤ ∑ r : Fin 7, matMeas vinzantVec Q ⟨4 + r.val, by omega⟩ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hQerr_sq : froNormSq (fun j k => Q j k - QParam t j k) =
      (∑ i : Fin 4, matMeas vinzantVec Q ⟨i.val, by omega⟩ ^ 2) + 2 * ∑ p : Fin 12, w p ^ 2 := by
    have hsplit : froNormSq (fun j k => Q j k - QParam t j k) =
        (∑ i : Fin 4, ‖Q i i‖ ^ 2) + froNormSq (hermFrom12 w) := by
      unfold froNormSq
      have hre : ∀ i : Fin 4, (Q i i).im = 0 := fun i => by
        have := congrArg Complex.im (hQ i i); simp at this; linarith
      simp only [Fin.sum_univ_four, QParam, hermFrom12, w, x, sub_zero,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]
      simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        hQ 1 0, hQ 2 0, hQ 3 0, hQ 2 1, hQ 3 1, hQ 3 2]
      ring
    rw [hsplit, froNormSq_hermFrom12]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matMeas, quadForm_vinzantVec_basis i Q]
    have hre : (Q i i).im = 0 := by
      have := congrArg Complex.im (hQ i i); simp at this; linarith
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]; ring
  have hw_all : ∑ p : Fin 12, w p ^ 2 = ∑ j : Fin 7, w ⟨j.val, by omega⟩ ^ 2 := by
    simp only [fin_sum_12, Fin.sum_univ_seven, h7, h8, h9, h10, h11]; simp
  have hbound : froNormSq (fun j k => Q j k - QParam t j k) ≤
      (270 * measNorm (matMeas vinzantVec Q)) ^ 2 := by
    rw [hQerr_sq, hw_all, mul_pow, measNorm_sq]
    have hdiag_le : ∑ i : Fin 4, matMeas vinzantVec Q ⟨i.val, by omega⟩ ^ 2 ≤
        measNormSq (matMeas vinzantVec Q) := by
      unfold measNormSq; simp only [Fin.sum_univ_four, fin_sum_11]
      change matMeas vinzantVec Q 0 ^ 2 + matMeas vinzantVec Q 1 ^ 2 +
          matMeas vinzantVec Q 2 ^ 2 + matMeas vinzantVec Q 3 ^ 2 ≤ _
      nlinarith [sq_nonneg (matMeas vinzantVec Q 4), sq_nonneg (matMeas vinzantVec Q 5),
        sq_nonneg (matMeas vinzantVec Q 6), sq_nonneg (matMeas vinzantVec Q 7),
        sq_nonneg (matMeas vinzantVec Q 8), sq_nonneg (matMeas vinzantVec Q 9),
        sq_nonneg (matMeas vinzantVec Q 10)]
    have hmn_nn : 0 ≤ measNormSq (matMeas vinzantVec Q) :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [hw_sq, hrhs_sq, hdiag_le, hmn_nn]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), hbound⟩

/-! ## Section 5: Kernel-checked exact integer degree-6 SOS certificate (`S = 1000, c = 10⁹`) -/

/-- The 35 degree-3 monomials in 5 variables (ascending lex order for `vinzant_int_cert.txt`). -/
def mono3 (i : Fin 35) : Exp5 := match i.val with
  | 0 => ⟨0, 0, 0, 0, 3⟩
  | 1 => ⟨0, 0, 0, 1, 2⟩
  | 2 => ⟨0, 0, 0, 2, 1⟩
  | 3 => ⟨0, 0, 0, 3, 0⟩
  | 4 => ⟨0, 0, 1, 0, 2⟩
  | 5 => ⟨0, 0, 1, 1, 1⟩
  | 6 => ⟨0, 0, 1, 2, 0⟩
  | 7 => ⟨0, 0, 2, 0, 1⟩
  | 8 => ⟨0, 0, 2, 1, 0⟩
  | 9 => ⟨0, 0, 3, 0, 0⟩
  | 10 => ⟨0, 1, 0, 0, 2⟩
  | 11 => ⟨0, 1, 0, 1, 1⟩
  | 12 => ⟨0, 1, 0, 2, 0⟩
  | 13 => ⟨0, 1, 1, 0, 1⟩
  | 14 => ⟨0, 1, 1, 1, 0⟩
  | 15 => ⟨0, 1, 2, 0, 0⟩
  | 16 => ⟨0, 2, 0, 0, 1⟩
  | 17 => ⟨0, 2, 0, 1, 0⟩
  | 18 => ⟨0, 2, 1, 0, 0⟩
  | 19 => ⟨0, 3, 0, 0, 0⟩
  | 20 => ⟨1, 0, 0, 0, 2⟩
  | 21 => ⟨1, 0, 0, 1, 1⟩
  | 22 => ⟨1, 0, 0, 2, 0⟩
  | 23 => ⟨1, 0, 1, 0, 1⟩
  | 24 => ⟨1, 0, 1, 1, 0⟩
  | 25 => ⟨1, 0, 2, 0, 0⟩
  | 26 => ⟨1, 1, 0, 0, 1⟩
  | 27 => ⟨1, 1, 0, 1, 0⟩
  | 28 => ⟨1, 1, 1, 0, 0⟩
  | 29 => ⟨1, 2, 0, 0, 0⟩
  | 30 => ⟨2, 0, 0, 0, 1⟩
  | 31 => ⟨2, 0, 0, 1, 0⟩
  | 32 => ⟨2, 0, 1, 0, 0⟩
  | 33 => ⟨2, 1, 0, 0, 0⟩
  | 34 => ⟨3, 0, 0, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0⟩

/-- The 210 degree-6 monomials in 5 variables (ascending lex order). -/
def mono6 (i : Fin 210) : Exp5 := match i.val with
  | 0 => ⟨0, 0, 0, 0, 6⟩
  | 1 => ⟨0, 0, 0, 1, 5⟩
  | 2 => ⟨0, 0, 0, 2, 4⟩
  | 3 => ⟨0, 0, 0, 3, 3⟩
  | 4 => ⟨0, 0, 0, 4, 2⟩
  | 5 => ⟨0, 0, 0, 5, 1⟩
  | 6 => ⟨0, 0, 0, 6, 0⟩
  | 7 => ⟨0, 0, 1, 0, 5⟩
  | 8 => ⟨0, 0, 1, 1, 4⟩
  | 9 => ⟨0, 0, 1, 2, 3⟩
  | 10 => ⟨0, 0, 1, 3, 2⟩
  | 11 => ⟨0, 0, 1, 4, 1⟩
  | 12 => ⟨0, 0, 1, 5, 0⟩
  | 13 => ⟨0, 0, 2, 0, 4⟩
  | 14 => ⟨0, 0, 2, 1, 3⟩
  | 15 => ⟨0, 0, 2, 2, 2⟩
  | 16 => ⟨0, 0, 2, 3, 1⟩
  | 17 => ⟨0, 0, 2, 4, 0⟩
  | 18 => ⟨0, 0, 3, 0, 3⟩
  | 19 => ⟨0, 0, 3, 1, 2⟩
  | 20 => ⟨0, 0, 3, 2, 1⟩
  | 21 => ⟨0, 0, 3, 3, 0⟩
  | 22 => ⟨0, 0, 4, 0, 2⟩
  | 23 => ⟨0, 0, 4, 1, 1⟩
  | 24 => ⟨0, 0, 4, 2, 0⟩
  | 25 => ⟨0, 0, 5, 0, 1⟩
  | 26 => ⟨0, 0, 5, 1, 0⟩
  | 27 => ⟨0, 0, 6, 0, 0⟩
  | 28 => ⟨0, 1, 0, 0, 5⟩
  | 29 => ⟨0, 1, 0, 1, 4⟩
  | 30 => ⟨0, 1, 0, 2, 3⟩
  | 31 => ⟨0, 1, 0, 3, 2⟩
  | 32 => ⟨0, 1, 0, 4, 1⟩
  | 33 => ⟨0, 1, 0, 5, 0⟩
  | 34 => ⟨0, 1, 1, 0, 4⟩
  | 35 => ⟨0, 1, 1, 1, 3⟩
  | 36 => ⟨0, 1, 1, 2, 2⟩
  | 37 => ⟨0, 1, 1, 3, 1⟩
  | 38 => ⟨0, 1, 1, 4, 0⟩
  | 39 => ⟨0, 1, 2, 0, 3⟩
  | 40 => ⟨0, 1, 2, 1, 2⟩
  | 41 => ⟨0, 1, 2, 2, 1⟩
  | 42 => ⟨0, 1, 2, 3, 0⟩
  | 43 => ⟨0, 1, 3, 0, 2⟩
  | 44 => ⟨0, 1, 3, 1, 1⟩
  | 45 => ⟨0, 1, 3, 2, 0⟩
  | 46 => ⟨0, 1, 4, 0, 1⟩
  | 47 => ⟨0, 1, 4, 1, 0⟩
  | 48 => ⟨0, 1, 5, 0, 0⟩
  | 49 => ⟨0, 2, 0, 0, 4⟩
  | 50 => ⟨0, 2, 0, 1, 3⟩
  | 51 => ⟨0, 2, 0, 2, 2⟩
  | 52 => ⟨0, 2, 0, 3, 1⟩
  | 53 => ⟨0, 2, 0, 4, 0⟩
  | 54 => ⟨0, 2, 1, 0, 3⟩
  | 55 => ⟨0, 2, 1, 1, 2⟩
  | 56 => ⟨0, 2, 1, 2, 1⟩
  | 57 => ⟨0, 2, 1, 3, 0⟩
  | 58 => ⟨0, 2, 2, 0, 2⟩
  | 59 => ⟨0, 2, 2, 1, 1⟩
  | 60 => ⟨0, 2, 2, 2, 0⟩
  | 61 => ⟨0, 2, 3, 0, 1⟩
  | 62 => ⟨0, 2, 3, 1, 0⟩
  | 63 => ⟨0, 2, 4, 0, 0⟩
  | 64 => ⟨0, 3, 0, 0, 3⟩
  | 65 => ⟨0, 3, 0, 1, 2⟩
  | 66 => ⟨0, 3, 0, 2, 1⟩
  | 67 => ⟨0, 3, 0, 3, 0⟩
  | 68 => ⟨0, 3, 1, 0, 2⟩
  | 69 => ⟨0, 3, 1, 1, 1⟩
  | 70 => ⟨0, 3, 1, 2, 0⟩
  | 71 => ⟨0, 3, 2, 0, 1⟩
  | 72 => ⟨0, 3, 2, 1, 0⟩
  | 73 => ⟨0, 3, 3, 0, 0⟩
  | 74 => ⟨0, 4, 0, 0, 2⟩
  | 75 => ⟨0, 4, 0, 1, 1⟩
  | 76 => ⟨0, 4, 0, 2, 0⟩
  | 77 => ⟨0, 4, 1, 0, 1⟩
  | 78 => ⟨0, 4, 1, 1, 0⟩
  | 79 => ⟨0, 4, 2, 0, 0⟩
  | 80 => ⟨0, 5, 0, 0, 1⟩
  | 81 => ⟨0, 5, 0, 1, 0⟩
  | 82 => ⟨0, 5, 1, 0, 0⟩
  | 83 => ⟨0, 6, 0, 0, 0⟩
  | 84 => ⟨1, 0, 0, 0, 5⟩
  | 85 => ⟨1, 0, 0, 1, 4⟩
  | 86 => ⟨1, 0, 0, 2, 3⟩
  | 87 => ⟨1, 0, 0, 3, 2⟩
  | 88 => ⟨1, 0, 0, 4, 1⟩
  | 89 => ⟨1, 0, 0, 5, 0⟩
  | 90 => ⟨1, 0, 1, 0, 4⟩
  | 91 => ⟨1, 0, 1, 1, 3⟩
  | 92 => ⟨1, 0, 1, 2, 2⟩
  | 93 => ⟨1, 0, 1, 3, 1⟩
  | 94 => ⟨1, 0, 1, 4, 0⟩
  | 95 => ⟨1, 0, 2, 0, 3⟩
  | 96 => ⟨1, 0, 2, 1, 2⟩
  | 97 => ⟨1, 0, 2, 2, 1⟩
  | 98 => ⟨1, 0, 2, 3, 0⟩
  | 99 => ⟨1, 0, 3, 0, 2⟩
  | 100 => ⟨1, 0, 3, 1, 1⟩
  | 101 => ⟨1, 0, 3, 2, 0⟩
  | 102 => ⟨1, 0, 4, 0, 1⟩
  | 103 => ⟨1, 0, 4, 1, 0⟩
  | 104 => ⟨1, 0, 5, 0, 0⟩
  | 105 => ⟨1, 1, 0, 0, 4⟩
  | 106 => ⟨1, 1, 0, 1, 3⟩
  | 107 => ⟨1, 1, 0, 2, 2⟩
  | 108 => ⟨1, 1, 0, 3, 1⟩
  | 109 => ⟨1, 1, 0, 4, 0⟩
  | 110 => ⟨1, 1, 1, 0, 3⟩
  | 111 => ⟨1, 1, 1, 1, 2⟩
  | 112 => ⟨1, 1, 1, 2, 1⟩
  | 113 => ⟨1, 1, 1, 3, 0⟩
  | 114 => ⟨1, 1, 2, 0, 2⟩
  | 115 => ⟨1, 1, 2, 1, 1⟩
  | 116 => ⟨1, 1, 2, 2, 0⟩
  | 117 => ⟨1, 1, 3, 0, 1⟩
  | 118 => ⟨1, 1, 3, 1, 0⟩
  | 119 => ⟨1, 1, 4, 0, 0⟩
  | 120 => ⟨1, 2, 0, 0, 3⟩
  | 121 => ⟨1, 2, 0, 1, 2⟩
  | 122 => ⟨1, 2, 0, 2, 1⟩
  | 123 => ⟨1, 2, 0, 3, 0⟩
  | 124 => ⟨1, 2, 1, 0, 2⟩
  | 125 => ⟨1, 2, 1, 1, 1⟩
  | 126 => ⟨1, 2, 1, 2, 0⟩
  | 127 => ⟨1, 2, 2, 0, 1⟩
  | 128 => ⟨1, 2, 2, 1, 0⟩
  | 129 => ⟨1, 2, 3, 0, 0⟩
  | 130 => ⟨1, 3, 0, 0, 2⟩
  | 131 => ⟨1, 3, 0, 1, 1⟩
  | 132 => ⟨1, 3, 0, 2, 0⟩
  | 133 => ⟨1, 3, 1, 0, 1⟩
  | 134 => ⟨1, 3, 1, 1, 0⟩
  | 135 => ⟨1, 3, 2, 0, 0⟩
  | 136 => ⟨1, 4, 0, 0, 1⟩
  | 137 => ⟨1, 4, 0, 1, 0⟩
  | 138 => ⟨1, 4, 1, 0, 0⟩
  | 139 => ⟨1, 5, 0, 0, 0⟩
  | 140 => ⟨2, 0, 0, 0, 4⟩
  | 141 => ⟨2, 0, 0, 1, 3⟩
  | 142 => ⟨2, 0, 0, 2, 2⟩
  | 143 => ⟨2, 0, 0, 3, 1⟩
  | 144 => ⟨2, 0, 0, 4, 0⟩
  | 145 => ⟨2, 0, 1, 0, 3⟩
  | 146 => ⟨2, 0, 1, 1, 2⟩
  | 147 => ⟨2, 0, 1, 2, 1⟩
  | 148 => ⟨2, 0, 1, 3, 0⟩
  | 149 => ⟨2, 0, 2, 0, 2⟩
  | 150 => ⟨2, 0, 2, 1, 1⟩
  | 151 => ⟨2, 0, 2, 2, 0⟩
  | 152 => ⟨2, 0, 3, 0, 1⟩
  | 153 => ⟨2, 0, 3, 1, 0⟩
  | 154 => ⟨2, 0, 4, 0, 0⟩
  | 155 => ⟨2, 1, 0, 0, 3⟩
  | 156 => ⟨2, 1, 0, 1, 2⟩
  | 157 => ⟨2, 1, 0, 2, 1⟩
  | 158 => ⟨2, 1, 0, 3, 0⟩
  | 159 => ⟨2, 1, 1, 0, 2⟩
  | 160 => ⟨2, 1, 1, 1, 1⟩
  | 161 => ⟨2, 1, 1, 2, 0⟩
  | 162 => ⟨2, 1, 2, 0, 1⟩
  | 163 => ⟨2, 1, 2, 1, 0⟩
  | 164 => ⟨2, 1, 3, 0, 0⟩
  | 165 => ⟨2, 2, 0, 0, 2⟩
  | 166 => ⟨2, 2, 0, 1, 1⟩
  | 167 => ⟨2, 2, 0, 2, 0⟩
  | 168 => ⟨2, 2, 1, 0, 1⟩
  | 169 => ⟨2, 2, 1, 1, 0⟩
  | 170 => ⟨2, 2, 2, 0, 0⟩
  | 171 => ⟨2, 3, 0, 0, 1⟩
  | 172 => ⟨2, 3, 0, 1, 0⟩
  | 173 => ⟨2, 3, 1, 0, 0⟩
  | 174 => ⟨2, 4, 0, 0, 0⟩
  | 175 => ⟨3, 0, 0, 0, 3⟩
  | 176 => ⟨3, 0, 0, 1, 2⟩
  | 177 => ⟨3, 0, 0, 2, 1⟩
  | 178 => ⟨3, 0, 0, 3, 0⟩
  | 179 => ⟨3, 0, 1, 0, 2⟩
  | 180 => ⟨3, 0, 1, 1, 1⟩
  | 181 => ⟨3, 0, 1, 2, 0⟩
  | 182 => ⟨3, 0, 2, 0, 1⟩
  | 183 => ⟨3, 0, 2, 1, 0⟩
  | 184 => ⟨3, 0, 3, 0, 0⟩
  | 185 => ⟨3, 1, 0, 0, 2⟩
  | 186 => ⟨3, 1, 0, 1, 1⟩
  | 187 => ⟨3, 1, 0, 2, 0⟩
  | 188 => ⟨3, 1, 1, 0, 1⟩
  | 189 => ⟨3, 1, 1, 1, 0⟩
  | 190 => ⟨3, 1, 2, 0, 0⟩
  | 191 => ⟨3, 2, 0, 0, 1⟩
  | 192 => ⟨3, 2, 0, 1, 0⟩
  | 193 => ⟨3, 2, 1, 0, 0⟩
  | 194 => ⟨3, 3, 0, 0, 0⟩
  | 195 => ⟨4, 0, 0, 0, 2⟩
  | 196 => ⟨4, 0, 0, 1, 1⟩
  | 197 => ⟨4, 0, 0, 2, 0⟩
  | 198 => ⟨4, 0, 1, 0, 1⟩
  | 199 => ⟨4, 0, 1, 1, 0⟩
  | 200 => ⟨4, 0, 2, 0, 0⟩
  | 201 => ⟨4, 1, 0, 0, 1⟩
  | 202 => ⟨4, 1, 0, 1, 0⟩
  | 203 => ⟨4, 1, 1, 0, 0⟩
  | 204 => ⟨4, 2, 0, 0, 0⟩
  | 205 => ⟨5, 0, 0, 0, 1⟩
  | 206 => ⟨5, 0, 0, 1, 0⟩
  | 207 => ⟨5, 0, 1, 0, 0⟩
  | 208 => ⟨5, 1, 0, 0, 0⟩
  | 209 => ⟨6, 0, 0, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0⟩

/-- Target integer polynomial `P_int(t) = ∑_{16} |m_jk(QParam t)|²` coefficients on `mono6`. -/
def pIntList : List Int :=
  [97055167672276, (-155996892784584), 220541491279676, (-78276063366280), 36366228596760,
   4563335470548, 6194961157178, (-37437572623168), 12685063203528, (-150905597811824),
   49631918987932, (-7848003761844), (-3477691243380), 30623242115668, (-42476889574032),
   53024381516400, (-13647122300908), 13570402529002, (-5693905066968), 64527251837360,
   (-9140321540028), (-2056824656900), (-5992553930988), (-18290615717976), 10406123986408,
   (-7243582288240), (-729127550064), 3797327665584, (-25112478116720), 84269151838808,
   (-209917261199964), 81058305437300, (-42594130118772), 1962627054316, (-61358545000216),
   96836991383896, 84063013466012, 3737492811304, 15845403543564, 11272582155960,
   75726625702376, (-56551490961040), 2800221576540, (-8328644402464), (-31648130094784),
   18150127256748, (-11023447807056), 9828034637640, 7382458909744, (-1707720005560),
   (-20892357833540), 106456342053910, (-18982561465424), 15125551397334, 19939584042884,
   (-400330924292), (-74076226016988), (-1165411467376), 11948277910000, (-39598026040268),
   36786051527198, 9891013360596, 4927717083324, 6941272140620, 6305578343576,
   (-5981564260232), (-33604248835304), 1110340540344, (-17557338842060), 27063133587952,
   20694527501624, 7459794923288, (-6008936250304), 4571434049468, (-1645954142400),
   8564135170804, 7072166791970, 5527609659140, (-10104255699324), 5529287088560,
   (-1728655084640), (-1720719462360), 3255387302252, 1045094914284, (-70318185898216),
   46036093264632, (-69624919637368), 6543306607748, (-11708738505904), (-7960536639356),
   58043224205488, (-50033212124080), 28838570445196, (-14936902784404), 4082580820984,
   (-47548124181896), 43794550317584, (-4238111986548), (-7174143418164), 17847738006200,
   (-13531125195248), 6996384792432, (-7341079007376), (-4990377126696), 3939441029568,
   (-9081413431712), 27566816844344, 2741988533612, 21025998361320, 519839164444,
   (-22921974902024), (-19359579330344), 8574289117252, (-13987257738888), 2421211535376,
   954538126256, (-8751743149796), (-4125874188096), 1283755035808, 3248665249336,
   12133366426916, (-9239655698432), (-9878496276704), (-10151138662432), 22685740219360,
   (-23261460187992), 11799801603828, 7536238211172, (-3420374931288), 400214004136,
   (-14163751728840), 2749802484536, 2819042732952, (-2642394839848), (-3113086055160),
   (-1447286946208), 8605766121508, (-3883040704152), (-1364800033656), (-1715265250216),
   55780872506968, (-20186705851952), 23834171929224, 2654391182872, 5815503102634,
   (-35724525836280), 24482953834656, (-12843023776088), (-1112059312548), 20685676405360,
   (-7036511310796), 11013783819494, (-12103483835052), (-3962767754812), 4321960397148,
   (-25014615165896), (-3732680157336), (-6374251022352), (-1863454054552), 3905150643032,
   19371244488168, (-1883259326836), (-5963376017520), 1872856772040, 3385132539860,
   20332207893804, 3477336122040, 7079820131892, (-800728750368), (-6688513488352),
   3991823126424, (-9553100710712), 1180851245488, 3807070688640, 2449991864240,
   (-15943007174648), 1883222159328, (-8383506310876), (-2151118706688), 11634082051832,
   (-3967747323184), 5183843100512, (-7021174159588), (-2285070393664), 2736712814616,
   (-3434827107272), 4587618019240, (-730392819064), (-663250215632), 464492574032,
   900273179080, 2937216532384, (-4978776976880), 604722450096, (-763718626128),
   6061211155604, 511350483056, 1626541868088, (-4241390414128), (-727915455696),
   1405992258720, (-1733582075840), 782144227664, 694617862096, 860039032368,
   (-1159237988768), (-258212264288), 505422868608, 163132045184, 86085632784]

def pIntVec (k : Fin 210) : ℤ := pIntList.getD k.val 0

/-- Coefficients of `(∑ tᵢ²)³` on `mono6`. -/
def s6List : List Int :=
  [1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 6, 0, 3, 0, 0, 0, 0, 3, 0, 3, 0, 0, 1, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 6, 0, 3, 0, 0, 0, 0, 6, 0,
   6, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 6, 0, 3, 0, 0, 0, 0, 6,
   0, 6, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 6, 0, 0, 0, 3, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 1]

def s6Vec (k : Fin 210) : ℤ := s6List.getD k.val 0

/-- Target certificate coefficients `1000 * P_int - 10⁹ * (∑ tᵢ²)³`. -/
def targetVec (k : Fin 210) : ℤ := 1000 * pIntVec k - 1000000000 * s6Vec k

/-- Lower-triangular `35 × 35` integer Cholesky factor `L` (only entries `j ≤ i` stored). -/
def certLList : Nat → List Int
  | 0 =>
    [311536774]
  | 1 =>
    [(-250366740), 360721210]
  | 2 =>
    [44518320, (-86874792), 216375163]
  | 3 =>
    [10738555, (-20242706), 208085, 75298261]
  | 4 =>
    [(-60085319), (-66146112), (-52896615), (-57541827), 197847329]
  | 5 =>
    [48660297, (-120622694), (-19320629), (-17194099), (-99392969), 179836159]
  | 6 =>
    [(-36543786), 30083700, (-6235391), (-9776390), (-22051008), (-22287220), 80348791]
  | 7 =>
    [(-36295874), (-45997272), (-8930454), (-13967060), (-49255852), 10213113, 2776490,
     72022427]
  | 8 =>
    [(-3643961), (-4121615), 1976107, 24350748, 47017880, (-7967133), (-8467437), (-18469889),
     63565142]
  | 9 =>
    [1279834, 37060804, 16726056, 19726390, (-21050513), (-13235411), (-55274), (-32591020),
     (-6901155), 5018498]
  | 10 =>
    [(-40304196), 11209646, 27966269, 29711750, 20302933, (-31413056), 24452545, 16349758,
     (-6329405), (-10452791), 133816447]
  | 11 =>
    [89877636, (-204830688), (-24817481), (-122411297), 20636610, 125508540, 49855180,
     75781534, (-39569364), 2606649, (-70608556), 106492923]
  | 12 =>
    [(-38045529), 36023774, (-57135696), 28300458, (-25447167), (-5729343), 2004469,
     (-3357798), (-2229926), (-36632710), (-25664162), (-12333762), 42319830]
  | 13 =>
    [(-106527970), 16494748, 5222537, 1940518, 4550326, 127424890, 6281317, 28218797, 59611974,
     24514677, (-11873061), (-12987254), 13094513, 39971282]
  | 14 =>
    [23243775, 2458656, 63778690, 57186832, 14548964, (-111729609), 9196234, (-31445847),
     48151183, (-22069957), 32201336, (-24084520), (-2767470), (-25226262), 29701812]
  | 15 =>
    [(-1261073), 34961619, 8864693, 21576152, (-36600778), 19893113, (-1534690), (-44159177),
     23469539, 7724345, (-28206687), 4870068, (-10512001), (-12850979), (-6205060), 7245965]
  | 16 =>
    [(-40834837), (-344301), (-20888716), 6679107, 14498260, (-16213773), (-7444569),
     (-25148177), 2093078, (-2214412), (-3414043), 26745708, (-10434128), (-25871955),
     16478355, 2929960, 20094761]
  | 17 =>
    [(-16455), 21517176, 28023599, 30083327, 8584042, (-23388350), 10930354, (-13081046),
     31477442, 5096542, 14948096, (-36874809), 21799754, 3499760, 3359071, (-8243325),
     (-111675), 17357016]
  | 18 =>
    [15215132, (-395823), (-18686833), 3098599, (-27885797), 21218125, (-9523418), 3476962,
     17968165, 4335273, (-38950971), 17400073, 1195515, (-17586350), 2439876, 946449,
     (-421594), 2826214, 10779181]
  | 19 =>
    [6846848, (-2759310), (-5778320), (-4212926), (-6845109), 17956907, (-5447279), 10079833,
     7880780, 3863958, (-16601504), (-1137921), 2628376, 3267395, 4283577, (-380310),
     (-3315208), 561370, 2294113, 5682245]
  | 20 =>
    [(-112856959), (-56735998), (-38188417), 5792779, 25486209, (-59767049), 930679,
     (-70054526), (-64697417), 6019598, (-51421248), 3965289, (-19356294), (-11784795),
     18694999, (-29152966), 14012284, (-7082686), 23139088, 15152603, 74846499]
  | 21 =>
    [48881214, (-36382218), (-63804860), 10239233, (-36665930), (-19862535), (-54844465),
     (-22483852), (-18125288), 11571499, 31176496, (-40985974), 29556180, (-10876029),
     (-20884289), (-11188995), 7132173, 3758567, (-9151182), (-5998696), (-41843997), 53911898]
  | 22 =>
    [(-3505502), 29103259, (-23981858), (-44469889), 12698006, (-38145), 16496052, 1559066,
     (-10440402), 17969415, 5201638, (-5247147), (-11372263), (-2208751), 5238825, (-6337641),
     (-3201793), (-8849636), 2794993, 5959893, (-20457472), (-5162761), 15005557]
  | 23 =>
    [37743893, 1764619, 10619442, 25299758, (-95982237), (-53577349), (-17266185), 82381126,
     11239744, (-17054831), 14110468, (-2402780), (-423187), (-11002291), 1969605, 11308586,
     3821558, 14124318, 3851150, (-4807458), (-7607319), (-13061954), 212095, 12517278]
  | 24 =>
    [278499, (-14695169), (-7272946), (-11844501), 45011278, 7508005, 915466, 24251686,
     25042216, 12497429, (-19029096), 18544371, (-10213082), 16135385, (-7195917), (-1974585),
     (-7176972), (-8884233), (-2491941), 3071011, 9625067, (-2530259), (-6416247), (-10760156),
     11194643]
  | 25 =>
    [(-1410873), 27756604, 16877627, (-2176678), 15331677, 13404874, 9253818, (-33392733),
     (-10568173), 8552436, 6087643, 74158, 5835422, 6217427, (-2029063), 1377289, (-4932191),
     (-5396688), (-6492015), (-1058561), (-12704184), 3543746, 375745, (-4219509), (-1291911),
     1801533]
  | 26 =>
    [(-7367704), 37891565, 16137455, (-3141249), (-39528448), 63303658, (-6039618), 58419560,
     34227717, 17321460, (-26872172), (-51564039), 26847321, 62827506, (-3444690), (-2459725),
     (-17505780), (-13599469), (-8009625), 5290474, (-7977157), 25439909, (-7782760),
     (-6336863), 8359844, 3567733, 8358029]
  | 27 =>
    [11826745, 3191047, 39277763, 4993166, 6010119, (-32124697), 14353655, (-20052515),
     (-6984115), (-8582964), 18948353, (-6596992), (-33736812), 4512883, 27161409, 6888525,
     (-12727149), (-20696239), 1020701, 4888582, 3797897, (-21102678), 7121606, 1135281,
     10837977, 2129224, (-2727902), 9571745]
  | 28 =>
    [(-2113067), (-536065), (-6804477), (-20183787), 17709184, 16637924, (-1784851),
     (-30389881), 1048526, (-38900), 1308321, 18963488, (-7822211), (-9348955), (-22051753),
     14166404, (-4642789), (-10332824), (-16536245), (-2840508), (-20464376), 12828591,
     1474840, (-6058858), 295809, 1643883, (-2591022), (-2775686), 2947151]
  | 29 =>
    [4052652, (-5616175), (-3750130), (-626), 2395787, (-17890381), 1712511, (-15220475),
     (-9439665), (-7808427), 9709956, 15139346, (-4187221), (-14682162), (-5139384), 7027469,
     243919, (-2043177), 1337447, (-9961225), (-11477694), (-717234), 247849, 1261139, 7698052,
     2618114, (-1853144), 2952095, 1215734, 3228652]
  | 30 =>
    [22460920, (-34388), 10477200, 17205590, (-4752888), (-6249452), (-1883427), 5214633,
     15684810, (-24811069), 21615432, 10711893, (-6575186), (-4447729), 1232796, 27846000,
     (-1071686), 18407954, (-380000), (-9815067), (-18984237), (-32638927), (-1427071),
     14354013, 4725283, (-365249), (-1941984), (-110774), 963555, 2706674, 2713280]
  | 31 =>
    [(-2840720), (-7457317), (-267639), 1569665, 7314893, 8186532, 2449376, 8707051, 11645954,
     (-495960), (-10287693), 10427019, (-522968), 2703365, (-3444392), 1595908, 1843768,
     6109905, 349393, (-1943213), 16515449, (-8138565), (-7594566), (-1609491), (-1970339),
     (-2410113), (-811250), (-2206542), (-1623116), (-2542825), (-919269), 2846769]
  | 32 =>
    [(-6614768), 10192307, 6747688, (-7311744), 4333318, 10817990, 3846255, (-10534315),
     (-7138459), 5836965, (-2439542), (-5683657), 6400872, 2408395, 2297077, (-8758537),
     (-1788042), (-9044554), (-2243953), 2963852, 358129, 11383749, 2129160, (-5253952),
     (-4495768), 1639128, 970773, 395568, (-717029), (-436528), (-981470), (-552850), 476080]
  | 33 =>
    [(-5517121), (-499880), (-10967152), (-9512259), 5303317, 9239881, (-3588717), 2524033,
     6887677, 7130570, (-6162859), 7284948, 3280649, (-5796054), (-8588551), (-5106697),
     3490726, (-337587), (-4326547), 1271330, 8361617, 9947927, 1375551, (-5135597),
     (-10913924), (-2672299), 81472, (-4769910), 864567, (-4636740), (-1064424), 717348,
     291848, 1165350]
  | 34 =>
    [(-1468366), 1698870, 734943, (-2049900), (-318979), 1036140, 788489, (-309284),
     (-2529971), 2351381, (-1168546), (-2394491), 827198, 689859, 538702, (-3450803),
     (-395333), (-3117133), 10337, 1362167, (-35588), 4848885, 1068305, (-1882775), (-264649),
     168617, 472812, 748413, 199217, 229972, (-45201), (-961565), 283310, (-82887), 314982]
  | _ => []

def certL (i j : Fin 35) : ℤ := (certLList i.val).getD j.val 0

/-- Symmetric diagonally dominant `35 × 35` integer remainder `E`. -/
def certEList : Nat → List Int
  | 0 =>
    [5117948924, 104204760, (-49586496), 147586710, 134436906, (-139217062), (-139068832),
     60564936, (-30248096), 98242902, 142143704, 100183834, (-84042377), (-132264282),
     (-71345688), (-27024708), (-143431430), (-21138066), 116941302, 25175105, (-18797734),
     (-138915722), (-139929778), 103665588, (-138550241), 46468991, 121628250, (-3205896),
     (-32763389), (-11443732), 104670180, (-39576699), (-3306192), 61272942, (-62554176)]
  | 1 =>
    [104204760, 4943357932, 124566840, (-12578986), (-90735356), (-49773360), 128661870,
     (-117890146), (-103028516), 39408283, (-184598798), 6321728, (-46341039), (-16853452),
     (-10355977), 202166741, 226708614, (-90544556), (-200765782), 24164037, (-9557994),
     222437272, 123669657, (-196214893), 118188811, (-121128378), (-38653446), 84021782,
     (-65726767), (-100852583), 3134259, 67205142, 94634672, (-17764834), 69947406]
  | 2 =>
    [(-49586496), 124566840, 4977285659, 8386393, (-26713303), 50911215, 74256805, 28596686,
     102895794, (-63251417), (-61621280), (-4008079), 12075499, 88936830, 74704798,
     (-82498414), 34921941, 43120563, 117127953, (-41140118), (-78081371), (-33340909),
     35445294, 62020878, (-13460531), (-9425862), 121856619, (-48843184), (-74988639),
     (-40345158), 90730130, (-71504720), 30795110, (-3915479), (-59476236)]
  | 3 =>
    [147586710, (-12578986), 8386393, 5038496193, (-90184791), 8091353, (-14134545),
     (-28120388), (-8761497), 12764554, 3230346, (-26476069), 7319661, (-31160440), 69115648,
     14972381, (-13369956), (-5486995), 26042956, 6896797, (-75160791), 25150937, (-4584577),
     47327666, 8877889, (-12208352), 14935192, 42542373, (-12461162), 37102476, 25308848,
     29911949, (-17541510), (-6567310), (-5518551)]
  | 4 =>
    [134436906, (-90735356), (-26713303), (-90184791), 4968040380, 114346524, (-3135514),
     (-41835210), (-83548885), 12887443, 50553618, (-89386608), (-6514299), 56623054, 12559085,
     14240916, 20972093, 28221398, (-2717453), 55865793, (-6794450), 32717481, 45170147,
     (-74290776), 21557642, (-24849848), (-20372912), (-114650458), 36327249, 18552914,
     (-113826802), 26453927, 21667775, (-34544516), 25637265]
  | 5 =>
    [(-139217062), (-49773360), 50911215, 8091353, 114346524, 4773990301, (-104222198),
     85093113, 82153593, (-32520996), 35017690, (-1790558), 1140114, 6130013, (-12952258),
     (-169897524), (-5819071), 68449993, (-37479494), 23131178, 53811219, (-48361885),
     (-33271349), 594762, (-62998978), 141842014, (-27575262), 11494091, 74348134, 22583490,
     91456984, 32170163, (-23805029), (-83670691), (-24741869)]
  | 6 =>
    [(-139068832), 128661870, 74256805, (-14134545), (-3135514), (-104222198), 5115463756,
     (-18678611), (-18546192), (-25205022), 16312021, (-129586359), (-35108324), (-21522010),
     85498013, 53456491, 8707455, 28192771, (-68051344), 450312, 79146828, (-30816020),
     41842979, (-49458390), 51555576, 27114124, (-15084917), 38419807, (-44429553), 2534278,
     (-42546175), (-25212300), 43174872, 18105022, (-2684524)]
  | 7 =>
    [60564936, (-117890146), 28596686, (-28120388), (-41835210), 85093113, (-18678611),
     4973386118, 57511146, (-159405), (-68656049), 75597426, 24047704, 18337107, (-46098010),
     (-31331537), (-58115707), 1153717, (-26872701), (-40063192), (-26102352), 13841567,
     (-1151340), (-1736761), (-18413198), 59233943, (-48301733), 38132707, 44245632, 28183910,
     18134886, 14041450, (-50596626), (-19870566), (-25384256)]
  | 8 =>
    [(-30248096), (-103028516), 102895794, (-8761497), (-83548885), 82153593, (-18546192),
     57511146, 4939881662, (-11299509), (-1073463), 65360551, (-37118691), (-6824636),
     49765531, (-21659788), (-6137480), 9040194, 534757, 7730338, (-26646043), 29548752,
     (-26728108), 83644629, (-12147023), (-67469306), 8162163, (-5029479), (-41443759),
     34826408, (-45963098), (-3968128), (-380808), (-6409708), 25145178]
  | 9 =>
    [98242902, 39408283, (-63251417), 12764554, 12887443, (-32520996), (-25205022), (-159405),
     (-11299509), 4981375197, (-30618272), 9063562, (-15369812), (-32178955), (-28498813),
     9863582, 13441744, (-23410739), 21836868, 16704123, (-70252800), 42794726, 22099000,
     25207692, 40005732, (-31376182), 51953483, (-16812571), (-25821780), (-28230993), 6449601,
     (-10469648), 15370195, 21864063, 11190858]
  | 10 =>
    [142143704, (-184598798), (-61621280), 3230346, 50553618, 35017690, 16312021, (-68656049),
     (-1073463), (-30618272), 4970055214, 63142404, (-14827245), (-16730915), 44168800,
     22381889, 82841613, (-99016194), (-26356857), 3814407, 75703214, 71778303, 35359940,
     (-31915436), (-10502565), 17461286, (-134003060), 18172046, 6290357, 35495565, 38653500,
     41474057, (-58862821), 42862179, (-9503667)]
  | 11 =>
    [100183834, 6321728, (-4008079), (-26476069), (-89386608), (-1790558), (-129586359),
     75597426, 65360551, 9063562, 63142404, 4874448668, 26218698, 53422187, (-79151183),
     (-69341408), (-141784735), 149138951, 88716984, 43398837, (-181256316), (-89582323),
     (-3899261), 32071234, (-97257439), 140244816, 120330669, (-112124154), 41412082,
     (-55267828), 100504049, (-21099838), (-29456082), (-60775432), (-88636615)]
  | 12 =>
    [(-84042377), (-46341039), 12075499, 7319661, (-6514299), 1140114, (-35108324), 24047704,
     (-37118691), (-15369812), (-14827245), 26218698, 4999206264, 277713, (-13087184),
     26963627, (-18635177), (-59362576), (-19984835), 5611023, 75019976, 70834551, (-4002300),
     8298266, 13655920, (-19456981), (-52348754), 33055932, (-15027190), 44985591, (-49268208),
     39560212, 23304991, 27940434, 32331015]
  | 13 =>
    [(-132264282), (-16853452), 88936830, (-31160440), 56623054, 6130013, (-21522010),
     18337107, (-6824636), (-32178955), (-16730915), 53422187, 277713, 5161542486, (-54561978),
     (-78812408), 92427603, 39639081, (-146163745), 28594351, (-51383216), 71376506, 12443020,
     (-128758801), 11350376, 30679338, 18105736, 9886773, 27887413, 11916383, 4370183,
     75069929, 30459071, (-75472176), 15629843]
  | 14 =>
    [(-71345688), (-10355977), 74704798, 69115648, 12559085, (-12952258), 85498013,
     (-46098010), 49765531, (-28498813), 44168800, (-79151183), (-13087184), (-54561978),
     5245407795, 12965832, (-3244735), 26896935, 38310282, (-74289100), 73774820, (-29074209),
     (-46029318), 81126164, 37302005, (-76898370), (-84056645), 46958909, (-73520637),
     52160362, (-28192073), (-64148653), (-12808028), 31711663, 11699271]
  | 15 =>
    [(-27024708), 202166741, (-82498414), 14972381, 14240916, (-169897524), 53456491,
     (-31331537), (-21659788), 9863582, 22381889, (-69341408), 26963627, (-78812408), 12965832,
     4993918503, 32670993, 20152109, (-31761229), (-1950145), (-13913210), (-20530498),
     26711829, (-31343694), 24924411, (-11171), (-3479410), 18579739, (-14541191), 7551886,
     17632168, (-27377708), 32074088, (-20164867), 17238049]
  | 16 =>
    [(-143431430), 226708614, 34921941, (-13369956), 20972093, (-5819071), 8707455,
     (-58115707), (-6137480), 13441744, 82841613, (-141784735), (-18635177), 92427603,
     (-3244735), 32670993, 5023649884, 31399118, (-28861429), (-18386773), 40440202,
     (-53902029), 49906817, (-125118091), 37160773, 11003084, (-38643037), (-2482107),
     24019754, (-12415111), (-43979385), (-23283089), 6904758, (-23387867), 28098402]
  | 17 =>
    [(-21138066), (-90544556), 43120563, (-5486995), 28221398, 68449993, 28192771, 1153717,
     9040194, (-23410739), (-99016194), 149138951, (-59362576), 39639081, 26896935, 20152109,
     31399118, 4954815705, 16438816, 17335552, 56519290, (-7231816), (-10290763), (-29628270),
     57311350, (-20799430), 3768713, 16427586, (-24000619), 29502701, (-44504245), 21516018,
     31664261, 24991609, 15944622]
  | 18 =>
    [116941302, (-200765782), 117127953, 26042956, (-2717453), (-37479494), (-68051344),
     (-26872701), 534757, 21836868, (-26356857), 88716984, (-19984835), (-146163745), 38310282,
     (-31761229), (-28861429), 16438816, 4998566316, (-11393390), 20006170, 1722488,
     (-41961945), (-1738944), (-11547637), 1370542, (-78196041), 47603288, (-4248744),
     20713343, 37563893, (-4967339), (-7124186), (-40373422), (-939348)]
  | 19 =>
    [25175105, 24164037, (-41140118), 6896797, 55865793, 23131178, 450312, (-40063192),
     7730338, 16704123, 3814407, 43398837, 5611023, 28594351, (-74289100), (-1950145),
     (-18386773), 17335552, (-11393390), 4994278851, (-22374151), 13801712, 3947467,
     (-91114398), (-3087196), 41226097, (-5091898), (-20331728), 46609796, 3536728, (-5221151),
     5892359, 10805043, (-4469170), 721632]
  | 20 =>
    [(-18797734), (-9557994), (-78081371), (-75160791), (-6794450), 53811219, 79146828,
     (-26102352), (-26646043), (-70252800), 75703214, (-181256316), 75019976, (-51383216),
     73774820, (-13913210), 40440202, 56519290, 20006170, (-22374151), 5023071524, 51417712,
     87089244, (-59712305), 85041922, (-97992902), (-73468729), (-36493816), 77204855,
     (-59126778), (-98475779), 4430499, 41503608, (-38614041), 29294228]
  | 21 =>
    [(-138915722), 222437272, (-33340909), 25150937, 32717481, (-48361885), (-30816020),
     13841567, 29548752, 42794726, 71778303, (-89582323), 70834551, 71376506, (-29074209),
     (-20530498), (-53902029), (-7231816), 1722488, 13801712, 51417712, 4894887846,
     (-37517036), 47755542, (-68065152), 65899118, 23470100, 9893381, 7844034, 62980598,
     (-57049396), (-2521222), (-54751668), 5514634, 41653391]
  | 22 =>
    [(-139929778), 123669657, 35445294, (-4584577), 45170147, (-33271349), 41842979,
     (-1151340), (-26728108), 22099000, 35359940, (-3899261), (-4002300), 12443020,
     (-46029318), 26711829, 49906817, (-10290763), (-41961945), 3947467, 87089244, (-37517036),
     5006617352, (-68934589), 8380907, 44750099, (-21908603), (-27016358), 46048205,
     (-22513736), (-35979593), (-22918321), 18176818, 180572, 15735275]
  | 23 =>
    [103665588, (-196214893), 62020878, 47327666, (-74290776), 594762, (-49458390), (-1736761),
     83644629, 25207692, (-31915436), 32071234, 8298266, (-128758801), 81126164, (-31343694),
     (-125118091), (-29628270), (-1738944), (-91114398), (-59712305), 47755542, (-68934589),
     5165677575, (-58800082), 15858591, (-61227319), 134773271, (-10312860), 44400809,
     77741260, (-31362959), (-93036244), 19508582, (-45909495)]
  | 24 =>
    [(-138550241), 118188811, (-13460531), 8877889, 21557642, (-62998978), 51555576,
     (-18413198), (-12147023), 40005732, (-10502565), (-97257439), 13655920, 11350376,
     37302005, 24924411, 37160773, 57311350, (-11547637), (-3087196), 85041922, (-68065152),
     8380907, (-58800082), 4989303700, (-2670742), (-25512632), 26437494, 2954930, 6087551,
     (-18102210), 13767940, (-3826938), (-27244505), 274421]
  | 25 =>
    [46468991, (-121128378), (-9425862), (-12208352), (-24849848), 141842014, 27114124,
     59233943, (-67469306), (-31376182), 17461286, 140244816, (-19456981), 30679338,
     (-76898370), (-11171), 11003084, (-20799430), 1370542, 41226097, (-97992902), 65899118,
     44750099, 15858591, (-2670742), 4991390024, 72487749, (-49889499), (-20169590),
     (-15687755), 21810749, (-17860921), 30800148, 4067069, 15606573]
  | 26 =>
    [121628250, (-38653446), 121856619, 14935192, (-20372912), (-27575262), (-15084917),
     (-48301733), 8162163, 51953483, (-134003060), 120330669, (-52348754), 18105736,
     (-84056645), (-3479410), (-38643037), 3768713, (-78196041), (-5091898), (-73468729),
     23470100, (-21908603), (-61227319), (-25512632), 72487749, 5107349258, 103178209,
     46070075, 18171199, (-28547488), 30452322, 28036740, (-21133430), (-740064)]
  | 27 =>
    [(-3205896), 84021782, (-48843184), 42542373, (-114650458), 11494091, 38419807, 38132707,
     (-5029479), (-16812571), 18172046, (-112124154), 33055932, 9886773, 46958909, 18579739,
     (-2482107), 16427586, 47603288, (-20331728), (-36493816), 9893381, (-27016358), 134773271,
     26437494, (-49889499), 103178209, 4975654349, (-27994839), (-65425650), 12412933,
     (-36839844), (-16265717), 10541062, (-2040288)]
  | 28 =>
    [(-32763389), (-65726767), (-74988639), (-12461162), 36327249, 74348134, (-44429553),
     44245632, (-41443759), (-25821780), 6290357, 41412082, (-15027190), 27887413, (-73520637),
     (-14541191), 24019754, (-24000619), (-4248744), 46609796, 77204855, 7844034, 46048205,
     (-10312860), 2954930, (-20169590), 46070075, (-27994839), 4945350076, (-10362529),
     (-36334775), (-31222638), 7265360, 2016355, 21153294]
  | 29 =>
    [(-11443732), (-100852583), (-40345158), 37102476, 18552914, 22583490, 2534278, 28183910,
     34826408, (-28230993), 35495565, (-55267828), 44985591, 11916383, 52160362, 7551886,
     (-12415111), 29502701, 20713343, 3536728, (-59126778), 62980598, (-22513736), 44400809,
     6087551, (-15687755), 18171199, (-65425650), (-10362529), 4997175016, 12081485,
     (-15347256), (-19222268), 25194151, 5385567]
  | 30 =>
    [104670180, 3134259, 90730130, 25308848, (-113826802), 91456984, (-42546175), 18134886,
     (-45963098), 6449601, 38653500, 100504049, (-49268208), 4370183, (-28192073), 17632168,
     (-43979385), (-44504245), 37563893, (-5221151), (-98475779), (-57049396), (-35979593),
     77741260, (-18102210), 21810749, (-28547488), 12412933, (-36334775), 12081485, 5052023833,
     (-14210108), (-21619332), 26613291, (-15822347)]
  | 31 =>
    [(-39576699), 67205142, (-71504720), 29911949, 26453927, 32170163, (-25212300), 14041450,
     (-3968128), (-10469648), 41474057, (-21099838), 39560212, 75069929, (-64148653),
     (-27377708), (-23283089), 21516018, (-4967339), 5892359, 4430499, (-2521222), (-22918321),
     (-31362959), 13767940, (-17860921), 30452322, (-36839844), (-31222638), (-15347256),
     (-14210108), 5022606337, 13316976, 2834468, (-9245359)]
  | 32 =>
    [(-3306192), 94634672, 30795110, (-17541510), 21667775, (-23805029), 43174872, (-50596626),
     (-380808), 15370195, (-58862821), (-29456082), 23304991, 30459071, (-12808028), 32074088,
     6904758, 31664261, (-7124186), 10805043, 41503608, (-54751668), 18176818, (-93036244),
     (-3826938), 30800148, 28036740, (-16265717), 7265360, (-19222268), (-21619332), 13316976,
     5037041724, 2741388, 9185823]
  | 33 =>
    [61272942, (-17764834), (-3915479), (-6567310), (-34544516), (-83670691), 18105022,
     (-19870566), (-6409708), 21864063, 42862179, (-60775432), 27940434, (-75472176), 31711663,
     (-20164867), (-23387867), 24991609, (-40373422), (-4469170), (-38614041), 5514634, 180572,
     19508582, (-27244505), 4067069, (-21133430), 10541062, 2016355, 25194151, 26613291,
     2834468, 2741388, 4979941719, (-4379649)]
  | 34 =>
    [(-62554176), 69947406, (-59476236), (-5518551), 25637265, (-24741869), (-2684524),
     (-25384256), 25145178, 11190858, (-9503667), (-88636615), 32331015, 15629843, 11699271,
     17238049, 28098402, 15944622, (-939348), 721632, 29294228, 41653391, 15735275,
     (-45909495), 274421, 15606573, (-740064), (-2040288), 21153294, 5385567, (-15822347),
     (-9245359), 9185823, (-4379649), 5003435030]
  | _ => []

def certE (i j : Fin 35) : ℤ := (certEList i.val).getD j.val 0

/-- Exact integer Gram matrix `G = L Lᵀ + E` matching `1000 * P_int - 10⁹ * (∑ tᵢ²)³`. -/
def certGList : Nat → List Int
  | 0 =>
    [97055166672276000, (-77998446392292000), 13869093747113184, 3345454929708280,
     (-18718786311584000), 15159471810044816, (-11384733339255196), (-11307499434905540),
     (-1135227884769910), 398715453858418, (-12556239058360000), 28000188874370098,
     (-11852581453825823), (-33187380246833062), 7241290607736162, (-392870641223210),
     (-12721553529227268), (-5126358754236), 4740073256205470, 2133044963163457,
     (-35159092949108000), 15228295579847914, (-1092092924260326), 11758610767086770,
     86762541471985, (-439538776474711), (-2295310614318646), 3684465981014734,
     (-658298109189247), 1262550118780916, 6997402662542260, (-884988784213979),
     (-2060743486784624), (-1718786016834712), (-457450069245460)]
  | 1 =>
    [(-77998446392292000), 192803300785449632, (-42483486612848280), (-9990550422233946),
     (-8816940208280816), (-55694084110234880), 20001177362016510, (-7504912081598506),
     (-574427416725526), 13048190235539963, 14134387045033902, (-96389144338397392),
     22519874367010961, 32621066008069428, (-4932578815105717), 12927128447317751,
     10099488571505784, 7765821456665104, (-3952144949781292), (-2709564630836583),
     7789751052468086, (-25362067673428868), 11375824032896527, (-8813280140664723),
     (-5370585911368939), 10365631332806482, 15512919168705164, (-1809945171432648),
     335671615026163, (-3040522812018813), (-5635871795636021), (-1978790538735628),
     5332699308382462, 1200986262735906, 980448520526946]
  | 2 =>
    [13869093747113184, (-42483486612848280), 56347326441227892, 2281667735274000,
     (-8373981456421924), 8464841926644376, (-5589566808986848), 447843692838428,
     623422001089795, 456429450801823, 3283095192241215, 16425938274875934,
     (-17186026430939237), (-5045396675417455), 14621303104239716, (-1175324919644063),
     (-6307786557392215), 4193578106209208, (-3331627263188770), (-705760320437398),
     (-8358299220994806), (-8468979867943953), (-7873477030291328), 3824777353775436,
     (-284646831819201), 1177740388932611, (-128075054379976), 8748017596638361,
     (-1519819552507350), (-143113736821108), 3269915822915426, 463478277507787,
     280099212493350, (-2575205292693015), (-53934813405687)]
  | 3 =>
    [3345454929708280, (-9990550422233946), 2281667735274000, 6194960157178000,
     (-3650059794694886), 1665564928064848, (-1738845621690000), (-512209636247676),
     1878281932986661, 752375925239350, 1583340076763105, (-4111038628446763), 981313527158000,
     (-1330650467901035), 4519175165205439, 905231472816429, 67040941172082, 1835310922664486,
     400831753065788, (-189047221424589), 364809138921426, 2019107777339328,
     (-3980268319678000), 2276831782312675, (-592923047287023), (-737407610989954),
     (-1079318914611732), 446556597940847, (-1533059863558409), 156378760357450,
     1539625110894366, 238588430723401, (-826510457004196), (-767665650697704),
     (-204358835121646)]
  | 4 =>
    [(-18718786311584000), (-8816940208280816), (-8373981456421924), (-3650059794694886),
     53238237985479080, (-12598304820647584), (-3264525368823817), (-3245667987342418),
     8288223356298673, (-8712959350008398), 2508107746725062, 20587855690733688,
     (-3737684015446905), 5822058032996321, (-5345078094864870), (-11188612803392986),
     6065404765673199, (-2937362144786165), (-5594983200390676), (-1035090866977258),
     17263001335657230, (-4998880412094130), 4625266161600124, (-23391932666370640),
     10926924193931968, 514593327418825, (-10557150271588910), (-2097579823470753),
     5187483489693642, 800388533695101, (-3831892718287908), 2035025966579938, 644405632746173,
     2541288141206609, (-8176529045157)]
  | 5 =>
    [15159471810044816, (-55694084110234880), 8464841926644376, 1665564928064848,
     (-12598304820647584), 59806593701821830, (-6934773515296119), 10927212326841364,
     (-6243049925727236), (-5358364866421360), (-12031716614591278), 52184782979815528,
     (-4080368256918427), 15155740615632372, (-22920129643856672), 2394578060426113,
     (-6013610648837842), (-8714214085088778), 7683320048695696, 4759740218831962,
     (-11291208050753132), 7896124775467943, (-3722080418356365), 888409956579499,
     (-993297709128443), (-2818569905522751), 10126264334682730, (-7028689516455757),
     1672279988101911, (-2508354720153854), (-52631403111110), 1484658935469688,
     (-41186425884011), 1301831326578247, (-37287096416487)]
  | 6 =>
    [(-11384733339255196), 20001177362016510, (-5589566808986848), (-1738845621690000),
     (-3264525368823817), (-6934773515296119), 9813835663028678, 1216459704911413,
     (-1780788253689350), 1525734071539048, 3562383259160549, (-7341537973768254),
     3403526606576561, 1902032941506362, 1176013511853155, 1072058965716500, 990350022219764,
     1389288441755540, (-1104878027793865), (-942952975141313), 3443702843123436,
     (-5738555924339109), 2634213457779023, 283502946559911, (-1377436312946380),
     909318245732707, 314752556857118, 1106816985639557, (-603883297337847), 189830605489001,
     (-962621810742408), (-281161275755549), 550143989555933, (-263265516454933),
     167521176718270]
  | 7 =>
    [(-11307499434905540), (-7504912081598506), 447843692838428, (-512209636247676),
     (-3245667987342418), 10927212326841364, 1216459704911413, 11433361769028796,
     (-3786942992566640), (-3621791144120000), 207103686206889, 13952574398874410,
     797510020617615, 6161170304199020, (-6422050922520126), (-3121627563992899),
     (-1120388581835911), (-3233036068164567), 1403783186911152, 1220260888302156,
     57409351897351, 157627401505538, (-843904617838003), 8166529661533880, 505031191114159,
     (-4343444077433534), 5208552153080603, (-3025054280548673), (-2452036136716885),
     (-1247450474848770), (-606912213654297), 783801502606457, (-1037849692565231),
     459013260874326, 3427562925136]
  | 8 =>
    [(-1135227884769910), (-574427416725526), 623422001089795, 1878281932986661,
     8288223356298673, (-6243049925727236), (-1780788253689350), (-3786942992566640),
     7354652843329904, (-364563775032000), 1172947484228337, (-6879833879143242),
     (-681134196399584), 2791366640838193, 6561638312282510, 844482470582279, 1743004528852107,
     3439166606026368, (-336895776655136), (-231596888848233), (-441317726031487),
     (-1743097001800076), (-1472227785145666), (-4254694517304615), 2949410408920554,
     351788391671255, (-1388994733088049), 486363502230171, 848124941414704, (-77279732462926),
     1100928805468680, 916207381401695, (-356819483824869), 366181746393690, (-235150453995684)]
  | 9 =>
    [398715453858418, 13048190235539963, 456429450801823, 752375925239350, (-8712959350008398),
     (-5358364866421360), 1525734071539048, (-3621791144120000), (-364563775032000),
     3797326665584000, 863120297961966, (-14587958826136180), 1441366350374990,
     (-2390096339535101), 4069534848237721, 3691229454872000, 421205656423819,
     2222505170542003, (-155485642715617), (-730033879989835), 242746014147295,
     (-197329365910793), (-360536258437261), 672904573745534, (-2846976955019255),
     1969720514784000, (-455845154634560), 1845389110191018, (-144429273135652),
     442577663501430, 322279308466971, (-882623479066185), 525165967466000, (-724408449805882),
     65235159248526]
  | 10 =>
    [(-12556239058360000), 14134387045033902, 3283095192241215, 1583340076763105,
     2508107746725062, (-12031716614591278), 3562383259160549, 207103686206889,
     1172947484228337, 863120297961966, 23735384052894536, (-20540541129521548),
     (-2199627492152937), (-835686000436669), 10324399025352370, (-4799621815705209),
     1019744208624543, 4629585174844091, (-7828244903272234), (-3576937236938737),
     (-2245396101537354), (-1521587620567387), (-262256079856089), 2201588748505111,
     (-2469905454189446), 1137963597258244, (-4897607727435732), 4629721335265689,
     (-1245601169522372), 1513186420741719, 3090151559253372, (-1281537147164572),
     (-319993109571134), (-1544463587843077), (-151864115668436)]
  | 11 =>
    [28000188874370098, (-96389144338397392), 16425938274875934, (-4111038628446763),
     20587855690733688, 52184782979815528, (-7341537973768254), 13952574398874410,
     (-6879833879143242), (-14587958826136180), (-20540541129521548), 107939521239670096,
     (-13751899780093290), 2378553255906929, (-29446327949362084), (-10215520595776018),
     (-4910802674123508), (-18206157196905192), 7312886975674100, 5193720693094242,
     (-3892389106980511), (-1330793595405739), 494193478938224, (-5394048023493747),
     10780251978931110, (-6016475355908175), (-2087097487769670), (-7675025866572535),
     4506669571768316, (-376460004390885), (-1992372234521489), 4421736677774665,
     (-1249350746033134), 3281587253908869, (-174176993831364)]
  | 12 =>
    [(-11852581453825823), 22519874367010961, (-17186026430939237), 981313527158000,
     (-3737684015446905), (-4080368256918427), 3403526606576561, 797510020617615,
     (-681134196399584), 1441366350374990, (-2199627492152937), (-13751899780093290),
     11454926552005028, 3463706266925868, (-2372825928509328), 2257834861233025,
     2109793099690590, 744217491596589, 1756283646677457, 269780449975690, 4902064167880452,
     2350107019695147, (-186637015718847), 1424331367111880, (-2413882660814730),
     (-508542253031513), 2820260272260120, (-3813310694861764), (-1168273640003316),
     (-352210257435026), (-923204532836145), (-252736086924369), 102887217307652,
     276326513269614, 35893543732497]
  | 13 =>
    [(-33187380246833062), 32621066008069428, (-5045396675417455), (-1330650467901035),
     5822058032996321, 15155740615632372, 1902032941506362, 6161170304199020, 2791366640838193,
     (-2390096339535101), (-835686000436669), 2378553255906929, 3463706266925868,
     34978259105863592, (-15776780933741218), 3120517836963029, 84666349219492, 47875219734070,
     1622767213460923, 2635407379377799, (-2447127818738954), (-10479854628338430),
     429802772805562, (-9264431184358448), 3814093922386899, 1417116961863317,
     17301839007811116, (-6561685701746111), 797061885059326, (-4939207486084197),
     (-3320693325889990), 2288815776736046, 2019338442897184, 2129188075841216, 301313755156940]
  | 14 =>
    [7241290607736162, (-4932578815105717), 14621303104239716, 4519175165205439,
     (-5345078094864870), (-22920129643856672), 1176013511853155, (-6422050922520126),
     6561638312282510, 4069534848237721, 10324399025352370, (-29446327949362084),
     (-2372825928509328), (-15776780933741218), 27601798648266944, 578249147775133,
     1411064379735868, 9533933079275856, (-4026295119522087), (-3105526976011944),
     299662314611483, (-113485048116563), (-4153503330710418), 6613233072552659,
     (-2830963193813892), 111270810775045, (-8888207903837592), 8921105702108715,
     (-3061478646727785), 2264452778067672, 4529836367190271, (-1250947164861984),
     (-1319939424689787), (-2758088020311907), (-361104443981371)]
  | 15 =>
    [(-392870641223210), 12927128447317751, (-1175324919644063), 905231472816429,
     (-11188612803392986), 2394578060426113, 1072058965716500, (-3121627563992899),
     844482470582279, 3691229454872000, (-4799621815705209), (-10215520595776018),
     2257834861233025, 3120517836963029, 578249147775133, 7252240426051234, 886869359880921,
     1253423883218320, 3015750904723835, 502353975097610, (-1058962287986041),
     (-1191813550368572), (-918846332944919), (-572172764559872), (-2162907344476767),
     1768761897803652, 1902804851049137, (-61780212852792), 1037266530398534,
     (-175314481536681), 196166930747335, (-104623823236461), 525350964524952, 53105216080180,
     2444796664952]
  | 16 =>
    [(-12721553529227268), 10099488571505784, (-6307786557392215), 67040941172082,
     6065404765673199, (-6013610648837842), 990350022219764, (-1120388581835911),
     1743004528852107, 421205656423819, 1019744208624543, (-4910802674123508),
     2109793099690590, 84666349219492, 1411064379735868, 886869359880921, 5507917331477474,
     (-911653107692242), 128397450192201, (-864327542320000), 9701740822112816,
     (-1344973806925153), 319242978712677, (-3680496904938243), (-13131746360563),
     46666015867232, (-6669359067343527), (-55205058342024), 1271659213898123,
     1343243867014578, (-541294884375456), 130718381707100, (-123861776333199),
     525226322826294, (-95396585218979)]
  | 17 =>
    [(-5126358754236), 7765821456665104, 4193578106209208, 1835310922664486,
     (-2937362144786165), (-8714214085088778), 1389288441755540, (-3233036068164567),
     3439166606026368, 2222505170542003, 4629585174844091, (-18206157196905192),
     744217491596589, 47875219734070, 9533933079275856, 1253423883218320, (-911653107692242),
     6532602892018620, (-1946600873650056), (-860359731180000), (-2776955077768053),
     (-260611785931154), (-1418637396711686), 935656408286072, (-1416571138046789),
     1197680688987759, 1768252082145445, 1761424242436805, (-1888309077996596),
     (-572607755113285), 1057365091210428, (-431535784858291), 201834822084972,
     (-896365825852283), (-18982052069400)]
  | 18 =>
    [4740073256205470, (-3952144949781292), (-3331627263188770), 400831753065788,
     (-5594983200390676), 7683320048695696, (-1104878027793865), 1403783186911152,
     (-336895776655136), (-155485642715617), (-7828244903272234), 7312886975674100,
     1756283646677457, 1622767213460923, (-4026295119522087), 3015750904723835,
     128397450192201, (-1946600873650056), 4524576138364780, 1627693651126000,
     (-1833259357365602), 898323998047732, (-626190727633611), 2269036828459075,
     292670437411744, (-1279737191831964), 1906364226944349, (-2700041218972692),
     10049744906244, (-444078842613753), (-97896821110039), 700712411970068,
     (-411202622199200), 735322038442494, (-73843740176953)]
  | 19 =>
    [2133044963163457, (-2709564630836583), (-705760320437398), (-189047221424589),
     (-1035090866977258), 4759740218831962, (-942952975141313), 1220260888302156,
     (-231596888848233), (-730033879989835), (-3576937236938737), 5193720693094242,
     269780449975690, 2635407379377799, (-3105526976011944), 502353975097610,
     (-864327542320000), (-860359731180000), 1627693651126000, 1045093914284000,
     (-1925703217818192), 38314222855464, 307381474221, 439986625317725, 767354491321616,
     (-558378736473563), 2959639193739422, (-1368912596962715), (-238321174214247),
     (-857632625108000), (-419188802281630), 395380647528611, 19531711736439, 357888201952168,
     29669277006692]
  | 20 =>
    [(-35159092949108000), 7789751052468086, (-8358299220994806), 364809138921426,
     17263001335657230, (-11291208050753132), 3443702843123436, 57409351897351,
     (-441317726031487), 242746014147295, (-2245396101537354), (-3892389106980511),
     4902064167880452, (-2447127818738954), 299662314611483, (-1058962287986041),
     9701740822112816, (-2776955077768053), (-1833259357365602), (-1925703217818192),
     41786064181883480, (-3572492346126000), (-699484345582350), (-11969626713067468),
     121094127910286, (-1125054011284733), (-13878673125366660), 1161172295095935,
     (-577001586740119), 1319056752843863, (-7514053518078540), 731035661985506,
     878331182646716, 949990580871879, 331446443568319]
  | 21 =>
    [15228295579847914, (-25362067673428868), (-8468979867943953), 2019107777339328,
     (-4998880412094130), 7896124775467943, (-5738555924339109), 157627401505538,
     (-1743097001800076), (-197329365910793), (-1521587620567387), (-1330793595405739),
     2350107019695147, (-10479854628338430), (-113485048116563), (-1191813550368572),
     (-1344973806925153), (-260611785931154), 898323998047732, 38314222855464,
     (-3572492346126000), 22650884052029104, (-675907796966153), 4805288917566424,
     (-4090897095775060), (-1421075481032568), (-954589254813780), (-4217595090233567),
     1006031685060293, 1468266317017746, (-769873102848452), (-2636277373955438),
     (-425827057864124), 218437080400215, 172540171767281]
  | 22 =>
    [(-1092092924260326), 11375824032896527, (-7873477030291328), (-3980268319678000),
     4625266161600124, (-3722080418356365), 2634213457779023, (-843904617838003),
     (-1472227785145666), (-360536258437261), (-262256079856089), 494193478938224,
     (-186637015718847), 429802772805562, (-4153503330710418), (-918846332944919),
     319242978712677, (-1418637396711686), (-626190727633611), 307381474221,
     (-699484345582350), (-675907796966153), 5338323241187198, (-3132751129489570),
     551642076485745, 1281729901456924, 107142726812062, 88674710346073, 1417637252526671,
     89724598930711, (-1501540968076875), (-871200518222354), 833772677225744, 436862382708548,
     254195867034194]
  | 23 =>
    [11758610767086770, (-8813280140664723), 3824777353775436, 2276831782312675,
     (-23391932666370640), 888409956579499, 283502946559911, 8166529661533880,
     (-4254694517304615), 672904573745534, 2201588748505111, (-5394048023493747),
     1424331367111880, (-9264431184358448), 6613233072552659, (-572172764559872),
     (-3680496904938243), 935656408286072, 2269036828459075, 439986625317725,
     (-11969626713067468), 4805288917566424, (-3132751129489570), 22860791589745714,
     (-3940724056556558), (-5336171533427740), 3628975202510634, 589029279854989,
     (-5820370300092562), 46329332328940, 4946886372314441, (-535395027615483),
     (-2973252011086272), (-1733105958712922), (-424101429280946)]
  | 24 =>
    [86762541471985, (-5370585911368939), (-284646831819201), (-592923047287023),
     10926924193931968, (-993297709128443), (-1377436312946380), 505031191114159,
     2949410408920554, (-2846976955019255), (-2469905454189446), 10780251978931110,
     (-2413882660814730), 3814093922386899, (-2830963193813892), (-2162907344476767),
     (-13131746360563), (-1416571138046789), 292670437411744, 767354491321616, 121094127910286,
     (-4090897095775060), 551642076485745, (-3940724056556558), 5517615274664896,
     (-741940914514946), 1219428554697288, (-947941451935406), 878742770618538,
     (-747290508006453), (-985364479695906), 1590627696311986, (-205249002179959),
     995272397554977, (-37795458436333)]
  | 25 =>
    [(-439538776474711), 10365631332806482, 1177740388932611, (-737407610989954),
     514593327418825, (-2818569905522751), 909318245732707, (-4343444077433534),
     351788391671255, 1969720514784000, 1137963597258244, (-6016475355908175),
     (-508542253031513), 1417116961863317, 111270810775045, 1768761897803652, 46666015867232,
     1197680688987759, (-1279737191831964), (-558378736473563), (-1125054011284733),
     (-1421075481032568), 1281729901456924, (-5336171533427740), (-741940914514946),
     3271625462216000, 164163656813717, 1116067116934020, 1891623755210930, 238219263395834,
     (-540762631632864), (-702135740656357), 1303121248059474, (-166248925278622),
     179431974566849]
  | 26 =>
    [(-2295310614318646), 15512919168705164, (-128075054379976), (-1079318914611732),
     (-10557150271588910), 10126264334682730, 314752556857118, 5208552153080603,
     (-1388994733088049), (-455845154634560), (-4897607727435732), (-2087097487769670),
     2820260272260120, 17301839007811116, (-8888207903837592), 1902804851049137,
     (-6669359067343527), 1768252082145445, 1906364226944349, 2959639193739422,
     (-13878673125366660), (-954589254813780), 107142726812062, 3628975202510634,
     1219428554697288, 164163656813717, 21865605332553340, (-4199268982824143),
     (-2354123185910918), (-4882587875900664), (-2515540018839443), 314849418874514,
     1461676931823422, 427301546569266, 516080448623415]
  | 27 =>
    [3684465981014734, (-1809945171432648), 8748017596638361, 446556597940847,
     (-2097579823470753), (-7028689516455757), 1106816985639557, (-3025054280548673),
     486363502230171, 1845389110191018, 4629721335265689, (-7675025866572535),
     (-3813310694861764), (-6561685701746111), 8921105702108715, (-61780212852792),
     (-55205058342024), 1761424242436805, (-2700041218972692), (-1368912596962715),
     1161172295095935, (-4217595090233567), 88674710346073, 589029279854989,
     (-947941451935406), 1116067116934020, (-4199268982824143), 7210783477207932,
     (-741425449912680), 1091410801067672, 1934699504176635, (-837952335973045),
     (-135828383573650), (-1971316521264903), (-71197603453686)]
  | 28 =>
    [(-658298109189247), 335671615026163, (-1519819552507350), (-1533059863558409),
     5187483489693642, 1672279988101911, (-603883297337847), (-2452036136716885),
     848124941414704, (-144429273135652), (-1245601169522372), 4506669571768316,
     (-1168273640003316), 797061885059326, (-3061478646727785), 1037266530398534,
     1271659213898123, (-1888309077996596), 10049744906244, (-238321174214247),
     (-577001586740119), 1006031685060293, 1417637252526671, (-5820370300092562),
     878742770618538, 1891623755210930, (-2354123185910918), (-741425449912680),
     4231573411870372, 1148681594141067, (-361509836083440), (-266093282983956),
     613940718153670, 791316650182538, 38185673920939]
  | 29 =>
    [1262550118780916, (-3040522812018813), (-143113736821108), 156378760357450,
     800388533695101, (-2508354720153854), 189830605489001, (-1247450474848770),
     (-77279732462926), 442577663501430, 1513186420741719, (-376460004390885),
     (-352210257435026), (-4939207486084197), 2264452778067672, (-175314481536681),
     1343243867014578, (-572607755113285), (-444078842613753), (-857632625108000),
     1319056752843863, 1468266317017746, 89724598930711, 46329332328940, (-747290508006453),
     238219263395834, (-4882587875900664), 1091410801067672, 1148681594141067,
     1734212460335664, 1136703304841713, (-499089915105697), (-415111684957585),
     (-411528590070692), (-125917039058765)]
  | 30 =>
    [6997402662542260, (-5635871795636021), 3269915822915426, 1539625110894366,
     (-3831892718287908), (-52631403111110), (-962621810742408), (-606912213654297),
     1100928805468680, 322279308466971, 3090151559253372, (-1992372234521489),
     (-923204532836145), (-3320693325889990), 4529836367190271, 196166930747335,
     (-541294884375456), 1057365091210428, (-97896821110039), (-419188802281630),
     (-7514053518078540), (-769873102848452), (-1501540968076875), 4946886372314441,
     (-985364479695906), (-540762631632864), (-2515540018839443), 1934699504176635,
     (-361509836083440), 1136703304841713, 5398315268467362, 83135069760719,
     (-1696593777783054), (-1382871486543415), (-579618994384000)]
  | 31 =>
    [(-884988784213979), (-1978790538735628), 463478277507787, 238588430723401,
     2035025966579938, 1484658935469688, (-281161275755549), 783801502606457, 916207381401695,
     (-882623479066185), (-1281537147164572), 4421736677774665, (-252736086924369),
     2288815776736046, (-1250947164861984), (-104623823236461), 130718381707100,
     (-431535784858291), 700712411970068, 395380647528611, 731035661985506,
     (-2636277373955438), (-871200518222354), (-535395027615483), 1590627696311986,
     (-702135740656357), 314849418874514, (-837952335973045), (-266093282983956),
     (-499089915105697), 83135069760719, 1118147134019612, (-326162269411667), 462269717285686,
     (-129106132144000)]
  | 32 =>
    [(-2060743486784624), 5332699308382462, 280099212493350, (-826510457004196),
     644405632746173, (-41186425884011), 550143989555933, (-1037849692565231),
     (-356819483824869), 525165967466000, (-319993109571134), (-1249350746033134),
     102887217307652, 2019338442897184, (-1319939424689787), 525350964524952,
     (-123861776333199), 201834822084972, (-411202622199200), 19531711736439, 878331182646716,
     (-425827057864124), 833772677225744, (-2973252011086272), (-205249002179959),
     1303121248059474, 1461676931823422, (-135828383573650), 613940718153670,
     (-415111684957585), (-1696593777783054), (-326162269411667), 1047125309586302,
     309123257127061, 252711434304000]
  | 33 =>
    [(-1718786016834712), 1200986262735906, (-2575205292693015), (-767665650697704),
     2541288141206609, 1301831326578247, (-263265516454933), 459013260874326, 366181746393690,
     (-724408449805882), (-1544463587843077), 3281587253908869, 276326513269614,
     2129188075841216, (-2758088020311907), 53105216080180, 525226322826294,
     (-896365825852283), 735322038442494, 357888201952168, 949990580871879, 218437080400215,
     436862382708548, (-1733105958712922), 995272397554977, (-166248925278622),
     427301546569266, (-1971316521264903), 791316650182538, (-411528590070692),
     (-1382871486543415), 462269717285686, 309123257127061, 1111870110485530, 81566022592000]
  | 34 =>
    [(-457450069245460), 980448520526946, (-53934813405687), (-204358835121646),
     (-8176529045157), (-37287096416487), 167521176718270, 3427562925136, (-235150453995684),
     65235159248526, (-151864115668436), (-174176993831364), 35893543732497, 301313755156940,
     (-361104443981371), 2444796664952, (-95396585218979), (-18982052069400),
     (-73843740176953), 29669277006692, 331446443568319, 172540171767281, 254195867034194,
     (-424101429280946), (-37795458436333), 179431974566849, 516080448623415,
     (-71197603453686), 38185673920939, (-125917039058765), (-579618994384000),
     (-129106132144000), 252711434304000, 81566022592000, 86084632784000]
  | _ => []

def certG (i j : Fin 35) : ℤ := (certGList i.val).getD j.val 0

/-- Tail-recursive integer dot product of two lists. -/
def dotList : List Int → List Int → Int → Int
  | [], _, acc => acc
  | _, [], acc => acc
  | a :: as, b :: bs, acc => dotList as bs (acc + a * b)

private def checkGRow (i : Nat) : Bool :=
  let li := certLList i
  let ei := certEList i
  let gi := certGList i
  (List.range 35).all fun j =>
    dotList li (certLList j) 0 + ei.getD j 0 == gi.getD j 0

private def checkERowDD (i : Nat) : Bool :=
  let ei := certEList i
  let off := (List.range 35).foldl (fun s j => if j == i then s else s + (ei.getD j 0).natAbs) 0
  (ei.getD i 0) ≥ (off : Int)

private def checkERowSym (i : Nat) : Bool :=
  let ei := certEList i
  (List.range 35).all fun j => ei.getD j 0 == (certEList j).getD i 0

private theorem checkGRow_0 : checkGRow 0 = true := by decide
private theorem checkGRow_1 : checkGRow 1 = true := by decide
private theorem checkGRow_2 : checkGRow 2 = true := by decide
private theorem checkGRow_3 : checkGRow 3 = true := by decide
private theorem checkGRow_4 : checkGRow 4 = true := by decide
private theorem checkGRow_5 : checkGRow 5 = true := by decide
private theorem checkGRow_6 : checkGRow 6 = true := by decide
private theorem checkGRow_7 : checkGRow 7 = true := by decide
private theorem checkGRow_8 : checkGRow 8 = true := by decide
private theorem checkGRow_9 : checkGRow 9 = true := by decide
private theorem checkGRow_10 : checkGRow 10 = true := by decide
private theorem checkGRow_11 : checkGRow 11 = true := by decide
private theorem checkGRow_12 : checkGRow 12 = true := by decide
private theorem checkGRow_13 : checkGRow 13 = true := by decide
private theorem checkGRow_14 : checkGRow 14 = true := by decide
private theorem checkGRow_15 : checkGRow 15 = true := by decide
private theorem checkGRow_16 : checkGRow 16 = true := by decide
private theorem checkGRow_17 : checkGRow 17 = true := by decide
private theorem checkGRow_18 : checkGRow 18 = true := by decide
private theorem checkGRow_19 : checkGRow 19 = true := by decide
private theorem checkGRow_20 : checkGRow 20 = true := by decide
private theorem checkGRow_21 : checkGRow 21 = true := by decide
private theorem checkGRow_22 : checkGRow 22 = true := by decide
private theorem checkGRow_23 : checkGRow 23 = true := by decide
private theorem checkGRow_24 : checkGRow 24 = true := by decide
private theorem checkGRow_25 : checkGRow 25 = true := by decide
private theorem checkGRow_26 : checkGRow 26 = true := by decide
private theorem checkGRow_27 : checkGRow 27 = true := by decide
private theorem checkGRow_28 : checkGRow 28 = true := by decide
private theorem checkGRow_29 : checkGRow 29 = true := by decide
private theorem checkGRow_30 : checkGRow 30 = true := by decide
private theorem checkGRow_31 : checkGRow 31 = true := by decide
private theorem checkGRow_32 : checkGRow 32 = true := by decide
private theorem checkGRow_33 : checkGRow 33 = true := by decide
private theorem checkGRow_34 : checkGRow 34 = true := by decide

private theorem checkG_all (i : Fin 35) : checkGRow i.val = true := by
  fin_cases i
  · exact checkGRow_0
  · exact checkGRow_1
  · exact checkGRow_2
  · exact checkGRow_3
  · exact checkGRow_4
  · exact checkGRow_5
  · exact checkGRow_6
  · exact checkGRow_7
  · exact checkGRow_8
  · exact checkGRow_9
  · exact checkGRow_10
  · exact checkGRow_11
  · exact checkGRow_12
  · exact checkGRow_13
  · exact checkGRow_14
  · exact checkGRow_15
  · exact checkGRow_16
  · exact checkGRow_17
  · exact checkGRow_18
  · exact checkGRow_19
  · exact checkGRow_20
  · exact checkGRow_21
  · exact checkGRow_22
  · exact checkGRow_23
  · exact checkGRow_24
  · exact checkGRow_25
  · exact checkGRow_26
  · exact checkGRow_27
  · exact checkGRow_28
  · exact checkGRow_29
  · exact checkGRow_30
  · exact checkGRow_31
  · exact checkGRow_32
  · exact checkGRow_33
  · exact checkGRow_34

private theorem checkE_dd_all : (List.range 35).all checkERowDD = true := by decide
private theorem checkE_sym_all : (List.range 35).all checkERowSym = true := by decide

private theorem foldl_add_shift {α : Type*} (f : α → Int) (l : List α) (u : Int) :
    l.foldl (fun t r => t + f r) u = u + l.foldl (fun t r => t + f r) 0 := by
  induction l generalizing u with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (0 + f hd)]; ring

private theorem foldl_add_shift_nat {α : Type*} (f : α → Nat) (l : List α) (u : Nat) :
    l.foldl (fun t r => t + f r) u = u + l.foldl (fun t r => t + f r) 0 := by
  induction l generalizing u with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (0 + f hd)]; omega

theorem certG_eq_LLt_add_E (i j : Fin 35) :
    certG i j = (∑ r : Fin 35, certL i r * certL j r) + certE i j := by
  have hrow := checkG_all i
  unfold checkGRow at hrow
  have hj := List.all_eq_true.mp hrow j.val (List.mem_range.mpr j.isLt)
  have heq : dotList (certLList i.val) (certLList j.val) 0 + certE i j = certG i j :=
    eq_of_beq hj
  have hgen : ∀ (k : Nat) (xs ys : List Int) (s : Int),
      xs.length ≤ k → ys.length ≤ k →
      dotList xs ys s = s + (List.range k).foldl
        (fun t r => t + xs.getD r 0 * ys.getD r 0) 0 := by
    intro k; induction k with
    | zero =>
      intro xs ys s hx hy
      simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx),
        List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hy), dotList]
    | succ k ih =>
      intro xs ys s hx hy
      have hstep : (List.range (k + 1)).foldl
          (fun t r => t + xs.getD r 0 * ys.getD r 0) 0 =
          xs.getD 0 0 * ys.getD 0 0 +
          (List.range k).foldl (fun t r => t + xs.tail.getD r 0 * ys.tail.getD r 0) 0 := by
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        have heq_f : ∀ (l : List Nat) (u : Int),
            l.foldl (fun t r => t + xs.getD (r + 1) 0 * ys.getD (r + 1) 0) u =
            l.foldl (fun t r => t + xs.tail.getD r 0 * ys.tail.getD r 0) u := fun l => by
          induction l with
          | nil => intro u; rfl
          | cons hd tl ihl =>
            intro u; simp only [List.foldl_cons]
            have htx : xs.getD (hd + 1) 0 = xs.tail.getD hd 0 := by cases xs <;> simp [List.getD]
            have hty : ys.getD (hd + 1) 0 = ys.tail.getD hd 0 := by cases ys <;> simp [List.getD]
            rw [htx, hty]; exact ihl _
        rw [heq_f, foldl_add_shift]; ring
      rw [hstep]
      cases xs with
      | nil =>
        cases ys with
        | nil => simp [dotList, List.getD]
        | cons y ys' =>
          have h0 := ih [] ys' s (by simp) (by simpa using hy)
          simp [dotList, List.getD] at h0 ⊢
      | cons x xs' =>
        cases ys with
        | nil =>
          have h0 := ih xs' [] s (by simpa using hx) (by simp)
          simp [dotList, List.getD] at h0 ⊢
        | cons y ys' =>
          simp only [dotList, List.getD_cons_zero, List.tail_cons]
          have h0 := ih xs' ys' (s + x * y) (by simpa using hx) (by simpa using hy)
          linarith
  have hlenL : ∀ m : Fin 35, (certLList m.val).length ≤ 35 := by decide
  have hfold_fin : ∀ (f : Fin 35 → Int),
      (List.range 35).foldl (fun s r => s + f ⟨r % 35, Nat.mod_lt _ (by omega)⟩) 0 =
      ∑ r : Fin 35, f r := fun f => by
    have : ∀ (k : Nat) (hk : k ≤ 35) (s : Int),
        (List.range k).foldl (fun t r => t + f ⟨r % 35, Nat.mod_lt _ (by omega)⟩) s =
        s + ∑ r ∈ Finset.univ.filter (fun r : Fin 35 => r.val < k), f r := fun k => by
      induction k with
      | zero => intro _ s; simp
      | succ k ih =>
        intro hk s
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (by omega) s]
        have hflt : Finset.univ.filter (fun r : Fin 35 => r.val < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun r : Fin 35 => r.val < k)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hflt, Finset.sum_insert (by simp)]
        have hm : (⟨k % 35, Nat.mod_lt _ (by omega)⟩ : Fin 35) = ⟨k, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hm]; ring
    simpa using this 35 le_rfl 0
  have hd := hgen 35 (certLList i.val) (certLList j.val) 0 (hlenL i) (hlenL j)
  rw [zero_add] at hd
  have hfe : (List.range 35).foldl
      (fun s r => s + (certLList i.val).getD r 0 * (certLList j.val).getD r 0) 0 =
      ∑ r : Fin 35, certL i r * certL j r := by
    rw [← hfold_fin (fun r => certL i r * certL j r)]
    have hcongr : ∀ (l : List Nat) (s : Int), (∀ r ∈ l, r < 35) →
        l.foldl (fun t r => t + (certLList i.val).getD r 0 * (certLList j.val).getD r 0) s =
        l.foldl (fun t r => t + certL i ⟨r % 35, Nat.mod_lt _ (by omega)⟩ *
          certL j ⟨r % 35, Nat.mod_lt _ (by omega)⟩) s := fun l => by
      induction l with
      | nil => intro _ _; rfl
      | cons hd' tl ih =>
        intro s hl; have hlt := hl hd' List.mem_cons_self
        simp only [List.foldl_cons, certL, Nat.mod_eq_of_lt hlt]
        exact ih _ fun r hr => hl r (List.mem_cons_of_mem _ hr)
    exact hcongr (List.range 35) 0 fun r hr => List.mem_range.mp hr
  rw [hd, hfe] at heq; exact heq.symm

theorem certE_sym (i j : Fin 35) : certE i j = certE j i := by
  have hrow := List.all_eq_true.mp checkE_sym_all i.val (List.mem_range.mpr i.isLt)
  unfold checkERowSym at hrow
  exact eq_of_beq (List.all_eq_true.mp hrow j.val (List.mem_range.mpr j.isLt))

theorem certE_dd (i : Fin 35) : ∑ j ∈ Finset.univ.erase i, |certE i j| ≤ certE i i := by
  have hrow := List.all_eq_true.mp checkE_dd_all i.val (List.mem_range.mpr i.isLt)
  unfold checkERowDD at hrow
  have hle : (((List.range 35).foldl
      (fun s j => if j == i.val then s else s + ((certEList i.val).getD j 0).natAbs) 0 : Nat) :
      Int) ≤ certE i i := by
    exact decide_eq_true_eq.mp hrow
  have hconv : ∀ (k : Nat) (hk : k ≤ 35) (s : Nat),
      (((List.range k).foldl (fun t j =>
        if j == i.val then t else t + ((certEList i.val).getD j 0).natAbs) s : Nat) : Int) =
      (s : Int) + ∑ j ∈ (Finset.univ.filter fun j : Fin 35 => j.val < k).erase i, |certE i j| := by
    intro k; induction k with
    | zero => intro _ s; simp
    | succ k ih =>
      intro hk s
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hflt : Finset.univ.filter (fun j : Fin 35 => j.val < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter fun j : Fin 35 => j.val < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      by_cases heq : k = i.val
      · rw [ite_eq_left (by simp [heq]), ih (by omega) s, hflt,
          show (⟨k, by omega⟩ : Fin 35) = i from Fin.ext heq, Finset.erase_insert_eq_erase]
      · have hne : (k == i.val) = false := beq_false_of_ne heq
        rw [ite_eq_right (by rw [hne]; decide), Nat.cast_add, ih (by omega) s, hflt,
          Finset.erase_insert_of_ne (fun h => heq (congrArg Fin.val h)),
          Finset.sum_insert (by simp)]
        have hab : ((((certEList i.val).getD k 0).natAbs : Nat) : Int) =
            |certE i ⟨k, by omega⟩| := by
          simp [certE]
        rw [hab]; ring
  have hc := hconv 35 le_rfl 0
  simp only [Fin.isLt, Finset.filter_true_of_mem (fun _ _ => trivial), Nat.cast_zero,
    zero_add] at hc
  linarith

private def certBucket : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | 1 => [(0, 1), (1, 0)]
  | 2 => [(0, 2), (1, 1), (2, 0)]
  | 3 => [(0, 3), (1, 2), (2, 1), (3, 0)]
  | 4 => [(1, 3), (2, 2), (3, 1)]
  | 5 => [(2, 3), (3, 2)]
  | 6 => [(3, 3)]
  | 7 => [(0, 4), (4, 0)]
  | 8 => [(0, 5), (1, 4), (4, 1), (5, 0)]
  | 9 => [(0, 6), (1, 5), (2, 4), (4, 2), (5, 1), (6, 0)]
  | 10 => [(1, 6), (2, 5), (3, 4), (4, 3), (5, 2), (6, 1)]
  | 11 => [(2, 6), (3, 5), (5, 3), (6, 2)]
  | 12 => [(3, 6), (6, 3)]
  | 13 => [(0, 7), (4, 4), (7, 0)]
  | 14 => [(0, 8), (1, 7), (4, 5), (5, 4), (7, 1), (8, 0)]
  | 15 => [(1, 8), (2, 7), (4, 6), (5, 5), (6, 4), (7, 2), (8, 1)]
  | 16 => [(2, 8), (3, 7), (5, 6), (6, 5), (7, 3), (8, 2)]
  | 17 => [(3, 8), (6, 6), (8, 3)]
  | 18 => [(0, 9), (4, 7), (7, 4), (9, 0)]
  | 19 => [(1, 9), (4, 8), (5, 7), (7, 5), (8, 4), (9, 1)]
  | 20 => [(2, 9), (5, 8), (6, 7), (7, 6), (8, 5), (9, 2)]
  | 21 => [(3, 9), (6, 8), (8, 6), (9, 3)]
  | 22 => [(4, 9), (7, 7), (9, 4)]
  | 23 => [(5, 9), (7, 8), (8, 7), (9, 5)]
  | 24 => [(6, 9), (8, 8), (9, 6)]
  | 25 => [(7, 9), (9, 7)]
  | 26 => [(8, 9), (9, 8)]
  | 27 => [(9, 9)]
  | 28 => [(0, 10), (10, 0)]
  | 29 => [(0, 11), (1, 10), (10, 1), (11, 0)]
  | 30 => [(0, 12), (1, 11), (2, 10), (10, 2), (11, 1), (12, 0)]
  | 31 => [(1, 12), (2, 11), (3, 10), (10, 3), (11, 2), (12, 1)]
  | 32 => [(2, 12), (3, 11), (11, 3), (12, 2)]
  | 33 => [(3, 12), (12, 3)]
  | 34 => [(0, 13), (4, 10), (10, 4), (13, 0)]
  | 35 => [(0, 14), (1, 13), (4, 11), (5, 10), (10, 5), (11, 4), (13, 1), (14, 0)]
  | 36 => [(1, 14), (2, 13), (4, 12), (5, 11), (6, 10), (10, 6), (11, 5), (12, 4), (13, 2),
 (14, 1)]
  | 37 => [(2, 14), (3, 13), (5, 12), (6, 11), (11, 6), (12, 5), (13, 3), (14, 2)]
  | 38 => [(3, 14), (6, 12), (12, 6), (14, 3)]
  | 39 => [(0, 15), (4, 13), (7, 10), (10, 7), (13, 4), (15, 0)]
  | 40 => [(1, 15), (4, 14), (5, 13), (7, 11), (8, 10), (10, 8), (11, 7), (13, 5), (14, 4),
 (15, 1)]
  | 41 => [(2, 15), (5, 14), (6, 13), (7, 12), (8, 11), (11, 8), (12, 7), (13, 6), (14, 5),
 (15, 2)]
  | 42 => [(3, 15), (6, 14), (8, 12), (12, 8), (14, 6), (15, 3)]
  | 43 => [(4, 15), (7, 13), (9, 10), (10, 9), (13, 7), (15, 4)]
  | 44 => [(5, 15), (7, 14), (8, 13), (9, 11), (11, 9), (13, 8), (14, 7), (15, 5)]
  | 45 => [(6, 15), (8, 14), (9, 12), (12, 9), (14, 8), (15, 6)]
  | 46 => [(7, 15), (9, 13), (13, 9), (15, 7)]
  | 47 => [(8, 15), (9, 14), (14, 9), (15, 8)]
  | 48 => [(9, 15), (15, 9)]
  | 49 => [(0, 16), (10, 10), (16, 0)]
  | 50 => [(0, 17), (1, 16), (10, 11), (11, 10), (16, 1), (17, 0)]
  | 51 => [(1, 17), (2, 16), (10, 12), (11, 11), (12, 10), (16, 2), (17, 1)]
  | 52 => [(2, 17), (3, 16), (11, 12), (12, 11), (16, 3), (17, 2)]
  | 53 => [(3, 17), (12, 12), (17, 3)]
  | 54 => [(0, 18), (4, 16), (10, 13), (13, 10), (16, 4), (18, 0)]
  | 55 => [(1, 18), (4, 17), (5, 16), (10, 14), (11, 13), (13, 11), (14, 10), (16, 5), (17, 4),
 (18, 1)]
  | 56 => [(2, 18), (5, 17), (6, 16), (11, 14), (12, 13), (13, 12), (14, 11), (16, 6), (17, 5),
 (18, 2)]
  | 57 => [(3, 18), (6, 17), (12, 14), (14, 12), (17, 6), (18, 3)]
  | 58 => [(4, 18), (7, 16), (10, 15), (13, 13), (15, 10), (16, 7), (18, 4)]
  | 59 => [(5, 18), (7, 17), (8, 16), (11, 15), (13, 14), (14, 13), (15, 11), (16, 8), (17, 7),
 (18, 5)]
  | 60 => [(6, 18), (8, 17), (12, 15), (14, 14), (15, 12), (17, 8), (18, 6)]
  | 61 => [(7, 18), (9, 16), (13, 15), (15, 13), (16, 9), (18, 7)]
  | 62 => [(8, 18), (9, 17), (14, 15), (15, 14), (17, 9), (18, 8)]
  | 63 => [(9, 18), (15, 15), (18, 9)]
  | 64 => [(0, 19), (10, 16), (16, 10), (19, 0)]
  | 65 => [(1, 19), (10, 17), (11, 16), (16, 11), (17, 10), (19, 1)]
  | 66 => [(2, 19), (11, 17), (12, 16), (16, 12), (17, 11), (19, 2)]
  | 67 => [(3, 19), (12, 17), (17, 12), (19, 3)]
  | 68 => [(4, 19), (10, 18), (13, 16), (16, 13), (18, 10), (19, 4)]
  | 69 => [(5, 19), (11, 18), (13, 17), (14, 16), (16, 14), (17, 13), (18, 11), (19, 5)]
  | 70 => [(6, 19), (12, 18), (14, 17), (17, 14), (18, 12), (19, 6)]
  | 71 => [(7, 19), (13, 18), (15, 16), (16, 15), (18, 13), (19, 7)]
  | 72 => [(8, 19), (14, 18), (15, 17), (17, 15), (18, 14), (19, 8)]
  | 73 => [(9, 19), (15, 18), (18, 15), (19, 9)]
  | 74 => [(10, 19), (16, 16), (19, 10)]
  | 75 => [(11, 19), (16, 17), (17, 16), (19, 11)]
  | 76 => [(12, 19), (17, 17), (19, 12)]
  | 77 => [(13, 19), (16, 18), (18, 16), (19, 13)]
  | 78 => [(14, 19), (17, 18), (18, 17), (19, 14)]
  | 79 => [(15, 19), (18, 18), (19, 15)]
  | 80 => [(16, 19), (19, 16)]
  | 81 => [(17, 19), (19, 17)]
  | 82 => [(18, 19), (19, 18)]
  | 83 => [(19, 19)]
  | 84 => [(0, 20), (20, 0)]
  | 85 => [(0, 21), (1, 20), (20, 1), (21, 0)]
  | 86 => [(0, 22), (1, 21), (2, 20), (20, 2), (21, 1), (22, 0)]
  | 87 => [(1, 22), (2, 21), (3, 20), (20, 3), (21, 2), (22, 1)]
  | 88 => [(2, 22), (3, 21), (21, 3), (22, 2)]
  | 89 => [(3, 22), (22, 3)]
  | 90 => [(0, 23), (4, 20), (20, 4), (23, 0)]
  | 91 => [(0, 24), (1, 23), (4, 21), (5, 20), (20, 5), (21, 4), (23, 1), (24, 0)]
  | 92 => [(1, 24), (2, 23), (4, 22), (5, 21), (6, 20), (20, 6), (21, 5), (22, 4), (23, 2),
 (24, 1)]
  | 93 => [(2, 24), (3, 23), (5, 22), (6, 21), (21, 6), (22, 5), (23, 3), (24, 2)]
  | 94 => [(3, 24), (6, 22), (22, 6), (24, 3)]
  | 95 => [(0, 25), (4, 23), (7, 20), (20, 7), (23, 4), (25, 0)]
  | 96 => [(1, 25), (4, 24), (5, 23), (7, 21), (8, 20), (20, 8), (21, 7), (23, 5), (24, 4),
 (25, 1)]
  | 97 => [(2, 25), (5, 24), (6, 23), (7, 22), (8, 21), (21, 8), (22, 7), (23, 6), (24, 5),
 (25, 2)]
  | 98 => [(3, 25), (6, 24), (8, 22), (22, 8), (24, 6), (25, 3)]
  | 99 => [(4, 25), (7, 23), (9, 20), (20, 9), (23, 7), (25, 4)]
  | 100 => [(5, 25), (7, 24), (8, 23), (9, 21), (21, 9), (23, 8), (24, 7), (25, 5)]
  | 101 => [(6, 25), (8, 24), (9, 22), (22, 9), (24, 8), (25, 6)]
  | 102 => [(7, 25), (9, 23), (23, 9), (25, 7)]
  | 103 => [(8, 25), (9, 24), (24, 9), (25, 8)]
  | 104 => [(9, 25), (25, 9)]
  | 105 => [(0, 26), (10, 20), (20, 10), (26, 0)]
  | 106 => [(0, 27), (1, 26), (10, 21), (11, 20), (20, 11), (21, 10), (26, 1), (27, 0)]
  | 107 => [(1, 27), (2, 26), (10, 22), (11, 21), (12, 20), (20, 12), (21, 11), (22, 10), (26, 2),
 (27, 1)]
  | 108 => [(2, 27), (3, 26), (11, 22), (12, 21), (21, 12), (22, 11), (26, 3), (27, 2)]
  | 109 => [(3, 27), (12, 22), (22, 12), (27, 3)]
  | 110 => [(0, 28), (4, 26), (10, 23), (13, 20), (20, 13), (23, 10), (26, 4), (28, 0)]
  | 111 => [(1, 28), (4, 27), (5, 26), (10, 24), (11, 23), (13, 21), (14, 20), (20, 14), (21, 13),
 (23, 11), (24, 10), (26, 5), (27, 4), (28, 1)]
  | 112 => [(2, 28), (5, 27), (6, 26), (11, 24), (12, 23), (13, 22), (14, 21), (21, 14), (22, 13),
 (23, 12), (24, 11), (26, 6), (27, 5), (28, 2)]
  | 113 => [(3, 28), (6, 27), (12, 24), (14, 22), (22, 14), (24, 12), (27, 6), (28, 3)]
  | 114 => [(4, 28), (7, 26), (10, 25), (13, 23), (15, 20), (20, 15), (23, 13), (25, 10), (26, 7),
 (28, 4)]
  | 115 => [(5, 28), (7, 27), (8, 26), (11, 25), (13, 24), (14, 23), (15, 21), (21, 15), (23, 14),
 (24, 13), (25, 11), (26, 8), (27, 7), (28, 5)]
  | 116 => [(6, 28), (8, 27), (12, 25), (14, 24), (15, 22), (22, 15), (24, 14), (25, 12), (27, 8),
 (28, 6)]
  | 117 => [(7, 28), (9, 26), (13, 25), (15, 23), (23, 15), (25, 13), (26, 9), (28, 7)]
  | 118 => [(8, 28), (9, 27), (14, 25), (15, 24), (24, 15), (25, 14), (27, 9), (28, 8)]
  | 119 => [(9, 28), (15, 25), (25, 15), (28, 9)]
  | 120 => [(0, 29), (10, 26), (16, 20), (20, 16), (26, 10), (29, 0)]
  | 121 => [(1, 29), (10, 27), (11, 26), (16, 21), (17, 20), (20, 17), (21, 16), (26, 11),
 (27, 10), (29, 1)]
  | 122 => [(2, 29), (11, 27), (12, 26), (16, 22), (17, 21), (21, 17), (22, 16), (26, 12),
 (27, 11), (29, 2)]
  | 123 => [(3, 29), (12, 27), (17, 22), (22, 17), (27, 12), (29, 3)]
  | 124 => [(4, 29), (10, 28), (13, 26), (16, 23), (18, 20), (20, 18), (23, 16), (26, 13),
 (28, 10), (29, 4)]
  | 125 => [(5, 29), (11, 28), (13, 27), (14, 26), (16, 24), (17, 23), (18, 21), (21, 18),
 (23, 17), (24, 16), (26, 14), (27, 13), (28, 11), (29, 5)]
  | 126 => [(6, 29), (12, 28), (14, 27), (17, 24), (18, 22), (22, 18), (24, 17), (27, 14),
 (28, 12), (29, 6)]
  | 127 => [(7, 29), (13, 28), (15, 26), (16, 25), (18, 23), (23, 18), (25, 16), (26, 15),
 (28, 13), (29, 7)]
  | 128 => [(8, 29), (14, 28), (15, 27), (17, 25), (18, 24), (24, 18), (25, 17), (27, 15),
 (28, 14), (29, 8)]
  | 129 => [(9, 29), (15, 28), (18, 25), (25, 18), (28, 15), (29, 9)]
  | 130 => [(10, 29), (16, 26), (19, 20), (20, 19), (26, 16), (29, 10)]
  | 131 => [(11, 29), (16, 27), (17, 26), (19, 21), (21, 19), (26, 17), (27, 16), (29, 11)]
  | 132 => [(12, 29), (17, 27), (19, 22), (22, 19), (27, 17), (29, 12)]
  | 133 => [(13, 29), (16, 28), (18, 26), (19, 23), (23, 19), (26, 18), (28, 16), (29, 13)]
  | 134 => [(14, 29), (17, 28), (18, 27), (19, 24), (24, 19), (27, 18), (28, 17), (29, 14)]
  | 135 => [(15, 29), (18, 28), (19, 25), (25, 19), (28, 18), (29, 15)]
  | 136 => [(16, 29), (19, 26), (26, 19), (29, 16)]
  | 137 => [(17, 29), (19, 27), (27, 19), (29, 17)]
  | 138 => [(18, 29), (19, 28), (28, 19), (29, 18)]
  | 139 => [(19, 29), (29, 19)]
  | 140 => [(0, 30), (20, 20), (30, 0)]
  | 141 => [(0, 31), (1, 30), (20, 21), (21, 20), (30, 1), (31, 0)]
  | 142 => [(1, 31), (2, 30), (20, 22), (21, 21), (22, 20), (30, 2), (31, 1)]
  | 143 => [(2, 31), (3, 30), (21, 22), (22, 21), (30, 3), (31, 2)]
  | 144 => [(3, 31), (22, 22), (31, 3)]
  | 145 => [(0, 32), (4, 30), (20, 23), (23, 20), (30, 4), (32, 0)]
  | 146 => [(1, 32), (4, 31), (5, 30), (20, 24), (21, 23), (23, 21), (24, 20), (30, 5), (31, 4),
 (32, 1)]
  | 147 => [(2, 32), (5, 31), (6, 30), (21, 24), (22, 23), (23, 22), (24, 21), (30, 6), (31, 5),
 (32, 2)]
  | 148 => [(3, 32), (6, 31), (22, 24), (24, 22), (31, 6), (32, 3)]
  | 149 => [(4, 32), (7, 30), (20, 25), (23, 23), (25, 20), (30, 7), (32, 4)]
  | 150 => [(5, 32), (7, 31), (8, 30), (21, 25), (23, 24), (24, 23), (25, 21), (30, 8), (31, 7),
 (32, 5)]
  | 151 => [(6, 32), (8, 31), (22, 25), (24, 24), (25, 22), (31, 8), (32, 6)]
  | 152 => [(7, 32), (9, 30), (23, 25), (25, 23), (30, 9), (32, 7)]
  | 153 => [(8, 32), (9, 31), (24, 25), (25, 24), (31, 9), (32, 8)]
  | 154 => [(9, 32), (25, 25), (32, 9)]
  | 155 => [(0, 33), (10, 30), (20, 26), (26, 20), (30, 10), (33, 0)]
  | 156 => [(1, 33), (10, 31), (11, 30), (20, 27), (21, 26), (26, 21), (27, 20), (30, 11),
 (31, 10), (33, 1)]
  | 157 => [(2, 33), (11, 31), (12, 30), (21, 27), (22, 26), (26, 22), (27, 21), (30, 12),
 (31, 11), (33, 2)]
  | 158 => [(3, 33), (12, 31), (22, 27), (27, 22), (31, 12), (33, 3)]
  | 159 => [(4, 33), (10, 32), (13, 30), (20, 28), (23, 26), (26, 23), (28, 20), (30, 13),
 (32, 10), (33, 4)]
  | 160 => [(5, 33), (11, 32), (13, 31), (14, 30), (21, 28), (23, 27), (24, 26), (26, 24),
 (27, 23), (28, 21), (30, 14), (31, 13), (32, 11), (33, 5)]
  | 161 => [(6, 33), (12, 32), (14, 31), (22, 28), (24, 27), (27, 24), (28, 22), (31, 14),
 (32, 12), (33, 6)]
  | 162 => [(7, 33), (13, 32), (15, 30), (23, 28), (25, 26), (26, 25), (28, 23), (30, 15),
 (32, 13), (33, 7)]
  | 163 => [(8, 33), (14, 32), (15, 31), (24, 28), (25, 27), (27, 25), (28, 24), (31, 15),
 (32, 14), (33, 8)]
  | 164 => [(9, 33), (15, 32), (25, 28), (28, 25), (32, 15), (33, 9)]
  | 165 => [(10, 33), (16, 30), (20, 29), (26, 26), (29, 20), (30, 16), (33, 10)]
  | 166 => [(11, 33), (16, 31), (17, 30), (21, 29), (26, 27), (27, 26), (29, 21), (30, 17),
 (31, 16), (33, 11)]
  | 167 => [(12, 33), (17, 31), (22, 29), (27, 27), (29, 22), (31, 17), (33, 12)]
  | 168 => [(13, 33), (16, 32), (18, 30), (23, 29), (26, 28), (28, 26), (29, 23), (30, 18),
 (32, 16), (33, 13)]
  | 169 => [(14, 33), (17, 32), (18, 31), (24, 29), (27, 28), (28, 27), (29, 24), (31, 18),
 (32, 17), (33, 14)]
  | 170 => [(15, 33), (18, 32), (25, 29), (28, 28), (29, 25), (32, 18), (33, 15)]
  | 171 => [(16, 33), (19, 30), (26, 29), (29, 26), (30, 19), (33, 16)]
  | 172 => [(17, 33), (19, 31), (27, 29), (29, 27), (31, 19), (33, 17)]
  | 173 => [(18, 33), (19, 32), (28, 29), (29, 28), (32, 19), (33, 18)]
  | 174 => [(19, 33), (29, 29), (33, 19)]
  | 175 => [(0, 34), (20, 30), (30, 20), (34, 0)]
  | 176 => [(1, 34), (20, 31), (21, 30), (30, 21), (31, 20), (34, 1)]
  | 177 => [(2, 34), (21, 31), (22, 30), (30, 22), (31, 21), (34, 2)]
  | 178 => [(3, 34), (22, 31), (31, 22), (34, 3)]
  | 179 => [(4, 34), (20, 32), (23, 30), (30, 23), (32, 20), (34, 4)]
  | 180 => [(5, 34), (21, 32), (23, 31), (24, 30), (30, 24), (31, 23), (32, 21), (34, 5)]
  | 181 => [(6, 34), (22, 32), (24, 31), (31, 24), (32, 22), (34, 6)]
  | 182 => [(7, 34), (23, 32), (25, 30), (30, 25), (32, 23), (34, 7)]
  | 183 => [(8, 34), (24, 32), (25, 31), (31, 25), (32, 24), (34, 8)]
  | 184 => [(9, 34), (25, 32), (32, 25), (34, 9)]
  | 185 => [(10, 34), (20, 33), (26, 30), (30, 26), (33, 20), (34, 10)]
  | 186 => [(11, 34), (21, 33), (26, 31), (27, 30), (30, 27), (31, 26), (33, 21), (34, 11)]
  | 187 => [(12, 34), (22, 33), (27, 31), (31, 27), (33, 22), (34, 12)]
  | 188 => [(13, 34), (23, 33), (26, 32), (28, 30), (30, 28), (32, 26), (33, 23), (34, 13)]
  | 189 => [(14, 34), (24, 33), (27, 32), (28, 31), (31, 28), (32, 27), (33, 24), (34, 14)]
  | 190 => [(15, 34), (25, 33), (28, 32), (32, 28), (33, 25), (34, 15)]
  | 191 => [(16, 34), (26, 33), (29, 30), (30, 29), (33, 26), (34, 16)]
  | 192 => [(17, 34), (27, 33), (29, 31), (31, 29), (33, 27), (34, 17)]
  | 193 => [(18, 34), (28, 33), (29, 32), (32, 29), (33, 28), (34, 18)]
  | 194 => [(19, 34), (29, 33), (33, 29), (34, 19)]
  | 195 => [(20, 34), (30, 30), (34, 20)]
  | 196 => [(21, 34), (30, 31), (31, 30), (34, 21)]
  | 197 => [(22, 34), (31, 31), (34, 22)]
  | 198 => [(23, 34), (30, 32), (32, 30), (34, 23)]
  | 199 => [(24, 34), (31, 32), (32, 31), (34, 24)]
  | 200 => [(25, 34), (32, 32), (34, 25)]
  | 201 => [(26, 34), (30, 33), (33, 30), (34, 26)]
  | 202 => [(27, 34), (31, 33), (33, 31), (34, 27)]
  | 203 => [(28, 34), (32, 33), (33, 32), (34, 28)]
  | 204 => [(29, 34), (33, 33), (34, 29)]
  | 205 => [(30, 34), (34, 30)]
  | 206 => [(31, 34), (34, 31)]
  | 207 => [(32, 34), (34, 32)]
  | 208 => [(33, 34), (34, 33)]
  | 209 => [(34, 34)]
  | _ => []

private def checkBucket (k : Nat) : Bool :=
  let b := certBucket k
  let mk := mono6 ⟨k % 210, Nat.mod_lt _ (by omega)⟩
  b.Nodup && b.all fun (i, j) =>
    (i < 35) && (j < 35) &&
    ((mono3 ⟨i % 35, Nat.mod_lt _ (by omega)⟩).add
      (mono3 ⟨j % 35, Nat.mod_lt _ (by omega)⟩) == mk)

private def checkBucketSum (k : Nat) : Bool :=
  let s := (certBucket k).foldl (fun acc (i, j) => acc + (certGList i).getD j 0) 0
  s == targetVec ⟨k % 210, Nat.mod_lt _ (by omega)⟩

private theorem checkBucket_chunk0 :
    (List.range' 0 30).all checkBucket = true := by decide
private theorem checkBucket_chunk1 :
    (List.range' 30 30).all checkBucket = true := by decide
private theorem checkBucket_chunk2 :
    (List.range' 60 30).all checkBucket = true := by decide
private theorem checkBucket_chunk3 :
    (List.range' 90 30).all checkBucket = true := by decide
private theorem checkBucket_chunk4 :
    (List.range' 120 30).all checkBucket = true := by decide
private theorem checkBucket_chunk5 :
    (List.range' 150 30).all checkBucket = true := by decide
private theorem checkBucket_chunk6 :
    (List.range' 180 30).all checkBucket = true := by decide
private theorem checkBucketSum_chunk0 :
    (List.range' 0 30).all checkBucketSum = true := by decide
private theorem checkBucketSum_chunk1 :
    (List.range' 30 30).all checkBucketSum = true := by decide
private theorem checkBucketSum_chunk2 :
    (List.range' 60 30).all checkBucketSum = true := by decide
private theorem checkBucketSum_chunk3 :
    (List.range' 90 30).all checkBucketSum = true := by decide
private theorem checkBucketSum_chunk4 :
    (List.range' 120 30).all checkBucketSum = true := by decide
private theorem checkBucketSum_chunk5 :
    (List.range' 150 30).all checkBucketSum = true := by decide
private theorem checkBucketSum_chunk6 :
    (List.range' 180 30).all checkBucketSum = true := by decide
private theorem checkBucket_len_chunk0 :
    (List.range' 0 30).foldl (fun s k => s + (certBucket k).length) 0 =
    106 := by decide
private theorem checkBucket_len_chunk1 :
    (List.range' 30 30).foldl (fun s k => s + (certBucket k).length) 0 =
    188 := by decide
private theorem checkBucket_len_chunk2 :
    (List.range' 60 30).foldl (fun s k => s + (certBucket k).length) 0 =
    130 := by decide
private theorem checkBucket_len_chunk3 :
    (List.range' 90 30).foldl (fun s k => s + (certBucket k).length) 0 =
    228 := by decide
private theorem checkBucket_len_chunk4 :
    (List.range' 120 30).foldl (fun s k => s + (certBucket k).length) 0 =
    212 := by decide
private theorem checkBucket_len_chunk5 :
    (List.range' 150 30).foldl (fun s k => s + (certBucket k).length) 0 =
    222 := by decide
private theorem checkBucket_len_chunk6 :
    (List.range' 180 30).foldl (fun s k => s + (certBucket k).length) 0 =
    139 := by decide

private theorem range_210_split :
    List.range 210 = List.range' 0 30 ++ List.range' 30 30 ++ List.range' 60 30 ++
      List.range' 90 30 ++ List.range' 120 30 ++ List.range' 150 30 ++ List.range' 180 30 := by
  have hcat : ∀ a b : Nat, List.range' a 30 ++ List.range' (a + 30) b = List.range' a (30 + b) :=
    fun a b => by rw [List.range'_append]
  rw [List.range_eq_range']
  simp only [List.append_assoc]
  rw [show 180 = 150 + 30 from rfl, hcat, show 150 = 120 + 30 from rfl, hcat,
    show 120 = 90 + 30 from rfl, hcat, show 90 = 60 + 30 from rfl, hcat,
    show 60 = 30 + 30 from rfl, hcat, show 30 = 0 + 30 from rfl, hcat]

private theorem checkBucket_len :
    (List.range 210).foldl (fun s k => s + (certBucket k).length) 0 = 1225 := by
  have hs := fun (s n u : Nat) => foldl_add_shift_nat (fun k => (certBucket k).length)
    (List.range' s n) u
  rw [range_210_split]
  simp only [List.foldl_append]
  rw [hs 180 30, checkBucket_len_chunk6, hs 150 30, checkBucket_len_chunk5,
    hs 120 30, checkBucket_len_chunk4, hs 90 30, checkBucket_len_chunk3,
    hs 60 30, checkBucket_len_chunk2, hs 30 30, checkBucket_len_chunk1,
    checkBucket_len_chunk0]

private theorem checkBucket_all (k : Fin 210) : checkBucket k.val = true := by
  have hklt : k.val < 210 := k.isLt
  have h : (List.range' (k.val / 30 * 30) 30).all checkBucket = true := by
    have hd : k.val / 30 < 7 := by omega
    interval_cases hq : k.val / 30
    · exact checkBucket_chunk0
    · exact checkBucket_chunk1
    · exact checkBucket_chunk2
    · exact checkBucket_chunk3
    · exact checkBucket_chunk4
    · exact checkBucket_chunk5
    · exact checkBucket_chunk6
  exact List.all_eq_true.mp h k.val (by
    rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)

private theorem checkBucketSum_all (k : Fin 210) : checkBucketSum k.val = true := by
  have hklt : k.val < 210 := k.isLt
  have h : (List.range' (k.val / 30 * 30) 30).all checkBucketSum = true := by
    have hd : k.val / 30 < 7 := by omega
    interval_cases hq : k.val / 30
    · exact checkBucketSum_chunk0
    · exact checkBucketSum_chunk1
    · exact checkBucketSum_chunk2
    · exact checkBucketSum_chunk3
    · exact checkBucketSum_chunk4
    · exact checkBucketSum_chunk5
    · exact checkBucketSum_chunk6
  exact List.all_eq_true.mp h k.val (by
    rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)

private def bucketFinset (k : Fin 210) : Finset (Fin 35 × Fin 35) :=
  ((certBucket k.val).filterMap fun (i, j) =>
    if hi : i < 35 then
      if hj : j < 35 then some (⟨i, hi⟩, ⟨j, hj⟩) else none
    else none).toFinset

private theorem mem_bucketFinset_mono (k : Fin 210) {p : Fin 35 × Fin 35}
    (hp : p ∈ bucketFinset k) : (mono3 p.1).add (mono3 p.2) = mono6 k := by
  rcases p with ⟨a, b⟩
  have hb := checkBucket_all k
  unfold checkBucket at hb
  have hall := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hb).2
  simp only [bucketFinset, List.mem_toFinset, List.mem_filterMap] at hp
  obtain ⟨⟨i, j⟩, hij, hopt⟩ := hp
  have hv := hall (i, j) hij
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  split_ifs at hopt with hi hj
  simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hopt
  have ha : a = ⟨i, hi⟩ := Fin.ext hopt.1.symm
  have hb' : b = ⟨j, hj⟩ := Fin.ext hopt.2.symm
  rw [ha, hb']
  simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt k.isLt] using hv.2

private theorem bucketFinset_card (k : Fin 210) :
    (bucketFinset k).card = (certBucket k.val).length := by
  have hb := checkBucket_all k
  unfold checkBucket at hb
  obtain ⟨hnodup, hall_b⟩ := Bool.and_eq_true _ _ |>.mp hb
  have hnd : (certBucket k.val).Nodup := decide_eq_true_eq.mp hnodup
  have hall := List.all_eq_true.mp hall_b
  let fn : Nat × Nat → Option (Fin 35 × Fin 35) := fun (i, j) =>
    if hi : i < 35 then if hj : j < 35 then some (⟨i, hi⟩, ⟨j, hj⟩) else none else none
  have hlen : ((certBucket k.val).filterMap fn).length = (certBucket k.val).length := by
    have : ∀ l : List (Nat × Nat), (∀ p ∈ l, p.1 < 35 ∧ p.2 < 35) →
        (l.filterMap fn).length = l.length := fun l => by
      induction l with
      | nil => intro _; rfl
      | cons hd tl ih =>
        intro hl; obtain ⟨h1, h2⟩ := hl hd List.mem_cons_self
        simp [fn, h1, h2, ih fun p hp => hl p (List.mem_cons_of_mem _ hp)]
    exact this _ fun (i, j) hij => by
      have := hall (i, j) hij
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨this.1.1, this.1.2⟩
  have hnd2 : ((certBucket k.val).filterMap fn).Nodup := by
    have : ∀ l : List (Nat × Nat), l.Nodup → (l.filterMap fn).Nodup := fun l => by
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hnd'; obtain ⟨hnmem, htl⟩ := List.nodup_cons.mp hnd'; rcases hd with ⟨i, j⟩
        by_cases hi : i < 35
        · by_cases hj : j < 35
          · simp only [List.filterMap_cons, fn, dite_eq_left hi, dite_eq_left hj]
            refine List.nodup_cons.mpr ⟨?_, ih htl⟩
            intro hmem; rw [List.mem_filterMap] at hmem
            obtain ⟨⟨i', j'⟩, hmem', heq'⟩ := hmem
            split_ifs at heq' with hi' hj'
            simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at heq'
            rcases heq' with ⟨rfl, rfl⟩; exact hnmem hmem'
          · simp [fn, hi, hj, ih htl]
        · simp [fn, hi, ih htl]
    exact this _ hnd
  change ((certBucket k.val).filterMap fn).toFinset.card = _
  rw [List.toFinset_card_of_nodup hnd2, hlen]

private theorem bucketFinset_sum_eq (M : Fin 35 → Fin 35 → ℤ) (MN : Nat → Nat → Int)
    (hMM : ∀ (i j : Nat) (hi : i < 35) (hj : j < 35), MN i j = M ⟨i, hi⟩ ⟨j, hj⟩)
    (k : Fin 210) :
    ∑ p ∈ bucketFinset k, M p.1 p.2 =
      (certBucket k.val).foldl (fun acc (i, j) => acc + MN i j) 0 := by
  have hb := checkBucket_all k
  unfold checkBucket at hb
  obtain ⟨hnodup, hall_b⟩ := Bool.and_eq_true _ _ |>.mp hb
  have hnd : (certBucket k.val).Nodup := decide_eq_true_eq.mp hnodup
  have hall := List.all_eq_true.mp hall_b
  let fn : Nat × Nat → Option (Fin 35 × Fin 35) := fun (i, j) =>
    if hi : i < 35 then if hj : j < 35 then some (⟨i, hi⟩, ⟨j, hj⟩) else none else none
  have hfold_eq : ∀ (l : List (Nat × Nat)) (acc : Int),
      l.Nodup → (∀ p ∈ l, p.1 < 35 ∧ p.2 < 35) →
      l.foldl (fun s (i, j) => s + MN i j) acc =
      acc + ((l.filterMap fn).toFinset.sum fun p => M p.1 p.2) := fun l => by
    induction l with
    | nil => intro acc _ _; simp
    | cons hd tl ih =>
      intro acc hnd' hl
      obtain ⟨hnmem, htl⟩ := List.nodup_cons.mp hnd'
      obtain ⟨h1, h2⟩ := hl hd List.mem_cons_self
      rcases hd with ⟨i, j⟩
      simp only [List.foldl_cons, List.filterMap_cons, fn, dite_eq_left h1, dite_eq_left h2,
        List.toFinset_cons]
      have hnot : (⟨i, h1⟩, ⟨j, h2⟩) ∉ (tl.filterMap fn).toFinset := by
        rw [List.mem_toFinset, List.mem_filterMap]
        rintro ⟨⟨i', j'⟩, hmem', heq'⟩
        dsimp only [fn] at heq'
        split_ifs at heq' with hi' hj'
        simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at heq'
        rcases heq' with ⟨rfl, rfl⟩; exact hnmem hmem'
      rw [Finset.sum_insert hnot, ih (acc + MN i j) htl
        (fun p hp => hl p (List.mem_cons_of_mem _ hp)), hMM i j h1 h2]; ring
  have h := hfold_eq (certBucket k.val) 0 hnd (fun (i, j) hij => by
    have := hall (i, j) hij
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2⟩)
  rw [zero_add] at h
  change ((certBucket k.val).filterMap fn).toFinset.sum (fun p => M p.1 p.2) = _
  exact h.symm

private theorem exp5_lt_trans {a b c : Exp5} (h1 : a.lt b = true) (h2 : b.lt c = true) :
    a.lt c = true := by
  unfold Exp5.lt at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> simp_all <;> omega

private theorem exp5_lt_irrefl (a : Exp5) : a.lt a = false := by simp [Exp5.lt]

private def mono6StepOk (k : Nat) : Bool :=
  (mono6 ⟨k % 210, Nat.mod_lt _ (by omega)⟩).lt
    (mono6 ⟨(k + 1) % 210, Nat.mod_lt _ (by omega)⟩)

private theorem mono6_step_0 : (List.range' 0 30).all mono6StepOk = true := by decide
private theorem mono6_step_1 : (List.range' 30 30).all mono6StepOk = true := by decide
private theorem mono6_step_2 : (List.range' 60 30).all mono6StepOk = true := by decide
private theorem mono6_step_3 : (List.range' 90 30).all mono6StepOk = true := by decide
private theorem mono6_step_4 : (List.range' 120 30).all mono6StepOk = true := by decide
private theorem mono6_step_5 : (List.range' 150 30).all mono6StepOk = true := by decide
private theorem mono6_step_6 : (List.range' 180 29).all mono6StepOk = true := by decide

private theorem mono6_lt_of_lt {a b : Fin 210} (h : a.val < b.val) :
    (mono6 a).lt (mono6 b) = true := by
  have hstep : ∀ k : Nat, (hk : k < 209) →
      (mono6 ⟨k, by omega⟩).lt (mono6 ⟨k + 1, by omega⟩) = true := fun k hk => by
    have hch : mono6StepOk k = true := by
      have hd : k / 30 < 7 := by omega
      interval_cases hq : k / 30
      · exact List.all_eq_true.mp mono6_step_0
          k (by rw [List.mem_range']; exact ⟨k % 30, by omega, by omega⟩)
      · exact List.all_eq_true.mp mono6_step_1
          k (by rw [List.mem_range']; exact ⟨k % 30, by omega, by omega⟩)
      · exact List.all_eq_true.mp mono6_step_2
          k (by rw [List.mem_range']; exact ⟨k % 30, by omega, by omega⟩)
      · exact List.all_eq_true.mp mono6_step_3
          k (by rw [List.mem_range']; exact ⟨k % 30, by omega, by omega⟩)
      · exact List.all_eq_true.mp mono6_step_4
          k (by rw [List.mem_range']; exact ⟨k % 30, by omega, by omega⟩)
      · exact List.all_eq_true.mp mono6_step_5
          k (by rw [List.mem_range']; exact ⟨k % 30, by omega, by omega⟩)
      · exact List.all_eq_true.mp mono6_step_6
          k (by rw [List.mem_range']; exact ⟨k % 30, by omega, by omega⟩)
    unfold mono6StepOk at hch
    simpa [Nat.mod_eq_of_lt (by omega : k < 210), Nat.mod_eq_of_lt (by omega : k + 1 < 210)]
      using hch
  have hrec : ∀ d : Nat, ∀ a : Fin 210, (hab : a.val + d + 1 < 210) →
      (mono6 a).lt (mono6 ⟨a.val + d + 1, hab⟩) = true := fun d => by
    induction d with
    | zero => intro a hab; exact hstep a.val (by omega)
    | succ d ih =>
        intro a hab
        exact exp5_lt_trans (ih a (by omega)) (hstep (a.val + d + 1) (by omega))
  have hd : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
  simpa [hd] using hrec (b.val - a.val - 1) a (by omega)

theorem mono6_injective : Function.Injective mono6 := fun a b hab => by
  rcases lt_trichotomy a.val b.val with h | h | h
  · have := mono6_lt_of_lt h; rw [hab, exp5_lt_irrefl] at this; cases this
  · exact Fin.ext h
  · have := mono6_lt_of_lt h; rw [hab, exp5_lt_irrefl] at this; cases this

private theorem bucketFinset_disjoint :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin 210)) bucketFinset := fun k1 _ k2 _ hne => by
  change Disjoint (bucketFinset k1) (bucketFinset k2)
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  exact hne (mono6_injective ((mem_bucketFinset_mono k1 hp1).symm.trans
    (mem_bucketFinset_mono k2 hp2)))

private theorem biUnion_bucketFinset_eq_univ :
    Finset.univ.biUnion bucketFinset = (Finset.univ : Finset (Fin 35 × Fin 35)) := by
  have hcard_sum : ∑ k : Fin 210, (bucketFinset k).card = 1225 := by
    simp only [bucketFinset_card]
    have : ∀ (n : Nat) (hn : n ≤ 210) (s : Nat),
        (List.range n).foldl (fun t k => t + (certBucket k).length) s =
        s + ∑ k ∈ Finset.univ.filter (fun k : Fin 210 => k.val < n), (certBucket k.val).length := by
      intro n; induction n with
      | zero => intro _ s; simp
      | succ n ih =>
        intro hn s
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega) s]
        have hflt : Finset.univ.filter (fun k : Fin 210 => k.val < n + 1) =
            insert ⟨n, by omega⟩ (Finset.univ.filter fun k : Fin 210 => k.val < n) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hflt, Finset.sum_insert (by simp)]; ring
    have h0 := this 210 le_rfl 0
    simp only [Fin.isLt, Finset.filter_true_of_mem (fun _ _ => trivial), zero_add] at h0
    rw [← h0]; exact checkBucket_len
  apply Finset.eq_univ_of_card
  rw [Finset.card_biUnion bucketFinset_disjoint, hcard_sum]
  norm_num [Fintype.card_prod, Fintype.card_fin]

private theorem intQuadForm_eq_sum_mono6 (M : Fin 35 → Fin 35 → ℤ) (v : Fin 210 → ℤ)
    (h : ∀ k : Fin 210, ∑ p ∈ bucketFinset k, M p.1 p.2 = v k) (t : Fin 5 → ℝ) :
    intQuadForm M (fun i => evalExp5 (mono3 i) t) =
      ∑ k : Fin 210, (v k : ℝ) * evalExp5 (mono6 k) t := by
  unfold intQuadForm
  calc ∑ i : Fin 35, ∑ j : Fin 35,
          (M i j : ℝ) * evalExp5 (mono3 i) t * evalExp5 (mono3 j) t
      = ∑ p : Fin 35 × Fin 35, (M p.1 p.2 : ℝ) * evalExp5 ((mono3 p.1).add (mono3 p.2)) t := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [evalExp5_add]; ring
    _ = ∑ k : Fin 210, ∑ p ∈ bucketFinset k,
          (M p.1 p.2 : ℝ) * evalExp5 ((mono3 p.1).add (mono3 p.2)) t := by
        rw [← biUnion_bucketFinset_eq_univ, Finset.sum_biUnion bucketFinset_disjoint]
    _ = ∑ k : Fin 210, ((∑ p ∈ bucketFinset k, M p.1 p.2 : ℤ) : ℝ) * evalExp5 (mono6 k) t :=
        Finset.sum_congr rfl fun k _ => by
          rw [Int.cast_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p hp => by rw [mem_bucketFinset_mono k hp]
    _ = ∑ k : Fin 210, (v k : ℝ) * evalExp5 (mono6 k) t :=
        Finset.sum_congr rfl fun k _ => by rw [h k]

theorem certG_quad_eq_target (t : Fin 5 → ℝ) :
    intQuadForm certG (fun i => evalExp5 (mono3 i) t) =
      ∑ k : Fin 210, (targetVec k : ℝ) * evalExp5 (mono6 k) t :=
  intQuadForm_eq_sum_mono6 certG targetVec (fun k => by
    rw [bucketFinset_sum_eq certG (fun i j => (certGList i).getD j 0) (fun _ _ _ _ => rfl) k]
    have h := eq_of_beq (checkBucketSum_all k)
    have hk_eq : (⟨k.val % 210, Nat.mod_lt _ (by omega)⟩ : Fin 210) = k :=
      Fin.ext (Nat.mod_eq_of_lt k.isLt)
    rwa [hk_eq] at h) t

/-! ## Section 6: Exact 35-dim minor certificate and final phase-retrieval theorems -/

private def qPoly (j k : Fin 4) : CPoly5 :=
  match j.val, k.val with
  | 0, 1 => (
    [(⟨0, 0, 0, 0, 1⟩, 91), (⟨0, 0, 0, 1, 0⟩, 66), (⟨0, 0, 1, 0, 0⟩, 136),
     (⟨0, 1, 0, 0, 0⟩, (-53))],
    [(⟨0, 0, 0, 0, 1⟩, (-55)), (⟨0, 0, 0, 1, 0⟩, (-143)), (⟨0, 0, 1, 0, 0⟩, (-22)),
     (⟨0, 1, 0, 0, 0⟩, (-38)), (⟨1, 0, 0, 0, 0⟩, 17)])
  | 1, 0 => (
    [(⟨0, 0, 0, 0, 1⟩, 91), (⟨0, 0, 0, 1, 0⟩, 66), (⟨0, 0, 1, 0, 0⟩, 136),
     (⟨0, 1, 0, 0, 0⟩, (-53))],
    [(⟨0, 0, 0, 0, 1⟩, 55), (⟨0, 0, 0, 1, 0⟩, 143), (⟨0, 0, 1, 0, 0⟩, 22),
     (⟨0, 1, 0, 0, 0⟩, 38), (⟨1, 0, 0, 0, 0⟩, (-17))])
  | 0, 2 => (
    [(⟨0, 0, 0, 0, 1⟩, (-83)), (⟨0, 0, 0, 1, 0⟩, 103), (⟨0, 1, 0, 0, 0⟩, (-94)),
     (⟨1, 0, 0, 0, 0⟩, 41)],
    [(⟨0, 0, 0, 0, 1⟩, 5), (⟨0, 0, 0, 1, 0⟩, 37), (⟨0, 0, 1, 0, 0⟩, (-44)),
     (⟨0, 1, 0, 0, 0⟩, (-40)), (⟨1, 0, 0, 0, 0⟩, (-77))])
  | 2, 0 => (
    [(⟨0, 0, 0, 0, 1⟩, (-83)), (⟨0, 0, 0, 1, 0⟩, 103), (⟨0, 1, 0, 0, 0⟩, (-94)),
     (⟨1, 0, 0, 0, 0⟩, 41)],
    [(⟨0, 0, 0, 0, 1⟩, (-5)), (⟨0, 0, 0, 1, 0⟩, (-37)), (⟨0, 0, 1, 0, 0⟩, 44),
     (⟨0, 1, 0, 0, 0⟩, 40), (⟨1, 0, 0, 0, 0⟩, 77)])
  | 0, 3 => (
    [(⟨0, 0, 0, 0, 1⟩, 208), (⟨0, 0, 0, 1, 0⟩, (-122)), (⟨0, 0, 1, 0, 0⟩, 46),
     (⟨0, 1, 0, 0, 0⟩, (-10)), (⟨1, 0, 0, 0, 0⟩, 30)],
    [(⟨0, 0, 0, 0, 1⟩, 140), (⟨0, 0, 0, 1, 0⟩, 7), (⟨0, 0, 1, 0, 0⟩, (-78)),
     (⟨0, 1, 0, 0, 0⟩, (-66)), (⟨1, 0, 0, 0, 0⟩, 37)])
  | 3, 0 => (
    [(⟨0, 0, 0, 0, 1⟩, 208), (⟨0, 0, 0, 1, 0⟩, (-122)), (⟨0, 0, 1, 0, 0⟩, 46),
     (⟨0, 1, 0, 0, 0⟩, (-10)), (⟨1, 0, 0, 0, 0⟩, 30)],
    [(⟨0, 0, 0, 0, 1⟩, (-140)), (⟨0, 0, 0, 1, 0⟩, (-7)), (⟨0, 0, 1, 0, 0⟩, 78),
     (⟨0, 1, 0, 0, 0⟩, 66), (⟨1, 0, 0, 0, 0⟩, (-37))])
  | 1, 2 => (
    [(⟨0, 0, 0, 0, 1⟩, (-7)), (⟨0, 0, 0, 1, 0⟩, 9), (⟨0, 0, 1, 0, 0⟩, (-4)),
     (⟨0, 1, 0, 0, 0⟩, 12), (⟨1, 0, 0, 0, 0⟩, (-8))],
    [(⟨0, 0, 0, 0, 1⟩, 42), (⟨0, 0, 0, 1, 0⟩, (-19)), (⟨0, 0, 1, 0, 0⟩, (-12)),
     (⟨0, 1, 0, 0, 0⟩, (-7)), (⟨1, 0, 0, 0, 0⟩, (-16))])
  | 2, 1 => (
    [(⟨0, 0, 0, 0, 1⟩, (-7)), (⟨0, 0, 0, 1, 0⟩, 9), (⟨0, 0, 1, 0, 0⟩, (-4)),
     (⟨0, 1, 0, 0, 0⟩, 12), (⟨1, 0, 0, 0, 0⟩, (-8))],
    [(⟨0, 0, 0, 0, 1⟩, (-42)), (⟨0, 0, 0, 1, 0⟩, 19), (⟨0, 0, 1, 0, 0⟩, 12),
     (⟨0, 1, 0, 0, 0⟩, 7), (⟨1, 0, 0, 0, 0⟩, 16)])
  | 1, 3 => (
    [(⟨0, 0, 0, 0, 1⟩, (-79)), (⟨0, 0, 0, 1, 0⟩, (-11)), (⟨0, 0, 1, 0, 0⟩, 45),
     (⟨0, 1, 0, 0, 0⟩, 6), (⟨1, 0, 0, 0, 0⟩, 28)],
    [(⟨0, 0, 0, 0, 1⟩, 59), (⟨0, 0, 0, 1, 0⟩, 7), (⟨0, 0, 1, 0, 0⟩, (-44)),
     (⟨0, 1, 0, 0, 0⟩, (-41)), (⟨1, 0, 0, 0, 0⟩, (-10))])
  | 3, 1 => (
    [(⟨0, 0, 0, 0, 1⟩, (-79)), (⟨0, 0, 0, 1, 0⟩, (-11)), (⟨0, 0, 1, 0, 0⟩, 45),
     (⟨0, 1, 0, 0, 0⟩, 6), (⟨1, 0, 0, 0, 0⟩, 28)],
    [(⟨0, 0, 0, 0, 1⟩, (-59)), (⟨0, 0, 0, 1, 0⟩, (-7)), (⟨0, 0, 1, 0, 0⟩, 44),
     (⟨0, 1, 0, 0, 0⟩, 41), (⟨1, 0, 0, 0, 0⟩, 10)])
  | 2, 3 => (
    [(⟨0, 0, 0, 0, 1⟩, (-16)), (⟨0, 0, 0, 1, 0⟩, (-28)), (⟨0, 0, 1, 0, 0⟩, 9),
     (⟨0, 1, 0, 0, 0⟩, (-17)), (⟨1, 0, 0, 0, 0⟩, 10)],
    [(⟨0, 0, 0, 0, 1⟩, 35), (⟨0, 0, 0, 1, 0⟩, (-29)), (⟨0, 0, 1, 0, 0⟩, (-16)),
     (⟨0, 1, 0, 0, 0⟩, (-26)), (⟨1, 0, 0, 0, 0⟩, 4)])
  | 3, 2 => (
    [(⟨0, 0, 0, 0, 1⟩, (-16)), (⟨0, 0, 0, 1, 0⟩, (-28)), (⟨0, 0, 1, 0, 0⟩, 9),
     (⟨0, 1, 0, 0, 0⟩, (-17)), (⟨1, 0, 0, 0, 0⟩, 10)],
    [(⟨0, 0, 0, 0, 1⟩, (-35)), (⟨0, 0, 0, 1, 0⟩, 29), (⟨0, 0, 1, 0, 0⟩, 16),
     (⟨0, 1, 0, 0, 0⟩, 26), (⟨1, 0, 0, 0, 0⟩, (-4))])
  | _, _ => ([], [])

private theorem cpeval_qPoly (j k : Fin 4) (t : Fin 5 → ℝ) :
    cpeval (qPoly j k) t = QParam t j k := by
  fin_cases j <;> fin_cases k <;>
    simp [cpeval, qPoly, evalPoly5, evalExp5, QParam, hermFrom12, kerBasisInt,
      Fin.sum_univ_five] <;> ring

private def det3Poly (r0 r1 r2 c0 c1 c2 : Fin 4) : CPoly5 :=
  cpadd
    (cpsub
      (cpmul (qPoly r0 c0) (cpsub (cpmul (qPoly r1 c1) (qPoly r2 c2))
                                  (cpmul (qPoly r1 c2) (qPoly r2 c1))))
      (cpmul (qPoly r0 c1) (cpsub (cpmul (qPoly r1 c0) (qPoly r2 c2))
                                  (cpmul (qPoly r1 c2) (qPoly r2 c0)))))
    (cpmul (qPoly r0 c2) (cpsub (cpmul (qPoly r1 c0) (qPoly r2 c1))
                                (cpmul (qPoly r1 c1) (qPoly r2 c0))))

private theorem cpeval_det3Poly (r0 r1 r2 c0 c1 c2 : Fin 4) (t : Fin 5 → ℝ) :
    cpeval (det3Poly r0 r1 r2 c0 c1 c2) t = det3 (QParam t) r0 r1 r2 c0 c1 c2 := by
  simp only [det3Poly, det3, cpeval_cpadd, cpeval_cpsub, cpeval_cpmul, cpeval_qPoly]

private def minorPoly (r c : Fin 4) : CPoly5 :=
  let rt := omitIdx r; let ct := omitIdx c
  det3Poly rt.1 rt.2.1 rt.2.2 ct.1 ct.2.1 ct.2.2

/-- Build a sparse degree-3 polynomial from a 35-element coefficient list in `mono3` order. -/
private def poly3OfList (v : List Int) : Poly5 :=
  (List.range 35).filterMap fun i =>
    let c := v.getD i 0
    if c == 0 then none else some (mono3 ⟨i % 35, Nat.mod_lt _ (by omega)⟩, c)

private theorem evalPoly5_poly3OfList (v : List Int) (t : Fin 5 → ℝ) :
    evalPoly5 (poly3OfList v) t =
      ∑ i : Fin 35, ((v.getD i.val 0 : ℤ) : ℝ) * evalExp5 (mono3 i) t := by
  have hgen : ∀ (l : List Nat), (∀ i ∈ l, i < 35) →
      evalPoly5 (l.filterMap fun i =>
        let c := v.getD i 0
        if c == 0 then none else some (mono3 ⟨i % 35, Nat.mod_lt _ (by omega)⟩, c)) t =
      (l.map fun i => ((v.getD i 0 : ℤ) : ℝ) *
        evalExp5 (mono3 ⟨i % 35, Nat.mod_lt _ (by omega)⟩) t).sum := fun l => by
    induction l with
    | nil => intro _; simp [evalPoly5]
    | cons hd tl ih =>
      intro hl
      have htl := ih fun i hi => hl i (List.mem_cons_of_mem _ hi)
      by_cases hc : (v.getD hd 0 == 0) = true
      · have hc0 : (v.getD hd 0 : ℝ) = 0 := by exact_mod_cast (beq_iff_eq.mp hc)
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons, hc, ↓reduceIte, htl,
          hc0, zero_mul, zero_add]
      · simp only [List.filterMap_cons, List.map_cons, List.sum_cons, hc, Bool.false_eq_true,
          ↓reduceIte, evalPoly5, htl]
  have h1 := hgen (List.range 35) fun i hi => List.mem_range.mp hi
  unfold poly3OfList
  rw [h1]
  have hsum : ∀ (k : Nat) (hk : k ≤ 35),
      ((List.range k).map fun i => ((v.getD i 0 : ℤ) : ℝ) *
        evalExp5 (mono3 ⟨i % 35, Nat.mod_lt _ (by omega)⟩) t).sum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 35 => i.val < k),
        ((v.getD i.val 0 : ℤ) : ℝ) * evalExp5 (mono3 i) t := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih (by omega)]
      have hflt : Finset.univ.filter (fun i : Fin 35 => i.val < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter fun i : Fin 35 => i.val < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hk_eq : (⟨k % 35, Nat.mod_lt _ (by omega)⟩ : Fin 35) = ⟨k, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hflt, Finset.sum_insert (by simp), hk_eq]; ring
  simpa using hsum 35 le_rfl

private def mReList : Nat → List Int
  | 0 =>
    [106358, (-330464), 111326, 21460, (-150262), 277532, (-84102), 81506, (-48966), (-16648),
     (-140814), 204394, (-6648), 127870, (-111740), (-26112), 53382, (-3276), (-25078), 11194,
     (-85384), 184452, (-41396), 91108, (-76480), (-27312), 120908, (-99860), (-58508),
     (-56896), (-2288), (-17000), 576, (-1000), 2944]
  | 1 =>
    [(-356152), 958094, (-1690240), 385562, 1516464, (-973374), 400522, (-647440), 201536,
     (-2992), 2058520, (-1345090), 408150, (-356992), 653056, (-470760), 1094112, (-177224),
     (-633152), (-423528), 1010714, (-444310), 227880, (-843306), (-351732), 144336,
     (-1711102), 741392, (-4824), 404592, 376838, (-204190), (-13014), (-182550), (-1764)]
  | 2 =>
    [1079216, 6784084, 278154, (-38610), (-4191728), (-4602442), 731826, (-1036568), (-513192),
     1561928, (-411928), (-6337428), 803434, (-2338248), 2231904, 1229788, 222336, 1041578,
     278200, (-219220), (-165924), (-157316), 26220, 1924626, (-1173244), 380872, (-152220),
     375714, (-591784), 111734, (-16982), (-375850), 111930, (-168220), 45424]
  | 3 =>
    [(-235648), (-211342), 1537142, (-625372), (-145644), 181396, (-240384), (-320784),
     (-16528), 135872, (-1127538), (-595280), 200394, (-124252), 816548, 313088, (-93270),
     193642, (-190272), 176376, (-136590), 51456, (-278496), (-570964), (-62816), 353504,
     1272532, 653904, 445580, (-157134), (-62126), (-195572), 229088, (-254410), 43248]
  | 4 =>
    [(-812817), 833013, (-492777), (-15627), 475795, (-153462), (-157840), 95388, (-64639),
     (-67144), 275728, (-899862), 208497, 483216, (-316217), (-253619), (-84830), 126178,
     (-312780), (-56993), 183009, 363744, 80173, (-141331), (-97620), 13645, 376517, (-96816),
     (-113195), (-91310), (-96682), (-89408), 40868, (-30962), 18580]
  | 5 =>
    [(-2247168), 1157700, 627063, 56943, 1978589, (-1366529), (-358417), (-150616), 267169,
     (-118112), 819356, (-781674), (-193086), 441137, 151741, (-518169), 244304, 114244,
     (-581511), (-168830), 1405482, (-553937), (-152207), (-955818), 352423, 140197, (-313153),
     183051, 9172, (-9338), (-239468), 63220, 86962, (-21748), 15024]
  | 6 =>
    [(-817215), 843974, (-392988), 21185, 392744, (-32531), 18783, (-6252), (-56386), (-7832),
     417241, (-620409), 121096, 153745, (-128635), (-26922), 113366, 18174, (-192326),
     (-36692), 717835, (-213582), 123605, (-464591), 42299, 61588, (-219589), 138533, 105814,
     (-73036), (-302082), (-5154), 117184, 95216, 31696]
  | 7 =>
    [1668316, (-2898999), 561434, 783645, 1613532, (-1842848), (-465698), (-1714136), 624304,
     323468, 680836, (-909263), (-160857), (-2663866), 2051744, (-258438), 636370, 330360,
     (-483664), (-402670), 1990803, 389863, (-573668), (-1255084), (-121540), 318308,
     (-2555081), 756699, 94410, 511586, 248111, 4007, (-44650), (-210982), (-61200)]
  | 8 =>
    [(-1462972), 2006636, (-357865), (-576223), 817924, (-854105), 865741, (-320686), (-94774),
     163592, (-1504463), 534898, 369523, 543255, (-609557), 363624, 161317, 66519, 279234,
     127314, 1682436, (-507421), 737824, (-1525157), 365792, 420094, 430929, (-96321), 252025,
     (-3239), (-1136146), (-134847), 422699, 114082, 149198]
  | 9 =>
    [1493782, 1727757, 602271, 1039379, 796146, (-533929), (-192956), (-1369954), 1212162,
     219300, (-519948), (-833998), 167189, 1663709, 434095, 655944, (-146975), 861804, 233423,
     185475, (-1590239), (-1645566), (-530170), (-1448983), 688106, 641526, 905092, (-118105),
     69249, (-283248), 270331, 377611, 164482, 22708, (-29444)]
  | _ => []
private def mImList : Nat → List Int
  | 0 =>
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0]
  | 1 =>
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0]
  | 2 =>
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0]
  | 3 =>
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0]
  | 4 =>
    [(-249859), (-8175), (-98686), (-316746), 155651, 176593, 101456, (-59302), (-96296),
     21574, (-56207), 460998, (-344151), 40128, (-338620), 5928, 193668, (-275840), (-165756),
     (-101838), 394273, (-98303), 247568, (-393276), 84154, 108610, (-235757), 167003, 210246,
     85214, (-134548), (-13620), 48172, 29676, 6592]
  | 5 =>
    [(-245894), (-826132), (-602717), (-74731), 580637, 632097, 252118, (-498300), (-38114),
     133870, (-596112), 815608, (-41809), (-205598), (-418565), 361886, 340407, (-358811),
     113773, (-41355), 1401606, 388941, 229153, (-1357860), (-52420), 320058, (-648631),
     (-1404), 519893, 147264, (-559264), (-75890), 228534, 153070, 53940]
  | 6 =>
    [488537, (-673710), 381539, (-105999), (-252504), 688902, (-246431), (-16278), (-121042),
     3800, 169522, 313276, (-228973), (-292890), (-75330), 99292, (-25004), (-85493), 61933,
     (-65575), (-208015), 200595, (-61019), 55358, (-183495), 1412, (-492255), (-8628), 184605,
     164502, 97368, 2610, (-12264), 76174, (-14464)]
  | 7 =>
    [5397564, (-5435355), 2383644, (-468178), (-1684584), 2496974, 267583, (-333800),
     (-1122302), 102500, (-1200756), 4636688, (-1318814), (-1802898), (-636265), 100218,
     (-923490), (-513327), 272612, 124430, (-1827633), 596931, 464624, 130810, (-423760),
     399050, (-101328), 349288, 363007, 223105, 7801, (-288580), 184361, (-163934), 62278]
  | 8 =>
    [(-1223214), 3058468, (-1965903), (-327389), (-107216), 472477, (-46403), 286146,
     (-294670), (-33440), (-1295747), 1617250, 819681, 973865, (-1480143), 372880, 812657,
     (-918359), 867136, 328096, 824118, (-308639), 7344, (-327731), 34056, (-81874), 235269,
     (-987561), 106915, (-247911), (-730774), 213135, 238243, 512412, 59182]
  | 9 =>
    [1823088, (-73693), (-1819715), (-593912), 2687342, (-2398961), (-353707), (-41974),
     140198, (-664416), (-721696), 1900511, (-305809), (-1418553), (-511339), (-930244),
     178396, (-700748), 44934, 88610, (-271347), (-449532), 636694, 151893, 1192500, (-421626),
     (-695713), (-112705), 218667, 134357, 107387, 219460, (-300665), 195230, (-45594)]
  | _ => []

private theorem minorPoly_re_0 :
    ((minorPoly 0 0).1 == poly3OfList (mReList 0)) = true := by decide
private theorem minorPoly_im_0 :
    ((minorPoly 0 0).2 == poly3OfList (mImList 0)) = true := by decide
private theorem minorPoly_re_1 :
    ((minorPoly 1 1).1 == poly3OfList (mReList 1)) = true := by decide
private theorem minorPoly_im_1 :
    ((minorPoly 1 1).2 == poly3OfList (mImList 1)) = true := by decide
private theorem minorPoly_re_2 :
    ((minorPoly 2 2).1 == poly3OfList (mReList 2)) = true := by decide
private theorem minorPoly_im_2 :
    ((minorPoly 2 2).2 == poly3OfList (mImList 2)) = true := by decide
private theorem minorPoly_re_3 :
    ((minorPoly 3 3).1 == poly3OfList (mReList 3)) = true := by decide
private theorem minorPoly_im_3 :
    ((minorPoly 3 3).2 == poly3OfList (mImList 3)) = true := by decide
private theorem minorPoly_re_4 :
    ((minorPoly 0 1).1 == poly3OfList (mReList 4)) = true := by decide
private theorem minorPoly_im_4 :
    ((minorPoly 0 1).2 == poly3OfList (mImList 4)) = true := by decide
private theorem minorPoly_re_5 :
    ((minorPoly 0 2).1 == poly3OfList (mReList 5)) = true := by decide
private theorem minorPoly_im_5 :
    ((minorPoly 0 2).2 == poly3OfList (mImList 5)) = true := by decide
private theorem minorPoly_re_6 :
    ((minorPoly 0 3).1 == poly3OfList (mReList 6)) = true := by decide
private theorem minorPoly_im_6 :
    ((minorPoly 0 3).2 == poly3OfList (mImList 6)) = true := by decide
private theorem minorPoly_re_7 :
    ((minorPoly 1 2).1 == poly3OfList (mReList 7)) = true := by decide
private theorem minorPoly_im_7 :
    ((minorPoly 1 2).2 == poly3OfList (mImList 7)) = true := by decide
private theorem minorPoly_re_8 :
    ((minorPoly 1 3).1 == poly3OfList (mReList 8)) = true := by decide
private theorem minorPoly_im_8 :
    ((minorPoly 1 3).2 == poly3OfList (mImList 8)) = true := by decide
private theorem minorPoly_re_9 :
    ((minorPoly 2 3).1 == poly3OfList (mReList 9)) = true := by decide
private theorem minorPoly_im_9 :
    ((minorPoly 2 3).2 == poly3OfList (mImList 9)) = true := by decide

private def minorGramNat (i j : Nat) : Int :=
  ((List.range 10).foldl (fun s idx =>
    let wt : Int := if idx < 4 then 1 else 2
    s + wt * ((mReList idx).getD i 0 * (mReList idx).getD j 0 +
              (mImList idx).getD i 0 * (mImList idx).getD j 0)) 0)

private def minorGram (i j : Fin 35) : ℤ := minorGramNat i.val j.val

private def checkMinorBucket (k : Nat) : Bool :=
  (certBucket k).foldl (fun acc (i, j) => acc + minorGramNat i j) 0 ==
    pIntVec ⟨k % 210, Nat.mod_lt _ (by omega)⟩

private def wS6List : List Int :=
  [1, 3, 3, 1, 3, 6, 3, 3, 3, 1, 3, 6, 3, 6, 6, 3, 3, 3, 3, 1, 3, 6, 3, 6, 6, 3, 6, 6, 6, 3, 3,
   3, 3, 3, 1]

private def wS6MatNat (i j : Nat) : Int := if i == j then wS6List.getD i 0 else 0
private def wS6Mat (i j : Fin 35) : ℤ := wS6MatNat i.val j.val

private def checkS6Bucket (k : Nat) : Bool :=
  (certBucket k).foldl (fun acc (i, j) => acc + wS6MatNat i j) 0 ==
    s6Vec ⟨k % 210, Nat.mod_lt _ (by omega)⟩

private theorem checkMinorBucket_chunk0 :
    (List.range' 0 30).all checkMinorBucket = true := by decide
private theorem checkMinorBucket_chunk1 :
    (List.range' 30 30).all checkMinorBucket = true := by decide
private theorem checkMinorBucket_chunk2 :
    (List.range' 60 30).all checkMinorBucket = true := by decide
private theorem checkMinorBucket_chunk3 :
    (List.range' 90 30).all checkMinorBucket = true := by decide
private theorem checkMinorBucket_chunk4 :
    (List.range' 120 30).all checkMinorBucket = true := by decide
private theorem checkMinorBucket_chunk5 :
    (List.range' 150 30).all checkMinorBucket = true := by decide
private theorem checkMinorBucket_chunk6 :
    (List.range' 180 30).all checkMinorBucket = true := by decide
private theorem checkS6Bucket_chunk0 :
    (List.range' 0 30).all checkS6Bucket = true := by decide
private theorem checkS6Bucket_chunk1 :
    (List.range' 30 30).all checkS6Bucket = true := by decide
private theorem checkS6Bucket_chunk2 :
    (List.range' 60 30).all checkS6Bucket = true := by decide
private theorem checkS6Bucket_chunk3 :
    (List.range' 90 30).all checkS6Bucket = true := by decide
private theorem checkS6Bucket_chunk4 :
    (List.range' 120 30).all checkS6Bucket = true := by decide
private theorem checkS6Bucket_chunk5 :
    (List.range' 150 30).all checkS6Bucket = true := by decide
private theorem checkS6Bucket_chunk6 :
    (List.range' 180 30).all checkS6Bucket = true := by decide

private theorem checkMinorBucket_all (k : Fin 210) : checkMinorBucket k.val = true := by
  have hklt : k.val < 210 := k.isLt
  have hd : k.val / 30 < 7 := by omega
  interval_cases hq : k.val / 30
  · exact List.all_eq_true.mp checkMinorBucket_chunk0
      k.val (by rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)
  · exact List.all_eq_true.mp checkMinorBucket_chunk1
      k.val (by rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)
  · exact List.all_eq_true.mp checkMinorBucket_chunk2
      k.val (by rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)
  · exact List.all_eq_true.mp checkMinorBucket_chunk3
      k.val (by rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)
  · exact List.all_eq_true.mp checkMinorBucket_chunk4
      k.val (by rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)
  · exact List.all_eq_true.mp checkMinorBucket_chunk5
      k.val (by rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)
  · exact List.all_eq_true.mp checkMinorBucket_chunk6
      k.val (by rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)

private theorem checkS6Bucket_all (k : Fin 210) : checkS6Bucket k.val = true := by
  have hklt : k.val < 210 := k.isLt
  have hd : k.val / 30 < 7 := by omega
  interval_cases hq : k.val / 30
  · exact List.all_eq_true.mp checkS6Bucket_chunk0
      k.val (by rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)
  · exact List.all_eq_true.mp checkS6Bucket_chunk1
      k.val (by rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)
  · exact List.all_eq_true.mp checkS6Bucket_chunk2
      k.val (by rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)
  · exact List.all_eq_true.mp checkS6Bucket_chunk3
      k.val (by rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)
  · exact List.all_eq_true.mp checkS6Bucket_chunk4
      k.val (by rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)
  · exact List.all_eq_true.mp checkS6Bucket_chunk5
      k.val (by rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)
  · exact List.all_eq_true.mp checkS6Bucket_chunk6
      k.val (by rw [List.mem_range']; exact ⟨k.val % 30, by omega, by omega⟩)

private theorem norm_sq_minor_eq_quad (r c : Fin 4) (idx : Nat) (t : Fin 5 → ℝ)
    (hre : (minorPoly r c).1 = poly3OfList (mReList idx))
    (him : (minorPoly r c).2 = poly3OfList (mImList idx)) :
    ‖minor3 (QParam t) r c‖ ^ 2 =
      intQuadForm (fun i j : Fin 35 =>
        (mReList idx).getD i.val 0 * (mReList idx).getD j.val 0 +
        (mImList idx).getD i.val 0 * (mImList idx).getD j.val 0)
        (fun i => evalExp5 (mono3 i) t) := by
  have hev : minor3 (QParam t) r c = cpeval (minorPoly r c) t := by
    unfold minor3 minorPoly; exact (cpeval_det3Poly ..).symm
  rw [hev, cpeval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 : (↑(evalPoly5 (minorPoly r c).1 t) + Complex.I * ↑(evalPoly5 (minorPoly r c).2 t)).re =
      evalPoly5 (minorPoly r c).1 t := by simp
  have h2 : (↑(evalPoly5 (minorPoly r c).1 t) + Complex.I * ↑(evalPoly5 (minorPoly r c).2 t)).im =
      evalPoly5 (minorPoly r c).2 t := by simp
  rw [h1, h2, hre, him, evalPoly5_poly3OfList, evalPoly5_poly3OfList]
  unfold intQuadForm
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem sumMinorSq_QParam_eq_sum_pIntVec (t : Fin 5 → ℝ) :
    sumMinorSq (QParam t) = ∑ k : Fin 210, (pIntVec k : ℝ) * evalExp5 (mono6 k) t := by
  rw [sumMinorSq_herm_eq _ (isHerm4_QParam t)]
  rw [norm_sq_minor_eq_quad 0 0 0 t (eq_of_beq minorPoly_re_0) (eq_of_beq minorPoly_im_0),
      norm_sq_minor_eq_quad 1 1 1 t (eq_of_beq minorPoly_re_1) (eq_of_beq minorPoly_im_1),
      norm_sq_minor_eq_quad 2 2 2 t (eq_of_beq minorPoly_re_2) (eq_of_beq minorPoly_im_2),
      norm_sq_minor_eq_quad 3 3 3 t (eq_of_beq minorPoly_re_3) (eq_of_beq minorPoly_im_3),
      norm_sq_minor_eq_quad 0 1 4 t (eq_of_beq minorPoly_re_4) (eq_of_beq minorPoly_im_4),
      norm_sq_minor_eq_quad 0 2 5 t (eq_of_beq minorPoly_re_5) (eq_of_beq minorPoly_im_5),
      norm_sq_minor_eq_quad 0 3 6 t (eq_of_beq minorPoly_re_6) (eq_of_beq minorPoly_im_6),
      norm_sq_minor_eq_quad 1 2 7 t (eq_of_beq minorPoly_re_7) (eq_of_beq minorPoly_im_7),
      norm_sq_minor_eq_quad 1 3 8 t (eq_of_beq minorPoly_re_8) (eq_of_beq minorPoly_im_8),
      norm_sq_minor_eq_quad 2 3 9 t (eq_of_beq minorPoly_re_9) (eq_of_beq minorPoly_im_9)]
  have hqadd : ∀ (A B : Fin 35 → Fin 35 → ℤ) (v : Fin 35 → ℝ),
      intQuadForm A v + intQuadForm B v = intQuadForm (fun i j => A i j + B i j) v :=
    fun A B v => by
      unfold intQuadForm
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hqmul : ∀ (c : ℤ) (A : Fin 35 → Fin 35 → ℤ) (v : Fin 35 → ℝ),
      (c : ℝ) * intQuadForm A v = intQuadForm (fun i j => c * A i j) v :=
    fun c A v => by
      unfold intQuadForm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hqtwo := hqmul 2
  push_cast at hqtwo
  simp only [hqadd, hqtwo]
  trans intQuadForm minorGram (fun i => evalExp5 (mono3 i) t)
  · refine congrArg (fun M => intQuadForm M (fun i => evalExp5 (mono3 i) t)) ?_
    funext i j
    simp only [minorGram, minorGramNat, List.range_succ, List.range_zero,
      List.foldl_cons, List.foldl_nil, List.foldl_append, List.nil_append]
    norm_num
    ring
  exact intQuadForm_eq_sum_mono6 minorGram pIntVec (fun k => by
    rw [bucketFinset_sum_eq minorGram minorGramNat (fun _ _ _ _ => rfl) k]
    have h := eq_of_beq (checkMinorBucket_all k)
    have hk_eq : (⟨k.val % 210, Nat.mod_lt _ (by omega)⟩ : Fin 210) = k :=
      Fin.ext (Nat.mod_eq_of_lt k.isLt)
    rwa [hk_eq] at h) t

theorem norm_pow_six_eq_sum_s6Vec (t : Fin 5 → ℝ) :
    (∑ a : Fin 5, t a ^ 2) ^ 3 = ∑ k : Fin 210, (s6Vec k : ℝ) * evalExp5 (mono6 k) t := by
  have hmult : (∑ a : Fin 5, t a ^ 2) ^ 3 =
      intQuadForm wS6Mat (fun i => evalExp5 (mono3 i) t) := by
    have hdiag : intQuadForm wS6Mat (fun i => evalExp5 (mono3 i) t) =
        ∑ i : Fin 35, (wS6List.getD i.val 0 : ℝ) * evalExp5 (mono3 i) t ^ 2 := by
      unfold intQuadForm
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [wS6Mat, wS6MatNat, sq]; ring
      · intro j _ hj
        have hne : (i.val == j.val) = false :=
          beq_false_of_ne fun h => hj (Fin.ext h.symm)
        simp [wS6Mat, wS6MatNat, hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hdiag]
    simp only [Fin.sum_univ_five,
      show ∀ f : Fin 35 → ℝ, ∑ i : Fin 35, f i =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
        f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 +
        f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 +
        f 30 + f 31 + f 32 + f 33 + f 34 by
          intro f; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl]
    simp only [wS6List, List.getD, mono3, evalExp5]
    norm_num; ring
  rw [hmult]
  exact intQuadForm_eq_sum_mono6 wS6Mat s6Vec (fun k => by
    rw [bucketFinset_sum_eq wS6Mat wS6MatNat (fun _ _ _ _ => rfl) k]
    have h := eq_of_beq (checkS6Bucket_all k)
    have hk_eq : (⟨k.val % 210, Nat.mod_lt _ (by omega)⟩ : Fin 210) = k :=
      Fin.ext (Nat.mod_eq_of_lt k.isLt)
    rwa [hk_eq] at h) t

/-- **Certified exact SOS lower bound:** for every `t ∈ ℝ⁵`,
`10⁶ · (∑ tᵢ²)³ ≤ ∑_{j,k} |m_jk(QParam t)|²`. -/
theorem sumMinorSq_QParam_ge_norm_pow_six (t : Fin 5 → ℝ) :
    (1000000 : ℝ) * (∑ a : Fin 5, t a ^ 2) ^ 3 ≤ sumMinorSq (QParam t) := by
  have hGnn : 0 ≤ intQuadForm certG (fun i => evalExp5 (mono3 i) t) := by
    rw [← sum_sq_add_quad_eq_quad certL certE certG certG_eq_LLt_add_E]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (diagDom_quadForm_nonneg certE certE_sym certE_dd _)
  rw [certG_quad_eq_target t] at hGnn
  have hlin : ∑ k : Fin 210, (targetVec k : ℝ) * evalExp5 (mono6 k) t =
      1000 * sumMinorSq (QParam t) - 1000000000 * (∑ a : Fin 5, t a ^ 2) ^ 3 := by
    rw [sumMinorSq_QParam_eq_sum_pIntVec t, norm_pow_six_eq_sum_s6Vec t]
    simp only [targetVec, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ => by ring)
      (Finset.sum_congr rfl fun _ _ => by ring)
  linarith

/-- **Quantitative minor lower bound in Frobenius norm:**
`(1 / (2 · 10¹¹)) · ‖QParam t‖_F⁶ ≤ ∑ |m_jk(QParam t)|²` for every `t ∈ ℝ⁵`. -/
theorem sumMinorSq_QParam_ge_froNorm_pow_six (t : Fin 5 → ℝ) :
    (1 / 200000000000 : ℝ) * froNorm (QParam t) ^ 6 ≤ sumMinorSq (QParam t) := by
  have h1 := sumMinorSq_QParam_ge_norm_pow_six t
  have hf := froNormSq_QParam_le t
  have hpow : froNorm (QParam t) ^ 6 ≤ (262874 : ℝ) ^ 3 * (∑ a : Fin 5, t a ^ 2) ^ 3 := by
    rw [show froNorm (QParam t) ^ 6 = (froNorm (QParam t) ^ 2) ^ 3 by ring, froNorm_sq]
    exact (pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hf 3).trans_eq
      (mul_pow ..)
  have hnum : (262874 : ℝ) ^ 3 ≤ 200000000000 * 1000000 := by norm_num
  have ht_nn : 0 ≤ (∑ a : Fin 5, t a ^ 2) ^ 3 :=
    pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) 3
  nlinarith

/-- Explicit quantitative stability constant for Vinzant's 11-vector frame in `ℂ⁴`. -/
noncomputable def cVinzant : ℝ := 1 / 270000000000

/-- Explicit open perturbation ball radius around Vinzant's 11-vector frame in `ℂ⁴`. -/
noncomputable def rVinzant : ℝ := cVinzant / 240

theorem cVinzant_pos : 0 < cVinzant := by unfold cVinzant; norm_num
theorem rVinzant_pos : 0 < rVinzant := by unfold rVinzant cVinzant; norm_num

/-- **Explicit quantitative stability for Vinzant's 11-vector frame:**
for every Hermitian `4 × 4` matrix `Q` whose `3 × 3` minors all vanish (`rank Q ≤ 2`),
`cVinzant · ‖Q‖_F ≤ ‖Φ(Q)‖₂`. -/
theorem vinzant_quantitative_stability_rank2 (Q : Mat4) (hQ : IsHerm4 Q)
    (hrk : sumMinorSq Q = 0) :
    cVinzant * froNorm Q ≤ measNorm (matMeas vinzantVec Q) := by
  obtain ⟨t, hdecomp⟩ := vinzant_ker_decomp Q hQ
  let Qerr : Mat4 := fun j k => Q j k - QParam t j k
  have hQerr_le : froNorm Qerr ≤ 270 * measNorm (matMeas vinzantVec Q) := hdecomp
  by_cases hcase : froNorm Q / 2 ≤ froNorm Qerr
  · have h1 : cVinzant ≤ 1 / 540 := by unfold cVinzant; norm_num
    nlinarith [froNorm_nonneg Q]
  · push Not at hcase
    have hQker_ge : froNorm Q / 2 ≤ froNorm (QParam t) := by
      have htri : froNorm Q ≤ froNorm (QParam t) + froNorm Qerr := by
        have hsum := froNorm_sub_le (QParam t) (fun j k => -Qerr j k)
        have hsub2 : (fun j k => QParam t j k - -Qerr j k) = Q := by ext j k; simp [Qerr]
        have hneg2 : froNorm (fun j k => -Qerr j k) = froNorm Qerr := by
          unfold froNorm froNormSq; simp
        rwa [hsub2, hneg2] at hsum
      linarith
    have hQker_le : froNorm (QParam t) ≤ (3 / 2 : ℝ) * froNorm Q := by
      have htri := froNorm_sub_le Q Qerr
      have heq : (fun j k => Q j k - Qerr j k) = QParam t := by ext j k; simp [Qerr]
      rw [heq] at htri; linarith
    have hdiff_norm : froNorm (fun j k => QParam t j k - Q j k) = froNorm Qerr := by
      rw [show (fun j k => QParam t j k - Q j k) = fun j k => -Qerr j k by ext; simp [Qerr]]
      unfold froNorm froNormSq; simp
    have hup := sumMinorSq_le_of_vanish (QParam t) Q hrk
      (fun j k => max_le ((norm_entry_le_froNorm _ j k).trans hQker_le)
        ((norm_entry_le_froNorm _ j k).trans (by linarith [froNorm_nonneg Q])))
      (by rw [hdiff_norm]; exact hcase.le)
    rw [hdiff_norm] at hup
    have hlow := sumMinorSq_QParam_ge_froNorm_pow_six t
    have h6 : (froNorm Q / 2) ^ 6 ≤ froNorm (QParam t) ^ 6 :=
      pow_le_pow_left₀ (by linarith [froNorm_nonneg Q]) hQker_ge 6
    have hcomb : (1 / 200000000000 : ℝ) * (froNorm Q / 2) ^ 6 ≤
        26896 * froNorm Q ^ 4 * froNorm Qerr ^ 2 := by linarith
    have hQerr_sq_ge : (1 / (1000000000 : ℝ)) ^ 2 * froNorm Q ^ 2 ≤ froNorm Qerr ^ 2 := by
      by_cases h0 : froNorm Q = 0
      · simp [h0, sq_nonneg]
      · have hpos : 0 < froNorm Q ^ 4 := pow_pos (lt_of_le_of_ne (froNorm_nonneg Q) (Ne.symm h0)) 4
        have hfac : (1 / 200000000000 : ℝ) * (froNorm Q / 2) ^ 6 =
            ((1 / 12800000000000 : ℝ) * froNorm Q ^ 2) * froNorm Q ^ 4 := by ring
        rw [hfac, show 26896 * froNorm Q ^ 4 * froNorm Qerr ^ 2 =
            (26896 * froNorm Qerr ^ 2) * froNorm Q ^ 4 by ring] at hcomb
        have := le_of_mul_le_mul_right hcomb hpos
        nlinarith [sq_nonneg (froNorm Q)]
    have hQerr_ge : (1 / 1000000000 : ℝ) * froNorm Q ≤ froNorm Qerr :=
      (sq_le_sq₀ (mul_nonneg (by norm_num) (froNorm_nonneg Q)) (froNorm_nonneg _)).mp
        (by rw [mul_pow]; exact hQerr_sq_ge)
    unfold cVinzant; linarith

private theorem froNorm_eq_zero_imp_outer4_eq (x y : C4) (hf0 : froNorm (outerDiff x y) = 0) :
    outer4 x = outer4 y := by
  have hfsq : froNormSq (outerDiff x y) = 0 := by rw [← froNorm_sq, hf0]; ring
  ext j k
  have hjk : ‖outerDiff x y j k‖ ^ 2 ≤ 0 := by
    rw [← hfsq]; unfold froNormSq
    calc ‖outerDiff x y j k‖ ^ 2
        ≤ ∑ c : Fin 4, ‖outerDiff x y j c‖ ^ 2 :=
          Finset.single_le_sum (f := fun c => ‖outerDiff x y j c‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      _ ≤ ∑ r : Fin 4, ∑ c : Fin 4, ‖outerDiff x y r c‖ ^ 2 :=
          Finset.single_le_sum (f := fun r => ∑ c : Fin 4, ‖outerDiff x y r c‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hjk (sq_nonneg _))))

/-- **Vinzant (2015) main theorem (refuting BCMN Conjecture 2 for `d = 4`):**
the `11 = 4 · 4 - 5` vectors `vinzantVec` in `ℂ⁴` define injective phaseless measurements. -/
theorem vinzant_11_vectors_phase_retrievable_C4 : IsPhaseRetrievable vinzantVec := by
  intro x y hmeas
  have hQ0 : matMeas vinzantVec (outerDiff x y) = 0 := by
    rw [matMeas_outerDiff]; ext r; simp [hmeas]
  have hstab := vinzant_quantitative_stability_rank2 (outerDiff x y) (isHerm4_outerDiff x y)
    (sumMinorSq_outerDiff_eq_zero x y)
  have hm0 : measNorm (matMeas vinzantVec (outerDiff x y)) = 0 := by
    simp [measNorm, measNormSq, hQ0]
  rw [hm0] at hstab
  exact (outer4_eq_iff_phase x y).mp (froNorm_eq_zero_imp_outer4_eq x y
    (le_antisymm (nonpos_of_mul_nonpos_right hstab cVinzant_pos) (froNorm_nonneg _)))

/-- **Open perturbation ball stability theorem:** every 11-vector frame `Ψ` in `ℂ⁴` within
distance `rVinzant` of `vinzantVec` in every vector satisfies quantitative stability with constant
`cVinzant / 2` and is therefore phase-retrievable on `ℂ⁴`. -/
theorem vinzant_perturbation_ball_stability (Ψ : Fin 11 → C4)
    (hpert : ∀ r : Fin 11, vecNorm (fun j => Ψ r j - vinzantVec r j) < rVinzant)
    (Q : Mat4) (hQ : IsHerm4 Q) (hrk : sumMinorSq Q = 0) :
    (cVinzant / 2) * froNorm Q ≤ measNorm (matMeas Ψ Q) := by
  have _hr_lt_one : rVinzant < 1 := by unfold rVinzant cVinzant; norm_num
  have hdiff_pt : ∀ r : Fin 11,
      |matMeas Ψ Q r - matMeas vinzantVec Q r| ≤ 33 * rVinzant * froNorm Q := fun r => by
    have h1 := abs_quadForm_sub_le (vinzantVec r) (Ψ r) Q
    have h2 := hpert r
    have h3 : vecNorm (Ψ r) ≤ 17 := by
      have htri := vecNorm_add_le (vinzantVec r) (fun j => Ψ r j - vinzantVec r j)
      have heq : (fun j => vinzantVec r j + (Ψ r j - vinzantVec r j)) = Ψ r := by ext j; ring
      rw [heq] at htri; linarith [vecNorm_vinzantVec_le r]
    have hmul : vecNorm (fun j => Ψ r j - vinzantVec r j) *
        (vecNorm (Ψ r) + vecNorm (vinzantVec r)) ≤ 33 * rVinzant := by
      nlinarith [vecNorm_nonneg (fun j => Ψ r j - vinzantVec r j),
        vecNorm_nonneg (Ψ r), vecNorm_nonneg (vinzantVec r), vecNorm_vinzantVec_le r]
    exact h1.trans (mul_le_mul_of_nonneg_right hmul (froNorm_nonneg Q))
  have hdiff_norm : measNorm (fun r => matMeas Ψ Q r - matMeas vinzantVec Q r) ≤
      (cVinzant / 2) * froNorm Q := by
    have hsq : measNormSq (fun r => matMeas Ψ Q r - matMeas vinzantVec Q r) ≤
        ((cVinzant / 2) * froNorm Q) ^ 2 := by
      unfold measNormSq
      calc ∑ r : Fin 11, (matMeas Ψ Q r - matMeas vinzantVec Q r) ^ 2
          ≤ ∑ _r : Fin 11, (33 * rVinzant * froNorm Q) ^ 2 :=
            Finset.sum_le_sum fun r _ => by
              rw [← sq_abs (matMeas Ψ Q r - matMeas vinzantVec Q r)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_pt r) 2
        _ = 11 * (33 * rVinzant) ^ 2 * froNorm Q ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (cVinzant / 2) ^ 2 * froNorm Q ^ 2 :=
            mul_le_mul_of_nonneg_right (by unfold rVinzant cVinzant; norm_num) (sq_nonneg _)
        _ = ((cVinzant / 2) * froNorm Q) ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (half_pos cVinzant_pos).le (froNorm_nonneg Q), hsq⟩
  have htri : measNorm (matMeas vinzantVec Q) ≤
      measNorm (matMeas Ψ Q) +
        measNorm (fun r => matMeas Ψ Q r - matMeas vinzantVec Q r) := by
    let a := matMeas Ψ Q
    let b : Fin 11 → ℝ := fun r => matMeas Ψ Q r - matMeas vinzantVec Q r
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 11))
      (fun r => |a r|) (fun r => |b r|)
    have hcr : ∑ r : Fin 11, |a r| * |b r| ≤ measNorm a * measNorm b :=
      (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
        (by
          rw [mul_pow,
            Real.sq_sqrt (show 0 ≤ measNormSq a from Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (show 0 ≤ measNormSq b from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          simpa [sq_abs, measNormSq] using hcs)
    have hsq : measNormSq (matMeas vinzantVec Q) ≤ (measNorm a + measNorm b) ^ 2 :=
      calc measNormSq (matMeas vinzantVec Q)
          = ∑ r : Fin 11, (a r - b r) ^ 2 :=
            Finset.sum_congr rfl fun r _ => by dsimp [a, b]; ring
        _ ≤ ∑ r : Fin 11, (|a r| + |b r|) ^ 2 := Finset.sum_le_sum fun r _ => by
            nlinarith [sq_abs (a r), sq_abs (b r), neg_abs_le (a r), le_abs_self (a r),
              neg_abs_le (b r), le_abs_self (b r), abs_nonneg (a r), abs_nonneg (b r)]
        _ = measNormSq a + 2 * (∑ r : Fin 11, |a r| * |b r|) + measNormSq b := by
            unfold measNormSq
            simp only [add_sq, sq_abs, Finset.sum_add_distrib, Finset.mul_sum]
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ measNorm a ^ 2 + 2 * (measNorm a * measNorm b) + measNorm b ^ 2 := by
            rw [measNorm_sq, measNorm_sq]; linarith
        _ = (measNorm a + measNorm b) ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩
  linarith [vinzant_quantitative_stability_rank2 Q hQ hrk]

theorem vinzant_perturbation_ball_phase_retrievable (Ψ : Fin 11 → C4)
    (hpert : ∀ r : Fin 11, vecNorm (fun j => Ψ r j - vinzantVec r j) < rVinzant) :
    IsPhaseRetrievable Ψ := by
  intro x y hmeas
  have hQ0 : matMeas Ψ (outerDiff x y) = 0 := by
    rw [matMeas_outerDiff]; ext r; simp [hmeas]
  have hstab := vinzant_perturbation_ball_stability Ψ hpert (outerDiff x y)
    (isHerm4_outerDiff x y) (sumMinorSq_outerDiff_eq_zero x y)
  have hm0 : measNorm (matMeas Ψ (outerDiff x y)) = 0 := by simp [measNorm, measNormSq, hQ0]
  rw [hm0] at hstab
  exact (outer4_eq_iff_phase x y).mp (froNorm_eq_zero_imp_outer4_eq x y
    (le_antisymm (nonpos_of_mul_nonpos_right hstab (half_pos cVinzant_pos)) (froNorm_nonneg _)))

/-! ## Section 7: AH23 Capstone -/

/-- **AH23 Capstone (`vinzant_phase_retrieval_C4_capstone`):**
1. Exact kernel-checked SOS lower bound `10⁶ · ‖t‖⁶ ≤ ∑ |m_jk(QParam t)|²` on `ker(Φ)`.
2. Quantitative Frobenius-norm minor bound `(1 / 2·10¹¹) · ‖QParam t‖_F⁶ ≤ ∑ |m_jk(QParam t)|²`.
3. Explicit quantitative stability `cVinzant · ‖Q‖_F ≤ ‖Φ(Q)‖₂` for all rank-≤2 Hermitian `Q`.
4. Vinzant's 2015 theorem: `11 = 4 · 4 - 5` vectors in `ℂ⁴` are phase-retrievable.
5. Explicit open perturbation ball of radius `rVinzant = cVinzant / 240 > 0` of phase-retrievable
   11-vector frames around `vinzantVec`. -/
theorem vinzant_phase_retrieval_C4_capstone :
    (∀ t : Fin 5 → ℝ, (1000000 : ℝ) * (∑ a : Fin 5, t a ^ 2) ^ 3 ≤ sumMinorSq (QParam t)) ∧
    (∀ t : Fin 5 → ℝ,
      (1 / 200000000000 : ℝ) * froNorm (QParam t) ^ 6 ≤ sumMinorSq (QParam t)) ∧
    (∀ Q : Mat4, IsHerm4 Q → sumMinorSq Q = 0 →
      cVinzant * froNorm Q ≤ measNorm (matMeas vinzantVec Q)) ∧
    IsPhaseRetrievable vinzantVec ∧
    (∀ Ψ : Fin 11 → C4,
      (∀ r : Fin 11, vecNorm (fun j => Ψ r j - vinzantVec r j) < rVinzant) →
      IsPhaseRetrievable Ψ) :=
  ⟨sumMinorSq_QParam_ge_norm_pow_six,
   sumMinorSq_QParam_ge_froNorm_pow_six,
   vinzant_quantitative_stability_rank2,
   vinzant_11_vectors_phase_retrievable_C4,
   vinzant_perturbation_ball_phase_retrievable⟩

end POVM10C4.VinzantPhaseRetrievalC4

