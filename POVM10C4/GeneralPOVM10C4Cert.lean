/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import POVM10C4.VinzantPhaseRetrievalC4

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit 10-Outcome Pure-State Informationally Complete General POVM in `ℂ⁴` (AH28)

Resolves the 10-versus-11 outcome question for general pure-state informationally complete
POVMs in `ℂ⁴` (left open by Heinosaari–Mazzarella–Wolf 2013/2018, Huang–Kim arXiv:2607.27719,
Han–Liu arXiv:2608.30006v2, and Grinko hexagon:2609.00126v1):

1. Exhibits an explicit `6`-dimensional real subspace `V = span_ℝ {H₀, …, H₅} ⊂ Herm₀(ℂ⁴)` of
   traceless `4 × 4` Hermitian matrices with small Gaussian-integer entries in `{-2, -1, 0, 1, 2}`
   containing **no nonzero matrix of rank ≤ 2**.
2. Certifies `∀ t ∈ ℝ⁶, (∑ tₐ²)³ ≤ ∑_{r,c} |m_{r,c}(Q(t))|²` via a kernel-checked exact integer
   degree-6 Sum-of-Squares decomposition (`56 × 56` Gram matrix `certG = certL * certLᵀ + certE`
   with `certE` symmetric and strictly diagonally dominant; pure kernel `decide`, default
   heartbeat budget, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).
3. Exhibits an exact integer orthogonal complement `A₀, …, A₈ ∈ Herm₀(ℂ⁴)` (`9` traceless
   observables with entries in `{-3, …, 3}`) and constructs the explicit **10-outcome strictly
   positive-definite POVM** on `ℂ⁴`:
   `Eₐ = (1/10) I₄ + (1/150) Aₐ` (`0 ≤ a ≤ 8`), `E₉ = (1/10) I₄ - (1/150) ∑ Aₐ`,
   satisfying `∑ Eₘ = I₄` and `Re ⟨v, Eₘ v⟩ ≥ (1/50) ‖v‖² > 0` for all `v ≠ 0`.
4. Proves full generalized phase retrievability (`IsPOVMPhaseRetrievable povm10`), pure-state
   informational completeness (`IsPureStateIC povm10`), explicit quantitative bi-Lipschitz
   stability `cPOVM10 · ‖Q‖_F ≤ ‖Φ_E(Q)‖₂` with `cPOVM10 = 1 / 36000000` for every rank-≤2
   Hermitian `Q`, and an explicit open perturbation ball of radius `rPOVM10 = 1 / 288000000` on
   which strict positive definiteness, quantitative stability, and phase retrievability persist.

Together with the Heinosaari–Mazzarella–Wolf lower bound (`≥ 10` outcomes) and the Huang–Kim /
Grinko rank-1 lower bound (`11` outcomes), this establishes a strict separation in dimension `4`:
general POVMs distinguish all pure states in `ℂ⁴` with **10** outcomes, strictly fewer than the
**11** required for rank-1 POVMs or phase-retrieval vector frames.
-/

set_option autoImplicit false

@[expose] public section

namespace POVM10C4.GeneralPOVM10C4

open POVM10C4.VinzantPhaseRetrievalC4

/-! ## Section 1: General POVM definitions, trace inner product, and positive definiteness -/

/-- Complete binary tree for `O(log n)` kernel-reducible table lookup without large `match`
splitters. -/
inductive BTree (α : Type) where
  | leaf (val : α)
  | node (left right : BTree α)

/-- Bit-addressed lookup in a `BTree` (LSB selects left/right at each level). -/
def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

/-- The `4 × 4` complex identity matrix. -/
def idMat4 : Mat4 := fun j k => if j = k then 1 else 0

/-- Real trace `∑ i, Re(Q i i)` of a `4 × 4` complex matrix. -/
def tr4 (Q : Mat4) : ℝ := ∑ i : Fin 4, (Q i i).re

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

theorem trInner_symm (A B : Mat4) : trInner A B = trInner B A := by
  unfold trInner
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem trInner_self (A : Mat4) : trInner A A = froNormSq A := by
  unfold trInner froNormSq
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

theorem trInner_add_left (A B C : Mat4) :
    trInner (fun j k => A j k + B j k) C = trInner A C + trInner B C := by
  unfold trInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.add_re, Complex.add_im]; ring

theorem trInner_sub_left (A B C : Mat4) :
    trInner (fun j k => A j k - B j k) C = trInner A C - trInner B C := by
  unfold trInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.sub_re, Complex.sub_im]; ring

theorem trInner_smul_left (c : ℝ) (A B : Mat4) :
    trInner (fun j k => (c : ℂ) * A j k) B = c * trInner A B := by
  unfold trInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

theorem trInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Mat4) (B : Mat4) :
    trInner (fun j k => ∑ i ∈ s, f i j k) B = ∑ i ∈ s, trInner (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trInner]
  | insert a s ha ih =>
    have hfun : (fun j k => ∑ i ∈ insert a s, f i j k) =
        fun j k => f a j k + ∑ i ∈ s, f i j k := by
      ext j k; simp [Finset.sum_insert ha]
    rw [hfun, trInner_add_left, ih, Finset.sum_insert ha]

theorem trInner_idMat4 (Q : Mat4) : trInner idMat4 Q = tr4 Q := by
  unfold trInner idMat4 tr4
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Ne.symm hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem trInner_outer4 (A : Mat4) (x : C4) : trInner A (outer4 x) = quadForm x A := by
  unfold trInner outer4 quadForm
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem povmMeas_outerDiff {m : ℕ} (E : Fin m → Mat4) (x y : C4) :
    povmMeas E (outerDiff x y) = fun r => povmProb E x r - povmProb E y r := by
  ext r
  unfold povmMeas povmProb outerDiff
  rw [trInner_symm (E r), trInner_sub_left, trInner_symm (outer4 x), trInner_symm (outer4 y),
    trInner_outer4, trInner_outer4]

theorem abs_trInner_le (A B : Mat4) : |trInner A B| ≤ froNorm A * froNorm B := by
  have h1 : |trInner A B| ≤ ∑ j : Fin 4, ∑ k : Fin 4, ‖A j k‖ * ‖B j k‖ := by
    unfold trInner
    calc |∑ j : Fin 4, ∑ k : Fin 4,
            ((A j k).re * (B j k).re + (A j k).im * (B j k).im)|
        ≤ ∑ j : Fin 4, |∑ k : Fin 4,
            ((A j k).re * (B j k).re + (A j k).im * (B j k).im)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 4, ∑ k : Fin 4,
            |(A j k).re * (B j k).re + (A j k).im * (B j k).im| :=
          Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 4, ∑ k : Fin 4, ‖A j k‖ * ‖B j k‖ := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          have hsq : ((A j k).re * (B j k).re + (A j k).im * (B j k).im) ^ 2 ≤
              (‖A j k‖ * ‖B j k‖) ^ 2 := by
            rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
              Complex.normSq_apply, Complex.normSq_apply]
            nlinarith [sq_nonneg ((A j k).re * (B j k).im - (A j k).im * (B j k).re)]
          exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 × Fin 4))
    (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  have h2 : ∑ j : Fin 4, ∑ k : Fin 4, ‖A j k‖ * ‖B j k‖ ≤ froNorm A * froNorm B :=
    (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (mul_nonneg (froNorm_nonneg A) (froNorm_nonneg B))).mp
      (by
        rw [mul_pow, froNorm_sq, froNorm_sq]
        simpa [Fintype.sum_prod_type, froNormSq] using hcs)
  exact h1.trans h2

theorem quadForm_idMat4 (v : C4) : quadForm v idMat4 = vecNormSq v := by
  unfold quadForm idMat4 vecNormSq
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  · intro k _ hkj; simp [Ne.symm hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem abs_quadForm_le_froNorm (v : C4) (M : Mat4) : |quadForm v M| ≤ froNorm M * vecNormSq v := by
  unfold quadForm
  calc |(∑ j : Fin 4, ∑ k : Fin 4, star (v j) * M j k * v k).re|
      ≤ ‖∑ j : Fin 4, ∑ k : Fin 4, star (v j) * M j k * v k‖ := Complex.abs_re_le_norm _
    _ ≤ vecNorm v * vecNorm v * froNorm M := abs_sesq_le_vecNorm_froNorm v v M
    _ = froNorm M * vecNormSq v := by rw [← sq, vecNorm_sq]; ring

theorem vecNormSq_pos_of_ne_zero (v : C4) (hv : ∃ i : Fin 4, v i ≠ 0) : 0 < vecNormSq v := by
  obtain ⟨i, hi⟩ := hv
  have hpos : 0 < ‖v i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
  have hle : ‖v i‖ ^ 2 ≤ vecNormSq v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

theorem sum_povmProb_eq_vecNormSq {m : ℕ} (E : Fin m → Mat4)
    (hsum : ∀ j k : Fin 4, ∑ r : Fin m, E r j k = idMat4 j k) (x : C4) :
    ∑ r : Fin m, povmProb E x r = vecNormSq x := by
  unfold povmProb
  rw [← quadForm_idMat4 x]
  have h1 : ∀ r : Fin m, quadForm x (E r) = trInner (E r) (outer4 x) :=
    fun r => (trInner_outer4 (E r) x).symm
  simp only [h1, ← trInner_sum_left]
  rw [show (fun j k => ∑ r : Fin m, E r j k) = idMat4 from funext fun j => funext fun k => hsum j k]
  exact trInner_outer4 idMat4 x

theorem isHerm4_idMat4 : IsHerm4 idMat4 := by
  intro j k; unfold idMat4; by_cases h : j = k <;> simp [h, eq_comm]

theorem isHerm4_add (A B : Mat4) (hA : IsHerm4 A) (hB : IsHerm4 B) :
    IsHerm4 (fun j k => A j k + B j k) := by
  intro j k; simp [hA j k, hB j k]

theorem isHerm4_sub (A B : Mat4) (hA : IsHerm4 A) (hB : IsHerm4 B) :
    IsHerm4 (fun j k => A j k - B j k) := by
  intro j k; simp [hA j k, hB j k]

theorem isHerm4_smul_real (c : ℝ) (A : Mat4) (hA : IsHerm4 A) :
    IsHerm4 (fun j k => (c : ℂ) * A j k) := by
  intro j k; simp [hA j k]

/-! ## Section 2: Explicit 6-dim kernel basis, 9 observables, and 10-outcome POVM -/

/-- Exact Gaussian-integer `16`-coordinate representation of a Hermitian `4 × 4` matrix:
entries `0..3` are diagonal reals, `4..9` are upper-triangular reals
`(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)`, and `10..15` are upper-triangular imaginary parts. -/
def hermFrom16 (v : Fin 16 → ℝ) : Mat4 := fun j k =>
  match j.val, k.val with
  | 0, 0 => (v 0 : ℂ)
  | 1, 1 => (v 1 : ℂ)
  | 2, 2 => (v 2 : ℂ)
  | 3, 3 => (v 3 : ℂ)
  | 0, 1 => (v 4 : ℂ) + (v 10 : ℂ) * Complex.I
  | 1, 0 => (v 4 : ℂ) - (v 10 : ℂ) * Complex.I
  | 0, 2 => (v 5 : ℂ) + (v 11 : ℂ) * Complex.I
  | 2, 0 => (v 5 : ℂ) - (v 11 : ℂ) * Complex.I
  | 0, 3 => (v 6 : ℂ) + (v 12 : ℂ) * Complex.I
  | 3, 0 => (v 6 : ℂ) - (v 12 : ℂ) * Complex.I
  | 1, 2 => (v 7 : ℂ) + (v 13 : ℂ) * Complex.I
  | 2, 1 => (v 7 : ℂ) - (v 13 : ℂ) * Complex.I
  | 1, 3 => (v 8 : ℂ) + (v 14 : ℂ) * Complex.I
  | 3, 1 => (v 8 : ℂ) - (v 14 : ℂ) * Complex.I
  | 2, 3 => (v 9 : ℂ) + (v 15 : ℂ) * Complex.I
  | 3, 2 => (v 9 : ℂ) - (v 15 : ℂ) * Complex.I
  | _, _ => 0

/-- Extract the `16` real coordinates of a Hermitian `4 × 4` matrix. -/
def hermCoord (Q : Mat4) : Fin 16 → ℝ := fun p =>
  match p.val with
  | 0 => (Q 0 0).re | 1 => (Q 1 1).re | 2 => (Q 2 2).re | 3 => (Q 3 3).re
  | 4 => (Q 0 1).re | 5 => (Q 0 2).re | 6 => (Q 0 3).re
  | 7 => (Q 1 2).re | 8 => (Q 1 3).re | 9 => (Q 2 3).re
  | 10 => (Q 0 1).im | 11 => (Q 0 2).im | 12 => (Q 0 3).im
  | 13 => (Q 1 2).im | 14 => (Q 1 3).im | 15 => (Q 2 3).im
  | _ => 0

/-- Weight `1` on diagonal coordinates (`0..3`) and `2` on off-diagonal coordinates (`4..15`). -/
def wt16Nat (p : Nat) : Int := if p < 4 then 1 else 2

/-- Weight `1` on diagonal coordinates (`0..3`) and `2` on off-diagonal coordinates (`4..15`). -/
def wt16 (p : Fin 16) : ℤ := wt16Nat p.val

theorem isHerm4_hermFrom16 (v : Fin 16 → ℝ) : IsHerm4 (hermFrom16 v) := by
  intro j k; fin_cases j <;> fin_cases k <;> simp [hermFrom16, sub_eq_add_neg]

theorem hermFrom16_sub (u v : Fin 16 → ℝ) :
    (fun j k => hermFrom16 u j k - hermFrom16 v j k) = hermFrom16 (fun p => u p - v p) := by
  ext j k; fin_cases j <;> fin_cases k <;> simp [hermFrom16] <;> ring

theorem hermFrom16_hermCoord (Q : Mat4) (hQ : IsHerm4 Q) : hermFrom16 (hermCoord Q) = Q := by
  have hdiag : ∀ i : Fin 4, (Q i i).im = 0 := fun i => by
    have := congrArg Complex.im (hQ i i); simp at this; linarith
  ext j k
  fin_cases j <;> fin_cases k <;> apply Complex.ext <;>
    simp [hermFrom16, hermCoord, hdiag, hQ 1 0, hQ 2 0, hQ 3 0, hQ 2 1, hQ 3 1, hQ 3 2]

private theorem fin_sum_16 {α : Type*} [AddCommMonoid α] (f : Fin 16 → α) :
    ∑ i : Fin 16, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl

private theorem fin_sum_9 {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl

private theorem fin_sum_10 {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl

theorem trInner_hermFrom16 (u v : Fin 16 → ℝ) :
    trInner (hermFrom16 u) (hermFrom16 v) = ∑ p : Fin 16, (wt16 p : ℝ) * u p * v p := by
  unfold trInner
  simp only [Fin.sum_univ_four, fin_sum_16, hermFrom16, wt16, wt16Nat]
  norm_num; ring

theorem froNormSq_hermFrom16 (u : Fin 16 → ℝ) :
    froNormSq (hermFrom16 u) = ∑ p : Fin 16, (wt16 p : ℝ) * u p ^ 2 := by
  rw [← trInner_self, trInner_hermFrom16]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact integer `16`-coordinate lists for the `6` traceless Hermitian kernel basis `H₀..H₅`. -/
def kerBasisList : Nat → List Int
  | 0 => [(-1), 1, (-1), 1, 0, 0, 0, (-1), 0, 1, 1, 0, 1, (-1), 0, 0]
  | 1 => [(-1), 2, (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0, (-2), 0, 1, 0]
  | 2 => [1, 1, (-1), (-1), 0, 0, 1, 0, 1, (-1), 1, 0, 0, (-1), 1, (-1)]
  | 3 => [1, 1, 0, (-2), (-1), (-1), (-1), (-1), 1, (-1), 1, 0, 0, 1, 0, 0]
  | 4 => [0, 1, 0, (-1), (-1), 0, 1, 0, 0, 0, 0, 0, 0, (-1), (-2), 1]
  | 5 => [(-1), 1, (-1), 1, (-1), 0, 0, 2, 1, (-1), 0, 0, (-1), 0, (-1), 1]
  | _ => []

/-- Integer `16`-coordinate matrix of the `6` kernel basis elements. -/
def kerBasisInt (k : Fin 6) (p : Fin 16) : ℤ := (kerBasisList k.val).getD p.val 0

/-- The `6` explicit Gaussian-integer traceless Hermitian kernel basis matrices `H₀..H₅`. -/
def kerBasis (k : Fin 6) : Mat4 := hermFrom16 fun p => (kerBasisInt k p : ℝ)

/-- Kernel parametrization `QParam t = ∑_{k : Fin 6} t_k · H_k ∈ Herm₀(ℂ⁴)`. -/
def QParam (t : Fin 6 → ℝ) : Mat4 :=
  fun j k => ∑ a : Fin 6, (t a : ℂ) * kerBasis a j k

/-- Exact integer `16`-coordinate lists for the `9` traceless Hermitian observables `A₀..A₈`. -/
def obsList : Nat → List Int
  | 0 => [2, 0, (-2), 0, 0, (-1), (-2), 0, 0, 0, (-2), 0, 0, (-2), 0, 0]
  | 1 => [3, (-3), (-1), 1, (-2), 1, 0, 0, 0, 2, 2, 0, (-2), 0, 0, 0]
  | 2 => [0, 0, 0, 0, 2, (-2), 0, 0, 2, 2, 0, 0, (-2), 0, (-2), (-2)]
  | 3 => [0, (-2), 0, 2, 2, 1, 0, (-2), 0, (-2), 2, 0, (-2), 0, (-2), 0]
  | 4 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
  | 5 => [(-1), 1, (-1), 1, 0, (-1), 2, 0, (-2), (-2), 0, 0, 2, 2, 0, 0]
  | 6 => [2, 2, (-2), (-2), 0, 2, (-2), 2, (-2), 0, 0, 0, 2, 0, 0, 0]
  | 7 => [(-1), 1, (-1), 1, 0, 1, 2, (-2), 2, 0, (-2), 0, 0, 2, 0, 0]
  | 8 => [(-2), 0, 2, 0, (-2), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2)]
  | _ => []

/-- Integer `16`-coordinate matrix of the `9` traceless Hermitian observables. -/
def obsInt (a : Fin 9) (p : Fin 16) : ℤ := (obsList a.val).getD p.val 0

/-- The `9` explicit Gaussian-integer traceless Hermitian observables `A₀..A₈`. -/
def obsMat (a : Fin 9) : Mat4 := hermFrom16 fun p => (obsInt a p : ℝ)

/-- The explicit **10-outcome strictly positive-definite POVM** `E₀, …, E₉` on `ℂ⁴`:
`Eₐ = (1/10) I₄ + (1/150) Aₐ` for `a = 0..8`, and `E₉ = (1/10) I₄ - (1/150) ∑_{a=0}^8 Aₐ`. -/
noncomputable def povm10 (r : Fin 10) : Mat4 :=
  if hr : r.val < 9 then
    fun j k => ((1 / 10 : ℝ) : ℂ) * idMat4 j k + ((1 / 150 : ℝ) : ℂ) * obsMat ⟨r.val, hr⟩ j k
  else
    fun j k => ((1 / 10 : ℝ) : ℂ) * idMat4 j k - ((1 / 150 : ℝ) : ℂ) * ∑ a : Fin 9, obsMat a j k

theorem isHerm4_kerBasis (k : Fin 6) : IsHerm4 (kerBasis k) := isHerm4_hermFrom16 _
theorem isHerm4_obsMat (a : Fin 9) : IsHerm4 (obsMat a) := isHerm4_hermFrom16 _

theorem isHerm4_QParam (t : Fin 6 → ℝ) : IsHerm4 (QParam t) := by
  intro j k; unfold QParam
  simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun a _ => by
    rw [← Complex.star_def, ← isHerm4_kerBasis a j k, mul_comm]

theorem isHerm4_povm10 (r : Fin 10) : IsHerm4 (povm10 r) := by
  unfold povm10
  split_ifs with hr
  · exact isHerm4_add _ _ (isHerm4_smul_real (1 / 10) idMat4 isHerm4_idMat4)
      (isHerm4_smul_real (1 / 150) (obsMat ⟨r.val, hr⟩) (isHerm4_obsMat _))
  · refine isHerm4_sub _ _ (isHerm4_smul_real (1 / 10) idMat4 isHerm4_idMat4) ?_
    refine isHerm4_smul_real (1 / 150) (fun j k => ∑ a : Fin 9, obsMat a j k) fun j k => ?_
    simp only [star_sum]
    exact Finset.sum_congr rfl fun a _ => isHerm4_obsMat a j k

theorem QParam_eq_hermFrom16 (t : Fin 6 → ℝ) :
    QParam t = hermFrom16 (fun p => ∑ a : Fin 6, (kerBasisInt a p : ℝ) * t a) := by
  ext j k; unfold QParam kerBasis
  fin_cases j <;> fin_cases k <;>
    simp only [hermFrom16, Fin.sum_univ_six, Complex.ofReal_add, Complex.ofReal_mul] <;> ring

theorem povm10_sum_eq_id (j k : Fin 4) : ∑ r : Fin 10, povm10 r j k = idMat4 j k := by
  rw [fin_sum_10]
  have hlt : ∀ a : Fin 9, povm10 ⟨a.val, by omega⟩ j k =
      ((1 / 10 : ℝ) : ℂ) * idMat4 j k + ((1 / 150 : ℝ) : ℂ) * obsMat a j k := fun a => by
    unfold povm10; simp [a.isLt]
  have h9 : povm10 9 j k =
      ((1 / 10 : ℝ) : ℂ) * idMat4 j k - ((1 / 150 : ℝ) : ℂ) * ∑ a : Fin 9, obsMat a j k := by
    unfold povm10; simp
  change povm10 ⟨(0 : Fin 9).val, by omega⟩ j k + povm10 ⟨(1 : Fin 9).val, by omega⟩ j k +
    povm10 ⟨(2 : Fin 9).val, by omega⟩ j k + povm10 ⟨(3 : Fin 9).val, by omega⟩ j k +
    povm10 ⟨(4 : Fin 9).val, by omega⟩ j k + povm10 ⟨(5 : Fin 9).val, by omega⟩ j k +
    povm10 ⟨(6 : Fin 9).val, by omega⟩ j k + povm10 ⟨(7 : Fin 9).val, by omega⟩ j k +
    povm10 ⟨(8 : Fin 9).val, by omega⟩ j k + povm10 9 j k = idMat4 j k
  rw [hlt 0, hlt 1, hlt 2, hlt 3, hlt 4, hlt 5, hlt 6, hlt 7, hlt 8, h9, fin_sum_9]
  push_cast; ring

private theorem obsMat_froNormSq_le (a : Fin 9) : froNormSq (obsMat a) ≤ 58 := by
  rw [obsMat, froNormSq_hermFrom16]
  have h : ∑ p : Fin 16, wt16 p * obsInt a p ^ 2 ≤ 58 := by revert a; decide
  exact_mod_cast h

private theorem sumObsMat_froNormSq_le :
    froNormSq (fun j k => ∑ a : Fin 9, obsMat a j k) ≤ 142 := by
  have heq : (fun j k => ∑ a : Fin 9, obsMat a j k) =
      hermFrom16 (fun p => ∑ a : Fin 9, (obsInt a p : ℝ)) := by
    ext j k; unfold obsMat
    fin_cases j <;> fin_cases k <;>
      simp only [hermFrom16, fin_sum_9, Complex.ofReal_add] <;> ring
  rw [heq, froNormSq_hermFrom16]
  have h : ∑ p : Fin 16, wt16 p * (∑ a : Fin 9, obsInt a p) ^ 2 ≤ 142 := by decide
  have hcast : (∑ p : Fin 16, (wt16 p : ℝ) * (∑ a : Fin 9, (obsInt a p : ℝ)) ^ 2) =
      ((∑ p : Fin 16, wt16 p * (∑ a : Fin 9, obsInt a p) ^ 2 : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast]; exact_mod_cast h

/-- Quantitative strict positive-definiteness margin: every POVM element satisfies
`(1 / 50) · ‖v‖² ≤ Re ⟨v, Eᵣ v⟩` for all `v ∈ ℂ⁴`. -/
theorem povm10_quadForm_ge (r : Fin 10) (v : C4) :
    (1 / 50 : ℝ) * vecNormSq v ≤ quadForm v (povm10 r) := by
  have hv_nn : 0 ≤ vecNormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold povm10
  split_ifs with hr
  · have hsp : quadForm v (fun j k => ((1 / 10 : ℝ) : ℂ) * idMat4 j k +
        ((1 / 150 : ℝ) : ℂ) * obsMat ⟨r.val, hr⟩ j k) =
        (1 / 10 : ℝ) * vecNormSq v + (1 / 150 : ℝ) * quadForm v (obsMat ⟨r.val, hr⟩) := by
      rw [← trInner_outer4, trInner_add_left, trInner_smul_left, trInner_smul_left,
        trInner_outer4, trInner_outer4, quadForm_idMat4]
    have hfn : froNorm (obsMat ⟨r.val, hr⟩) ≤ 8 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, (obsMat_froNormSq_le ⟨r.val, hr⟩).trans (by norm_num)⟩
    have habs : |quadForm v (obsMat ⟨r.val, hr⟩)| ≤ 8 * vecNormSq v :=
      (abs_quadForm_le_froNorm v _).trans (mul_le_mul_of_nonneg_right hfn hv_nn)
    rw [hsp]; linarith [(abs_le.mp habs).1]
  · have hsp : quadForm v (fun j k => ((1 / 10 : ℝ) : ℂ) * idMat4 j k -
        ((1 / 150 : ℝ) : ℂ) * ∑ a : Fin 9, obsMat a j k) =
        (1 / 10 : ℝ) * vecNormSq v -
          (1 / 150 : ℝ) * quadForm v (fun j k => ∑ a : Fin 9, obsMat a j k) := by
      rw [← trInner_outer4, trInner_sub_left, trInner_smul_left, trInner_smul_left,
        trInner_outer4, trInner_outer4, quadForm_idMat4]
    have hfn : froNorm (fun j k => ∑ a : Fin 9, obsMat a j k) ≤ 12 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, sumObsMat_froNormSq_le.trans (by norm_num)⟩
    have habs : |quadForm v (fun j k => ∑ a : Fin 9, obsMat a j k)| ≤ 12 * vecNormSq v :=
      (abs_quadForm_le_froNorm v _).trans (mul_le_mul_of_nonneg_right hfn hv_nn)
    rw [hsp]; linarith [(abs_le.mp habs).2]

/-- `povm10` is a strictly positive-definite 10-outcome POVM on `ℂ⁴`. -/
theorem povm10_isStrictPOVM : IsStrictPOVM povm10 := by
  refine ⟨fun r => ⟨isHerm4_povm10 r, fun v hv => ?_⟩, povm10_sum_eq_id⟩
  have h1 := povm10_quadForm_ge r v
  have h2 := vecNormSq_pos_of_ne_zero v hv
  linarith

/-- Integer `6 × 6` Gram matrix `W₆(a,b) = ⟨Hₐ, H_b⟩_F`. -/
def w6Mat (a b : Fin 6) : ℤ := ∑ p : Fin 16, wt16 p * kerBasisInt a p * kerBasisInt b p

private theorem w6Mat_symm (a b : Fin 6) : w6Mat a b = w6Mat b a := by revert a b; decide
private theorem w6Mat_row_abs_sum_le (a : Fin 6) : ∑ b : Fin 6, |w6Mat a b| ≤ 40 := by
  revert a; decide

/-- Quadratic Frobenius norm upper bound on `QParam t`: `‖QParam t‖_F² ≤ 40 · ∑ tₐ²`. -/
theorem froNormSq_QParam_le (t : Fin 6 → ℝ) :
    froNormSq (QParam t) ≤ 40 * ∑ a : Fin 6, t a ^ 2 := by
  rw [QParam_eq_hermFrom16, froNormSq_hermFrom16]
  have hexp : ∑ p : Fin 16, (wt16 p : ℝ) * (∑ a : Fin 6, (kerBasisInt a p : ℝ) * t a) ^ 2 =
      ∑ a : Fin 6, ∑ b : Fin 6, (w6Mat a b : ℝ) * t a * t b := by
    calc _ = ∑ p : Fin 16, ∑ a : Fin 6, ∑ b : Fin 6,
            (wt16 p : ℝ) * (kerBasisInt a p : ℝ) * (kerBasisInt b p : ℝ) * t a * t b := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin 6, ∑ p : Fin 16, ∑ b : Fin 6,
            (wt16 p : ℝ) * (kerBasisInt a p : ℝ) * (kerBasisInt b p : ℝ) * t a * t b :=
          Finset.sum_comm
      _ = ∑ a : Fin 6, ∑ b : Fin 6, ∑ p : Fin 16,
            (wt16 p : ℝ) * (kerBasisInt a p : ℝ) * (kerBasisInt b p : ℝ) * t a * t b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin 6, ∑ b : Fin 6, (w6Mat a b : ℝ) * t a * t b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            unfold w6Mat; simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [hexp]
  have hpt : ∀ a b : Fin 6,
      (w6Mat a b : ℝ) * t a * t b ≤ (|w6Mat a b| : ℝ) * (t a ^ 2 + t b ^ 2) / 2 := fun a b => by
    have hsq : |t a * t b| ≤ (t a ^ 2 + t b ^ 2) / 2 := by
      rcases le_or_gt 0 (t a * t b) with h | h
      · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (t a - t b)]
      · rw [abs_of_neg h]; nlinarith [sq_nonneg (t a + t b)]
    have hmul : |(w6Mat a b : ℝ) * t a * t b| ≤ (|w6Mat a b| : ℝ) * (t a ^ 2 + t b ^ 2) / 2 := by
      rw [mul_assoc, abs_mul, ← Int.cast_abs]
      nlinarith [abs_nonneg (w6Mat a b : ℝ), Int.cast_abs (R := ℝ) (a := w6Mat a b)]
    exact (abs_le.mp hmul).2
  calc ∑ a : Fin 6, ∑ b : Fin 6, (w6Mat a b : ℝ) * t a * t b
      ≤ ∑ a : Fin 6, ∑ b : Fin 6, (|w6Mat a b| : ℝ) * (t a ^ 2 + t b ^ 2) / 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
    _ = (∑ a : Fin 6, ∑ b : Fin 6, (|w6Mat a b| : ℝ) * t a ^ 2) / 2 +
        (∑ a : Fin 6, ∑ b : Fin 6, (|w6Mat a b| : ℝ) * t b ^ 2) / 2 := by
        simp only [Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a : Fin 6, (∑ b : Fin 6, (|w6Mat a b| : ℝ)) * t a ^ 2 := by
        have hswap : ∑ a : Fin 6, ∑ b : Fin 6, (|w6Mat a b| : ℝ) * t b ^ 2 =
            ∑ a : Fin 6, ∑ b : Fin 6, (|w6Mat a b| : ℝ) * t a ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            rw [w6Mat_symm b a]
        rw [hswap]; simp only [← Finset.sum_mul]; ring
    _ ≤ ∑ a : Fin 6, (40 : ℝ) * t a ^ 2 := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast w6Mat_row_abs_sum_le a) (sq_nonneg _)
    _ = 40 * ∑ a : Fin 6, t a ^ 2 := by rw [← Finset.mul_sum]

/-! ## Section 3: Exact orthogonal decomposition `Herm(ℂ⁴) = V ⊕ ℝ I₄ ⊕ W₉` -/

/-- Exact integer adjugate `C₆` satisfying `C₆ * W₆ = 1600684 · I₆`. -/
def c6List : Nat → List Int
  | 0 => [134368, (-7918), (-20338), 18864, (-32162), 34435]
  | 1 => [(-7918), 98782, (-12108), 6036, 22802, (-25384)]
  | 2 => [(-20338), (-12108), 102728, (-30588), 3784, (-2633)]
  | 3 => [18864, 6036, (-30588), 83464, (-8232), 4882]
  | 4 => [(-32162), 22802, 3784, (-8232), 116878, (-48120)]
  | 5 => [34435, (-25384), (-2633), 4882, (-48120), 92705]
  | _ => []

/-- Exact integer adjugate `C₉` satisfying `C₉ * W₉ = 6402736 · I₉`. -/
def c9List : Nat → List Int
  | 0 =>
    [318364, 51792, (-106), 50772, 0, 126192, (-35402), 29700, 132140]
  | 1 =>
    [51792, 168492, 27656, (-18408), 0, 101226, 9998, 28010, 14136]
  | 2 =>
    [(-106), 27656, 178951, (-9605), 0, 85557, 72825, 2137, 40767]
  | 3 =>
    [50772, (-18408), (-9605), 145880, 0, 3362, 46332, 18372, 59104]
  | 4 =>
    [0, 0, 0, 0, 3201368, 0, 0, 0, 0]
  | 5 =>
    [126192, 101226, 85557, 3362, 0, 271858, (-3826), (-22246), 76722]
  | 6 =>
    [(-35402), 9998, 72825, 46332, 0, (-3826), 198660, 71934, 32246]
  | 7 =>
    [29700, 28010, 2137, 18372, 0, (-22246), 71934, 186478, 8848]
  | 8 =>
    [132140, 14136, 40767, 59104, 0, 76722, 32246, 8848, 326088]
  | _ => []

/-- Entry `(i, j)` of `C₆`. -/
def c6Mat (i j : Fin 6) : ℤ := (c6List i.val).getD j.val 0

/-- Entry `(i, j)` of `C₉`. -/
def c9Mat (i j : Fin 9) : ℤ := (c9List i.val).getD j.val 0

/-- Integer `9 × 9` Gram matrix `W₉(a,b) = ⟨Aₐ, A_b⟩_F`. -/
def w9Mat (a b : Fin 9) : ℤ := ∑ p : Fin 16, wt16 p * obsInt a p * obsInt b p

/-- `16`-coordinate representation of `I₄`. -/
def id16Int (p : Fin 16) : ℤ := if p.val < 4 then 1 else 0

private theorem c9Mat_symm (a b : Fin 9) : c9Mat a b = c9Mat b a := by revert a b; decide

private theorem c9Mat_mul_w9Mat (a c : Fin 9) :
    ∑ b : Fin 9, c9Mat a b * w9Mat b c = if a = c then 6402736 else 0 := by
  revert a c; decide

private theorem c9Mat_row_abs_sum_le (a : Fin 9) : ∑ b : Fin 9, |c9Mat a b| ≤ 3201368 := by
  revert a; decide

private theorem obsMat_traceless_int (a : Fin 9) :
    ∑ p : Fin 16, wt16 p * id16Int p * obsInt a p = 0 := by revert a; decide

private theorem ker_obs_ortho_int (k : Fin 6) (a : Fin 9) :
    ∑ p : Fin 16, wt16 p * kerBasisInt k p * obsInt a p = 0 := by revert k a; decide

private theorem ker_traceless_int (k : Fin 6) :
    ∑ p : Fin 16, wt16 p * id16Int p * kerBasisInt k p = 0 := by revert k; decide

private theorem foldl_range_fin {n : Nat} (hn : 0 < n) (f : Fin n → Int) :
    (List.range n).foldl (fun s i => s + f ⟨i % n, Nat.mod_lt _ hn⟩) 0 = ∑ i : Fin n, f i := by
  have hgen : ∀ (k : Nat) (hk : k ≤ n) (s : Int),
      (List.range k).foldl (fun t i => t + f ⟨i % n, Nat.mod_lt _ hn⟩) s =
      s + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), f i := by
    intro k; induction k with
    | zero => intro _ s; simp
    | succ k ih =>
      intro hk s
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega) s]
      have hflt : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter fun i : Fin n => i.val < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hflt, Finset.sum_insert (by simp)]
      have hm : (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨k, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hm]; ring
  simpa using hgen n le_rfl 0

private theorem foldl_range_congr {n : Nat} (g : Nat → Int) (f : Fin n → Int)
    (hn : 0 < n) (hfg : ∀ i : Nat, i < n → g i = f ⟨i % n, Nat.mod_lt _ hn⟩) :
    (List.range n).foldl (fun s i => s + g i) 0 = ∑ i : Fin n, f i := by
  rw [← foldl_range_fin hn f]
  have hcongr : ∀ (l : List Nat) (s : Int), (∀ i ∈ l, i < n) →
      l.foldl (fun t i => t + g i) s =
      l.foldl (fun t i => t + f ⟨i % n, Nat.mod_lt _ hn⟩) s := fun l => by
    induction l with
    | nil => intro _ _; rfl
    | cons hd tl ih =>
      intro s hl
      simp only [List.foldl_cons, hfg hd (hl hd List.mem_cons_self)]
      exact ih _ fun i hi => hl i (List.mem_cons_of_mem _ hi)
  exact hcongr (List.range n) 0 fun i hi => List.mem_range.mp hi

private def checkOrthoRow (p : Nat) : Bool :=
  (List.range 16).all fun q =>
    let wq := wt16Nat q
    let t6 := (List.range 6).foldl (fun s j =>
      s + (List.range 6).foldl (fun s2 k =>
        s2 + 4 * (c6List j).getD k 0 * (kerBasisList j).getD p 0 *
          (wq * (kerBasisList k).getD q 0)) 0) 0
    let tI := 1600684 * (if p < 4 then 1 else 0) * (wq * (if q < 4 then 1 else 0))
    let t9 := (List.range 9).foldl (fun s a =>
      s + (List.range 9).foldl (fun s2 b =>
        s2 + (c9List a).getD b 0 * (obsList a).getD p 0 *
          (wq * (obsList b).getD q 0)) 0) 0
    (t6 + tI + t9) == (if p == q then 6402736 else 0)

private theorem checkOrtho_0 : checkOrthoRow 0 = true := by decide
private theorem checkOrtho_1 : checkOrthoRow 1 = true := by decide
private theorem checkOrtho_2 : checkOrthoRow 2 = true := by decide
private theorem checkOrtho_3 : checkOrthoRow 3 = true := by decide
private theorem checkOrtho_4 : checkOrthoRow 4 = true := by decide
private theorem checkOrtho_5 : checkOrthoRow 5 = true := by decide
private theorem checkOrtho_6 : checkOrthoRow 6 = true := by decide
private theorem checkOrtho_7 : checkOrthoRow 7 = true := by decide
private theorem checkOrtho_8 : checkOrthoRow 8 = true := by decide
private theorem checkOrtho_9 : checkOrthoRow 9 = true := by decide
private theorem checkOrtho_10 : checkOrthoRow 10 = true := by decide
private theorem checkOrtho_11 : checkOrthoRow 11 = true := by decide
private theorem checkOrtho_12 : checkOrthoRow 12 = true := by decide
private theorem checkOrtho_13 : checkOrthoRow 13 = true := by decide
private theorem checkOrtho_14 : checkOrthoRow 14 = true := by decide
private theorem checkOrtho_15 : checkOrthoRow 15 = true := by decide

private theorem ortho_resolution_int (p q : Fin 16) :
    (∑ j : Fin 6, ∑ k : Fin 6, 4 * c6Mat j k * kerBasisInt j p * (wt16 q * kerBasisInt k q)) +
    1600684 * id16Int p * (wt16 q * id16Int q) +
    (∑ a : Fin 9, ∑ b : Fin 9, c9Mat a b * obsInt a p * (wt16 q * obsInt b q)) =
    if p = q then 6402736 else 0 := by
  have hrow : checkOrthoRow p.val = true := by
    fin_cases p
    · exact checkOrtho_0
    · exact checkOrtho_1
    · exact checkOrtho_2
    · exact checkOrtho_3
    · exact checkOrtho_4
    · exact checkOrtho_5
    · exact checkOrtho_6
    · exact checkOrtho_7
    · exact checkOrtho_8
    · exact checkOrtho_9
    · exact checkOrtho_10
    · exact checkOrtho_11
    · exact checkOrtho_12
    · exact checkOrtho_13
    · exact checkOrtho_14
    · exact checkOrtho_15
  have hq := eq_of_beq (List.all_eq_true.mp hrow q.val (List.mem_range.mpr q.isLt))
  have h6 : (List.range 6).foldl (fun s j =>
      s + (List.range 6).foldl (fun s2 k =>
        s2 + 4 * (c6List j).getD k 0 * (kerBasisList j).getD p.val 0 *
          (wt16Nat q.val * (kerBasisList k).getD q.val 0)) 0) 0 =
      ∑ j : Fin 6, ∑ k : Fin 6, 4 * c6Mat j k * kerBasisInt j p * (wt16 q * kerBasisInt k q) :=
    foldl_range_congr _ _ (by omega) fun j hj =>
      foldl_range_congr _ _ (by omega) fun k hk => by
        simp [c6Mat, kerBasisInt, wt16, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk]
  have h9 : (List.range 9).foldl (fun s a =>
      s + (List.range 9).foldl (fun s2 b =>
        s2 + (c9List a).getD b 0 * (obsList a).getD p.val 0 *
          (wt16Nat q.val * (obsList b).getD q.val 0)) 0) 0 =
      ∑ a : Fin 9, ∑ b : Fin 9, c9Mat a b * obsInt a p * (wt16 q * obsInt b q) :=
    foldl_range_congr _ _ (by omega) fun a ha =>
      foldl_range_congr _ _ (by omega) fun b hb => by
        simp [c9Mat, obsInt, wt16, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [← h6, ← h9]
  have hpq : (p.val == q.val) = decide (p = q) := by
    by_cases h : p = q
    · subst h; simp
    · have hne : p.val ≠ q.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  simpa [id16Int, wt16, hpq] using hq

theorem trInner_ker_obs (k : Fin 6) (a : Fin 9) : trInner (kerBasis k) (obsMat a) = 0 := by
  rw [kerBasis, obsMat, trInner_hermFrom16]
  have h := ker_obs_ortho_int k a
  have hc : (∑ p : Fin 16, (wt16 p : ℝ) * (kerBasisInt k p : ℝ) * (obsInt a p : ℝ)) =
      ((∑ p : Fin 16, wt16 p * kerBasisInt k p * obsInt a p : ℤ) : ℝ) := by push_cast; rfl
  rw [hc, h]; simp

theorem trInner_id_obs (a : Fin 9) : trInner idMat4 (obsMat a) = 0 := by
  have hid : idMat4 = hermFrom16 (fun p => (id16Int p : ℝ)) := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [idMat4, hermFrom16, id16Int]
  rw [hid, obsMat, trInner_hermFrom16]
  have h := obsMat_traceless_int a
  have hc : (∑ p : Fin 16, (wt16 p : ℝ) * (id16Int p : ℝ) * (obsInt a p : ℝ)) =
      ((∑ p : Fin 16, wt16 p * id16Int p * obsInt a p : ℤ) : ℝ) := by push_cast; rfl
  rw [hc, h]; simp

theorem trInner_obs_obs (a b : Fin 9) : trInner (obsMat a) (obsMat b) = (w9Mat a b : ℝ) := by
  rw [obsMat, obsMat, trInner_hermFrom16, w9Mat]; push_cast; rfl

theorem tr4_eq_sum_povmMeas (Q : Mat4) : tr4 Q = ∑ r : Fin 10, povmMeas povm10 Q r := by
  unfold povmMeas
  rw [← trInner_sum_left,
    show (fun j k => ∑ r : Fin 10, povm10 r j k) = idMat4 from
      funext fun j => funext fun k => povm10_sum_eq_id j k, trInner_idMat4]

theorem trInner_obs_eq_povmMeas (Q : Mat4) (a : Fin 9) :
    trInner (obsMat a) Q =
      150 * (povmMeas povm10 Q ⟨a.val, by omega⟩ - (∑ r : Fin 10, povmMeas povm10 Q r) / 10) := by
  have h1 : povmMeas povm10 Q ⟨a.val, by omega⟩ =
      (1 / 10 : ℝ) * tr4 Q + (1 / 150 : ℝ) * trInner (obsMat a) Q := by
    unfold povmMeas povm10
    have ha : a.val < 9 := a.isLt
    simp only [ha, ↓reduceDIte]
    rw [trInner_add_left, trInner_smul_left, trInner_smul_left, trInner_idMat4]
  rw [← tr4_eq_sum_povmMeas Q, h1]; ring

/-- **Exact kernel-projection error bound:** every Hermitian `Q ∈ Herm(ℂ⁴)` decomposes as
`Q = QParam t + Q_err` with `‖Q_err‖_F ≤ 107 · ‖Φ_E(Q)‖₂`. -/
theorem povm10_ker_decomp (Q : Mat4) (hQ : IsHerm4 Q) :
    ∃ t : Fin 6 → ℝ,
      froNorm (fun j k => Q j k - QParam t j k) ≤ 107 * measNorm (povmMeas povm10 Q) := by
  let x : Fin 16 → ℝ := hermCoord Q
  let t : Fin 6 → ℝ := fun j =>
    (1 / (1600684 : ℝ)) * ∑ k : Fin 6, (c6Mat j k : ℝ) * trInner (kerBasis k) Q
  let u : Fin 9 → ℝ := fun a =>
    (1 / (6402736 : ℝ)) * ∑ b : Fin 9, (c9Mat a b : ℝ) * trInner (obsMat b) Q
  refine ⟨t, ?_⟩
  let Qerr : Mat4 := fun j k =>
    ((tr4 Q / 4 : ℝ) : ℂ) * idMat4 j k + ∑ a : Fin 9, (u a : ℂ) * obsMat a j k
  have hQerr_coord : Qerr = hermFrom16 (fun p =>
      (tr4 Q / 4) * (id16Int p : ℝ) + ∑ a : Fin 9, (obsInt a p : ℝ) * u a) := by
    ext j k; unfold Qerr idMat4 obsMat
    fin_cases j <;> fin_cases k <;>
      simp [hermFrom16, id16Int, fin_sum_9] <;> ring
  have hcoord_eq : ∀ p : Fin 16,
      (∑ j : Fin 6, (kerBasisInt j p : ℝ) * t j) +
      ((tr4 Q / 4) * (id16Int p : ℝ) + ∑ a : Fin 9, (obsInt a p : ℝ) * u a) = x p := by
    intro p
    have htrK : ∀ k : Fin 6, trInner (kerBasis k) Q =
        ∑ q : Fin 16, (wt16 q : ℝ) * (kerBasisInt k q : ℝ) * x q := fun k => by
      rw [← hermFrom16_hermCoord Q hQ, kerBasis, trInner_hermFrom16]
    have htrI : tr4 Q = ∑ q : Fin 16, (wt16 q : ℝ) * (id16Int q : ℝ) * x q := by
      have hid : idMat4 = hermFrom16 (fun q => (id16Int q : ℝ)) := by
        ext j k; fin_cases j <;> fin_cases k <;> simp [idMat4, hermFrom16, id16Int]
      rw [← trInner_idMat4, ← hermFrom16_hermCoord Q hQ, hid, trInner_hermFrom16]
    have htrA : ∀ b : Fin 9, trInner (obsMat b) Q =
        ∑ q : Fin 16, (wt16 q : ℝ) * (obsInt b q : ℝ) * x q := fun b => by
      rw [← hermFrom16_hermCoord Q hQ, obsMat, trInner_hermFrom16]
    have hmul : (6402736 : ℝ) * ((∑ j : Fin 6, (kerBasisInt j p : ℝ) * t j) +
        ((tr4 Q / 4) * (id16Int p : ℝ) + ∑ a : Fin 9, (obsInt a p : ℝ) * u a)) =
        (6402736 : ℝ) * x p := by
      have ht6 : (6402736 : ℝ) * (∑ j : Fin 6, (kerBasisInt j p : ℝ) * t j) =
          ∑ q : Fin 16, (∑ j : Fin 6, ∑ k : Fin 6,
            (4 : ℝ) * (c6Mat j k : ℝ) * (kerBasisInt j p : ℝ) *
              ((wt16 q : ℝ) * (kerBasisInt k q : ℝ))) * x q := by
        calc (6402736 : ℝ) * (∑ j : Fin 6, (kerBasisInt j p : ℝ) * t j)
            = ∑ j : Fin 6, ∑ k : Fin 6, ∑ q : Fin 16,
                (4 : ℝ) * (c6Mat j k : ℝ) * (kerBasisInt j p : ℝ) *
                  ((wt16 q : ℝ) * (kerBasisInt k q : ℝ)) * x q := by
              dsimp only [t]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [htrK, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              exact Finset.sum_congr rfl fun q _ => by ring
          _ = ∑ j : Fin 6, ∑ q : Fin 16, ∑ k : Fin 6,
                (4 : ℝ) * (c6Mat j k : ℝ) * (kerBasisInt j p : ℝ) *
                  ((wt16 q : ℝ) * (kerBasisInt k q : ℝ)) * x q :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ q : Fin 16, ∑ j : Fin 6, ∑ k : Fin 6,
                (4 : ℝ) * (c6Mat j k : ℝ) * (kerBasisInt j p : ℝ) *
                  ((wt16 q : ℝ) * (kerBasisInt k q : ℝ)) * x q := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun q _ => by
                simp only [Finset.sum_mul]
      have htI : (6402736 : ℝ) * ((tr4 Q / 4) * (id16Int p : ℝ)) =
          ∑ q : Fin 16, ((1600684 : ℝ) * (id16Int p : ℝ) *
            ((wt16 q : ℝ) * (id16Int q : ℝ))) * x q := by
        rw [htrI, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
      have ht9 : (6402736 : ℝ) * (∑ a : Fin 9, (obsInt a p : ℝ) * u a) =
          ∑ q : Fin 16, (∑ a : Fin 9, ∑ b : Fin 9,
            (c9Mat a b : ℝ) * (obsInt a p : ℝ) *
              ((wt16 q : ℝ) * (obsInt b q : ℝ))) * x q := by
        calc (6402736 : ℝ) * (∑ a : Fin 9, (obsInt a p : ℝ) * u a)
            = ∑ a : Fin 9, ∑ b : Fin 9, ∑ q : Fin 16,
                (c9Mat a b : ℝ) * (obsInt a p : ℝ) *
                  ((wt16 q : ℝ) * (obsInt b q : ℝ)) * x q := by
              dsimp only [u]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              simp only [htrA, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              exact Finset.sum_congr rfl fun q _ => by ring
          _ = ∑ a : Fin 9, ∑ q : Fin 16, ∑ b : Fin 9,
                (c9Mat a b : ℝ) * (obsInt a p : ℝ) *
                  ((wt16 q : ℝ) * (obsInt b q : ℝ)) * x q :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ q : Fin 16, ∑ a : Fin 9, ∑ b : Fin 9,
                (c9Mat a b : ℝ) * (obsInt a p : ℝ) *
                  ((wt16 q : ℝ) * (obsInt b q : ℝ)) * x q := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun q _ => by
                simp only [Finset.sum_mul]
      rw [mul_add, mul_add, ht6, htI, ht9, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hcomb : ∀ q : Fin 16,
          ((∑ j : Fin 6, ∑ k : Fin 6, (4 : ℝ) * (c6Mat j k : ℝ) * (kerBasisInt j p : ℝ) *
              ((wt16 q : ℝ) * (kerBasisInt k q : ℝ))) * x q +
           (((1600684 : ℝ) * (id16Int p : ℝ) * ((wt16 q : ℝ) * (id16Int q : ℝ))) * x q +
            (∑ a : Fin 9, ∑ b : Fin 9, (c9Mat a b : ℝ) * (obsInt a p : ℝ) *
              ((wt16 q : ℝ) * (obsInt b q : ℝ))) * x q)) =
          (if p = q then (6402736 : ℝ) else 0) * x q := fun q => by
        have hi := ortho_resolution_int p q
        have hcast : (((∑ j : Fin 6, ∑ k : Fin 6,
            4 * c6Mat j k * kerBasisInt j p * (wt16 q * kerBasisInt k q)) +
            1600684 * id16Int p * (wt16 q * id16Int q) +
            (∑ a : Fin 9, ∑ b : Fin 9,
              c9Mat a b * obsInt a p * (wt16 q * obsInt b q)) : ℤ) : ℝ) =
            ((if p = q then (6402736 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast hi
        push_cast at hcast
        rw [← hcast]; ring
      rw [Finset.sum_congr rfl fun q _ => hcomb q]
      simp
    linarith
  have hsub_eq : (fun j k => Q j k - QParam t j k) = Qerr := by
    rw [← hermFrom16_hermCoord Q hQ, QParam_eq_hermFrom16, hQerr_coord, hermFrom16_sub]
    congr 1; funext p; linarith [hcoord_eq p]
  rw [hsub_eq]
  let v : Fin 9 → ℝ := fun a => trInner (obsMat a) Q
  have hQerr_sq : froNormSq Qerr =
      (tr4 Q) ^ 2 / 4 +
        (1 / (6402736 : ℝ)) * ∑ a : Fin 9, ∑ b : Fin 9, (c9Mat a b : ℝ) * v a * v b := by
    rw [← trInner_self]
    have hA : trInner Qerr (fun j k => ((tr4 Q / 4 : ℝ) : ℂ) * idMat4 j k) = (tr4 Q) ^ 2 / 4 := by
      rw [trInner_symm, trInner_smul_left, trInner_symm]
      unfold Qerr
      rw [trInner_add_left, trInner_smul_left, trInner_sum_left]
      have hid4 : trInner idMat4 idMat4 = 4 := by
        rw [trInner_idMat4]; unfold tr4 idMat4; simp
      have h0 : ∑ a : Fin 9, trInner (fun j k => (u a : ℂ) * obsMat a j k) idMat4 = 0 :=
        Finset.sum_eq_zero fun a _ => by
          rw [trInner_smul_left, trInner_symm, trInner_id_obs, mul_zero]
      rw [hid4, h0]; ring
    have hB : trInner Qerr (fun j k => ∑ a : Fin 9, (u a : ℂ) * obsMat a j k) =
        (1 / (6402736 : ℝ)) * ∑ a : Fin 9, ∑ b : Fin 9, (c9Mat a b : ℝ) * v a * v b := by
      rw [trInner_symm, trInner_sum_left]
      have hterm : ∀ a : Fin 9, trInner (fun j k => (u a : ℂ) * obsMat a j k) Qerr =
          u a * v a := fun a => by
        rw [trInner_smul_left, trInner_symm]
        unfold Qerr
        rw [trInner_add_left, trInner_smul_left, trInner_id_obs, mul_zero, zero_add,
          trInner_sum_left]
        have hsum_w :
            ∑ b : Fin 9, trInner (fun j k => (u b : ℂ) * obsMat b j k) (obsMat a) = v a := by
          have h1 : ∑ b : Fin 9, trInner (fun j k => (u b : ℂ) * obsMat b j k) (obsMat a) =
              ∑ b : Fin 9, u b * (w9Mat b a : ℝ) :=
            Finset.sum_congr rfl fun b _ => by rw [trInner_smul_left, trInner_obs_obs]
          rw [h1]
          dsimp only [u]
          calc ∑ b : Fin 9,
                  ((1 / (6402736 : ℝ)) * ∑ c : Fin 9, (c9Mat b c : ℝ) * v c) * (w9Mat b a : ℝ)
              = (1 / (6402736 : ℝ)) * ∑ c : Fin 9,
                  ((∑ b : Fin 9, c9Mat c b * w9Mat b a : ℤ) : ℝ) * v c := by
                simp only [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => ?_
                simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun b _ => by rw [c9Mat_symm b c]; ring
            _ = v a := by
                simp only [c9Mat_mul_w9Mat]
                have hite : ∀ c : Fin 9,
                    ((if c = a then (6402736 : ℤ) else 0 : ℤ) : ℝ) * v c =
                    if c = a then (6402736 : ℝ) * v c else 0 := fun c => by split_ifs <;> norm_num
                simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [hsum_w]
      simp only [hterm]
      dsimp only [u]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun b _ => by dsimp only [v]; ring
    conv_lhs => unfold Qerr
    rw [trInner_add_left, trInner_symm (fun j k => ((tr4 Q / 4 : ℝ) : ℂ) * idMat4 j k),
      trInner_symm (fun j k => ∑ a : Fin 9, (u a : ℂ) * obsMat a j k), hA, hB]
  have hc9_quad : ∑ a : Fin 9, ∑ b : Fin 9, (c9Mat a b : ℝ) * v a * v b ≤
      (3201368 : ℝ) * ∑ a : Fin 9, v a ^ 2 := by
    have hpt : ∀ a b : Fin 9,
        (c9Mat a b : ℝ) * v a * v b ≤ (|c9Mat a b| : ℝ) * (v a ^ 2 + v b ^ 2) / 2 := fun a b => by
      have hsq : |v a * v b| ≤ (v a ^ 2 + v b ^ 2) / 2 := by
        rcases le_or_gt 0 (v a * v b) with h | h
        · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (v a - v b)]
        · rw [abs_of_neg h]; nlinarith [sq_nonneg (v a + v b)]
      have hmul : |(c9Mat a b : ℝ) * v a * v b| ≤ (|c9Mat a b| : ℝ) * (v a ^ 2 + v b ^ 2) / 2 := by
        rw [mul_assoc, abs_mul, ← Int.cast_abs]
        nlinarith [abs_nonneg (c9Mat a b : ℝ), Int.cast_abs (R := ℝ) (a := c9Mat a b)]
      exact (abs_le.mp hmul).2
    calc ∑ a : Fin 9, ∑ b : Fin 9, (c9Mat a b : ℝ) * v a * v b
        ≤ ∑ a : Fin 9, ∑ b : Fin 9, (|c9Mat a b| : ℝ) * (v a ^ 2 + v b ^ 2) / 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
      _ = (∑ a : Fin 9, ∑ b : Fin 9, (|c9Mat a b| : ℝ) * v a ^ 2) / 2 +
          (∑ a : Fin 9, ∑ b : Fin 9, (|c9Mat a b| : ℝ) * v b ^ 2) / 2 := by
          simp only [Finset.sum_div, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin 9, (∑ b : Fin 9, (|c9Mat a b| : ℝ)) * v a ^ 2 := by
          have hswap : ∑ a : Fin 9, ∑ b : Fin 9, (|c9Mat a b| : ℝ) * v b ^ 2 =
              ∑ a : Fin 9, ∑ b : Fin 9, (|c9Mat a b| : ℝ) * v a ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
              rw [c9Mat_symm b a]
          rw [hswap]; simp only [← Finset.sum_mul]; ring
      _ ≤ ∑ a : Fin 9, (3201368 : ℝ) * v a ^ 2 := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast c9Mat_row_abs_sum_le a) (sq_nonneg _)
      _ = 3201368 * ∑ a : Fin 9, v a ^ 2 := by rw [← Finset.mul_sum]
  let y := povmMeas povm10 Q
  have htr_sq : (tr4 Q) ^ 2 ≤ 10 * measNormSq y := by
    rw [tr4_eq_sum_povmMeas Q]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 10)) (fun _ => (1 : ℝ)) y
    simpa [measNormSq] using hcs
  have hv_sq : ∑ a : Fin 9, v a ^ 2 ≤ 22500 * measNormSq y := by
    let ybar : ℝ := (∑ r : Fin 10, y r) / 10
    have h9le10 : ∑ a : Fin 9, (y ⟨a.val, by omega⟩ - ybar) ^ 2 ≤
        ∑ r : Fin 10, (y r - ybar) ^ 2 := by
      rw [fin_sum_9, fin_sum_10]
      change (y 0 - ybar) ^ 2 + (y 1 - ybar) ^ 2 + (y 2 - ybar) ^ 2 + (y 3 - ybar) ^ 2 +
        (y 4 - ybar) ^ 2 + (y 5 - ybar) ^ 2 + (y 6 - ybar) ^ 2 + (y 7 - ybar) ^ 2 +
        (y 8 - ybar) ^ 2 ≤ _
      nlinarith [sq_nonneg (y 9 - ybar)]
    have hvar : ∑ r : Fin 10, (y r - ybar) ^ 2 ≤ measNormSq y := by
      have hid : ∑ r : Fin 10, (y r - ybar) ^ 2 = measNormSq y - 10 * ybar ^ 2 := by
        unfold measNormSq
        have hs : ∑ r : Fin 10, (y r - ybar) ^ 2 =
            (∑ r : Fin 10, y r ^ 2) - 2 * ybar * (∑ r : Fin 10, y r) + 10 * ybar ^ 2 := by
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h2 : ∑ r : Fin 10, 2 * y r * ybar = 2 * ybar * ∑ r : Fin 10, y r := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [h2]; ring
        rw [hs]; dsimp only [ybar]; ring
      rw [hid]; nlinarith [sq_nonneg ybar]
    have hv_eq : ∑ a : Fin 9, v a ^ 2 = 22500 * ∑ a : Fin 9, (y ⟨a.val, by omega⟩ - ybar) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [v, ybar, y]
      rw [trInner_obs_eq_povmMeas Q a]; ring
    rw [hv_eq]; nlinarith
  have hbound : froNormSq Qerr ≤ (107 * measNorm y) ^ 2 := by
    rw [mul_pow, measNorm_sq, hQerr_sq]
    have hmn_nn : 0 ≤ measNormSq y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [hc9_quad, htr_sq, hv_sq]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), hbound⟩

/-! ## Section 4: Sparse 6-variable integer polynomial engine -/

/-- Exponent tuple for a 6-variable monomial. -/
structure Exp6 where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  e4 : Nat
  e5 : Nat
  deriving DecidableEq, Repr

/-- Componentwise addition of 6-variable exponent tuples. -/
def Exp6.add (a b : Exp6) : Exp6 :=
  ⟨a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.e3 + b.e3, a.e4 + b.e4, a.e5 + b.e5⟩

/-- Ascending lexicographic strict order on `Exp6`. -/
def Exp6.lt (a b : Exp6) : Bool :=
  if a.e0 != b.e0 then a.e0 < b.e0
  else if a.e1 != b.e1 then a.e1 < b.e1
  else if a.e2 != b.e2 then a.e2 < b.e2
  else if a.e3 != b.e3 then a.e3 < b.e3
  else if a.e4 != b.e4 then a.e4 < b.e4
  else a.e5 < b.e5

/-- Real evaluation of a 6-variable monomial at `t : Fin 6 → ℝ`. -/
def evalExp6 (e : Exp6) (t : Fin 6 → ℝ) : ℝ :=
  t 0 ^ e.e0 * t 1 ^ e.e1 * t 2 ^ e.e2 * t 3 ^ e.e3 * t 4 ^ e.e4 * t 5 ^ e.e5

theorem evalExp6_add (a b : Exp6) (t : Fin 6 → ℝ) :
    evalExp6 (a.add b) t = evalExp6 a t * evalExp6 b t := by
  unfold evalExp6 Exp6.add; simp only [pow_add]; ring

/-- Sparse integer polynomial in 6 variables. -/
abbrev Poly6 := List (Exp6 × Int)

/-- Real evaluation of a sparse integer polynomial in 6 variables. -/
def evalPoly6 : Poly6 → (Fin 6 → ℝ) → ℝ
  | [], _ => 0
  | (e, c) :: rest, t => (c : ℝ) * evalExp6 e t + evalPoly6 rest t

theorem evalPoly6_append (p q : Poly6) (t : Fin 6 → ℝ) :
    evalPoly6 (p ++ q) t = evalPoly6 p t + evalPoly6 q t := by
  induction p with
  | nil => simp [evalPoly6]
  | cons hd tl ih => rcases hd with ⟨e, c⟩; simp [evalPoly6, ih]; ring

/-- Tail-recursive reverse-append helper for `Poly6`. -/
def revApp6 : Poly6 → Poly6 → Poly6
  | [], acc => acc
  | h :: t, acc => revApp6 t (h :: acc)

theorem evalPoly6_revApp6 (p acc : Poly6) (t : Fin 6 → ℝ) :
    evalPoly6 (revApp6 p acc) t = evalPoly6 p t + evalPoly6 acc t := by
  induction p generalizing acc with
  | nil => simp [revApp6, evalPoly6]
  | cons h tl ih => rcases h with ⟨e, c⟩; simp [revApp6, ih, evalPoly6]; ring

/-- Negate a sparse 6-variable integer polynomial. -/
def pneg6 (p : Poly6) : Poly6 := p.map fun (e, c) => (e, -c)

theorem evalPoly6_pneg6 (p : Poly6) (t : Fin 6 → ℝ) :
    evalPoly6 (pneg6 p) t = -evalPoly6 p t := by
  induction p with
  | nil => simp [pneg6, evalPoly6]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    simp only [pneg6, List.map_cons, evalPoly6, Int.cast_neg]
    have htl : (tl.map fun x => (x.1, -x.2)) = pneg6 tl := rfl
    rw [htl, ih]; ring

/-- Fuel-bounded tail-recursive merge of two ascending-sorted sparse `Poly6` polynomials. -/
def pmergeGo6 : Nat → Poly6 → Poly6 → Poly6 → Poly6
  | 0, p, q, acc => revApp6 acc (p ++ q)
  | _ + 1, [], q, acc => revApp6 acc q
  | _ + 1, p, [], acc => revApp6 acc p
  | n + 1, (e1, c1) :: p1, (e2, c2) :: q1, acc =>
    if e1 == e2 then
      if c1 + c2 == 0 then pmergeGo6 n p1 q1 acc
      else pmergeGo6 n p1 q1 ((e1, c1 + c2) :: acc)
    else if e1.lt e2 then
      if c1 == 0 then pmergeGo6 n p1 ((e2, c2) :: q1) acc
      else pmergeGo6 n p1 ((e2, c2) :: q1) ((e1, c1) :: acc)
    else
      if c2 == 0 then pmergeGo6 n ((e1, c1) :: p1) q1 acc
      else pmergeGo6 n ((e1, c1) :: p1) q1 ((e2, c2) :: acc)

theorem evalPoly6_pmergeGo6 (n : Nat) (p q acc : Poly6) (t : Fin 6 → ℝ) :
    evalPoly6 (pmergeGo6 n p q acc) t = evalPoly6 p t + evalPoly6 q t + evalPoly6 acc t := by
  induction n generalizing p q acc with
  | zero => simp only [pmergeGo6, evalPoly6_revApp6, evalPoly6_append]; ring
  | succ n ih =>
    cases p with
    | nil => simp only [pmergeGo6, evalPoly6_revApp6, evalPoly6]; ring
    | cons h1 p1 =>
      rcases h1 with ⟨e1, c1⟩
      cases q with
      | nil => simp only [pmergeGo6, evalPoly6_revApp6, evalPoly6]; ring
      | cons h2 q1 =>
        rcases h2 with ⟨e2, c2⟩
        simp only [pmergeGo6]
        split_ifs with heq h0 hlt hc1 hc2
        · have he : e1 = e2 := eq_of_beq heq
          have hz : c1 + c2 = 0 := eq_of_beq h0
          have hzr : (c1 : ℝ) + (c2 : ℝ) = 0 := by exact_mod_cast hz
          have hzero : (c1 : ℝ) * evalExp6 e1 t + (c2 : ℝ) * evalExp6 e1 t = 0 := by
            linear_combination hzr * evalExp6 e1 t
          rw [ih]; subst he; simp only [evalPoly6]; linarith
        · have he : e1 = e2 := eq_of_beq heq
          rw [ih]; subst he; simp only [evalPoly6, Int.cast_add]; ring
        · have hz : (c1 : ℝ) = 0 := by exact_mod_cast eq_of_beq hc1
          rw [ih]; simp only [evalPoly6, hz, zero_mul, zero_add]
        · rw [ih]; simp only [evalPoly6]; ring
        · have hz : (c2 : ℝ) = 0 := by exact_mod_cast eq_of_beq hc2
          rw [ih]; simp only [evalPoly6, hz, zero_mul, zero_add]
        · rw [ih]; simp only [evalPoly6]; ring

/-- Add two sparse `Poly6` polynomials. -/
def padd6 (p q : Poly6) : Poly6 := pmergeGo6 (p.length + q.length) p q []

/-- Subtract two sparse `Poly6` polynomials. -/
def psub6 (p q : Poly6) : Poly6 := padd6 p (pneg6 q)

theorem evalPoly6_padd6 (p q : Poly6) (t : Fin 6 → ℝ) :
    evalPoly6 (padd6 p q) t = evalPoly6 p t + evalPoly6 q t := by
  unfold padd6; rw [evalPoly6_pmergeGo6]; simp [evalPoly6]

theorem evalPoly6_psub6 (p q : Poly6) (t : Fin 6 → ℝ) :
    evalPoly6 (psub6 p q) t = evalPoly6 p t - evalPoly6 q t := by
  unfold psub6; rw [evalPoly6_padd6, evalPoly6_pneg6]; ring

/-- Multiply a sparse `Poly6` by a single term `(e, c)`. -/
def pmulTerm6 (e : Exp6) (c : Int) (q : Poly6) : Poly6 :=
  if c == 0 then [] else q.map fun (e', c') => (e.add e', c * c')

theorem evalPoly6_pmulTerm6 (e : Exp6) (c : Int) (q : Poly6) (t : Fin 6 → ℝ) :
    evalPoly6 (pmulTerm6 e c q) t = (c : ℝ) * evalExp6 e t * evalPoly6 q t := by
  unfold pmulTerm6
  split_ifs with hc
  · have hz : (c : ℝ) = 0 := by exact_mod_cast eq_of_beq hc
    simp [evalPoly6, hz]
  · induction q with
    | nil => simp [evalPoly6]
    | cons hd tl ih =>
      rcases hd with ⟨e', c'⟩
      simp only [List.map_cons, evalPoly6, Int.cast_mul, evalExp6_add]
      rw [ih]; ring

/-- Multiply two sparse `Poly6` polynomials. -/
def pmul6 : Poly6 → Poly6 → Poly6
  | [], _ => []
  | (e, c) :: rest, q => padd6 (pmulTerm6 e c q) (pmul6 rest q)

theorem evalPoly6_pmul6 (p q : Poly6) (t : Fin 6 → ℝ) :
    evalPoly6 (pmul6 p q) t = evalPoly6 p t * evalPoly6 q t := by
  induction p with
  | nil => simp [pmul6, evalPoly6]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    simp only [pmul6, evalPoly6_padd6, evalPoly6_pmulTerm6, ih, evalPoly6]; ring

/-- Complex Gaussian-integer polynomial in 6 real variables `(re, im)`. -/
abbrev CPoly6 := Poly6 × Poly6

/-- Complex evaluation of a `CPoly6` at `t : Fin 6 → ℝ`. -/
def cpeval6 (p : CPoly6) (t : Fin 6 → ℝ) : ℂ :=
  (evalPoly6 p.1 t : ℂ) + Complex.I * (evalPoly6 p.2 t : ℂ)

/-- Add two `CPoly6` polynomials. -/
def cpadd6 (p q : CPoly6) : CPoly6 := (padd6 p.1 q.1, padd6 p.2 q.2)

/-- Subtract two `CPoly6` polynomials. -/
def cpsub6 (p q : CPoly6) : CPoly6 := (psub6 p.1 q.1, psub6 p.2 q.2)

/-- Multiply two `CPoly6` polynomials. -/
def cpmul6 (p q : CPoly6) : CPoly6 :=
  (psub6 (pmul6 p.1 q.1) (pmul6 p.2 q.2), padd6 (pmul6 p.1 q.2) (pmul6 p.2 q.1))

theorem cpeval6_cpadd6 (p q : CPoly6) (t : Fin 6 → ℝ) :
    cpeval6 (cpadd6 p q) t = cpeval6 p t + cpeval6 q t := by
  unfold cpeval6 cpadd6
  simp only [evalPoly6_padd6, Complex.ofReal_add]; ring

theorem cpeval6_cpsub6 (p q : CPoly6) (t : Fin 6 → ℝ) :
    cpeval6 (cpsub6 p q) t = cpeval6 p t - cpeval6 q t := by
  unfold cpeval6 cpsub6
  simp only [evalPoly6_psub6, Complex.ofReal_sub]; ring

theorem cpeval6_cpmul6 (p q : CPoly6) (t : Fin 6 → ℝ) :
    cpeval6 (cpmul6 p q) t = cpeval6 p t * cpeval6 q t := by
  unfold cpeval6 cpmul6
  simp only [evalPoly6_psub6, evalPoly6_padd6, evalPoly6_pmul6,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination -(evalPoly6 p.2 t : ℂ) * (evalPoly6 q.2 t : ℂ) * Complex.I_sq

/-! ## Section 5: Kernel-checked integer degree-6 SOS certificate (`56 × 56`, `462` buckets) -/

def mono3TreeT0 : BTree (Exp6) :=
  (.node
    (.node
      (.node
        (.node (.leaf ⟨0, 0, 0, 0, 0, 3⟩) (.leaf ⟨0, 2, 0, 1, 0, 0⟩))
        (.node (.leaf ⟨0, 0, 2, 0, 0, 1⟩) (.leaf ⟨1, 1, 1, 0, 0, 0⟩)))
      (.node
        (.node (.leaf ⟨0, 0, 0, 2, 1, 0⟩) (.leaf ⟨1, 0, 0, 2, 0, 0⟩))
        (.node (.leaf ⟨0, 1, 0, 1, 1, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
    (.node
      (.node
        (.node (.leaf ⟨0, 0, 0, 1, 0, 2⟩) (.leaf ⟨1, 0, 0, 0, 1, 1⟩))
        (.node (.leaf ⟨0, 1, 0, 0, 0, 2⟩) (.leaf ⟨2, 0, 0, 1, 0, 0⟩)))
      (.node
        (.node (.leaf ⟨0, 0, 1, 0, 2, 0⟩) (.leaf ⟨1, 0, 2, 0, 0, 0⟩))
        (.node (.leaf ⟨0, 1, 1, 1, 0, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
def mono3TreeT1 : BTree (Exp6) :=
  (.node
    (.node
      (.node
        (.node (.leaf ⟨0, 0, 0, 0, 1, 2⟩) (.leaf ⟨0, 2, 1, 0, 0, 0⟩))
        (.node (.leaf ⟨0, 0, 2, 0, 1, 0⟩) (.leaf ⟨1, 2, 0, 0, 0, 0⟩)))
      (.node
        (.node (.leaf ⟨0, 0, 0, 3, 0, 0⟩) (.leaf ⟨1, 0, 1, 0, 0, 1⟩))
        (.node (.leaf ⟨0, 1, 0, 2, 0, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
    (.node
      (.node
        (.node (.leaf ⟨0, 0, 0, 1, 1, 1⟩) (.leaf ⟨1, 0, 0, 0, 2, 0⟩))
        (.node (.leaf ⟨0, 1, 0, 0, 1, 1⟩) (.leaf ⟨2, 0, 1, 0, 0, 0⟩)))
      (.node
        (.node (.leaf ⟨0, 0, 1, 1, 0, 1⟩) (.leaf ⟨1, 1, 0, 0, 0, 1⟩))
        (.node (.leaf ⟨0, 1, 2, 0, 0, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
def mono3TreeT2 : BTree (Exp6) :=
  (.node
    (.node
      (.node
        (.node (.leaf ⟨0, 0, 0, 0, 2, 1⟩) (.leaf ⟨0, 3, 0, 0, 0, 0⟩))
        (.node (.leaf ⟨0, 0, 2, 1, 0, 0⟩) (.leaf ⟨2, 0, 0, 0, 0, 1⟩)))
      (.node
        (.node (.leaf ⟨0, 0, 1, 0, 0, 2⟩) (.leaf ⟨1, 0, 1, 0, 1, 0⟩))
        (.node (.leaf ⟨0, 1, 1, 0, 0, 1⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
    (.node
      (.node
        (.node (.leaf ⟨0, 0, 0, 1, 2, 0⟩) (.leaf ⟨1, 0, 0, 1, 0, 1⟩))
        (.node (.leaf ⟨0, 1, 0, 0, 2, 0⟩) (.leaf ⟨2, 1, 0, 0, 0, 0⟩)))
      (.node
        (.node (.leaf ⟨0, 0, 1, 1, 1, 0⟩) (.leaf ⟨1, 1, 0, 0, 1, 0⟩))
        (.node (.leaf ⟨0, 2, 0, 0, 0, 1⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
def mono3TreeT3 : BTree (Exp6) :=
  (.node
    (.node
      (.node
        (.node (.leaf ⟨0, 0, 0, 0, 3, 0⟩) (.leaf ⟨1, 0, 0, 0, 0, 2⟩))
        (.node (.leaf ⟨0, 0, 3, 0, 0, 0⟩) (.leaf ⟨2, 0, 0, 0, 1, 0⟩)))
      (.node
        (.node (.leaf ⟨0, 0, 1, 0, 1, 1⟩) (.leaf ⟨1, 0, 1, 1, 0, 0⟩))
        (.node (.leaf ⟨0, 1, 1, 0, 1, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
    (.node
      (.node
        (.node (.leaf ⟨0, 0, 0, 2, 0, 1⟩) (.leaf ⟨1, 0, 0, 1, 1, 0⟩))
        (.node (.leaf ⟨0, 1, 0, 1, 0, 1⟩) (.leaf ⟨3, 0, 0, 0, 0, 0⟩)))
      (.node
        (.node (.leaf ⟨0, 0, 1, 2, 0, 0⟩) (.leaf ⟨1, 1, 0, 1, 0, 0⟩))
        (.node (.leaf ⟨0, 2, 0, 0, 1, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
def mono3Tree : BTree (Exp6) :=
  .node (.node mono3TreeT0 mono3TreeT2) (.node mono3TreeT1 mono3TreeT3)

/-- The `56` degree-3 monomials in `6` variables in ascending lexicographic order. -/
def mono3 (i : Fin 56) : Exp6 := mono3Tree.get i.val

def mono6TreeT0 : BTree (Exp6) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 0, 0, 6⟩) (.leaf ⟨1, 0, 3, 0, 0, 2⟩))
            (.node (.leaf ⟨0, 1, 2, 2, 1, 0⟩) (.leaf ⟨2, 1, 1, 1, 0, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 3, 0, 0, 3⟩) (.leaf ⟨1, 2, 3, 0, 0, 0⟩))
            (.node (.leaf ⟨0, 3, 2, 0, 1, 0⟩) (.leaf ⟨4, 0, 1, 0, 1, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 0, 4, 1⟩) (.leaf ⟨1, 1, 1, 2, 0, 1⟩))
            (.node (.leaf ⟨0, 2, 1, 1, 1, 1⟩) (.leaf ⟨3, 0, 1, 0, 0, 2⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 2, 1, 2⟩) (.leaf ⟨2, 0, 1, 0, 1, 2⟩))
            (.node (.leaf ⟨1, 0, 0, 2, 3, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 2, 3, 1⟩) (.leaf ⟨1, 1, 0, 1, 1, 2⟩))
            (.node (.leaf ⟨0, 2, 0, 0, 4, 0⟩) (.leaf ⟨2, 2, 2, 0, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 5, 0, 0, 1⟩) (.leaf ⟨2, 0, 0, 0, 0, 4⟩))
            (.node (.leaf ⟨0, 5, 1, 0, 0, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 5, 0, 0⟩) (.leaf ⟨1, 2, 0, 0, 3, 0⟩))
            (.node (.leaf ⟨0, 3, 0, 0, 1, 2⟩) (.leaf ⟨3, 1, 1, 0, 0, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 1, 2, 1⟩) (.leaf ⟨2, 0, 3, 0, 1, 0⟩))
            (.node (.leaf ⟨1, 0, 1, 2, 0, 2⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 1, 1, 4⟩) (.leaf ⟨1, 0, 4, 1, 0, 0⟩))
            (.node (.leaf ⟨0, 1, 4, 0, 0, 1⟩) (.leaf ⟨2, 2, 0, 0, 1, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 3, 2, 1, 0⟩) (.leaf ⟨1, 3, 1, 0, 1, 0⟩))
            (.node (.leaf ⟨0, 4, 0, 2, 0, 0⟩) (.leaf ⟨5, 0, 0, 0, 0, 1⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 2, 1, 2⟩) (.leaf ⟨1, 1, 2, 2, 0, 0⟩))
            (.node (.leaf ⟨0, 2, 2, 1, 0, 1⟩) (.leaf ⟨3, 0, 2, 1, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 5, 0, 0⟩) (.leaf ⟨2, 0, 1, 3, 0, 0⟩))
            (.node (.leaf ⟨1, 0, 1, 0, 1, 3⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 4, 2, 0⟩) (.leaf ⟨1, 1, 0, 4, 0, 0⟩))
            (.node (.leaf ⟨0, 2, 0, 3, 0, 1⟩) (.leaf ⟨3, 0, 0, 0, 2, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 0, 4, 1⟩) (.leaf ⟨2, 0, 0, 1, 3, 0⟩))
            (.node (.leaf ⟨1, 0, 0, 1, 0, 4⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 1, 2, 1⟩) (.leaf ⟨1, 2, 1, 0, 1, 1⟩))
            (.node (.leaf ⟨0, 3, 0, 3, 0, 0⟩) (.leaf ⟨3, 3, 0, 0, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 2, 0, 0, 3⟩) (.leaf ⟨2, 1, 0, 1, 1, 1⟩))
            (.node (.leaf ⟨1, 0, 2, 0, 2, 1⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))))
def mono6TreeT1 : BTree (Exp6) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 0, 1, 5⟩) (.leaf ⟨1, 0, 3, 0, 1, 1⟩))
            (.node (.leaf ⟨0, 1, 2, 3, 0, 0⟩) (.leaf ⟨2, 1, 1, 1, 1, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 3, 0, 1, 2⟩) (.leaf ⟨1, 3, 0, 0, 0, 2⟩))
            (.node (.leaf ⟨0, 3, 2, 1, 0, 0⟩) (.leaf ⟨4, 0, 1, 1, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 0, 5, 0⟩) (.leaf ⟨1, 1, 1, 2, 1, 0⟩))
            (.node (.leaf ⟨0, 2, 1, 1, 2, 0⟩) (.leaf ⟨3, 0, 1, 0, 1, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 2, 2, 1⟩) (.leaf ⟨2, 0, 1, 0, 2, 1⟩))
            (.node (.leaf ⟨1, 0, 0, 3, 0, 2⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 2, 4, 0⟩) (.leaf ⟨1, 1, 0, 1, 2, 1⟩))
            (.node (.leaf ⟨0, 2, 0, 1, 0, 3⟩) (.leaf ⟨2, 3, 0, 0, 0, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 5, 0, 1, 0⟩) (.leaf ⟨2, 0, 0, 0, 1, 3⟩))
            (.node (.leaf ⟨0, 6, 0, 0, 0, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 0, 0, 4⟩) (.leaf ⟨1, 2, 0, 1, 0, 2⟩))
            (.node (.leaf ⟨0, 3, 0, 0, 2, 1⟩) (.leaf ⟨3, 1, 1, 0, 1, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 1, 3, 0⟩) (.leaf ⟨2, 0, 3, 1, 0, 0⟩))
            (.node (.leaf ⟨1, 0, 1, 2, 1, 1⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 1, 2, 3⟩) (.leaf ⟨1, 0, 5, 0, 0, 0⟩))
            (.node (.leaf ⟨0, 1, 4, 0, 1, 0⟩) (.leaf ⟨2, 2, 0, 0, 2, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 3, 3, 0, 0⟩) (.leaf ⟨1, 3, 1, 1, 0, 0⟩))
            (.node (.leaf ⟨0, 4, 1, 0, 0, 1⟩) (.leaf ⟨5, 0, 0, 0, 1, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 2, 2, 1⟩) (.leaf ⟨1, 1, 3, 0, 0, 1⟩))
            (.node (.leaf ⟨0, 2, 2, 1, 1, 0⟩) (.leaf ⟨3, 0, 3, 0, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 0, 0, 4⟩) (.leaf ⟨2, 0, 2, 0, 0, 2⟩))
            (.node (.leaf ⟨1, 0, 1, 0, 2, 2⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 5, 0, 1⟩) (.leaf ⟨1, 1, 1, 0, 0, 3⟩))
            (.node (.leaf ⟨0, 2, 0, 3, 1, 0⟩) (.leaf ⟨3, 0, 0, 0, 3, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 0, 5, 0⟩) (.leaf ⟨2, 0, 0, 2, 0, 2⟩))
            (.node (.leaf ⟨1, 0, 0, 1, 1, 3⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 1, 3, 0⟩) (.leaf ⟨1, 2, 1, 0, 2, 0⟩))
            (.node (.leaf ⟨0, 3, 1, 0, 0, 2⟩) (.leaf ⟨4, 0, 0, 0, 0, 2⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 2, 0, 1, 2⟩) (.leaf ⟨2, 1, 0, 1, 2, 0⟩))
            (.node (.leaf ⟨1, 0, 2, 0, 3, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))))
def mono6TreeT2 : BTree (Exp6) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 0, 2, 4⟩) (.leaf ⟨1, 0, 3, 0, 2, 0⟩))
            (.node (.leaf ⟨0, 1, 3, 0, 0, 2⟩) (.leaf ⟨2, 1, 1, 2, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 3, 0, 2, 1⟩) (.leaf ⟨1, 3, 0, 0, 1, 1⟩))
            (.node (.leaf ⟨0, 3, 3, 0, 0, 0⟩) (.leaf ⟨4, 0, 2, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 1, 0, 4⟩) (.leaf ⟨1, 1, 1, 3, 0, 0⟩))
            (.node (.leaf ⟨0, 2, 1, 2, 0, 1⟩) (.leaf ⟨3, 0, 1, 0, 2, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 2, 3, 0⟩) (.leaf ⟨2, 0, 1, 0, 3, 0⟩))
            (.node (.leaf ⟨1, 0, 0, 3, 1, 1⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 3, 0, 3⟩) (.leaf ⟨1, 1, 0, 1, 3, 0⟩))
            (.node (.leaf ⟨0, 2, 0, 1, 1, 2⟩) (.leaf ⟨2, 3, 0, 0, 1, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 5, 1, 0, 0⟩) (.leaf ⟨2, 0, 0, 0, 2, 2⟩))
            (.node (.leaf ⟨1, 0, 0, 0, 0, 5⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 0, 1, 3⟩) (.leaf ⟨1, 2, 0, 1, 1, 1⟩))
            (.node (.leaf ⟨0, 3, 0, 0, 3, 0⟩) (.leaf ⟨3, 1, 1, 1, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 2, 0, 2⟩) (.leaf ⟨2, 0, 4, 0, 0, 0⟩))
            (.node (.leaf ⟨1, 0, 1, 2, 2, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 1, 3, 2⟩) (.leaf ⟨1, 1, 0, 0, 0, 4⟩))
            (.node (.leaf ⟨0, 1, 4, 1, 0, 0⟩) (.leaf ⟨2, 2, 0, 1, 0, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 4, 0, 0, 2⟩) (.leaf ⟨1, 3, 2, 0, 0, 0⟩))
            (.node (.leaf ⟨0, 4, 1, 0, 1, 0⟩) (.leaf ⟨5, 0, 0, 1, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 2, 3, 0⟩) (.leaf ⟨1, 1, 3, 0, 1, 0⟩))
            (.node (.leaf ⟨0, 2, 2, 2, 0, 0⟩) (.leaf ⟨3, 1, 0, 0, 0, 2⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 0, 1, 3⟩) (.leaf ⟨2, 0, 2, 0, 1, 1⟩))
            (.node (.leaf ⟨1, 0, 1, 0, 3, 1⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 5, 1, 0⟩) (.leaf ⟨1, 1, 1, 0, 1, 2⟩))
            (.node (.leaf ⟨0, 2, 0, 4, 0, 0⟩) (.leaf ⟨3, 0, 0, 1, 0, 2⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 1, 0, 4⟩) (.leaf ⟨2, 0, 0, 2, 1, 1⟩))
            (.node (.leaf ⟨1, 0, 0, 1, 2, 2⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 2, 0, 2⟩) (.leaf ⟨1, 2, 1, 1, 0, 1⟩))
            (.node (.leaf ⟨0, 3, 1, 0, 1, 1⟩) (.leaf ⟨4, 0, 0, 0, 1, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 2, 0, 2, 1⟩) (.leaf ⟨2, 1, 0, 2, 0, 1⟩))
            (.node (.leaf ⟨1, 0, 2, 1, 0, 2⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))))
def mono6TreeT3 : BTree (Exp6) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 0, 3, 3⟩) (.leaf ⟨1, 0, 3, 1, 0, 1⟩))
            (.node (.leaf ⟨0, 1, 3, 0, 1, 1⟩) (.leaf ⟨2, 1, 2, 0, 0, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 3, 0, 3, 0⟩) (.leaf ⟨1, 3, 0, 0, 2, 0⟩))
            (.node (.leaf ⟨0, 4, 0, 0, 0, 2⟩) (.leaf ⟨4, 1, 0, 0, 0, 1⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 1, 1, 3⟩) (.leaf ⟨1, 1, 2, 0, 0, 2⟩))
            (.node (.leaf ⟨0, 2, 1, 2, 1, 0⟩) (.leaf ⟨3, 0, 1, 1, 0, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 3, 0, 2⟩) (.leaf ⟨2, 0, 1, 1, 0, 2⟩))
            (.node (.leaf ⟨1, 0, 0, 3, 2, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 3, 1, 2⟩) (.leaf ⟨1, 1, 0, 2, 0, 2⟩))
            (.node (.leaf ⟨0, 2, 0, 1, 2, 1⟩) (.leaf ⟨2, 3, 0, 1, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 6, 0, 0, 0⟩) (.leaf ⟨2, 0, 0, 0, 3, 1⟩))
            (.node (.leaf ⟨1, 0, 0, 0, 1, 4⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 0, 2, 2⟩) (.leaf ⟨1, 2, 0, 1, 2, 0⟩))
            (.node (.leaf ⟨0, 3, 0, 1, 0, 2⟩) (.leaf ⟨3, 1, 2, 0, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 2, 1, 1⟩) (.leaf ⟨2, 1, 0, 0, 0, 3⟩))
            (.node (.leaf ⟨1, 0, 1, 3, 0, 1⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 1, 4, 1⟩) (.leaf ⟨1, 1, 0, 0, 1, 3⟩))
            (.node (.leaf ⟨0, 1, 5, 0, 0, 0⟩) (.leaf ⟨2, 2, 0, 1, 1, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 4, 0, 1, 1⟩) (.leaf ⟨1, 4, 0, 0, 0, 1⟩))
            (.node (.leaf ⟨0, 4, 1, 1, 0, 0⟩) (.leaf ⟨5, 0, 1, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 3, 0, 2⟩) (.leaf ⟨1, 1, 3, 1, 0, 0⟩))
            (.node (.leaf ⟨0, 2, 3, 0, 0, 1⟩) (.leaf ⟨3, 1, 0, 0, 1, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 0, 2, 2⟩) (.leaf ⟨2, 0, 2, 0, 2, 0⟩))
            (.node (.leaf ⟨1, 0, 1, 0, 4, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 6, 0, 0⟩) (.leaf ⟨1, 1, 1, 0, 2, 1⟩))
            (.node (.leaf ⟨0, 2, 1, 0, 0, 3⟩) (.leaf ⟨3, 0, 0, 1, 1, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 1, 1, 3⟩) (.leaf ⟨2, 0, 0, 2, 2, 0⟩))
            (.node (.leaf ⟨1, 0, 0, 1, 3, 1⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 2, 1, 1⟩) (.leaf ⟨1, 2, 1, 1, 1, 0⟩))
            (.node (.leaf ⟨0, 3, 1, 0, 2, 0⟩) (.leaf ⟨4, 0, 0, 0, 2, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 2, 0, 3, 0⟩) (.leaf ⟨2, 1, 0, 2, 1, 0⟩))
            (.node (.leaf ⟨1, 0, 2, 1, 1, 1⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))))
def mono6TreeT4 : BTree (Exp6) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 0, 4, 2⟩) (.leaf ⟨1, 0, 3, 1, 1, 0⟩))
            (.node (.leaf ⟨0, 1, 3, 0, 2, 0⟩) (.leaf ⟨2, 1, 2, 0, 1, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 3, 1, 0, 2⟩) (.leaf ⟨1, 3, 0, 1, 0, 1⟩))
            (.node (.leaf ⟨0, 4, 0, 0, 1, 1⟩) (.leaf ⟨4, 1, 0, 0, 1, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 1, 2, 2⟩) (.leaf ⟨1, 1, 2, 0, 1, 1⟩))
            (.node (.leaf ⟨0, 2, 1, 3, 0, 0⟩) (.leaf ⟨3, 0, 1, 1, 1, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 3, 1, 1⟩) (.leaf ⟨2, 0, 1, 1, 1, 1⟩))
            (.node (.leaf ⟨1, 0, 0, 4, 0, 1⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 3, 2, 1⟩) (.leaf ⟨1, 1, 0, 2, 1, 1⟩))
            (.node (.leaf ⟨0, 2, 0, 1, 3, 0⟩) (.leaf ⟨2, 3, 1, 0, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 0, 0, 5⟩) (.leaf ⟨2, 0, 0, 0, 4, 0⟩))
            (.node (.leaf ⟨1, 0, 0, 0, 2, 3⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 0, 3, 1⟩) (.leaf ⟨1, 2, 0, 2, 0, 1⟩))
            (.node (.leaf ⟨0, 3, 0, 1, 1, 1⟩) (.leaf ⟨3, 2, 0, 0, 0, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 2, 2, 0⟩) (.leaf ⟨2, 1, 0, 0, 1, 2⟩))
            (.node (.leaf ⟨1, 0, 1, 3, 1, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 1, 5, 0⟩) (.leaf ⟨1, 1, 0, 0, 2, 2⟩))
            (.node (.leaf ⟨0, 2, 0, 0, 0, 4⟩) (.leaf ⟨2, 2, 0, 2, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 4, 0, 2, 0⟩) (.leaf ⟨1, 4, 0, 0, 1, 0⟩))
            (.node (.leaf ⟨0, 4, 2, 0, 0, 0⟩) (.leaf ⟨5, 1, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 3, 1, 1⟩) (.leaf ⟨1, 1, 4, 0, 0, 0⟩))
            (.node (.leaf ⟨0, 2, 3, 0, 1, 0⟩) (.leaf ⟨3, 1, 0, 0, 2, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 0, 3, 1⟩) (.leaf ⟨2, 0, 2, 1, 0, 1⟩))
            (.node (.leaf ⟨1, 0, 1, 1, 0, 3⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 0, 0, 5⟩) (.leaf ⟨1, 1, 1, 0, 3, 0⟩))
            (.node (.leaf ⟨0, 2, 1, 0, 1, 2⟩) (.leaf ⟨3, 0, 0, 1, 2, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 1, 2, 2⟩) (.leaf ⟨2, 0, 0, 3, 0, 1⟩))
            (.node (.leaf ⟨1, 0, 0, 1, 4, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 2, 2, 0⟩) (.leaf ⟨1, 2, 1, 2, 0, 0⟩))
            (.node (.leaf ⟨0, 3, 1, 1, 0, 1⟩) (.leaf ⟨4, 0, 0, 1, 0, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 2, 1, 0, 2⟩) (.leaf ⟨2, 1, 0, 3, 0, 0⟩))
            (.node (.leaf ⟨1, 0, 2, 1, 2, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))))
def mono6TreeT5 : BTree (Exp6) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 0, 5, 1⟩) (.leaf ⟨1, 0, 3, 2, 0, 0⟩))
            (.node (.leaf ⟨0, 1, 3, 1, 0, 1⟩) (.leaf ⟨2, 1, 2, 1, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 3, 1, 1, 1⟩) (.leaf ⟨1, 3, 0, 1, 1, 0⟩))
            (.node (.leaf ⟨0, 4, 0, 0, 2, 0⟩) (.leaf ⟨4, 1, 0, 1, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 1, 3, 1⟩) (.leaf ⟨1, 1, 2, 0, 2, 0⟩))
            (.node (.leaf ⟨0, 2, 2, 0, 0, 2⟩) (.leaf ⟨3, 0, 1, 2, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 3, 2, 0⟩) (.leaf ⟨2, 0, 1, 1, 2, 0⟩))
            (.node (.leaf ⟨1, 0, 0, 4, 1, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 3, 3, 0⟩) (.leaf ⟨1, 1, 0, 2, 2, 0⟩))
            (.node (.leaf ⟨0, 2, 0, 2, 0, 2⟩) (.leaf ⟨2, 4, 0, 0, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 0, 1, 4⟩) (.leaf ⟨2, 0, 0, 1, 0, 3⟩))
            (.node (.leaf ⟨1, 0, 0, 0, 3, 2⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 0, 4, 0⟩) (.leaf ⟨1, 2, 0, 2, 1, 0⟩))
            (.node (.leaf ⟨0, 3, 0, 1, 2, 0⟩) (.leaf ⟨3, 2, 0, 0, 1, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 3, 0, 1⟩) (.leaf ⟨2, 1, 0, 0, 2, 1⟩))
            (.node (.leaf ⟨1, 0, 1, 4, 0, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 2, 0, 4⟩) (.leaf ⟨1, 1, 0, 0, 3, 1⟩))
            (.node (.leaf ⟨0, 2, 0, 0, 1, 3⟩) (.leaf ⟨2, 2, 1, 0, 0, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 4, 1, 0, 1⟩) (.leaf ⟨1, 4, 0, 1, 0, 0⟩))
            (.node (.leaf ⟨0, 5, 0, 0, 0, 1⟩) (.leaf ⟨6, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 3, 2, 0⟩) (.leaf ⟨1, 2, 0, 0, 0, 3⟩))
            (.node (.leaf ⟨0, 2, 3, 1, 0, 0⟩) (.leaf ⟨3, 1, 0, 1, 0, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 0, 4, 0⟩) (.leaf ⟨2, 0, 2, 1, 1, 0⟩))
            (.node (.leaf ⟨1, 0, 1, 1, 1, 2⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 0, 1, 4⟩) (.leaf ⟨1, 1, 1, 1, 0, 2⟩))
            (.node (.leaf ⟨0, 2, 1, 0, 2, 1⟩) (.leaf ⟨3, 0, 0, 2, 0, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 1, 3, 1⟩) (.leaf ⟨2, 0, 0, 3, 1, 0⟩))
            (.node (.leaf ⟨1, 0, 0, 2, 0, 3⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 3, 0, 1⟩) (.leaf ⟨1, 2, 2, 0, 0, 1⟩))
            (.node (.leaf ⟨0, 3, 1, 1, 1, 0⟩) (.leaf ⟨4, 0, 0, 1, 1, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 2, 1, 1, 1⟩) (.leaf ⟨2, 1, 1, 0, 0, 2⟩))
            (.node (.leaf ⟨1, 0, 2, 2, 0, 1⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))))
def mono6TreeT6 : BTree (Exp6) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 0, 6, 0⟩) (.leaf ⟨1, 0, 4, 0, 0, 1⟩))
            (.node (.leaf ⟨0, 1, 3, 1, 1, 0⟩) (.leaf ⟨2, 1, 3, 0, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 3, 1, 2, 0⟩) (.leaf ⟨1, 3, 0, 2, 0, 0⟩))
            (.node (.leaf ⟨0, 4, 0, 1, 0, 1⟩) (.leaf ⟨4, 1, 1, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 1, 4, 0⟩) (.leaf ⟨1, 1, 2, 1, 0, 1⟩))
            (.node (.leaf ⟨0, 2, 2, 0, 1, 1⟩) (.leaf ⟨3, 0, 2, 0, 0, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 4, 0, 1⟩) (.leaf ⟨2, 0, 1, 2, 0, 1⟩))
            (.node (.leaf ⟨1, 0, 0, 5, 0, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 4, 0, 2⟩) (.leaf ⟨1, 1, 0, 3, 0, 1⟩))
            (.node (.leaf ⟨0, 2, 0, 2, 1, 1⟩) (.leaf ⟨3, 0, 0, 0, 0, 3⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 0, 2, 3⟩) (.leaf ⟨2, 0, 0, 1, 1, 2⟩))
            (.node (.leaf ⟨1, 0, 0, 0, 4, 1⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 1, 0, 3⟩) (.leaf ⟨1, 2, 0, 3, 0, 0⟩))
            (.node (.leaf ⟨0, 3, 0, 2, 0, 1⟩) (.leaf ⟨3, 2, 0, 1, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 3, 1, 0⟩) (.leaf ⟨2, 1, 0, 0, 3, 0⟩))
            (.node (.leaf ⟨1, 0, 2, 0, 0, 3⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 2, 1, 3⟩) (.leaf ⟨1, 1, 0, 0, 4, 0⟩))
            (.node (.leaf ⟨0, 2, 0, 0, 2, 2⟩) (.leaf ⟨2, 2, 1, 0, 1, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 4, 1, 1, 0⟩) (.leaf ⟨1, 4, 1, 0, 0, 0⟩))
            (.node (.leaf ⟨0, 5, 0, 0, 1, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 4, 0, 1⟩) (.leaf ⟨1, 2, 0, 0, 1, 2⟩))
            (.node (.leaf ⟨0, 2, 4, 0, 0, 0⟩) (.leaf ⟨3, 1, 0, 1, 1, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 1, 0, 3⟩) (.leaf ⟨2, 0, 2, 2, 0, 0⟩))
            (.node (.leaf ⟨1, 0, 1, 1, 2, 1⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 0, 2, 3⟩) (.leaf ⟨1, 1, 1, 1, 1, 1⟩))
            (.node (.leaf ⟨0, 2, 1, 0, 3, 0⟩) (.leaf ⟨3, 0, 0, 2, 1, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 1, 4, 0⟩) (.leaf ⟨2, 0, 0, 4, 0, 0⟩))
            (.node (.leaf ⟨1, 0, 0, 2, 1, 2⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 3, 1, 0⟩) (.leaf ⟨1, 2, 2, 0, 1, 0⟩))
            (.node (.leaf ⟨0, 3, 1, 2, 0, 0⟩) (.leaf ⟨4, 0, 0, 2, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 2, 1, 2, 0⟩) (.leaf ⟨2, 1, 1, 0, 1, 1⟩))
            (.node (.leaf ⟨1, 0, 2, 2, 1, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))))
def mono6TreeT7 : BTree (Exp6) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 1, 0, 5⟩) (.leaf ⟨1, 0, 4, 0, 1, 0⟩))
            (.node (.leaf ⟨0, 1, 3, 2, 0, 0⟩) (.leaf ⟨2, 2, 0, 0, 0, 2⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 3, 2, 0, 1⟩) (.leaf ⟨1, 3, 1, 0, 0, 1⟩))
            (.node (.leaf ⟨0, 4, 0, 1, 1, 0⟩) (.leaf ⟨4, 2, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 2, 0, 3⟩) (.leaf ⟨1, 1, 2, 1, 1, 0⟩))
            (.node (.leaf ⟨0, 2, 2, 0, 2, 0⟩) (.leaf ⟨3, 0, 2, 0, 1, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 4, 1, 0⟩) (.leaf ⟨2, 0, 1, 2, 1, 0⟩))
            (.node (.leaf ⟨1, 0, 1, 0, 0, 4⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 4, 1, 1⟩) (.leaf ⟨1, 1, 0, 3, 1, 0⟩))
            (.node (.leaf ⟨0, 2, 0, 2, 2, 0⟩) (.leaf ⟨3, 0, 0, 0, 1, 2⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 0, 3, 2⟩) (.leaf ⟨2, 0, 0, 1, 2, 1⟩))
            (.node (.leaf ⟨1, 0, 0, 0, 5, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 1, 1, 2⟩) (.leaf ⟨1, 2, 1, 0, 0, 2⟩))
            (.node (.leaf ⟨0, 3, 0, 2, 1, 0⟩) (.leaf ⟨3, 2, 1, 0, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 4, 0, 0⟩) (.leaf ⟨2, 1, 0, 1, 0, 2⟩))
            (.node (.leaf ⟨1, 0, 2, 0, 1, 2⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 0, 2, 2, 2⟩) (.leaf ⟨1, 1, 0, 1, 0, 3⟩))
            (.node (.leaf ⟨0, 2, 0, 0, 3, 1⟩) (.leaf ⟨2, 2, 1, 1, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 0, 4, 2, 0, 0⟩) (.leaf ⟨1, 5, 0, 0, 0, 0⟩))
            (.node (.leaf ⟨0, 5, 0, 1, 0, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 4, 1, 0⟩) (.leaf ⟨1, 2, 0, 0, 2, 1⟩))
            (.node (.leaf ⟨0, 3, 0, 0, 0, 3⟩) (.leaf ⟨3, 1, 0, 2, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 1, 1, 1, 2⟩) (.leaf ⟨2, 0, 3, 0, 0, 1⟩))
            (.node (.leaf ⟨1, 0, 1, 1, 3, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))
      (.node
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 1, 0, 3, 2⟩) (.leaf ⟨1, 1, 1, 1, 2, 0⟩))
            (.node (.leaf ⟨0, 2, 1, 1, 0, 2⟩) (.leaf ⟨3, 0, 0, 3, 0, 0⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 0, 2, 0, 3⟩) (.leaf ⟨2, 0, 1, 0, 0, 3⟩))
            (.node (.leaf ⟨1, 0, 0, 2, 2, 1⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩))))
        (.node
          (.node
            (.node (.leaf ⟨0, 0, 2, 4, 0, 0⟩) (.leaf ⟨1, 2, 2, 1, 0, 0⟩))
            (.node (.leaf ⟨0, 3, 2, 0, 0, 1⟩) (.leaf ⟨4, 0, 1, 0, 0, 1⟩)))
          (.node
            (.node (.leaf ⟨0, 1, 2, 2, 0, 1⟩) (.leaf ⟨2, 1, 1, 0, 2, 0⟩))
            (.node (.leaf ⟨1, 0, 2, 3, 0, 0⟩) (.leaf ⟨0, 0, 0, 0, 0, 0⟩)))))))
def mono6Tree : BTree (Exp6) :=
  .node (.node (.node mono6TreeT0 mono6TreeT4) (.node mono6TreeT2 mono6TreeT6))
    (.node (.node mono6TreeT1 mono6TreeT5) (.node mono6TreeT3 mono6TreeT7))

/-- The `462` degree-6 monomials in `6` variables in ascending lexicographic order. -/
def mono6 (k : Fin 462) : Exp6 := mono6Tree.get k.val

def pIntTreeT0 : BTree (Int) :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 492) (.leaf 700)) (.node (.leaf (-204)) (.leaf (-932))))
          (.node (.node (.leaf (-432)) (.leaf 340)) (.node (.leaf 86) (.leaf 10))))
        (.node
          (.node (.node (.leaf (-68)) (.leaf (-48))) (.node (.leaf 272) (.leaf 668)))
          (.node (.node (.leaf 442) (.leaf 540)) (.node (.leaf 280) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 620) (.leaf (-1444))) (.node (.leaf 274) (.leaf 426)))
          (.node (.node (.leaf (-132)) (.leaf 946)) (.node (.leaf 164) (.leaf 0))))
        (.node
          (.node (.node (.leaf 258) (.leaf 200)) (.node (.leaf 372) (.leaf 428)))
          (.node (.node (.leaf (-72)) (.leaf 60)) (.node (.leaf 864) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 106) (.leaf 36)) (.node (.leaf 82) (.leaf 474)))
          (.node (.node (.leaf 196) (.leaf (-224))) (.node (.leaf 515) (.leaf (-340)))))
        (.node
          (.node (.node (.leaf (-150)) (.leaf (-108))) (.node (.leaf (-712)) (.leaf (-306))))
          (.node (.node (.leaf (-200)) (.leaf (-88))) (.node (.leaf (-96)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 671) (.leaf 84)) (.node (.leaf (-590)) (.leaf 252)))
          (.node (.node (.leaf 228) (.leaf (-118))) (.node (.leaf (-332)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-220)) (.leaf (-176))) (.node (.leaf (-262)) (.leaf (-74))))
          (.node (.node (.leaf 784) (.leaf 320)) (.node (.leaf (-152)) (.leaf 0)))))))
def pIntTreeT1 : BTree (Int) :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 664) (.leaf 88)) (.node (.leaf (-126)) (.leaf (-496))))
          (.node (.node (.leaf (-4)) (.leaf (-368))) (.node (.leaf (-216)) (.leaf (-546)))))
        (.node
          (.node (.node (.leaf 72) (.leaf (-88))) (.node (.leaf (-44)) (.leaf (-272))))
          (.node (.node (.leaf 964) (.leaf 120)) (.node (.leaf (-526)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 421) (.leaf (-188))) (.node (.leaf (-638)) (.leaf 858)))
          (.node (.node (.leaf 82) (.leaf 192)) (.node (.leaf 112) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1006) (.leaf (-134))) (.node (.leaf 648) (.leaf (-228))))
          (.node (.node (.leaf (-24)) (.leaf 54)) (.node (.leaf 412) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-94)) (.leaf 212)) (.node (.leaf (-28)) (.leaf 632)))
          (.node (.node (.leaf 562) (.leaf 64)) (.node (.leaf 192) (.leaf (-54)))))
        (.node
          (.node (.node (.leaf (-432)) (.leaf 476)) (.node (.leaf 148) (.leaf 216)))
          (.node (.node (.leaf (-36)) (.leaf 1120)) (.node (.leaf 600) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-122)) (.leaf 712)) (.node (.leaf 220) (.leaf 106)))
          (.node (.node (.leaf (-16)) (.leaf 1718)) (.node (.leaf (-712)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 154) (.leaf 596)) (.node (.leaf 448) (.leaf 720)))
          (.node (.node (.leaf 428) (.leaf 40)) (.node (.leaf 318) (.leaf 0)))))))
def pIntTreeT2 : BTree (Int) :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 1130) (.leaf 304)) (.node (.leaf 204) (.leaf 334)))
          (.node (.node (.leaf (-172)) (.leaf 796)) (.node (.leaf 314) (.leaf 134))))
        (.node
          (.node (.node (.leaf 276) (.leaf (-348))) (.node (.leaf (-232)) (.leaf (-88))))
          (.node (.node (.leaf (-132)) (.leaf (-54))) (.node (.leaf (-556)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-190)) (.leaf (-72))) (.node (.leaf 92) (.leaf (-106))))
          (.node (.node (.leaf 268) (.leaf 766)) (.node (.leaf (-392)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1032) (.leaf (-896))) (.node (.leaf (-24)) (.leaf (-252))))
          (.node (.node (.leaf 390) (.leaf 294)) (.node (.leaf 640) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 176) (.leaf (-544))) (.node (.leaf 26) (.leaf (-846))))
          (.node (.node (.leaf 716) (.leaf 94)) (.node (.leaf 8) (.leaf (-170)))))
        (.node
          (.node (.node (.leaf 184) (.leaf (-108))) (.node (.leaf 1144) (.leaf (-1096))))
          (.node (.node (.leaf 424) (.leaf 152)) (.node (.leaf 328) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 198) (.leaf (-400))) (.node (.leaf 755) (.leaf (-370))))
          (.node (.node (.leaf (-310)) (.leaf 318)) (.node (.leaf (-30)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1928) (.leaf 392)) (.node (.leaf 292) (.leaf (-86))))
          (.node (.node (.leaf 466) (.leaf 1262)) (.node (.leaf (-62)) (.leaf 0)))))))
def pIntTreeT3 : BTree (Int) :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 796) (.leaf (-372))) (.node (.leaf 556) (.leaf 604)))
          (.node (.node (.leaf 166) (.leaf 60)) (.node (.leaf 974) (.leaf 946))))
        (.node
          (.node (.node (.leaf 44) (.leaf 120)) (.node (.leaf (-8)) (.leaf 436)))
          (.node (.node (.leaf (-538)) (.leaf (-242))) (.node (.leaf (-74)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 320) (.leaf (-514))) (.node (.leaf (-504)) (.leaf (-294))))
          (.node (.node (.leaf 178) (.leaf 558)) (.node (.leaf 196) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1502) (.leaf 96)) (.node (.leaf (-486)) (.leaf (-120))))
          (.node (.node (.leaf 528) (.leaf 1856)) (.node (.leaf 28) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 50) (.leaf 1160)) (.node (.leaf 190) (.leaf (-116))))
          (.node (.node (.leaf 390) (.leaf (-164))) (.node (.leaf (-150)) (.leaf 100))))
        (.node
          (.node (.node (.leaf 542) (.leaf (-220))) (.node (.leaf (-72)) (.leaf 292)))
          (.node (.node (.leaf 176) (.leaf 502)) (.node (.leaf 252) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 317) (.leaf 508)) (.node (.leaf (-24)) (.leaf (-532))))
          (.node (.node (.leaf 124) (.leaf 666)) (.node (.leaf 72) (.leaf 0))))
        (.node
          (.node (.node (.leaf 944) (.leaf 72)) (.node (.leaf 180) (.leaf (-169))))
          (.node (.node (.leaf (-10)) (.leaf (-222))) (.node (.leaf (-24)) (.leaf 0)))))))
def pIntTreeT4 : BTree (Int) :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 602) (.leaf 328)) (.node (.leaf 238) (.leaf (-192))))
          (.node (.node (.leaf 538) (.leaf (-228))) (.node (.leaf 256) (.leaf 12))))
        (.node
          (.node (.node (.leaf 334) (.leaf 588)) (.node (.leaf 46) (.leaf 132)))
          (.node (.node (.leaf 72) (.leaf 48)) (.node (.leaf (-420)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-30)) (.leaf 964)) (.node (.leaf 176) (.leaf (-86))))
          (.node (.node (.leaf 920) (.leaf 388)) (.node (.leaf (-208)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 718) (.leaf (-240))) (.node (.leaf 176) (.leaf (-248))))
          (.node (.node (.leaf 324) (.leaf (-364))) (.node (.leaf 204) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 80) (.leaf 304)) (.node (.leaf 1542) (.leaf 1100)))
          (.node (.node (.leaf 435) (.leaf 212)) (.node (.leaf 398) (.leaf (-14)))))
        (.node
          (.node (.node (.leaf 140) (.leaf 78)) (.node (.leaf 186) (.leaf (-162))))
          (.node (.node (.leaf 332) (.leaf 250)) (.node (.leaf (-104)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-336)) (.leaf (-112))) (.node (.leaf 132) (.leaf (-162))))
          (.node (.node (.leaf (-414)) (.leaf 32)) (.node (.leaf 46) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1232) (.leaf 472)) (.node (.leaf (-320)) (.leaf (-14))))
          (.node (.node (.leaf (-470)) (.leaf (-454))) (.node (.leaf 176) (.leaf 0)))))))
def pIntTreeT5 : BTree (Int) :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 208) (.leaf 492)) (.node (.leaf (-284)) (.leaf (-420))))
          (.node (.node (.leaf 128) (.leaf (-348))) (.node (.leaf 322) (.leaf (-366)))))
        (.node
          (.node (.node (.leaf 48) (.leaf (-2))) (.node (.leaf 1474) (.leaf 136)))
          (.node (.node (.leaf (-272)) (.leaf 554)) (.node (.leaf 200) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 266) (.leaf (-220))) (.node (.leaf 2176) (.leaf 366)))
          (.node (.node (.leaf 708) (.leaf (-6))) (.node (.leaf 116) (.leaf 0))))
        (.node
          (.node (.node (.leaf 364) (.leaf 672)) (.node (.leaf (-188)) (.leaf 306)))
          (.node (.node (.leaf (-96)) (.leaf (-114))) (.node (.leaf 268) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 1315) (.leaf 388)) (.node (.leaf 1044) (.leaf 92)))
          (.node (.node (.leaf (-244)) (.leaf (-30))) (.node (.leaf 364) (.leaf 154))))
        (.node
          (.node (.node (.leaf 274) (.leaf (-888))) (.node (.leaf (-60)) (.leaf (-20))))
          (.node (.node (.leaf 44) (.leaf (-266))) (.node (.leaf 364) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-200)) (.leaf 144)) (.node (.leaf (-108)) (.leaf (-576))))
          (.node (.node (.leaf 104) (.leaf 10)) (.node (.leaf (-888)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-538)) (.leaf (-76))) (.node (.leaf 156) (.leaf 4)))
          (.node (.node (.leaf 128) (.leaf (-708))) (.node (.leaf (-756)) (.leaf 0)))))))
def pIntTreeT6 : BTree (Int) :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 72) (.leaf (-360))) (.node (.leaf (-152)) (.leaf (-56))))
          (.node (.node (.leaf 312) (.leaf 60)) (.node (.leaf (-386)) (.leaf (-166)))))
        (.node
          (.node (.node (.leaf 42) (.leaf 480)) (.node (.leaf 930) (.leaf (-324))))
          (.node (.node (.leaf 640) (.leaf (-152))) (.node (.leaf (-258)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 1150) (.leaf (-300))) (.node (.leaf 664) (.leaf (-616))))
          (.node (.node (.leaf 1196) (.leaf 380)) (.node (.leaf 16) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-430)) (.leaf (-358))) (.node (.leaf 1016) (.leaf (-322))))
          (.node (.node (.leaf (-4)) (.leaf (-250))) (.node (.leaf (-720)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 1074) (.leaf 24)) (.node (.leaf 1680) (.leaf 150)))
          (.node (.node (.leaf 74) (.leaf 148)) (.node (.leaf (-4)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-408)) (.leaf 1028)) (.node (.leaf 333) (.leaf (-252))))
          (.node (.node (.leaf (-44)) (.leaf 1188)) (.node (.leaf (-116)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-496)) (.leaf 124)) (.node (.leaf 136) (.leaf 162)))
          (.node (.node (.leaf (-74)) (.leaf 636)) (.node (.leaf 482) (.leaf 0))))
        (.node
          (.node (.node (.leaf 252) (.leaf 318)) (.node (.leaf 420) (.leaf 405)))
          (.node (.node (.leaf (-174)) (.leaf 484)) (.node (.leaf 552) (.leaf 0)))))))
def pIntTreeT7 : BTree (Int) :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-60)) (.leaf 242)) (.node (.leaf 544) (.leaf 2226)))
          (.node (.node (.leaf (-608)) (.leaf (-52))) (.node (.leaf 78) (.leaf 269))))
        (.node
          (.node (.node (.leaf (-756)) (.leaf (-152))) (.node (.leaf 732) (.leaf 116)))
          (.node (.node (.leaf (-110)) (.leaf (-134))) (.node (.leaf 612) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 432) (.leaf (-304))) (.node (.leaf 1006) (.leaf 440)))
          (.node (.node (.leaf 364) (.leaf (-54))) (.node (.leaf 88) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-12)) (.leaf 112)) (.node (.leaf (-52)) (.leaf (-60))))
          (.node (.node (.leaf 260) (.leaf (-866))) (.node (.leaf 344) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 1782) (.leaf (-288))) (.node (.leaf 512) (.leaf (-126))))
          (.node (.node (.leaf 824) (.leaf 20)) (.node (.leaf (-72)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 160) (.leaf (-36))) (.node (.leaf 1300) (.leaf 94)))
          (.node (.node (.leaf (-128)) (.leaf (-268))) (.node (.leaf 148) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-76)) (.leaf (-244))) (.node (.leaf (-62)) (.leaf (-444))))
          (.node (.node (.leaf 1610) (.leaf (-584))) (.node (.leaf (-244)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 974) (.leaf 344)) (.node (.leaf 654) (.leaf (-336))))
          (.node (.node (.leaf 628) (.leaf (-122))) (.node (.leaf 146) (.leaf 0)))))))
def pIntTree : BTree (Int) :=
  .node (.node (.node pIntTreeT0 pIntTreeT4) (.node pIntTreeT2 pIntTreeT6))
    (.node (.node pIntTreeT1 pIntTreeT5) (.node pIntTreeT3 pIntTreeT7))

def s6TreeT0 : BTree (Int) :=
  (.node
    (.node
      (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))
      (.node
        (.node
          (.node (.leaf 0) (.node (.leaf 3) (.leaf 6)))
          (.node (.node (.leaf 0) (.leaf 3)) (.leaf 0)))
        (.leaf 0)))
    (.node
      (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 3) (.leaf 0)))) (.leaf 0))
      (.node (.node (.node (.node (.leaf 3) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))))
def s6TreeT1 : BTree (Int) :=
  (.node
    (.node
      (.leaf 0)
      (.node
        (.node
          (.node (.node (.leaf 3) (.leaf 0)) (.leaf 0))
          (.node (.leaf 0) (.node (.leaf 1) (.leaf 0))))
        (.node (.node (.node (.leaf 3) (.leaf 0)) (.leaf 0)) (.leaf 0))))
    (.node
      (.node
        (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf 6))) (.leaf 0))
        (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf 6)) (.leaf 0))))
      (.node
        (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf 6)) (.leaf 0)))
        (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf 3))) (.leaf 0)))))
def s6TreeT2 : BTree (Int) :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 3) (.leaf 0)) (.leaf 0))
          (.node (.leaf 0) (.node (.leaf 0) (.leaf 3))))
        (.leaf 0))
      (.node
        (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf 6)) (.leaf 0)))
        (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf 3)) (.leaf 0)))))
    (.node
      (.node
        (.node (.leaf 0) (.node (.node (.leaf 3) (.leaf 0)) (.leaf 0)))
        (.node (.node (.leaf 0) (.node (.leaf 6) (.leaf 0))) (.leaf 0)))
      (.node
        (.node (.node (.leaf 0) (.node (.leaf 3) (.leaf 0))) (.leaf 0))
        (.node (.node (.node (.leaf 6) (.leaf 0)) (.leaf 0)) (.leaf 0)))))
def s6TreeT3 : BTree (Int) :=
  (.node
    (.node
      (.node (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 3) (.leaf 0)))) (.leaf 0))
      (.node
        (.node (.leaf 0) (.node (.node (.leaf 1) (.leaf 0)) (.leaf 0)))
        (.node (.node (.node (.leaf 6) (.leaf 0)) (.leaf 0)) (.leaf 0))))
    (.node
      (.node (.leaf 0) (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf 6)) (.leaf 0))))
      (.node
        (.node
          (.node (.node (.leaf 1) (.leaf 0)) (.leaf 0))
          (.node (.node (.leaf 0) (.leaf 6)) (.leaf 0)))
        (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf 3))) (.leaf 0)))))
def s6TreeT4 : BTree (Int) :=
  (.node
    (.node
      (.node (.node (.node (.node (.leaf 3) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))
      (.node (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf 3)) (.leaf 0))) (.leaf 0)))
    (.node
      (.node
        (.node
          (.node (.leaf 0) (.node (.leaf 3) (.leaf 6)))
          (.node (.node (.leaf 3) (.leaf 0)) (.node (.leaf 3) (.leaf 0))))
        (.leaf 0))
      (.node (.leaf 0) (.node (.node (.node (.leaf 6) (.leaf 0)) (.leaf 0)) (.leaf 0)))))
def s6TreeT5 : BTree (Int) :=
  (.node
    (.node
      (.node
        (.node (.leaf 0) (.node (.leaf 0) (.node (.leaf 3) (.leaf 0))))
        (.node (.node (.leaf 0) (.node (.leaf 6) (.leaf 0))) (.leaf 0)))
      (.node
        (.node (.node (.leaf 0) (.node (.leaf 6) (.leaf 3))) (.leaf 0))
        (.node (.node (.node (.leaf 3) (.leaf 0)) (.leaf 0)) (.leaf 0))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 3) (.leaf 0)) (.leaf 0))
          (.node (.leaf 0) (.node (.leaf 0) (.leaf 1))))
        (.leaf 0))
      (.leaf 0)))
def s6TreeT6 : BTree (Int) :=
  (.node
    (.node
      (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))
      (.node (.node (.node (.node (.leaf 3) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)))
    (.node
      (.node
        (.node (.node (.leaf 0) (.node (.leaf 6) (.leaf 0))) (.leaf 0))
        (.node
          (.node (.leaf 0) (.node (.leaf 3) (.leaf 0)))
          (.node (.node (.leaf 0) (.leaf 6)) (.leaf 0))))
      (.node
        (.node (.leaf 0) (.node (.node (.leaf 0) (.leaf 3)) (.leaf 0)))
        (.node (.node (.leaf 0) (.node (.leaf 0) (.leaf 3))) (.leaf 0)))))
def s6TreeT7 : BTree (Int) :=
  (.node
    (.node
      (.node
        (.node
          (.node (.leaf 0) (.node (.leaf 0) (.leaf 6)))
          (.node (.leaf 0) (.node (.leaf 0) (.leaf 3))))
        (.node (.node (.leaf 0) (.node (.leaf 6) (.leaf 0))) (.leaf 0)))
      (.node (.node (.node (.leaf 0) (.node (.leaf 6) (.leaf 0))) (.leaf 0)) (.leaf 0)))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 6) (.leaf 0)) (.leaf 0))
          (.node (.node (.leaf 3) (.leaf 0)) (.leaf 0)))
        (.leaf 0))
      (.node (.leaf 0) (.node (.node (.node (.leaf 3) (.leaf 0)) (.leaf 0)) (.leaf 0)))))
def s6Tree : BTree (Int) :=
  .node (.node (.node s6TreeT0 s6TreeT4) (.node s6TreeT2 s6TreeT6))
    (.node (.node s6TreeT1 s6TreeT5) (.node s6TreeT3 s6TreeT7))

/-- Entry `k` of `P_int(t) = ∑_{16} |m_{r,c}(QParam t)|²`. -/
def pIntVec (k : Fin 462) : ℤ := pIntTree.get k.val

/-- Entry `k` of `(∑ tₐ²)³`. -/
def s6Vec (k : Fin 462) : ℤ := s6Tree.get k.val

/-- Target polynomial `10⁶ · P_int(t) - 10⁶ · (∑ tₐ²)³` on `mono6`. -/
def targetVec (k : Fin 462) : ℤ := 1000000 * pIntVec k - 1000000 * s6Vec k

def certLRow_0 : List Int :=
  [22118]
def certLRow_1 : List Int :=
  [15010, 18696]
def certLRow_2 : List Int :=
  [12441, 8095, 12353]
def certLRow_3 : List Int :=
  [2709, 3824, 3185, 6092]
def certLRow_4 : List Int :=
  [(-1356), 2871, (-1453), 6089, 23233]
def certLRow_5 : List Int :=
  [890, (-2433), 1571, 2921, 7370, 15248]
def certLRow_6 : List Int :=
  [(-149), 2122, (-505), 5564, 7689, 2624, 11476]
def certLRow_7 : List Int :=
  [16302, (-81), 4396, 1088, (-1671), 2341, (-317), 13709]
def certLRow_8 : List Int :=
  [5212, 9660, (-352), 6804, 1133, 0, 3118, 1100, 11728]
def certLRow_9 : List Int :=
  [(-1540), 2462, (-1251), 4842, 12519, 1094, 3715, (-1161), 2164, 10150]
def certLRow_10 : List Int :=
  [(-7596), 3198, (-970), 2521, 2782, (-1613), (-1775), (-2764), (-1414), 555, 19387]
def certLRow_11 : List Int :=
  [(-2069), (-4818), 1203, 4851, (-321), 1369, (-2038), (-189), (-1796), 1933, 9200, 12988]
def certLRow_12 : List Int :=
  [(-2092), 2105, (-2782), 6973, (-1518), 20, (-2292), (-81), (-386), 1331, 5260, 4796, 8518]
def certLRow_13 : List Int :=
  [1678, 424, 3356, (-1755), (-4426), 248, 1220, 4041, 702, (-2537), (-1728), 1436, 338, 16158]
def certLRow_14 : List Int :=
  [(-345), 1212, 1619, 837, (-208), (-2056), 2172, 361, 1351, 2003, 330, (-1425), 2106, 4234,
   13127]
def certLRow_15 : List Int :=
  [(-3942), 2393, (-2877), 5569, 2250, 1216, 845, (-2772), 409, 4899, 9924, 557, 4354, (-2659),
   1218, 16813]
def certLRow_16 : List Int :=
  [11906, 2302, 5282, 1241, (-2236), (-691), (-229), 2534, 1263, (-896), (-3834), 1846, (-67),
   2906, (-939), (-223), 11962]
def certLRow_17 : List Int :=
  [4514, 7578, 2610, 5112, (-1726), (-306), (-317), (-314), 2932, 1139, 945, (-1461), 3497,
   507, 1220, (-614), 3154, 8770]
def certLRow_18 : List Int :=
  [(-3272), 2928, (-1780), 6674, 9694, 176, 6013, (-2199), (-1345), 3938, 823, 864, 1787,
   (-2095), 330, 4888, 1634, (-1890), 13846]
def certLRow_19 : List Int :=
  [(-1927), 2866, (-1526), 2580, 1282, (-435), 844, (-2750), 135, 1544, 6812, 149, 3973,
   (-1455), 1073, 2546, (-163), (-58), 2996, 7799]
def certLRow_20 : List Int :=
  [20797, (-5620), 292, 3499, (-3114), 314, (-1227), 18, (-3590), 1040, 6492, 470, 1879,
   (-4194), 1588, 3157, (-2710), 887, 862, 564, 16038]
def certLRow_21 : List Int :=
  [6642, 9389, (-5385), 1501, (-1061), (-1447), 525, (-1097), (-1657), (-2044), 2212, 1935,
   919, 164, (-1966), 438, (-2425), (-1844), (-61), 3610, 5320, 12181]
def certLRow_22 : List Int :=
  [4789, (-2090), 2061, (-3208), (-260), 657, (-258), (-330), (-1442), (-341), 3101, 1179,
   2487, (-222), (-518), 2105, (-178), (-771), 470, 1145, 2318, 4597, 7429]
def certLRow_23 : List Int :=
  [(-2676), 2636, (-1905), 1356, 11449, (-1804), (-1264), (-3549), 151, (-556), (-2575), 1042,
   (-1036), 5988, 1750, (-4163), (-337), 1401, (-1195), 813, (-1735), (-676), 337, 12137]
def certLRow_24 : List Int :=
  [811, (-3146), 2183, (-1125), 1161, 5324, (-4147), (-1373), (-85), (-559), 235, (-1888),
   1471, 1959, 3680, (-68), 786, (-167), (-61), (-1109), 285, (-1597), 2381, 3401, 7948]
def certLRow_25 : List Int :=
  [7488, (-2368), 2261, (-1545), (-2035), 359, (-1428), 2171, (-3325), (-3175), 5803, (-468),
   2629, (-561), (-681), 4990, (-1432), (-1444), 2073, 2698, 4306, 1269, 2800, (-1435), 2732,
   12143]
def certLRow_26 : List Int :=
  [1127, 1526, 1406, 1259, (-570), 310, (-413), (-118), 1548, (-81), 7879, (-1211), (-1613),
   (-3026), 1343, (-143), 666, 3866, (-6853), (-2960), (-3512), 804, (-329), 1819, 1411,
   (-3532), 12271]
def certLRow_27 : List Int :=
  [2388, (-792), 2331, 1540, (-648), (-694), 1593, (-624), 1487, 951, 829, 2712, (-2936), (-4),
   (-2011), (-964), 515, 2615, (-1135), (-1900), (-248), (-83), 1927, 1483, 638, 859, 3837,
   8820]
def certLRow_28 : List Int :=
  [(-207), (-812), (-654), (-251), 2305, 719, 2253, (-765), 1760, 1438, (-2009), 1333, 871,
   4048, (-3965), (-831), (-1495), (-1815), 5599, (-1212), 239, 3394, 1241, (-4018), 1691, 492,
   574, 1420, 10272]
def certLRow_29 : List Int :=
  [3307, (-36), 464, 916, (-2047), 1310, (-1561), (-1989), (-1869), 2082, 5334, 1635, 2436,
   (-2305), 722, 2882, 1493, (-2119), 281, 4802, 3045, 370, 2393, (-93), 730, 2097, 211, 2369,
   (-1111), 7417]
def certLRow_30 : List Int :=
  [15669, 1339, 6765, 1066, (-3830), 244, (-1435), 3411, (-2808), 509, 4396, (-1286), (-1495),
   (-2404), 2276, 1426, 1976, 1697, (-19), (-1541), 10099, (-3305), 575, (-166), (-253), 1389,
   1847, (-262), (-1929), (-539), 9803]
def certLRow_31 : List Int :=
  [2709, 7234, 131, 3929, (-481), (-2235), 1643, (-43), 1051, (-939), (-106), 355, (-257),
   1002, (-999), (-1393), 499, 1601, 437, 1189, (-83), 2329, (-4730), 68, (-131), (-163),
   (-586), 584, 20, (-353), 3394, 7095]
def certLRow_32 : List Int :=
  [(-1232), 518, (-1976), 2730, 9092, 595, 5403, (-2936), (-26), 3359, (-1899), 828, (-1100),
   792, (-130), (-1281), (-1102), 480, 1603, 1603, (-776), 1748, 1281, 3411, (-1816), (-2110),
   (-491), 764, 3952, (-292), (-2328), 874, 8308]
def certLRow_33 : List Int :=
  [859, (-239), 16, 3233, (-1603), 1529, (-4415), (-1435), (-835), 961, 6447, 1460, 2598,
   (-2721), 2305, 1784, 259, 1027, (-3379), 828, 851, 710, 2299, 53, 2008, 700, 3638, (-928),
   (-697), 6088, (-1138), 963, 1244, 5419]
def certLRow_34 : List Int :=
  [4565, 1024, 2134, 1629, (-785), 181, (-1666), 1052, (-1261), (-425), 3127, 709, 526, (-798),
   1129, 1540, 1692, (-660), (-117), 167, 3524, 336, 2765, (-357), 587, 1679, 898, 138,
   (-1567), 1787, 1823, (-1759), 2098, 1613, 3502]
def certLRow_35 : List Int :=
  [(-8861), 10443, (-1503), 655, (-5531), (-2813), 2101, (-969), 49, (-2489), 4599, (-939),
   1861, (-245), (-207), (-45), (-1906), (-1781), (-760), 3839, (-1405), 4952, (-374), (-1617),
   (-347), (-516), 1637, (-617), 772, (-277), (-2143), 2297, (-936), (-2911), 2464, 12541]
def certLRow_36 : List Int :=
  [1617, (-3290), 3771, 3544, (-4003), 409, 411, 29, (-606), (-1119), 587, 1819, 1543, 726,
   378, 1430, (-522), (-2854), (-122), 1359, 3969, (-293), 2352, (-2893), (-821), (-1884),
   1010, 1267, 294, (-1017), (-2204), 2501, (-674), (-1465), 1463, 2839, 10818]
def certLRow_37 : List Int :=
  [(-1017), 966, (-1017), 7601, (-1422), 3735, (-2308), (-501), 2195, (-855), 423, 2938, 1148,
   (-987), 2059, 513, (-680), 2184, (-1114), (-1636), 4341, 876, 3450, (-1012), (-563),
   (-3883), 847, (-2689), 363, (-253), (-2626), 2846, 1558, 647, 2608, 3485, 7839, 8008]
def certLRow_38 : List Int :=
  [(-3874), (-2524), 3342, (-2153), (-7683), 6909, 1862, (-3562), (-1476), 1808, (-1042), 6,
   893, 2099, 2092, 1218, (-1074), 2136, (-1440), (-1594), 1262, (-2595), (-395), 1443, 708,
   (-1843), 2514, 224, (-1802), 1276, (-414), 602, 1981, (-574), (-2372), (-886), 1310,
   (-4899), 11210]
def certLRow_39 : List Int :=
  [(-2023), 1032, 2105, 73, 2645, (-2783), 4293, (-1640), (-1586), 1641, (-486), 741, 2043,
   3206, 1733, 392, 164, (-493), (-507), 305, (-2512), 1569, (-1558), 276, (-240), 1667, 989,
   (-212), (-371), (-234), (-2065), (-1083), 415, (-1216), (-1724), 869, (-833), (-2193), 531,
   9047]
def certLRow_40 : List Int :=
  [(-3755), 3636, (-1959), 965, (-7408), (-586), (-407), (-5456), 2416, (-6653), 2445, 1315,
   1016, (-310), 1584, 779, (-1018), 2506, 819, 1688, 723, (-249), 341, 726, (-800), 1497, 432,
   (-1561), 766, (-1587), (-831), 1033, (-1000), (-411), 3667, 4235, 1572, 2455, (-1236), 658,
   9803]
def certLRow_41 : List Int :=
  [5714, (-4954), 1556, 2230, (-225), 180, 1197, 1388, 2274, (-1627), (-6087), 5005, 1159,
   (-2212), 155, 604, 75, (-363), (-1896), (-405), 268, 2188, 3073, 2695, (-2270), (-1317),
   2218, 316, 3227, 578, (-3856), 2123, (-663), 1228, 1759, (-1676), 351, (-2677), 1121, 1460,
   (-799), 10513]
def certLRow_42 : List Int :=
  [(-500), 4169, 706, 2873, 526, (-1462), 578, 1489, 441, 1568, 1114, (-1375), 5466, 1594,
   (-2249), 276, (-344), (-1560), 290, (-443), (-2222), 855, (-1672), (-204), (-1232), 391,
   1434, 899, (-441), 56, (-1287), 114, (-537), (-862), (-528), 1657, 857, (-3637), 374, 3625,
   (-20), 144, 6767]
def certLRow_43 : List Int :=
  [(-238), 696, (-2651), 4011, 1707, 2614, 1463, 2031, (-2393), 4088, (-2665), 575, (-923),
   (-4006), 5522, 1515, (-1696), 4676, (-2598), (-5659), 1150, (-119), 2396, (-3515), 2606,
   (-3002), 269, (-1374), 1190, 1623, (-195), 2216, 2198, 666, 1776, 1081, 1520, 4897, (-824),
   1413, 3259, (-46), 829, 10102]
def certLRow_44 : List Int :=
  [(-2629), 3524, (-1816), 3227, (-262), 1509, 1225, (-2811), 358, 1237, 4725, (-1151), 2598,
   (-2172), 2758, 1196, (-3837), 5102, (-416), 2490, 1383, (-1342), 989, 752, (-2720), (-826),
   (-491), (-473), 1779, 2152, (-1039), 1486, 141, (-941), 1224, 3248, (-515), 2840, 2972,
   (-1729), 3896, (-58), 3367, (-209), 4836]
def certLRow_45 : List Int :=
  [(-2617), 10923, (-1693), (-2568), (-3122), (-4753), 1407, (-2387), 565, (-4885), 5096,
   (-92), 330, 820, (-1654), (-2910), 2822, (-4634), 3954, 6904, (-8622), 5025, (-2485),
   (-1461), 388, 1764, (-1093), 1890, 1885, (-2567), 608, (-10), (-2494), (-2310), 1955, 5847,
   (-5173), (-1914), 995, (-2478), 255, 707, (-4113), (-1087), (-505), 9390]
def certLRow_46 : List Int :=
  [5111, (-1289), 2603, (-2655), (-2529), (-134), 1635, (-585), (-581), 34, 873, 2664, (-1580),
   (-1340), (-217), 27, (-938), 1163, 2979, 554, 55, (-359), 1323, 1036, 742, 1741, (-310),
   2454, (-24), (-262), 2220, (-277), (-851), (-1041), (-340), (-2146), (-2863), (-4289), 692,
   (-155), (-382), 1701, (-1254), 1054, 13, 2289, 6675]
def certLRow_47 : List Int :=
  [(-1420), (-3729), 567, (-172), (-124), 3920, (-1810), (-601), (-543), 3837, (-2047), 477,
   (-1317), 398, 1110, (-2418), 3459, 1270, 195, (-1452), 1197, (-359), 1925, (-1988), 6055,
   (-4513), 1171, 521, 551, 3140, 319, (-1306), 1987, (-894), (-2461), (-30), 2534, 2127, 2581,
   496, (-359), (-1866), 1503, 510, (-2651), (-1631), (-263), 9391]
def certLRow_48 : List Int :=
  [1374, (-2327), 2000, 313, 681, 126, (-2071), (-36), 89, (-1701), 1284, 1792, (-1972), 2919,
   (-1455), 192, 2923, (-2869), (-252), 944, 152, (-654), 4173, 1929, (-2508), 2390, (-406),
   3739, 2638, 1827, (-551), (-1038), (-1302), 1429, 2201, (-582), 185, 4666, (-108), 474, 990,
   2978, 2390, 43, 474, 227, (-301), 976, 5000]
def certLRow_49 : List Int :=
  [(-1261), 3641, (-1908), 3732, (-3101), (-977), 141, 838, 467, (-3239), (-996), 1400, 1953,
   (-606), 974, 2542, (-627), (-747), 217, 3017, 547, 3321, (-988), (-2607), 38, (-455), 1074,
   (-3125), (-1011), 1377, (-2484), 4565, 1300, (-1839), 2780, 3506, 4231, 1184, (-1840),
   (-1134), 1742, 2346, (-388), (-435), 476, 3075, (-1865), (-520), (-1065), 5755]
def certLRow_50 : List Int :=
  [9884, (-6229), 3081, 7831, 8, 2214, (-1274), 3609, (-1824), 1165, (-1195), 3760, (-405),
   (-3071), 1639, 3106, 2041, 651, 613, 225, 7226, (-4199), (-318), (-646), (-1087), 284, 40,
   (-928), 212, (-11), 2168, 1941, (-785), 385, 2765, (-4938), 7746, (-1966), (-945), (-3190),
   114, 3464, (-1000), 2899, 3416, (-1364), 1412, 2886, (-2080), 131, 8796]
def certLRow_51 : List Int :=
  [1024, 2575, 1421, 1465, (-91), (-269), (-1266), 912, 1201, (-632), (-508), (-15), (-1379),
   (-229), 1317, (-2051), 387, 1062, (-1175), (-964), 233, (-1122), 66, 13, (-191), (-1990),
   974, (-2233), (-676), (-184), 317, 1088, 825, (-47), 1303, 2325, 1731, 2482, (-1385),
   (-1585), 964, (-906), 357, (-29), 1237, (-125), (-785), 1441, (-951), 668, (-689), 3080]
def certLRow_52 : List Int :=
  [(-128), (-395), (-1125), 2634, 8217, (-2656), 90, 1347, (-86), 3276, (-4175), 1780, 1110,
   385, (-134), (-3223), 1731, (-4694), 5165, (-3190), (-743), 2121, 2271, 673, 1565, (-1264),
   (-2534), (-1401), 1558, 969, (-2028), 181, 2148, 2056, (-1918), (-2720), (-2060), 3225,
   (-3314), 5057, (-4020), (-572), 997, (-4), (-430), 1049, (-384), 3094, (-5411), (-730),
   (-1761), 505, 4253]
def certLRow_53 : List Int :=
  [(-2776), 2779, 227, (-990), (-1919), 2233, 581, 922, (-1470), 703, 3397, (-2120), (-1047),
   1064, (-1497), 3050, (-1773), 2427, (-2828), 129, (-1191), (-489), (-1986), (-784), (-2837),
   1022, 595, 1063, (-717), 156, 785, 32, (-1044), (-1282), (-802), 2945, (-331), 420, 1999,
   (-494), 1798, (-1928), 3348, 1169, 2499, (-242), (-46), (-587), 5172, 361, (-1454), 2125,
   (-656), 3548]
def certLRow_54 : List Int :=
  [7126, (-5175), 407, 619, (-2647), (-96), (-819), 987, (-623), (-2862), (-1136), 995,
   (-1016), (-3278), (-696), 1516, (-542), 42, 194, 2663, 5042, (-742), (-1298), 716, (-1327),
   1606, 563, (-406), (-536), (-1579), 2616, (-24), (-1554), (-330), 2079, (-3372), 2691,
   (-5485), (-735), (-3789), (-1172), 2804, (-4665), (-404), 2886, (-2355), 2669, (-1062),
   (-801), (-850), 5502, 2057, (-1756), (-504), 2865]
def certLRow_55 : List Int :=
  [(-1892), 1374, (-1034), (-4578), (-2237), (-1796), (-473), (-1050), 21, (-1833), 1673,
   (-2775), (-238), 550, (-1647), (-1004), (-460), (-215), (-1493), 1823, (-2536), (-1),
   (-1011), (-109), (-230), 1009, (-132), 2023, (-818), (-853), 869, (-1580), (-971), (-388),
   (-1774), (-194), (-2842), (-2799), 368, (-1652), (-505), (-629), (-1823), (-1979), (-1283),
   633, (-811), (-2438), 1921, 20, (-1571), 2039, 383, 681, 2006, 4311]
def certLTreeT0 : BTree (List Int) :=
  (.node
    (.node
      (.node
        (.node (.leaf certLRow_0) (.leaf certLRow_32))
        (.node (.leaf certLRow_16) (.leaf certLRow_48)))
      (.node
        (.node (.leaf certLRow_8) (.leaf certLRow_40))
        (.node (.leaf certLRow_24) (.leaf []))))
    (.node
      (.node
        (.node (.leaf certLRow_4) (.leaf certLRow_36))
        (.node (.leaf certLRow_20) (.leaf certLRow_52)))
      (.node
        (.node (.leaf certLRow_12) (.leaf certLRow_44))
        (.node (.leaf certLRow_28) (.leaf [])))))
def certLTreeT1 : BTree (List Int) :=
  (.node
    (.node
      (.node
        (.node (.leaf certLRow_1) (.leaf certLRow_33))
        (.node (.leaf certLRow_17) (.leaf certLRow_49)))
      (.node
        (.node (.leaf certLRow_9) (.leaf certLRow_41))
        (.node (.leaf certLRow_25) (.leaf []))))
    (.node
      (.node
        (.node (.leaf certLRow_5) (.leaf certLRow_37))
        (.node (.leaf certLRow_21) (.leaf certLRow_53)))
      (.node
        (.node (.leaf certLRow_13) (.leaf certLRow_45))
        (.node (.leaf certLRow_29) (.leaf [])))))
def certLTreeT2 : BTree (List Int) :=
  (.node
    (.node
      (.node
        (.node (.leaf certLRow_2) (.leaf certLRow_34))
        (.node (.leaf certLRow_18) (.leaf certLRow_50)))
      (.node
        (.node (.leaf certLRow_10) (.leaf certLRow_42))
        (.node (.leaf certLRow_26) (.leaf []))))
    (.node
      (.node
        (.node (.leaf certLRow_6) (.leaf certLRow_38))
        (.node (.leaf certLRow_22) (.leaf certLRow_54)))
      (.node
        (.node (.leaf certLRow_14) (.leaf certLRow_46))
        (.node (.leaf certLRow_30) (.leaf [])))))
def certLTreeT3 : BTree (List Int) :=
  (.node
    (.node
      (.node
        (.node (.leaf certLRow_3) (.leaf certLRow_35))
        (.node (.leaf certLRow_19) (.leaf certLRow_51)))
      (.node
        (.node (.leaf certLRow_11) (.leaf certLRow_43))
        (.node (.leaf certLRow_27) (.leaf []))))
    (.node
      (.node
        (.node (.leaf certLRow_7) (.leaf certLRow_39))
        (.node (.leaf certLRow_23) (.leaf certLRow_55)))
      (.node
        (.node (.leaf certLRow_15) (.leaf certLRow_47))
        (.node (.leaf certLRow_31) (.leaf [])))))
def certLTree : BTree (List Int) :=
  .node (.node certLTreeT0 certLTreeT2) (.node certLTreeT1 certLTreeT3)

/-- Row `i` of lower-triangular integer Cholesky factor `certL`. -/
def certLList (i : Nat) : List Int := certLTree.get i

def certERow_0 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 1794076) (.leaf 7797)) (.node (.leaf 12210) (.leaf 1188)))
          (.node (.node (.leaf 2332) (.leaf (-7244))) (.node (.leaf (-5150)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-7992)) (.leaf 5382)) (.node (.leaf 11954) (.leaf 7958)))
          (.node (.node (.leaf 843) (.leaf 9669)) (.node (.leaf (-98)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 9030) (.leaf (-3631))) (.node (.leaf (-6343)) (.leaf (-7372))))
          (.node (.node (.leaf 8328) (.leaf 2374)) (.node (.leaf 7513) (.leaf 0))))
        (.node
          (.node (.node (.leaf 6382) (.leaf 9259)) (.node (.leaf (-5988)) (.leaf 10333)))
          (.node (.node (.leaf (-9024)) (.leaf 4297)) (.node (.leaf 238) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 8820) (.leaf (-9651))) (.node (.leaf 10249) (.leaf (-1628))))
          (.node (.node (.leaf (-2157)) (.leaf (-795))) (.node (.leaf (-8722)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-9032)) (.leaf 6980)) (.node (.leaf (-8775)) (.leaf (-4116))))
          (.node (.node (.leaf 4826) (.leaf 6533)) (.node (.leaf 5313) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-10045)) (.leaf (-12402))) (.node (.leaf 2558) (.leaf 1197)))
          (.node (.node (.leaf (-10698)) (.leaf 10905)) (.node (.leaf 3312) (.leaf 0))))
        (.node
          (.node (.node (.leaf 4928) (.leaf 4441)) (.node (.leaf (-6972)) (.leaf 2510)))
          (.node (.node (.leaf (-4612)) (.leaf (-162))) (.node (.leaf 4339) (.leaf 0)))))))
def certERow_1 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 8820) (.leaf 1849)) (.node (.leaf 8518) (.leaf 3294)))
          (.node (.node (.leaf 5748) (.leaf 4267)) (.node (.leaf (-11038)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1356) (.leaf 521)) (.node (.leaf 9569) (.leaf 6264)))
          (.node (.node (.leaf 8012) (.leaf 2951)) (.node (.leaf 8669) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 8853) (.leaf 5095)) (.node (.leaf (-12301)) (.leaf (-3967))))
          (.node (.node (.leaf (-1008)) (.leaf 11585)) (.node (.leaf 3645) (.leaf 0))))
        (.node
          (.node (.node (.leaf 9827) (.leaf 9531)) (.node (.leaf (-5199)) (.leaf 15550)))
          (.node (.node (.leaf (-13041)) (.leaf 1396)) (.node (.leaf (-6114)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 1801348) (.leaf (-4659))) (.node (.leaf 972) (.leaf 7891)))
          (.node (.node (.leaf (-3429)) (.leaf (-2586))) (.node (.leaf (-9561)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-1749)) (.leaf (-3639)))
            (.node (.leaf (-10081)) (.leaf (-7048))))
          (.node (.node (.leaf 11043) (.leaf 4302)) (.node (.leaf (-2932)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-7937)) (.leaf (-8906))) (.node (.leaf 3949) (.leaf (-6011))))
          (.node (.node (.leaf (-4245)) (.leaf 2542)) (.node (.leaf 219) (.leaf 0))))
        (.node
          (.node (.node (.leaf 3004) (.leaf (-4319))) (.node (.leaf (-12086)) (.leaf (-1139))))
          (.node (.node (.leaf (-6963)) (.leaf (-9876))) (.node (.leaf 11880) (.leaf 0)))))))
def certERow_2 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 9030) (.leaf 1282)) (.node (.leaf 10331) (.leaf 2956)))
          (.node (.node (.leaf 3801) (.leaf (-1228))) (.node (.leaf (-6171)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-2423)) (.leaf 5085)) (.node (.leaf 11150) (.leaf (-636))))
          (.node (.node (.leaf (-490)) (.leaf 2160)) (.node (.leaf (-2295)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 1800571) (.leaf 7226)) (.node (.leaf (-4389)) (.leaf (-1794))))
          (.node (.node (.leaf 3712) (.leaf (-758))) (.node (.leaf 7513) (.leaf 0))))
        (.node
          (.node (.node (.leaf 9903) (.leaf 4552)) (.node (.leaf (-1840)) (.leaf 8753)))
          (.node (.node (.leaf (-8746)) (.leaf 7721)) (.node (.leaf (-4294)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 8853) (.leaf (-7823))) (.node (.leaf 5844) (.leaf 1996)))
          (.node (.node (.leaf (-7927)) (.leaf (-2746))) (.node (.leaf (-780)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-4097)) (.leaf (-4770)))
            (.node (.leaf (-3595)) (.leaf (-3779))))
          (.node (.node (.leaf 2807) (.leaf (-4499))) (.node (.leaf (-4793)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-2254)) (.leaf (-4650))) (.node (.leaf 3061) (.leaf 2179)))
          (.node (.node (.leaf (-2038)) (.leaf (-169))) (.node (.leaf (-3599)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 5617) (.leaf 3462)) (.node (.leaf (-14092)) (.leaf (-6733))))
          (.node (.node (.leaf (-9024)) (.leaf 314)) (.node (.leaf 1341) (.leaf 0)))))))
def certERow_3 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-10045)) (.leaf 95)) (.node (.leaf (-4302)) (.leaf 2825)))
          (.node (.node (.leaf (-3685)) (.leaf 4669)) (.node (.leaf (-584)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 2247) (.leaf 322)) (.node (.leaf (-9749)) (.leaf 1533)))
          (.node (.node (.leaf (-1138)) (.leaf (-556))) (.node (.leaf 3355) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-2254)) (.leaf (-1545))) (.node (.leaf 1137) (.leaf (-5208))))
          (.node (.node (.leaf 1276) (.leaf (-1685))) (.node (.leaf 77) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1650) (.leaf 6259)) (.node (.leaf (-2390)) (.leaf (-768))))
          (.node (.node (.leaf (-5316)) (.leaf 859)) (.node (.leaf (-8824)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-7937)) (.leaf (-1111))) (.node (.leaf (-958)) (.leaf 274)))
          (.node (.node (.leaf (-3304)) (.leaf (-3827))) (.node (.leaf (-1740)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-1104)) (.leaf (-5078)))
            (.node (.leaf (-8673)) (.leaf (-2146))))
          (.node (.node (.leaf 2979) (.leaf (-2258))) (.node (.leaf (-3541)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 1781654) (.leaf 2890)) (.node (.leaf 1513) (.leaf (-2081))))
          (.node (.node (.leaf (-1761)) (.leaf (-2623))) (.node (.leaf (-2456)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-10119)) (.leaf 3551)) (.node (.leaf (-2461)) (.leaf (-1694))))
          (.node (.node (.leaf (-2473)) (.leaf 316)) (.node (.leaf (-293)) (.leaf 0)))))))
def certERow_4 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-7992)) (.leaf 3954)) (.node (.leaf (-6806)) (.leaf 1942)))
          (.node (.node (.leaf (-4205)) (.leaf (-2098))) (.node (.leaf (-2365)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 1814076) (.leaf (-6191)))
            (.node (.leaf (-3081)) (.leaf (-3603))))
          (.node (.node (.leaf (-6652)) (.leaf (-9385))) (.node (.leaf 7906) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-2423)) (.leaf (-3093))) (.node (.leaf 98) (.leaf (-11542))))
          (.node (.node (.leaf 5551) (.leaf 8552)) (.node (.leaf 6951) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-3231)) (.leaf 9653)) (.node (.leaf 4746) (.leaf 1758)))
          (.node (.node (.leaf 4360) (.leaf (-12292))) (.node (.leaf (-7572)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 1356) (.leaf 9993)) (.node (.leaf (-7239)) (.leaf 6720)))
          (.node (.node (.leaf 9522) (.leaf 5932)) (.node (.leaf (-11749)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-1529)) (.leaf (-9241))) (.node (.leaf 3749) (.leaf (-223))))
          (.node (.node (.leaf (-1455)) (.leaf (-9371))) (.node (.leaf 2224) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 2247) (.leaf 8073)) (.node (.leaf (-4310)) (.leaf 800)))
          (.node (.node (.leaf (-5610)) (.leaf (-7603))) (.node (.leaf 10415) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-13161)) (.leaf 2844)) (.node (.leaf 13104) (.leaf (-3913))))
          (.node (.node (.leaf 16591) (.leaf (-5697))) (.node (.leaf (-1629)) (.leaf 0)))))))
def certERow_5 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-9032)) (.leaf (-321)))
            (.node (.leaf (-11661)) (.leaf (-2753))))
          (.node (.node (.leaf (-6416)) (.leaf (-573))) (.node (.leaf (-9853)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-1529)) (.leaf (-455))) (.node (.leaf (-2948)) (.leaf 1922)))
          (.node (.node (.leaf (-7419)) (.leaf (-1339))) (.node (.leaf (-7187)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-4097)) (.leaf (-2936))) (.node (.leaf 592) (.leaf (-10940))))
          (.node (.node (.leaf 8231) (.leaf (-4652))) (.node (.leaf 4579) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-9683)) (.leaf 3360)) (.node (.leaf (-1276)) (.leaf (-6547))))
          (.node (.node (.leaf 8913) (.leaf (-10168))) (.node (.leaf 1389) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-1749)) (.leaf (-5601))) (.node (.leaf (-1635)) (.leaf 6928)))
          (.node (.node (.leaf 2454) (.leaf (-2579))) (.node (.leaf (-12075)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1768339) (.leaf (-381))) (.node (.leaf (-2723)) (.leaf (-4037))))
          (.node (.node (.leaf 3843) (.leaf 4371)) (.node (.leaf 6436) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-1104)) (.leaf 12326)) (.node (.leaf (-1380)) (.leaf 7439)))
          (.node (.node (.leaf (-7995)) (.leaf (-5759))) (.node (.leaf 4292) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-7222)) (.leaf 486)) (.node (.leaf (-3733)) (.leaf 3468)))
          (.node (.node (.leaf 11535) (.leaf 5146)) (.node (.leaf 2083) (.leaf 0)))))))
def certERow_6 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 6382) (.leaf (-4073))) (.node (.leaf 4996) (.leaf 896)))
          (.node (.node (.leaf (-3506)) (.leaf 3015)) (.node (.leaf (-5272)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-3231)) (.leaf (-3533))) (.node (.leaf 11749) (.leaf (-6166))))
          (.node (.node (.leaf (-9072)) (.leaf (-1653))) (.node (.leaf (-172)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 9903) (.leaf (-1129))) (.node (.leaf (-3439)) (.leaf 1765)))
          (.node (.node (.leaf (-6773)) (.leaf 7063)) (.node (.leaf (-384)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1788499) (.leaf 3820)) (.node (.leaf 9172) (.leaf 1572)))
          (.node (.node (.leaf 1359) (.leaf 3605)) (.node (.leaf 6536) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 9827) (.leaf 4276)) (.node (.leaf 3757) (.leaf 402)))
          (.node (.node (.leaf (-8018)) (.leaf 3160)) (.node (.leaf 2530) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-9683)) (.leaf (-5961))) (.node (.leaf 5510) (.leaf (-6972))))
          (.node (.node (.leaf 4371) (.leaf 4944)) (.node (.leaf (-968)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 1650) (.leaf 9645)) (.node (.leaf (-6411)) (.leaf (-2287))))
          (.node (.node (.leaf (-5293)) (.leaf (-6617))) (.node (.leaf 11114) (.leaf 0))))
        (.node
          (.node (.node (.leaf 249) (.leaf 3552)) (.node (.leaf (-6089)) (.leaf (-2716))))
          (.node (.node (.leaf (-1493)) (.leaf (-2945))) (.node (.leaf 7194) (.leaf 0)))))))
def certERow_7 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 4928) (.leaf 6616)) (.node (.leaf 2975) (.leaf (-3443))))
          (.node (.node (.leaf (-3486)) (.leaf (-6686))) (.node (.leaf (-7867)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-13161)) (.leaf (-877))) (.node (.leaf 7409) (.leaf (-3161))))
          (.node (.node (.leaf (-1822)) (.leaf 6175)) (.node (.leaf (-2625)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 5617) (.leaf 4492)) (.node (.leaf (-868)) (.leaf (-7073))))
          (.node (.node (.leaf 9066) (.leaf (-11659))) (.node (.leaf 2737) (.leaf 0))))
        (.node
          (.node (.node (.leaf 249) (.leaf 7720)) (.node (.leaf (-8531)) (.leaf 8902)))
          (.node (.node (.leaf (-13718)) (.leaf 3742)) (.node (.leaf (-5703)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 3004) (.leaf (-12612))) (.node (.leaf 11643) (.leaf (-1748))))
          (.node (.node (.leaf (-12199)) (.leaf (-5174))) (.node (.leaf (-2633)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-7222)) (.leaf 6325)) (.node (.leaf (-2718)) (.leaf (-1178))))
          (.node (.node (.leaf 5286) (.leaf 1240)) (.node (.leaf 1404) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-10119)) (.leaf (-5954))) (.node (.leaf (-2926)) (.leaf 4507)))
          (.node (.node (.leaf (-14592)) (.leaf 10859)) (.node (.leaf 5240) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1778519) (.leaf 9377)) (.node (.leaf (-5283)) (.leaf 8466)))
          (.node (.node (.leaf (-3184)) (.leaf 11060)) (.node (.leaf (-4021)) (.leaf 0)))))))
def certERow_8 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 2332) (.leaf (-3058))) (.node (.leaf 7205) (.leaf (-1182))))
          (.node (.node (.leaf 1777467) (.leaf 6037)) (.node (.leaf (-6754)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-4205)) (.leaf (-125))) (.node (.leaf 1370) (.leaf 5860)))
          (.node (.node (.leaf (-195)) (.leaf 258)) (.node (.leaf 1324) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 3801) (.leaf 3292)) (.node (.leaf (-10705)) (.leaf (-332))))
          (.node (.node (.leaf 140) (.leaf 9265)) (.node (.leaf 394) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-3506)) (.leaf 1766)) (.node (.leaf (-3824)) (.leaf 3469)))
          (.node (.node (.leaf (-12800)) (.leaf (-1301))) (.node (.leaf 4995) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 5748) (.leaf 6265)) (.node (.leaf 4817) (.leaf 2482)))
          (.node (.node (.leaf (-11449)) (.leaf (-3007))) (.node (.leaf (-83)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-6416)) (.leaf (-5648)))
            (.node (.leaf (-294)) (.leaf (-10114))))
          (.node (.node (.leaf 9370) (.leaf 7738)) (.node (.leaf (-6726)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-3685)) (.leaf 3541)) (.node (.leaf 1382) (.leaf (-9329))))
          (.node (.node (.leaf (-1337)) (.leaf (-7691))) (.node (.leaf 4258) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-3486)) (.leaf (-1493)))
            (.node (.leaf (-12963)) (.leaf (-2365))))
          (.node (.node (.leaf 246) (.leaf (-5439))) (.node (.leaf 12045) (.leaf 0)))))))
def certERow_9 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-2157)) (.leaf (-448))) (.node (.leaf (-1917)) (.leaf 681)))
          (.node (.node (.leaf (-11449)) (.leaf 1380)) (.node (.leaf 4620) (.leaf 0))))
        (.node
          (.node (.node (.leaf 9522) (.leaf (-6990))) (.node (.leaf 4464) (.leaf (-839))))
          (.node (.node (.leaf (-10549)) (.leaf (-5719))) (.node (.leaf 4312) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-7927)) (.leaf (-994)))
            (.node (.leaf (-10803)) (.leaf (-8723))))
          (.node (.node (.leaf 3668) (.leaf 930)) (.node (.leaf 845) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-8018)) (.leaf 6278)) (.node (.leaf 9548) (.leaf 2724)))
          (.node (.node (.leaf 100) (.leaf (-6754))) (.node (.leaf (-8828)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-3429)) (.leaf 13707)) (.node (.leaf (-12501)) (.leaf 2520)))
          (.node (.node (.leaf 1780252) (.leaf (-1304))) (.node (.leaf 1457) (.leaf 0))))
        (.node
          (.node (.node (.leaf 2454) (.leaf (-9407))) (.node (.leaf (-45)) (.leaf (-9041))))
          (.node (.node (.leaf (-5169)) (.leaf (-1409))) (.node (.leaf (-3993)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-3304)) (.leaf 112)) (.node (.leaf (-1921)) (.leaf (-3352))))
          (.node (.node (.leaf (-3690)) (.leaf (-6769))) (.node (.leaf 3903) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-12199)) (.leaf (-6172))) (.node (.leaf 3007) (.leaf (-4076))))
          (.node (.node (.leaf 8082) (.leaf (-3999))) (.node (.leaf (-1227)) (.leaf 0)))))))
def certERow_10 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 8328) (.leaf (-6582))) (.node (.leaf 6377) (.leaf 6933)))
          (.node (.node (.leaf 140) (.leaf (-6429))) (.node (.leaf 8587) (.leaf 0))))
        (.node
          (.node (.node (.leaf 5551) (.leaf (-8484))) (.node (.leaf 2127) (.leaf 4531)))
          (.node (.node (.leaf (-442)) (.leaf (-11278))) (.node (.leaf 5353) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 3712) (.leaf 5180)) (.node (.leaf (-14458)) (.leaf 9498)))
          (.node (.node (.leaf 1784199) (.leaf (-4883))) (.node (.leaf 8993) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-6773)) (.leaf 9789)) (.node (.leaf 12765) (.leaf 2330)))
          (.node (.node (.leaf 1195) (.leaf (-4185))) (.node (.leaf 10904) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-1008)) (.leaf 12790)) (.node (.leaf (-3505)) (.leaf (-5106))))
          (.node (.node (.leaf 3668) (.leaf 7970)) (.node (.leaf 16159) (.leaf 0))))
        (.node
          (.node (.node (.leaf 8231) (.leaf (-9913))) (.node (.leaf 3388) (.leaf (-8061))))
          (.node (.node (.leaf 5214) (.leaf (-2452))) (.node (.leaf 9846) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 1276) (.leaf (-4792))) (.node (.leaf (-265)) (.leaf (-4314))))
          (.node (.node (.leaf 11322) (.leaf (-11763))) (.node (.leaf (-1535)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 9066) (.leaf (-5966))) (.node (.leaf (-9572)) (.leaf 697)))
          (.node (.node (.leaf 2682) (.leaf (-4903))) (.node (.leaf (-6965)) (.leaf 0)))))))
def certERow_11 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-10698)) (.leaf 1277)) (.node (.leaf (-2163)) (.leaf 3034)))
          (.node (.node (.leaf (-1337)) (.leaf 4404)) (.node (.leaf (-2986)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-5610)) (.leaf (-506))) (.node (.leaf (-19016)) (.leaf 3414)))
          (.node (.node (.leaf (-325)) (.leaf 4986)) (.node (.leaf (-6118)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-2038)) (.leaf (-7792)))
            (.node (.leaf (-1361)) (.leaf (-6578))))
          (.node (.node (.leaf 11322) (.leaf (-9146))) (.node (.leaf 10194) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-5293)) (.leaf 10531)) (.node (.leaf 783) (.leaf (-2660))))
          (.node (.node (.leaf (-930)) (.leaf 2383)) (.node (.leaf (-1294)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-4245)) (.leaf 2198)) (.node (.leaf 3608) (.leaf (-761))))
          (.node (.node (.leaf (-3690)) (.leaf (-7394))) (.node (.leaf 4393) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-7995)) (.leaf 339)) (.node (.leaf (-2404)) (.leaf (-2993))))
          (.node (.node (.leaf 510) (.leaf 12418)) (.node (.leaf 11063) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-1761)) (.leaf 7959)) (.node (.leaf 6023) (.leaf 6585)))
          (.node (.node (.leaf 1775803) (.leaf (-11143))) (.node (.leaf (-6387)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-14592)) (.leaf (-1744))) (.node (.leaf 4291) (.leaf 10927)))
          (.node (.node (.leaf (-190)) (.leaf (-6718))) (.node (.leaf (-8398)) (.leaf 0)))))))
def certERow_12 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 843) (.leaf (-9790))) (.node (.leaf 1658) (.leaf 775)))
          (.node (.node (.leaf (-195)) (.leaf 8493)) (.node (.leaf 457) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-6652)) (.leaf 3965)) (.node (.leaf (-4339)) (.leaf 6003)))
          (.node (.node (.leaf 1797824) (.leaf 1170)) (.node (.leaf (-264)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-490)) (.leaf 3999)) (.node (.leaf (-8113)) (.leaf 4219)))
          (.node (.node (.leaf (-442)) (.leaf (-5204))) (.node (.leaf (-1513)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-9072)) (.leaf 7063)) (.node (.leaf (-1456)) (.leaf 5002)))
          (.node (.node (.leaf (-4841)) (.leaf 4425)) (.node (.leaf 8529) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 8012) (.leaf 6757)) (.node (.leaf 7345) (.leaf 7412)))
          (.node (.node (.leaf (-10549)) (.leaf (-3130))) (.node (.leaf 7512) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-7419)) (.leaf (-1888))) (.node (.leaf 5272) (.leaf (-3430))))
          (.node (.node (.leaf 3858) (.leaf 12820)) (.node (.leaf 6746) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-1138)) (.leaf 4568)) (.node (.leaf 900) (.leaf (-581))))
          (.node (.node (.leaf (-325)) (.leaf (-8461))) (.node (.leaf (-4757)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-1822)) (.leaf (-7381))) (.node (.leaf (-5599)) (.leaf 4904)))
          (.node (.node (.leaf (-4390)) (.leaf (-11639))) (.node (.leaf 4025) (.leaf 0)))))))
def certERow_13 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 4826) (.leaf 682)) (.node (.leaf 6831) (.leaf (-3244))))
          (.node (.node (.leaf 9370) (.leaf 9710)) (.node (.leaf (-9088)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-1455)) (.leaf 3211)) (.node (.leaf (-2110)) (.leaf (-2786))))
          (.node (.node (.leaf 3858) (.leaf 10606)) (.node (.leaf (-14851)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 2807) (.leaf 7862)) (.node (.leaf (-2696)) (.leaf 494)))
          (.node (.node (.leaf 5214) (.leaf 777)) (.node (.leaf (-276)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 4371) (.leaf (-10708))) (.node (.leaf 1367) (.leaf (-2925))))
          (.node (.node (.leaf (-85)) (.leaf 7305)) (.node (.leaf 634) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 11043) (.leaf (-7199))) (.node (.leaf 14169) (.leaf 2705)))
          (.node (.node (.leaf (-5169)) (.leaf (-3618))) (.node (.leaf 7460) (.leaf 0))))
        (.node
          (.node (.node (.leaf 3843) (.leaf 10191)) (.node (.leaf 12528) (.leaf (-3824))))
          (.node (.node (.leaf 1775309) (.leaf (-3340))) (.node (.leaf (-7093)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 2979) (.leaf 2078)) (.node (.leaf 7478) (.leaf 7532)))
          (.node (.node (.leaf 510) (.leaf 6146)) (.node (.leaf 2814) (.leaf 0))))
        (.node
          (.node (.node (.leaf 5286) (.leaf 4020)) (.node (.leaf (-7443)) (.leaf (-1638))))
          (.node (.node (.leaf (-9004)) (.leaf (-643))) (.node (.leaf (-4945)) (.leaf 0)))))))
def certERow_14 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-9024)) (.leaf (-56))) (.node (.leaf (-9003)) (.leaf 2226)))
          (.node (.node (.leaf (-12800)) (.leaf (-6216))) (.node (.leaf 2414) (.leaf 0))))
        (.node
          (.node (.node (.leaf 4360) (.leaf 1670)) (.node (.leaf (-11496)) (.leaf 5008)))
          (.node (.node (.leaf (-4841)) (.leaf (-1094))) (.node (.leaf (-192)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-8746)) (.leaf 2900)) (.node (.leaf (-4428)) (.leaf (-10654))))
          (.node (.node (.leaf 1195) (.leaf (-92))) (.node (.leaf (-10503)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1359) (.leaf 932)) (.node (.leaf 6603) (.leaf (-10759))))
          (.node (.node (.leaf 1786090) (.leaf 6325)) (.node (.leaf (-11258)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-13041)) (.leaf (-7683))) (.node (.leaf 392) (.leaf (-2255))))
          (.node (.node (.leaf 100) (.leaf (-8633))) (.node (.leaf 2783) (.leaf 0))))
        (.node
          (.node (.node (.leaf 8913) (.leaf (-5631))) (.node (.leaf 2075) (.leaf 2404)))
          (.node (.node (.leaf (-85)) (.leaf (-10676))) (.node (.leaf (-9550)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-5316)) (.leaf (-958))) (.node (.leaf 2134) (.leaf 181)))
          (.node (.node (.leaf (-930)) (.leaf (-3032))) (.node (.leaf 638) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-13718)) (.leaf 9764)) (.node (.leaf (-1820)) (.leaf 547)))
          (.node (.node (.leaf (-2254)) (.leaf 6406)) (.node (.leaf (-13805)) (.leaf 0)))))))
def certERow_15 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-4612)) (.leaf (-3588))) (.node (.leaf (-3974)) (.leaf 3925)))
          (.node (.node (.leaf 246) (.leaf (-11569))) (.node (.leaf 9129) (.leaf 0))))
        (.node
          (.node (.node (.leaf 16591) (.leaf (-4999))) (.node (.leaf (-10974)) (.leaf 18179)))
          (.node (.node (.leaf (-4390)) (.leaf 3733)) (.node (.leaf 7072) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-9024)) (.leaf 3344)) (.node (.leaf (-10122)) (.leaf 7174)))
          (.node (.node (.leaf 2682) (.leaf (-10275))) (.node (.leaf (-736)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-1493)) (.leaf 2230)) (.node (.leaf 555) (.leaf (-8437))))
          (.node (.node (.leaf (-2254)) (.leaf (-4184))) (.node (.leaf (-2410)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-6963)) (.leaf 12675)) (.node (.leaf (-9960)) (.leaf (-7617))))
          (.node (.node (.leaf 8082) (.leaf 3332)) (.node (.leaf 8336) (.leaf 0))))
        (.node
          (.node (.node (.leaf 11535) (.leaf 419)) (.node (.leaf (-6898)) (.leaf (-7527))))
          (.node (.node (.leaf (-9004)) (.leaf (-4326))) (.node (.leaf 1263) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-2473)) (.leaf (-3999))) (.node (.leaf (-5444)) (.leaf 2227)))
          (.node (.node (.leaf (-190)) (.leaf (-6117))) (.node (.leaf 1043) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-3184)) (.leaf (-3657))) (.node (.leaf 1207) (.leaf 1295)))
          (.node (.node (.leaf 1787965) (.leaf (-10048))) (.node (.leaf (-8281)) (.leaf 0)))))))
def certERow_16 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 12210) (.leaf 5809)) (.node (.leaf 1805209) (.leaf 1721)))
          (.node (.node (.leaf 7205) (.leaf (-887))) (.node (.leaf (-10838)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-6806)) (.leaf 9369)) (.node (.leaf 7658) (.leaf 2697)))
          (.node (.node (.leaf 1658) (.leaf 6941)) (.node (.leaf 2090) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 10331) (.leaf 8146)) (.node (.leaf 3379) (.leaf 975)))
          (.node (.node (.leaf 6377) (.leaf 6458)) (.node (.leaf 9046) (.leaf 0))))
        (.node
          (.node (.node (.leaf 4996) (.leaf (-6113))) (.node (.leaf (-1728)) (.leaf 1313)))
          (.node (.node (.leaf (-9003)) (.leaf 11300)) (.node (.leaf (-2454)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 8518) (.leaf (-3991))) (.node (.leaf 8335) (.leaf 3331)))
          (.node (.node (.leaf (-1917)) (.leaf (-1291))) (.node (.leaf (-7122)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-11661)) (.leaf 5209)) (.node (.leaf (-40)) (.leaf (-2265))))
          (.node (.node (.leaf 6831) (.leaf (-4614))) (.node (.leaf 1184) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-4302)) (.leaf (-14507))) (.node (.leaf 6230) (.leaf (-2165))))
          (.node (.node (.leaf (-2163)) (.leaf 5477)) (.node (.leaf 8914) (.leaf 0))))
        (.node
          (.node (.node (.leaf 2975) (.leaf 2922)) (.node (.leaf (-2803)) (.leaf (-52))))
          (.node (.node (.leaf (-3974)) (.leaf 4621)) (.node (.leaf (-1837)) (.leaf 0)))))))
def certERow_17 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 10249) (.leaf (-9726))) (.node (.leaf 8335) (.leaf 4613)))
          (.node (.node (.leaf 4817) (.leaf 8947)) (.node (.leaf 497) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-7239)) (.leaf 5357)) (.node (.leaf 9226) (.leaf (-1316))))
          (.node (.node (.leaf 7345) (.leaf 260)) (.node (.leaf (-1258)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 5844) (.leaf 9842)) (.node (.leaf (-13000)) (.leaf 9630)))
          (.node (.node (.leaf (-3505)) (.leaf 1461)) (.node (.leaf 1516) (.leaf 0))))
        (.node
          (.node (.node (.leaf 3757) (.leaf 5189)) (.node (.leaf (-2070)) (.leaf 8388)))
          (.node (.node (.leaf 392) (.leaf 10097)) (.node (.leaf 8526) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 972) (.leaf 1456)) (.node (.leaf 1797710) (.leaf 9784)))
          (.node (.node (.leaf (-12501)) (.leaf 4069)) (.node (.leaf 5170) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-1635)) (.leaf (-3559)))
            (.node (.leaf (-3362)) (.leaf (-6455))))
          (.node (.node (.leaf 14169) (.leaf (-8230))) (.node (.leaf (-666)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-958)) (.leaf (-3121))) (.node (.leaf 4463) (.leaf (-6266))))
          (.node (.node (.leaf 3608) (.leaf (-5347))) (.node (.leaf 2741) (.leaf 0))))
        (.node
          (.node (.node (.leaf 11643) (.leaf 2355)) (.node (.leaf (-9698)) (.leaf (-1197))))
          (.node (.node (.leaf (-9960)) (.leaf (-2850))) (.node (.leaf 9987) (.leaf 0)))))))
def certERow_18 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-6343)) (.leaf (-3336))) (.node (.leaf 3379) (.leaf 4690)))
          (.node (.node (.leaf (-10705)) (.leaf (-78))) (.node (.leaf 6247) (.leaf 0))))
        (.node
          (.node (.node (.leaf 98) (.leaf (-3666))) (.node (.leaf 2391) (.leaf (-3868))))
          (.node (.node (.leaf (-8113)) (.leaf (-10047))) (.node (.leaf 533) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-4389)) (.leaf (-3942))) (.node (.leaf 1767828) (.leaf 4167)))
          (.node (.node (.leaf (-14458)) (.leaf (-1706))) (.node (.leaf (-7265)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-3439)) (.leaf 13087)) (.node (.leaf 9168) (.leaf 9872)))
          (.node (.node (.leaf (-4428)) (.leaf (-1929))) (.node (.leaf 3234) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-12301)) (.leaf 9849)) (.node (.leaf (-13000)) (.leaf 8375)))
          (.node (.node (.leaf (-10803)) (.leaf 16163)) (.node (.leaf 2467) (.leaf 0))))
        (.node
          (.node (.node (.leaf 592) (.leaf (-5669))) (.node (.leaf (-13405)) (.leaf (-11833))))
          (.node (.node (.leaf (-2696)) (.leaf (-7612))) (.node (.leaf (-8527)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 1137) (.leaf 5547)) (.node (.leaf (-11879)) (.leaf (-5419))))
          (.node (.node (.leaf (-1361)) (.leaf (-7272))) (.node (.leaf 3858) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-868)) (.leaf (-295))) (.node (.leaf (-6401)) (.leaf (-9207))))
          (.node (.node (.leaf (-10122)) (.leaf (-2449))) (.node (.leaf (-6408)) (.leaf 0)))))))
def certERow_19 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 2558) (.leaf (-6438))) (.node (.leaf 6230) (.leaf 2889)))
          (.node (.node (.leaf 1382) (.leaf 4812)) (.node (.leaf 2190) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-4310)) (.leaf (-5545))) (.node (.leaf (-4458)) (.leaf 1263)))
          (.node (.node (.leaf 900) (.leaf 2794)) (.node (.leaf 2019) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 3061) (.leaf 2515)) (.node (.leaf (-11879)) (.leaf (-1254))))
          (.node (.node (.leaf (-265)) (.leaf (-3216))) (.node (.leaf 1060) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-6411)) (.leaf 8804)) (.node (.leaf (-406)) (.leaf (-1901))))
          (.node (.node (.leaf 2134) (.leaf 2372)) (.node (.leaf 4077) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 3949) (.leaf 8614)) (.node (.leaf 4463) (.leaf (-2137))))
          (.node (.node (.leaf (-1921)) (.leaf (-2775))) (.node (.leaf 1035) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-1380)) (.leaf 230)) (.node (.leaf 1421) (.leaf (-4188))))
          (.node (.node (.leaf 7478) (.leaf 6580)) (.node (.leaf 4773) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 1513) (.leaf 5123)) (.node (.leaf 1786799) (.leaf (-2125))))
          (.node (.node (.leaf 6023) (.leaf (-13172))) (.node (.leaf (-914)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-2926)) (.leaf (-3378)))
            (.node (.leaf (-4551)) (.leaf (-4125))))
          (.node (.node (.leaf (-5444)) (.leaf (-3519))) (.node (.leaf 875) (.leaf 0)))))))
def certERow_20 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 11954) (.leaf 6979)) (.node (.leaf 7658) (.leaf 472)))
          (.node (.node (.leaf 1370) (.leaf (-26424))) (.node (.leaf (-1313)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-3081)) (.leaf 4743)) (.node (.leaf 1781534) (.leaf 16224)))
          (.node (.node (.leaf (-4339)) (.leaf 13405)) (.node (.leaf 15) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 11150) (.leaf (-608))) (.node (.leaf 2391) (.leaf (-10347))))
          (.node (.node (.leaf 2127) (.leaf (-9012))) (.node (.leaf 6776) (.leaf 0))))
        (.node
          (.node (.node (.leaf 11749) (.leaf 14756)) (.node (.leaf (-1563)) (.leaf 6124)))
          (.node (.node (.leaf (-11496)) (.leaf 9871)) (.node (.leaf (-5217)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 9569) (.leaf (-21921))) (.node (.leaf 9226) (.leaf (-7357))))
          (.node (.node (.leaf 4464) (.leaf 5288)) (.node (.leaf (-12481)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-2948)) (.leaf 5577)) (.node (.leaf (-8376)) (.leaf (-2236))))
          (.node (.node (.leaf (-2110)) (.leaf 13958)) (.node (.leaf 10785) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-9749)) (.leaf (-16377))) (.node (.leaf (-4458)) (.leaf 388)))
          (.node (.node (.leaf (-19016)) (.leaf 18064)) (.node (.leaf 5178) (.leaf 0))))
        (.node
          (.node (.node (.leaf 7409) (.leaf 5497)) (.node (.leaf (-3661)) (.leaf 4412)))
          (.node (.node (.leaf (-10974)) (.leaf (-333))) (.node (.leaf (-2462)) (.leaf 0)))))))
def certERow_21 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-8775)) (.leaf (-1717))) (.node (.leaf (-40)) (.leaf 2090)))
          (.node (.node (.leaf (-294)) (.leaf (-1796))) (.node (.leaf (-355)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 3749) (.leaf (-1726))) (.node (.leaf (-8376)) (.leaf (-3628))))
          (.node (.node (.leaf 5272) (.leaf 5506)) (.node (.leaf (-3128)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-3595)) (.leaf (-2392)))
            (.node (.leaf (-13405)) (.leaf (-5811))))
          (.node (.node (.leaf 3388) (.leaf 4612)) (.node (.leaf 3631) (.leaf 0))))
        (.node
          (.node (.node (.leaf 5510) (.leaf 16613)) (.node (.leaf (-7158)) (.leaf 4046)))
          (.node (.node (.leaf 2075) (.leaf (-3585))) (.node (.leaf (-7288)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-10081)) (.leaf 3197)) (.node (.leaf (-3362)) (.leaf (-3357))))
          (.node (.node (.leaf (-45)) (.leaf (-715))) (.node (.leaf (-6376)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-2723)) (.leaf 1546)) (.node (.leaf 1761603) (.leaf (-910))))
          (.node (.node (.leaf 12528) (.leaf 7554)) (.node (.leaf 5947) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-8673)) (.leaf (-2753))) (.node (.leaf 1421) (.leaf 160)))
          (.node (.node (.leaf (-2404)) (.leaf (-487))) (.node (.leaf 2263) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-2718)) (.leaf (-3513))) (.node (.leaf (-2136)) (.leaf 2122)))
          (.node (.node (.leaf (-6898)) (.leaf (-5024))) (.node (.leaf 575) (.leaf 0)))))))
def certERow_22 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-5988)) (.leaf 9455)) (.node (.leaf (-1728)) (.leaf (-1603))))
          (.node (.node (.leaf (-3824)) (.leaf (-14138))) (.node (.leaf 3719) (.leaf 0))))
        (.node
          (.node (.node (.leaf 4746) (.leaf 5064)) (.node (.leaf (-1563)) (.leaf 5421)))
          (.node (.node (.leaf (-1456)) (.leaf 3052)) (.node (.leaf (-2764)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-1840)) (.leaf 2327)) (.node (.leaf 9168) (.leaf (-3308))))
          (.node (.node (.leaf 12765) (.leaf (-4911))) (.node (.leaf 2124) (.leaf 0))))
        (.node
          (.node (.node (.leaf 9172) (.leaf 7866)) (.node (.leaf 1786554) (.leaf (-6408))))
          (.node (.node (.leaf 6603) (.leaf (-899))) (.node (.leaf (-2800)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-5199)) (.leaf (-8329)))
            (.node (.leaf (-2070)) (.leaf (-8104))))
          (.node (.node (.leaf 9548) (.leaf (-7569))) (.node (.leaf (-1529)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-1276)) (.leaf 1953)) (.node (.leaf (-7158)) (.leaf 2317)))
          (.node (.node (.leaf 1367) (.leaf 687)) (.node (.leaf 5187) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-2390)) (.leaf (-7956))) (.node (.leaf (-406)) (.leaf 4329)))
          (.node (.node (.leaf 783) (.leaf 5343)) (.node (.leaf 4814) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-8531)) (.leaf 647)) (.node (.leaf 883) (.leaf (-980))))
          (.node (.node (.leaf 555) (.leaf 3967)) (.node (.leaf (-5096)) (.leaf 0)))))))
def certERow_23 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-6972)) (.leaf (-1194))) (.node (.leaf (-2803)) (.leaf 1744)))
          (.node (.node (.leaf (-12963)) (.leaf 5755)) (.node (.leaf (-12589)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 13104) (.leaf (-3881))) (.node (.leaf (-3661)) (.leaf (-3950))))
          (.node (.node (.leaf (-5599)) (.leaf (-10532))) (.node (.leaf (-1715)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-14092)) (.leaf (-2746)))
            (.node (.leaf (-6401)) (.leaf (-1887))))
          (.node (.node (.leaf (-9572)) (.leaf 7201)) (.node (.leaf 1146) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-6089)) (.leaf (-3799))) (.node (.leaf 883) (.leaf 11435)))
          (.node (.node (.leaf (-1820)) (.leaf 2478)) (.node (.leaf (-11565)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-12086)) (.leaf (-3710))) (.node (.leaf (-9698)) (.leaf 6023)))
          (.node (.node (.leaf 3007) (.leaf 5445)) (.node (.leaf (-6464)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-3733)) (.leaf (-12105)))
            (.node (.leaf (-2136)) (.leaf (-1830))))
          (.node (.node (.leaf (-7443)) (.leaf (-18273))) (.node (.leaf (-7824)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-2461)) (.leaf (-5909)))
            (.node (.leaf (-4551)) (.leaf (-1261))))
          (.node (.node (.leaf 4291) (.leaf (-2582))) (.node (.leaf 4193) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-5283)) (.leaf 3461)) (.node (.leaf 1796229) (.leaf (-8283))))
          (.node (.node (.leaf 1207) (.leaf (-6512))) (.node (.leaf (-5774)) (.leaf 0)))))))
def certERow_24 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-5150)) (.leaf (-84))) (.node (.leaf (-10838)) (.leaf (-2683))))
          (.node (.node (.leaf (-6754)) (.leaf (-7519))) (.node (.leaf 1782518) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-2365)) (.leaf 7448)) (.node (.leaf (-1313)) (.leaf 4811)))
          (.node (.node (.leaf 457) (.leaf (-262))) (.node (.leaf 2281) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-6171)) (.leaf (-834))) (.node (.leaf 6247) (.leaf (-7468))))
          (.node (.node (.leaf 8587) (.leaf (-3393))) (.node (.leaf 3607) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-5272)) (.leaf (-5611))) (.node (.leaf 3719) (.leaf (-5737))))
          (.node (.node (.leaf 2414) (.leaf (-2132))) (.node (.leaf (-6263)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-11038)) (.leaf (-10863))) (.node (.leaf 497) (.leaf 1901)))
          (.node (.node (.leaf 4620) (.leaf (-1147))) (.node (.leaf (-2959)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-9853)) (.leaf (-1990))) (.node (.leaf (-355)) (.leaf 3938)))
          (.node (.node (.leaf (-9088)) (.leaf (-3953))) (.node (.leaf 1457) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-584)) (.leaf (-1218))) (.node (.leaf 2190) (.leaf (-1606))))
          (.node (.node (.leaf (-2986)) (.leaf 2010)) (.node (.leaf 780) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-7867)) (.leaf 1862)) (.node (.leaf (-12589)) (.leaf 3837)))
          (.node (.node (.leaf 9129) (.leaf 6290)) (.node (.leaf (-3912)) (.leaf 0)))))))
def certERow_25 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-8722)) (.leaf (-2818))) (.node (.leaf (-7122)) (.leaf 5306)))
          (.node (.node (.leaf (-83)) (.leaf (-3820))) (.node (.leaf (-2959)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-11749)) (.leaf (-243)))
            (.node (.leaf (-12481)) (.leaf (-2356))))
          (.node (.node (.leaf 7512) (.leaf 15111)) (.node (.leaf (-1195)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-780)) (.leaf 4004)) (.node (.leaf 2467) (.leaf (-10698))))
          (.node (.node (.leaf 16159) (.leaf (-6195))) (.node (.leaf 6153) (.leaf 0))))
        (.node
          (.node (.node (.leaf 2530) (.leaf 4391)) (.node (.leaf (-1529)) (.leaf (-9021))))
          (.node (.node (.leaf 2783) (.leaf 3680)) (.node (.leaf (-12221)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-9561)) (.leaf (-8964))) (.node (.leaf 5170) (.leaf (-8779))))
          (.node (.node (.leaf 1457) (.leaf (-3664))) (.node (.leaf 1790883) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-12075)) (.leaf 4985)) (.node (.leaf (-6376)) (.leaf 8515)))
          (.node (.node (.leaf 7460) (.leaf 7574)) (.node (.leaf 12217) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-1740)) (.leaf (-1329))) (.node (.leaf 1035) (.leaf (-2316))))
          (.node (.node (.leaf 4393) (.leaf 6557)) (.node (.leaf (-166)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-2633)) (.leaf 3656)) (.node (.leaf (-6464)) (.leaf 9590)))
          (.node (.node (.leaf 8336) (.leaf (-5854))) (.node (.leaf (-676)) (.leaf 0)))))))
def certERow_26 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 7513) (.leaf 2965)) (.node (.leaf 9046) (.leaf 11562)))
          (.node (.node (.leaf 394) (.leaf (-8248))) (.node (.leaf 3607) (.leaf 0))))
        (.node
          (.node (.node (.leaf 6951) (.leaf (-1896))) (.node (.leaf 6776) (.leaf 1601)))
          (.node (.node (.leaf (-1513)) (.leaf (-11717))) (.node (.leaf (-4505)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 7513) (.leaf (-1000))) (.node (.leaf (-7265)) (.leaf 10000)))
          (.node (.node (.leaf 8993) (.leaf (-3984))) (.node (.leaf 1793220) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-384)) (.leaf (-5501))) (.node (.leaf 2124) (.leaf 1086)))
          (.node (.node (.leaf (-10503)) (.leaf 3283)) (.node (.leaf 11541) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 3645) (.leaf 12867)) (.node (.leaf 1516) (.leaf (-10757))))
          (.node (.node (.leaf 845) (.leaf (-1886))) (.node (.leaf 6153) (.leaf 0))))
        (.node
          (.node (.node (.leaf 4579) (.leaf (-3027))) (.node (.leaf 3631) (.leaf (-1913))))
          (.node (.node (.leaf (-276)) (.leaf 1895)) (.node (.leaf 8473) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 77) (.leaf 1042)) (.node (.leaf 1060) (.leaf 7526)))
          (.node (.node (.leaf 10194) (.leaf (-10712))) (.node (.leaf 2447) (.leaf 0))))
        (.node
          (.node (.node (.leaf 2737) (.leaf (-7228))) (.node (.leaf 1146) (.leaf (-464))))
          (.node (.node (.leaf (-736)) (.leaf 5510)) (.node (.leaf (-1738)) (.leaf 0)))))))
def certERow_27 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 3312) (.leaf 7466)) (.node (.leaf 8914) (.leaf 370)))
          (.node (.node (.leaf 4258) (.leaf (-4570))) (.node (.leaf 780) (.leaf 0))))
        (.node
          (.node (.node (.leaf 10415) (.leaf 1877)) (.node (.leaf 5178) (.leaf 6937)))
          (.node (.node (.leaf (-4757)) (.leaf (-3818))) (.node (.leaf (-6779)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-3599)) (.leaf (-6901))) (.node (.leaf 3858) (.leaf 7491)))
          (.node (.node (.leaf (-1535)) (.leaf 1024)) (.node (.leaf 2447) (.leaf 0))))
        (.node
          (.node (.node (.leaf 11114) (.leaf (-10587))) (.node (.leaf 4814) (.leaf (-1758))))
          (.node (.node (.leaf 638) (.leaf 1944)) (.node (.leaf (-1990)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 219) (.leaf (-5116))) (.node (.leaf 2741) (.leaf 2414)))
          (.node (.node (.leaf 3903) (.leaf (-3188))) (.node (.leaf (-166)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 4292) (.leaf 3938)) (.node (.leaf 2263) (.leaf (-8687))))
          (.node (.node (.leaf 2814) (.leaf (-12950))) (.node (.leaf 1186) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-2456)) (.leaf (-8451))) (.node (.leaf (-914)) (.leaf 518)))
          (.node (.node (.leaf (-6387)) (.leaf 7531)) (.node (.leaf 1775580) (.leaf 0))))
        (.node
          (.node (.node (.leaf 5240) (.leaf 168)) (.node (.leaf 4193) (.leaf (-5117))))
          (.node (.node (.leaf 1043) (.leaf 4470)) (.node (.leaf 4626) (.leaf 0)))))))
def certERow_28 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-98)) (.leaf 3259)) (.node (.leaf 2090) (.leaf (-1218))))
          (.node (.node (.leaf 1324) (.leaf 1473)) (.node (.leaf 2281) (.leaf 0))))
        (.node
          (.node (.node (.leaf 7906) (.leaf (-1284))) (.node (.leaf 15) (.leaf 5722)))
          (.node (.node (.leaf (-264)) (.leaf 2240)) (.node (.leaf 1778125) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-2295)) (.leaf (-8857))) (.node (.leaf 533) (.leaf (-4135))))
          (.node (.node (.leaf 5353) (.leaf (-286))) (.node (.leaf (-4505)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-172)) (.leaf (-10103)))
            (.node (.leaf (-2764)) (.leaf (-5760))))
          (.node (.node (.leaf (-192)) (.leaf (-13648))) (.node (.leaf (-626)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 8669) (.leaf 309)) (.node (.leaf (-1258)) (.leaf 6243)))
          (.node (.node (.leaf 4312) (.leaf (-4170))) (.node (.leaf (-1195)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-7187)) (.leaf 1354)) (.node (.leaf (-3128)) (.leaf (-3781))))
          (.node (.node (.leaf (-14851)) (.leaf 7317)) (.node (.leaf (-198)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 3355) (.leaf 1515)) (.node (.leaf 2019) (.leaf 2200)))
          (.node (.node (.leaf (-6118)) (.leaf 6058)) (.node (.leaf (-6779)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-2625)) (.leaf (-1064)))
            (.node (.leaf (-1715)) (.leaf (-6215))))
          (.node (.node (.leaf 7072) (.leaf (-7297))) (.node (.leaf 4111) (.leaf 0)))))))
def certERow_29 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 5313) (.leaf (-5225))) (.node (.leaf 1184) (.leaf 7921)))
          (.node (.node (.leaf (-6726)) (.leaf (-2823))) (.node (.leaf 1457) (.leaf 0))))
        (.node
          (.node (.node (.leaf 2224) (.leaf 3685)) (.node (.leaf 10785) (.leaf 1684)))
          (.node (.node (.leaf 6746) (.leaf 6895)) (.node (.leaf (-198)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-4793)) (.leaf 10152)) (.node (.leaf (-8527)) (.leaf 4333)))
          (.node (.node (.leaf 9846) (.leaf (-6179))) (.node (.leaf 8473) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-968)) (.leaf 429)) (.node (.leaf 5187) (.leaf 4994)))
          (.node (.node (.leaf (-9550)) (.leaf 8869)) (.node (.leaf 1829) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-2932)) (.leaf 8200)) (.node (.leaf (-666)) (.leaf (-4256))))
          (.node (.node (.leaf (-3993)) (.leaf 1118)) (.node (.leaf 12217) (.leaf 0))))
        (.node
          (.node (.node (.leaf 6436) (.leaf 9437)) (.node (.leaf 5947) (.leaf (-1085))))
          (.node (.node (.leaf (-7093)) (.leaf 6053)) (.node (.leaf 1809346) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-3541)) (.leaf (-12518))) (.node (.leaf 4773) (.leaf (-6819))))
          (.node (.node (.leaf 11063) (.leaf 2802)) (.node (.leaf 1186) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1404) (.leaf (-11894))) (.node (.leaf (-7824)) (.leaf 2812)))
          (.node (.node (.leaf 1263) (.leaf 2783)) (.node (.leaf (-5927)) (.leaf 0)))))))
def certERow_30 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 238) (.leaf 3579)) (.node (.leaf (-2454)) (.leaf 138)))
          (.node (.node (.leaf 4995) (.leaf (-2552))) (.node (.leaf (-6263)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-7572)) (.leaf 9282)) (.node (.leaf (-5217)) (.leaf 3991)))
          (.node (.node (.leaf 8529) (.leaf 16531)) (.node (.leaf (-626)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-4294)) (.leaf 8042)) (.node (.leaf 3234) (.leaf (-5858))))
          (.node (.node (.leaf 10904) (.leaf (-3803))) (.node (.leaf 11541) (.leaf 0))))
        (.node
          (.node (.node (.leaf 6536) (.leaf 5643)) (.node (.leaf (-2800)) (.leaf 2963)))
          (.node (.node (.leaf (-11258)) (.leaf 4196)) (.node (.leaf 1762185) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-6114)) (.leaf (-13952))) (.node (.leaf 8526) (.leaf 7328)))
          (.node (.node (.leaf (-8828)) (.leaf 3032)) (.node (.leaf (-12221)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1389) (.leaf 11976)) (.node (.leaf (-7288)) (.leaf 3569)))
          (.node (.node (.leaf 634) (.leaf (-1421))) (.node (.leaf 1829) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-8824)) (.leaf (-8152))) (.node (.leaf 4077) (.leaf (-1906))))
          (.node (.node (.leaf (-1294)) (.leaf 10411)) (.node (.leaf (-1990)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-5703)) (.leaf 4521)) (.node (.leaf (-11565)) (.leaf 4062)))
          (.node (.node (.leaf (-2410)) (.leaf 450)) (.node (.leaf (-1896)) (.leaf 0)))))))
def certERow_31 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 4339) (.leaf (-1366))) (.node (.leaf (-1837)) (.leaf (-1490))))
          (.node (.node (.leaf 12045) (.leaf 17146)) (.node (.leaf (-3912)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-1629)) (.leaf (-8552)))
            (.node (.leaf (-2462)) (.leaf (-2277))))
          (.node (.node (.leaf 4025) (.leaf 7624)) (.node (.leaf 4111) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 1341) (.leaf (-2004))) (.node (.leaf (-6408)) (.leaf (-1552))))
          (.node (.node (.leaf (-6965)) (.leaf 3250)) (.node (.leaf (-1738)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 7194) (.leaf 1251)) (.node (.leaf (-5096)) (.leaf 6012)))
          (.node (.node (.leaf (-13805)) (.leaf 3122)) (.node (.leaf (-1896)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 11880) (.leaf (-3137))) (.node (.leaf 9987) (.leaf 2152)))
          (.node (.node (.leaf (-1227)) (.leaf (-2558))) (.node (.leaf (-676)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 2083) (.leaf 3492)) (.node (.leaf 575) (.leaf (-802))))
          (.node (.node (.leaf (-4945)) (.leaf 1068)) (.node (.leaf (-5927)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-293)) (.leaf 6452)) (.node (.leaf 875) (.leaf (-2484))))
          (.node (.node (.leaf (-8398)) (.leaf 3064)) (.node (.leaf 4626) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-4021)) (.leaf (-5011))) (.node (.leaf (-5774)) (.leaf 3315)))
          (.node (.node (.leaf (-8281)) (.leaf (-4960))) (.node (.leaf 1802357) (.leaf 0)))))))
def certERow_32 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 7797) (.leaf 1786642)) (.node (.leaf 5809) (.leaf (-1626))))
          (.node (.node (.leaf (-3058)) (.leaf (-6549))) (.node (.leaf (-84)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 3954) (.leaf (-6225))) (.node (.leaf 6979) (.leaf 6062)))
          (.node (.node (.leaf (-9790)) (.leaf (-13878))) (.node (.leaf 3259) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 1282) (.leaf (-6933))) (.node (.leaf (-3336)) (.leaf (-4783))))
          (.node (.node (.leaf (-6582)) (.leaf 5283)) (.node (.leaf 2965) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-4073)) (.leaf (-219))) (.node (.leaf 9455) (.leaf 5882)))
          (.node (.node (.leaf (-56)) (.leaf (-1140))) (.node (.leaf 3579) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 1849) (.leaf 5778)) (.node (.leaf (-9726)) (.leaf (-538))))
          (.node (.node (.leaf (-448)) (.leaf 3370)) (.node (.leaf (-2818)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-321)) (.leaf (-5111))) (.node (.leaf (-1717)) (.leaf (-8762))))
          (.node (.node (.leaf 682) (.leaf 2770)) (.node (.leaf (-5225)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 95) (.leaf (-5651))) (.node (.leaf (-6438)) (.leaf 3137)))
          (.node (.node (.leaf 1277) (.leaf (-7567))) (.node (.leaf 7466) (.leaf 0))))
        (.node
          (.node (.node (.leaf 6616) (.leaf (-560))) (.node (.leaf (-1194)) (.leaf (-9023))))
          (.node (.node (.leaf (-3588)) (.leaf (-1813))) (.node (.leaf (-1366)) (.leaf 0)))))))
def certERow_33 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-9651)) (.leaf 5778)) (.node (.leaf (-3991)) (.leaf (-581))))
          (.node (.node (.leaf 6265) (.leaf (-5235))) (.node (.leaf (-10863)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 9993) (.leaf (-3090))) (.node (.leaf (-21921)) (.leaf 11877)))
          (.node (.node (.leaf 6757) (.leaf (-2450))) (.node (.leaf 309) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-7823)) (.leaf (-1108))) (.node (.leaf 9849) (.leaf (-13083))))
          (.node (.node (.leaf 12790) (.leaf 2333)) (.node (.leaf 12867) (.leaf 0))))
        (.node
          (.node (.node (.leaf 4276) (.leaf (-2982))) (.node (.leaf (-8329)) (.leaf (-8009))))
          (.node (.node (.leaf (-7683)) (.leaf (-6403))) (.node (.leaf (-13952)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-4659)) (.leaf 1786551)) (.node (.leaf 1456) (.leaf (-3534))))
          (.node (.node (.leaf 13707) (.leaf (-2802))) (.node (.leaf (-8964)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-5601)) (.leaf 2368)) (.node (.leaf 3197) (.leaf 5220)))
          (.node (.node (.leaf (-7199)) (.leaf 15097)) (.node (.leaf 8200) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-1111)) (.leaf 6874)) (.node (.leaf 8614) (.leaf (-1521))))
          (.node (.node (.leaf 2198) (.leaf (-3646))) (.node (.leaf (-5116)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-12612)) (.leaf 1085)) (.node (.leaf (-3710)) (.leaf 6660)))
          (.node (.node (.leaf 12675) (.leaf (-2792))) (.node (.leaf (-3137)) (.leaf 0)))))))
def certERow_34 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-3631)) (.leaf (-6933))) (.node (.leaf 8146) (.leaf 2033)))
          (.node (.node (.leaf 3292) (.leaf (-5292))) (.node (.leaf (-834)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-3093)) (.leaf 1362)) (.node (.leaf (-608)) (.leaf (-1819))))
          (.node (.node (.leaf 3999) (.leaf 6483)) (.node (.leaf (-8857)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 7226) (.leaf 1795188)) (.node (.leaf (-3942)) (.leaf 324)))
          (.node (.node (.leaf 5180) (.leaf 4272)) (.node (.leaf (-1000)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-1129)) (.leaf 4223)) (.node (.leaf 2327) (.leaf (-2113))))
          (.node (.node (.leaf 2900) (.leaf 1333)) (.node (.leaf 8042) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 5095) (.leaf (-1108))) (.node (.leaf 9842) (.leaf (-2715))))
          (.node (.node (.leaf (-994)) (.leaf (-3994))) (.node (.leaf 4004) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-2936)) (.leaf (-280))) (.node (.leaf (-2392)) (.leaf 7779)))
          (.node (.node (.leaf 7862) (.leaf (-2555))) (.node (.leaf 10152) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-1545)) (.leaf (-3165))) (.node (.leaf 2515) (.leaf 88)))
          (.node (.node (.leaf (-7792)) (.leaf (-1199))) (.node (.leaf (-6901)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 4492) (.leaf 797)) (.node (.leaf (-2746)) (.leaf 2708)))
          (.node (.node (.leaf 3344) (.leaf (-5328))) (.node (.leaf (-2004)) (.leaf 0)))))))
def certERow_35 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-12402)) (.leaf (-5651)))
            (.node (.leaf (-14507)) (.leaf (-7231))))
          (.node (.node (.leaf 3541) (.leaf 14060)) (.node (.leaf (-1218)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 8073) (.leaf (-7227))) (.node (.leaf (-16377)) (.leaf (-11143))))
          (.node (.node (.leaf 4568) (.leaf 5979)) (.node (.leaf 1515) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-4650)) (.leaf (-3165))) (.node (.leaf 5547) (.leaf 6393)))
          (.node (.node (.leaf (-4792)) (.leaf 9118)) (.node (.leaf 1042) (.leaf 0))))
        (.node
          (.node (.node (.leaf 9645) (.leaf 2351)) (.node (.leaf (-7956)) (.leaf (-1517))))
          (.node (.node (.leaf (-958)) (.leaf (-7988))) (.node (.leaf (-8152)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-8906)) (.leaf 6874)) (.node (.leaf (-3121)) (.leaf 7789)))
          (.node (.node (.leaf 112) (.leaf (-2434))) (.node (.leaf (-1329)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 12326) (.leaf (-6262))) (.node (.leaf (-2753)) (.leaf 1809)))
          (.node (.node (.leaf 2078) (.leaf 5163)) (.node (.leaf (-12518)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 2890) (.leaf 1810460)) (.node (.leaf 5123) (.leaf (-2942))))
          (.node (.node (.leaf 7959) (.leaf (-4869))) (.node (.leaf (-8451)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-5954)) (.leaf (-10899)))
            (.node (.leaf (-5909)) (.leaf (-8590))))
          (.node (.node (.leaf (-3999)) (.leaf (-4171))) (.node (.leaf 6452) (.leaf 0)))))))
def certERow_36 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 5382) (.leaf (-6225))) (.node (.leaf 9369) (.leaf 10052)))
          (.node (.node (.leaf (-125)) (.leaf (-8088))) (.node (.leaf 7448) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-6191)) (.leaf 1797861)) (.node (.leaf 4743) (.leaf 7918)))
          (.node (.node (.leaf 3965) (.leaf 2072)) (.node (.leaf (-1284)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 5085) (.leaf 1362)) (.node (.leaf (-3666)) (.leaf 10743)))
          (.node (.node (.leaf (-8484)) (.leaf (-6683))) (.node (.leaf (-1896)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-3533)) (.leaf 5669)) (.node (.leaf 5064) (.leaf (-1637))))
          (.node (.node (.leaf 1670) (.leaf (-1424))) (.node (.leaf 9282) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 521) (.leaf (-3090))) (.node (.leaf 5357) (.leaf (-10056))))
          (.node (.node (.leaf (-6990)) (.leaf 3106)) (.node (.leaf (-243)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-455)) (.leaf 8012)) (.node (.leaf (-1726)) (.leaf (-9220))))
          (.node (.node (.leaf 3211) (.leaf (-13968))) (.node (.leaf 3685) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 322) (.leaf (-7227))) (.node (.leaf (-5545)) (.leaf 165)))
          (.node (.node (.leaf (-506)) (.leaf (-120))) (.node (.leaf 1877) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-877)) (.leaf (-4516))) (.node (.leaf (-3881)) (.leaf (-3345))))
          (.node (.node (.leaf (-4999)) (.leaf 10925)) (.node (.leaf (-8552)) (.leaf 0)))))))
def certERow_37 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 6980) (.leaf (-5111))) (.node (.leaf 5209) (.leaf 7760)))
          (.node (.node (.leaf (-5648)) (.leaf (-7667))) (.node (.leaf (-1990)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-9241)) (.leaf 8012)) (.node (.leaf 5577) (.leaf 9235)))
          (.node (.node (.leaf (-1888)) (.leaf (-9556))) (.node (.leaf 1354) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-4770)) (.leaf (-280))) (.node (.leaf (-5669)) (.leaf 16434)))
          (.node (.node (.leaf (-9913)) (.leaf (-8499))) (.node (.leaf (-3027)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-5961)) (.leaf 10366)) (.node (.leaf 1953) (.leaf 6351)))
          (.node (.node (.leaf (-5631)) (.leaf (-1611))) (.node (.leaf 11976) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-3639)) (.leaf 2368)) (.node (.leaf (-3559)) (.leaf 8590)))
          (.node (.node (.leaf (-9407)) (.leaf 13086)) (.node (.leaf 4985) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-381)) (.leaf 1786491)) (.node (.leaf 1546) (.leaf (-9069))))
          (.node (.node (.leaf 10191) (.leaf (-7463))) (.node (.leaf 9437) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-5078)) (.leaf (-6262))) (.node (.leaf 230) (.leaf (-6483))))
          (.node (.node (.leaf 339) (.leaf (-10385))) (.node (.leaf 3938) (.leaf 0))))
        (.node
          (.node (.node (.leaf 6325) (.leaf (-8504))) (.node (.leaf (-12105)) (.leaf 3516)))
          (.node (.node (.leaf 419) (.leaf 8349)) (.node (.leaf 3492) (.leaf 0)))))))
def certERow_38 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 9259) (.leaf (-219))) (.node (.leaf (-6113)) (.leaf (-1962))))
          (.node (.node (.leaf 1766) (.leaf 324)) (.node (.leaf (-5611)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 9653) (.leaf 5669)) (.node (.leaf 14756) (.leaf 5364)))
          (.node (.node (.leaf 7063) (.leaf 3006)) (.node (.leaf (-10103)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 4552) (.leaf 4223)) (.node (.leaf 13087) (.leaf 4555)))
          (.node (.node (.leaf 9789) (.leaf (-2777))) (.node (.leaf (-5501)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 3820) (.leaf 1769625)) (.node (.leaf 7866) (.leaf (-5679))))
          (.node (.node (.leaf 932) (.leaf (-2753))) (.node (.leaf 5643) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 9531) (.leaf (-2982))) (.node (.leaf 5189) (.leaf 4850)))
          (.node (.node (.leaf 6278) (.leaf (-7877))) (.node (.leaf 4391) (.leaf 0))))
        (.node
          (.node (.node (.leaf 3360) (.leaf 10366)) (.node (.leaf 16613) (.leaf 1247)))
          (.node (.node (.leaf (-10708)) (.leaf 6873)) (.node (.leaf 429) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 6259) (.leaf 2351)) (.node (.leaf 8804) (.leaf 1564)))
          (.node (.node (.leaf 10531) (.leaf 6129)) (.node (.leaf (-10587)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 7720) (.leaf 1202)) (.node (.leaf (-3799)) (.leaf (-275))))
          (.node (.node (.leaf 2230) (.leaf 1961)) (.node (.leaf 1251) (.leaf 0)))))))
def certERow_39 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 4441) (.leaf (-560))) (.node (.leaf 2922) (.leaf (-114))))
          (.node (.node (.leaf (-1493)) (.leaf (-5922))) (.node (.leaf 1862) (.leaf 0))))
        (.node
          (.node (.node (.leaf 2844) (.leaf (-4516))) (.node (.leaf 5497) (.leaf (-8255))))
          (.node (.node (.leaf (-7381)) (.leaf 548)) (.node (.leaf (-1064)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 3462) (.leaf 797)) (.node (.leaf (-295)) (.leaf 4510)))
          (.node (.node (.leaf (-5966)) (.leaf (-1148))) (.node (.leaf (-7228)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 3552) (.leaf 1202)) (.node (.leaf 647) (.leaf 6255)))
          (.node (.node (.leaf 9764) (.leaf 10042)) (.node (.leaf 4521) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-4319)) (.leaf 1085)) (.node (.leaf 2355) (.leaf (-13107))))
          (.node (.node (.leaf (-6172)) (.leaf (-2043))) (.node (.leaf 3656) (.leaf 0))))
        (.node
          (.node (.node (.leaf 486) (.leaf (-8504))) (.node (.leaf (-3513)) (.leaf (-1832))))
          (.node (.node (.leaf 4020) (.leaf (-6014))) (.node (.leaf (-11894)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 3551) (.leaf (-10899))) (.node (.leaf (-3378)) (.leaf (-1723))))
          (.node (.node (.leaf (-1744)) (.leaf 1727)) (.node (.leaf 168) (.leaf 0))))
        (.node
          (.node (.node (.leaf 9377) (.leaf 1787833)) (.node (.leaf 3461) (.leaf (-7363))))
          (.node (.node (.leaf (-3657)) (.leaf (-2491))) (.node (.leaf (-5011)) (.leaf 0)))))))
def certERow_40 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-7244)) (.leaf (-6549))) (.node (.leaf (-887)) (.leaf 8692)))
          (.node (.node (.leaf 6037) (.leaf 1796102)) (.node (.leaf (-7519)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-2098)) (.leaf (-8088))) (.node (.leaf (-26424)) (.leaf 1049)))
          (.node (.node (.leaf 8493) (.leaf 8128)) (.node (.leaf 1473) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-1228)) (.leaf (-5292))) (.node (.leaf (-78)) (.leaf (-1016))))
          (.node (.node (.leaf (-6429)) (.leaf 3957)) (.node (.leaf (-8248)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 3015) (.leaf 324)) (.node (.leaf (-14138)) (.leaf (-8368))))
          (.node (.node (.leaf (-6216)) (.leaf 1541)) (.node (.leaf (-2552)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 4267) (.leaf (-5235))) (.node (.leaf 8947) (.leaf 1974)))
          (.node (.node (.leaf 1380) (.leaf (-865))) (.node (.leaf (-3820)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-573)) (.leaf (-7667))) (.node (.leaf (-1796)) (.leaf 6623)))
          (.node (.node (.leaf 9710) (.leaf 14525)) (.node (.leaf (-2823)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 4669) (.leaf 14060)) (.node (.leaf 4812) (.leaf (-2033))))
          (.node (.node (.leaf 4404) (.leaf (-19033))) (.node (.leaf (-4570)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-6686)) (.leaf (-5922))) (.node (.leaf 5755) (.leaf 3932)))
          (.node (.node (.leaf (-11569)) (.leaf (-12262))) (.node (.leaf 17146) (.leaf 0)))))))
def certERow_41 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-795)) (.leaf 3370)) (.node (.leaf (-1291)) (.leaf (-8088))))
          (.node (.node (.leaf (-3007)) (.leaf (-865))) (.node (.leaf (-1147)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 5932) (.leaf 3106)) (.node (.leaf 5288) (.leaf 6914)))
          (.node (.node (.leaf (-3130)) (.leaf 8387)) (.node (.leaf (-4170)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-2746)) (.leaf (-3994))) (.node (.leaf 16163) (.leaf (-169))))
          (.node (.node (.leaf 7970) (.leaf (-3916))) (.node (.leaf (-1886)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 3160) (.leaf (-7877))) (.node (.leaf (-7569)) (.leaf (-8084))))
          (.node (.node (.leaf (-8633)) (.leaf (-2013))) (.node (.leaf 3032) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-2586)) (.leaf (-2802))) (.node (.leaf 4069) (.leaf (-7325))))
          (.node (.node (.leaf (-1304)) (.leaf 1770164)) (.node (.leaf (-3664)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-2579)) (.leaf 13086)) (.node (.leaf (-715)) (.leaf 7383)))
          (.node (.node (.leaf (-3618)) (.leaf (-2885))) (.node (.leaf 1118) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-3827)) (.leaf (-2434))) (.node (.leaf (-2775)) (.leaf 10802)))
          (.node (.node (.leaf (-7394)) (.leaf 6695)) (.node (.leaf (-3188)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-5174)) (.leaf (-2043))) (.node (.leaf 5445) (.leaf (-6517))))
          (.node (.node (.leaf 3332) (.leaf 5247)) (.node (.leaf (-2558)) (.leaf 0)))))))
def certERow_42 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 2374) (.leaf 5283)) (.node (.leaf 6458) (.leaf (-1718))))
          (.node (.node (.leaf 9265) (.leaf 3957)) (.node (.leaf (-3393)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 8552) (.leaf (-6683))) (.node (.leaf (-9012)) (.leaf (-1918))))
          (.node (.node (.leaf (-5204)) (.leaf (-1487))) (.node (.leaf (-286)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-758)) (.leaf 4272)) (.node (.leaf (-1706)) (.leaf (-10523))))
          (.node (.node (.leaf (-4883)) (.leaf 1778400)) (.node (.leaf (-3984)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 7063) (.leaf (-2777))) (.node (.leaf (-4911)) (.leaf 4833)))
          (.node (.node (.leaf (-92)) (.leaf (-1340))) (.node (.leaf (-3803)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 11585) (.leaf 2333)) (.node (.leaf 1461) (.leaf (-933))))
          (.node (.node (.leaf 930) (.leaf (-3916))) (.node (.leaf (-6195)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-4652)) (.leaf (-8499))) (.node (.leaf 4612) (.leaf (-8059))))
          (.node (.node (.leaf 777) (.leaf 12338)) (.node (.leaf (-6179)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-1685)) (.leaf 9118)) (.node (.leaf (-3216)) (.leaf 950)))
          (.node (.node (.leaf (-9146)) (.leaf (-3106))) (.node (.leaf 1024) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-11659)) (.leaf (-1148))) (.node (.leaf 7201) (.leaf (-4868))))
          (.node (.node (.leaf (-10275)) (.leaf (-5749))) (.node (.leaf 3250) (.leaf 0)))))))
def certERow_43 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 10905) (.leaf (-7567))) (.leaf 5477))
          (.node (.node (.leaf (-7691)) (.leaf (-19033))) (.node (.leaf 2010) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-7603)) (.leaf (-120))) (.node (.leaf 18064) (.leaf 12944)))
          (.node (.node (.leaf (-8461)) (.leaf (-16768))) (.node (.leaf 6058) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-169)) (.leaf (-1199))) (.node (.leaf (-7272)) (.leaf 7657)))
          (.node (.node (.leaf (-11763)) (.leaf (-3106))) (.node (.leaf (-10712)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-6617)) (.leaf 6129)) (.node (.leaf 5343) (.leaf 5637)))
          (.node (.node (.leaf (-3032)) (.leaf (-2947))) (.node (.leaf 10411) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 2542) (.leaf (-3646))) (.node (.leaf (-5347)) (.leaf 2175)))
          (.node (.node (.leaf (-6769)) (.leaf 6695)) (.node (.leaf 6557) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-5759)) (.leaf (-10385))) (.node (.leaf (-487)) (.leaf 4768)))
          (.node (.node (.leaf 6146) (.leaf (-5783))) (.node (.leaf 2802) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-2623)) (.leaf (-4869)))
            (.node (.leaf (-13172)) (.leaf (-1268))))
          (.node (.node (.leaf (-11143)) (.leaf 1782289)) (.node (.leaf 7531) (.leaf 0))))
        (.node
          (.node (.node (.leaf 10859) (.leaf 1727)) (.node (.leaf (-2582)) (.leaf 12398)))
          (.node (.node (.leaf (-6117)) (.leaf 2094)) (.node (.leaf 3064) (.leaf 0)))))))
def certERow_44 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 9669) (.leaf (-13878))) (.node (.leaf 6941) (.leaf 6611)))
          (.node (.node (.leaf 258) (.leaf 8128)) (.node (.leaf (-262)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-9385)) (.leaf 2072)) (.node (.leaf 13405) (.leaf (-2330))))
          (.node (.node (.leaf 1170) (.leaf 1775753)) (.node (.leaf 2240) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 2160) (.leaf 6483)) (.node (.leaf (-10047)) (.leaf 10542)))
          (.node (.node (.leaf (-11278)) (.leaf (-1487))) (.node (.leaf (-11717)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-1653)) (.leaf 3006)) (.node (.leaf 3052) (.leaf 13679)))
          (.node (.node (.leaf (-1094)) (.leaf 3922)) (.node (.leaf 16531) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 2951) (.leaf (-2450))) (.node (.leaf 260) (.leaf 12307)))
          (.node (.node (.leaf (-5719)) (.leaf 8387)) (.node (.leaf 15111) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-1339)) (.leaf (-9556))) (.node (.leaf 5506) (.leaf (-5283))))
          (.node (.node (.leaf 10606) (.leaf 3360)) (.node (.leaf 6895) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-556)) (.leaf 5979)) (.node (.leaf 2794) (.leaf (-5080))))
          (.node (.node (.leaf 4986) (.leaf (-16768))) (.node (.leaf (-3818)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 6175) (.leaf 548)) (.node (.leaf (-10532)) (.leaf 1448)))
          (.node (.node (.leaf 3733) (.leaf (-8717))) (.node (.leaf 7624) (.leaf 0)))))))
def certERow_45 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 6533) (.leaf 2770)) (.node (.leaf (-4614)) (.leaf (-5567))))
          (.node (.node (.leaf 7738) (.leaf 14525)) (.node (.leaf (-3953)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-9371)) (.leaf (-13968))) (.node (.leaf 13958) (.leaf (-3118))))
          (.node (.node (.leaf 12820) (.leaf 3360)) (.node (.leaf 7317) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-4499)) (.leaf (-2555))) (.node (.leaf (-7612)) (.leaf 56)))
          (.node (.node (.leaf (-2452)) (.leaf 12338)) (.node (.leaf 1895) (.leaf 0))))
        (.node
          (.node (.node (.leaf 4944) (.leaf 6873)) (.node (.leaf 687) (.leaf 592)))
          (.node (.node (.leaf (-10676)) (.leaf 858)) (.node (.leaf (-1421)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 4302) (.leaf 15097)) (.node (.leaf (-8230)) (.leaf 123)))
          (.node (.node (.leaf (-1409)) (.leaf (-2885))) (.node (.leaf 7574) (.leaf 0))))
        (.node
          (.node (.node (.leaf 4371) (.leaf (-7463))) (.node (.leaf 7554) (.leaf (-6192))))
          (.node (.node (.leaf (-3340)) (.leaf 1781221)) (.node (.leaf 6053) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-2258)) (.leaf 5163)) (.node (.leaf 6580) (.leaf (-12416))))
          (.node (.node (.leaf 12418) (.leaf (-5783))) (.node (.leaf (-12950)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1240) (.leaf (-6014))) (.node (.leaf (-18273)) (.leaf (-5795))))
          (.node (.node (.leaf (-4326)) (.leaf 2087)) (.node (.leaf 1068) (.leaf 0)))))))
def certERow_46 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 4297) (.leaf (-1140))) (.node (.leaf 11300) (.leaf 2599)))
          (.node (.node (.leaf (-1301)) (.leaf 1541)) (.node (.leaf (-2132)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-12292)) (.leaf (-1424))) (.node (.leaf 9871) (.leaf (-573))))
          (.node (.node (.leaf 4425) (.leaf 3922)) (.node (.leaf (-13648)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 7721) (.leaf 1333)) (.node (.leaf (-1929)) (.leaf 1052)))
          (.node (.node (.leaf (-4185)) (.leaf (-1340))) (.node (.leaf 3283) (.leaf 0))))
        (.node
          (.node (.node (.leaf 3605) (.leaf (-2753))) (.node (.leaf (-899)) (.leaf 6344)))
          (.node (.node (.leaf 6325) (.leaf 1796427)) (.node (.leaf 4196) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 1396) (.leaf (-6403))) (.node (.leaf 10097) (.leaf (-3824))))
          (.node (.node (.leaf (-6754)) (.leaf (-2013))) (.node (.leaf 3680) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-10168)) (.leaf (-1611)))
            (.node (.leaf (-3585)) (.leaf (-2469))))
          (.node (.node (.leaf 7305) (.leaf 858)) (.node (.leaf 8869) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 859) (.leaf (-7988))) (.node (.leaf 2372) (.leaf 3624)))
          (.node (.node (.leaf 2383) (.leaf (-2947))) (.node (.leaf 1944) (.leaf 0))))
        (.node
          (.node (.node (.leaf 3742) (.leaf 10042)) (.node (.leaf 2478) (.leaf (-2557))))
          (.node (.node (.leaf (-4184)) (.leaf (-2595))) (.node (.leaf 3122) (.leaf 0)))))))
def certERow_47 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-162)) (.leaf (-1813))) (.node (.leaf 4621) (.leaf (-3119))))
          (.node (.node (.leaf (-5439)) (.leaf (-12262))) (.node (.leaf 6290) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-5697)) (.leaf 10925)) (.node (.leaf (-333)) (.leaf (-634))))
          (.node (.node (.leaf (-11639)) (.leaf (-8717))) (.node (.leaf (-7297)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 314) (.leaf (-5328))) (.node (.leaf (-2449)) (.leaf (-5912))))
          (.node (.node (.leaf (-4903)) (.leaf (-5749))) (.node (.leaf 5510) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-2945)) (.leaf 1961)) (.node (.leaf 3967) (.leaf (-10236))))
          (.node (.node (.leaf 6406) (.leaf (-2595))) (.node (.leaf 450) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-9876)) (.leaf (-2792))) (.node (.leaf (-2850)) (.leaf 11193)))
          (.node (.node (.leaf (-3999)) (.leaf 5247)) (.node (.leaf (-5854)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 5146) (.leaf 8349)) (.node (.leaf (-5024)) (.leaf (-932))))
          (.node (.node (.leaf (-643)) (.leaf 2087)) (.node (.leaf 2783) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 316) (.leaf (-4171))) (.node (.leaf (-3519)) (.leaf (-1922))))
          (.node (.node (.leaf (-6718)) (.leaf 2094)) (.node (.leaf 4470) (.leaf 0))))
        (.node
          (.node (.node (.leaf 11060) (.leaf (-2491))) (.node (.leaf (-6512)) (.leaf (-242))))
          (.node (.node (.leaf (-10048)) (.leaf 1807303)) (.node (.leaf (-4960)) (.leaf 0)))))))
def certERow_48 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 1188) (.leaf (-1626))) (.node (.leaf 1721) (.leaf 1775979)))
          (.node (.node (.leaf (-1182)) (.leaf 8692)) (.node (.leaf (-2683)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1942) (.leaf 10052)) (.node (.leaf 472) (.leaf (-1836))))
          (.node (.node (.leaf 775) (.leaf 6611)) (.node (.leaf (-1218)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 2956) (.leaf 2033)) (.node (.leaf 4690) (.leaf 4840)))
          (.node (.node (.leaf 6933) (.leaf (-1718))) (.node (.leaf 11562) (.leaf 0))))
        (.node
          (.node (.node (.leaf 896) (.leaf (-1962))) (.node (.leaf (-1603)) (.leaf (-2735))))
          (.node (.node (.leaf 2226) (.leaf 2599)) (.node (.leaf 138) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 3294) (.leaf (-581))) (.node (.leaf 4613) (.leaf 3216)))
          (.node (.node (.leaf 681) (.leaf (-8088))) (.node (.leaf 5306) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-2753)) (.leaf 7760)) (.node (.leaf 2090) (.leaf (-2407))))
          (.node (.node (.leaf (-3244)) (.leaf (-5567))) (.node (.leaf 7921) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 2825) (.leaf (-7231))) (.node (.leaf 2889) (.leaf (-1))))
          (.node (.node (.leaf 3034) (.leaf 5477)) (.node (.leaf 370) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-3443)) (.leaf (-114))) (.node (.leaf 1744) (.leaf (-5009))))
          (.node (.node (.leaf 3925) (.leaf (-3119))) (.node (.leaf (-1490)) (.leaf 0)))))))
def certERow_49 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-1628)) (.leaf (-538))) (.node (.leaf 3331) (.leaf 3216)))
          (.node (.node (.leaf 2482) (.leaf 1974)) (.node (.leaf 1901) (.leaf 0))))
        (.node
          (.node (.node (.leaf 6720) (.leaf (-10056))) (.node (.leaf (-7357)) (.leaf 7907)))
          (.node (.node (.leaf 7412) (.leaf 12307)) (.node (.leaf 6243) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 1996) (.leaf (-2715))) (.node (.leaf 8375) (.leaf 1536)))
          (.node (.node (.leaf (-5106)) (.leaf (-933))) (.node (.leaf (-10757)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 402) (.leaf 4850)) (.node (.leaf (-8104)) (.leaf (-6135))))
          (.node (.node (.leaf (-2255)) (.leaf (-3824))) (.node (.leaf 7328) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 7891) (.leaf (-3534))) (.node (.leaf 9784) (.leaf 1771017)))
          (.node (.node (.leaf 2520) (.leaf (-7325))) (.node (.leaf (-8779)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 6928) (.leaf 8590)) (.node (.leaf (-3357)) (.leaf 3927)))
          (.node (.node (.leaf 2705) (.leaf 123)) (.node (.leaf (-4256)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 274) (.leaf 7789)) (.node (.leaf (-2137)) (.leaf 1969)))
          (.node (.node (.leaf (-761)) (.leaf 2175)) (.node (.leaf 2414) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-1748)) (.leaf (-13107))) (.node (.leaf 6023) (.leaf (-168))))
          (.node (.node (.leaf (-7617)) (.leaf 11193)) (.node (.leaf 2152) (.leaf 0)))))))
def certERow_50 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-7372)) (.leaf (-4783))) (.node (.leaf 975) (.leaf 4840)))
          (.node (.node (.leaf (-332)) (.leaf (-1016))) (.node (.leaf (-7468)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-11542)) (.leaf 10743)) (.node (.leaf (-10347)) (.leaf 8853)))
          (.node (.node (.leaf 4219) (.leaf 10542)) (.node (.leaf (-4135)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-1794)) (.leaf 324)) (.node (.leaf 4167) (.leaf 1774311)))
          (.node (.node (.leaf 9498) (.leaf (-10523))) (.node (.leaf 10000) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1765) (.leaf 4555)) (.node (.leaf (-3308)) (.leaf (-5204))))
          (.node (.node (.leaf (-10654)) (.leaf 1052)) (.node (.leaf (-5858)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-3967)) (.leaf (-13083))) (.node (.leaf 9630) (.leaf 1536)))
          (.node (.node (.leaf (-8723)) (.leaf (-169))) (.node (.leaf (-10698)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-10940)) (.leaf 16434)) (.node (.leaf (-5811)) (.leaf 6066)))
          (.node (.node (.leaf 494) (.leaf 56)) (.node (.leaf 4333) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-5208)) (.leaf 6393)) (.node (.leaf (-1254)) (.leaf 2829)))
          (.node (.node (.leaf (-6578)) (.leaf 7657)) (.node (.leaf 7491) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-7073)) (.leaf 4510)) (.node (.leaf (-1887)) (.leaf 12522)))
          (.node (.node (.leaf 7174) (.leaf (-5912))) (.node (.leaf (-1552)) (.leaf 0)))))))
def certERow_51 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 1197) (.leaf 3137)) (.node (.leaf (-2165)) (.leaf (-1))))
          (.node (.node (.leaf (-9329)) (.leaf (-2033))) (.node (.leaf (-1606)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 800) (.leaf 165)) (.node (.leaf 388) (.leaf (-972))))
          (.node (.node (.leaf (-581)) (.leaf (-5080))) (.node (.leaf 2200) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 2179) (.leaf 88)) (.node (.leaf (-5419)) (.leaf 2829)))
          (.node (.node (.leaf (-4314)) (.leaf 950)) (.node (.leaf 7526) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-2287)) (.leaf 1564)) (.node (.leaf 4329) (.leaf 7502)))
          (.node (.node (.leaf 181) (.leaf 3624)) (.node (.leaf (-1906)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-6011)) (.leaf (-1521))) (.node (.leaf (-6266)) (.leaf 1969)))
          (.node (.node (.leaf (-3352)) (.leaf 10802)) (.node (.leaf (-2316)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 7439) (.leaf (-6483))) (.node (.leaf 160) (.leaf (-668))))
          (.node (.node (.leaf 7532) (.leaf (-12416))) (.node (.leaf (-6819)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-2081)) (.leaf (-2942)))
            (.node (.leaf (-2125)) (.leaf 1784913)))
          (.node (.node (.leaf 6585) (.leaf (-1268))) (.node (.leaf 518) (.leaf 0))))
        (.node
          (.node (.node (.leaf 4507) (.leaf (-1723))) (.node (.leaf (-1261)) (.leaf (-1984))))
          (.node (.node (.leaf 2227) (.leaf (-1922))) (.node (.leaf (-2484)) (.leaf 0)))))))
def certERow_52 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 7958) (.leaf 6062)) (.node (.leaf 2697) (.leaf (-1836))))
          (.node (.node (.leaf 5860) (.leaf 1049)) (.node (.leaf 4811) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-3603)) (.leaf 7918)) (.node (.leaf 16224) (.leaf 1769781)))
          (.node (.node (.leaf 6003) (.leaf (-2330))) (.node (.leaf 5722) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-636)) (.leaf (-1819))) (.node (.leaf (-3868)) (.leaf 8853)))
          (.node (.node (.leaf 4531) (.leaf (-1918))) (.node (.leaf 1601) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-6166)) (.leaf 5364)) (.node (.leaf 5421) (.leaf 15495)))
          (.node (.node (.leaf 5008) (.leaf (-573))) (.node (.leaf 3991) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 6264) (.leaf 11877)) (.node (.leaf (-1316)) (.leaf 7907)))
          (.node (.node (.leaf (-839)) (.leaf 6914)) (.node (.leaf (-2356)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1922) (.leaf 9235)) (.node (.leaf (-3628)) (.leaf (-4489))))
          (.node (.node (.leaf (-2786)) (.leaf (-3118))) (.node (.leaf 1684) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 1533) (.leaf (-11143))) (.node (.leaf 1263) (.leaf (-972))))
          (.node (.node (.leaf 3414) (.leaf 12944)) (.node (.leaf 6937) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-3161)) (.leaf (-8255)))
            (.node (.leaf (-3950)) (.leaf (-4923))))
          (.node (.node (.leaf 18179) (.leaf (-634))) (.node (.leaf (-2277)) (.leaf 0)))))))
def certERow_53 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-4116)) (.leaf (-8762)))
            (.node (.leaf (-2265)) (.leaf (-2407))))
          (.node (.node (.leaf (-10114)) (.leaf 6623)) (.node (.leaf 3938) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-223)) (.leaf (-9220))) (.node (.leaf (-2236)) (.leaf (-4489))))
          (.node (.node (.leaf (-3430)) (.leaf (-5283))) (.node (.leaf (-3781)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-3779)) (.leaf 7779)) (.node (.leaf (-11833)) (.leaf 6066)))
          (.node (.node (.leaf (-8061)) (.leaf (-8059))) (.node (.leaf (-1913)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-6972)) (.leaf 1247)) (.node (.leaf 2317) (.leaf 11083)))
          (.node (.node (.leaf 2404) (.leaf (-2469))) (.node (.leaf 3569) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-7048)) (.leaf 5220)) (.node (.leaf (-6455)) (.leaf 3927)))
          (.node (.node (.leaf (-9041)) (.leaf 7383)) (.node (.leaf 8515) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-4037)) (.leaf (-9069))) (.node (.leaf (-910)) (.leaf 1778253)))
          (.node (.node (.leaf (-3824)) (.leaf (-6192))) (.node (.leaf (-1085)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-2146)) (.leaf 1809)) (.node (.leaf (-4188)) (.leaf (-668))))
          (.node (.node (.leaf (-2993)) (.leaf 4768)) (.node (.leaf (-8687)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-1178)) (.leaf (-1832))) (.node (.leaf (-1830)) (.leaf 1151)))
          (.node (.node (.leaf (-7527)) (.leaf (-932))) (.node (.leaf (-802)) (.leaf 0)))))))
def certERow_54 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 10333) (.leaf 5882)) (.node (.leaf 1313) (.leaf (-2735))))
          (.node (.node (.leaf 3469) (.leaf (-8368))) (.node (.leaf (-5737)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1758) (.leaf (-1637))) (.node (.leaf 6124) (.leaf 15495)))
          (.node (.node (.leaf 5002) (.leaf 13679)) (.node (.leaf (-5760)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf 8753) (.leaf (-2113))) (.node (.leaf 9872) (.leaf (-5204))))
          (.node (.node (.leaf 2330) (.leaf 4833)) (.node (.leaf 1086) (.leaf 0))))
        (.node
          (.node (.node (.leaf 1572) (.leaf (-5679))) (.node (.leaf (-6408)) (.leaf 1778653)))
          (.node (.node (.leaf (-10759)) (.leaf 6344)) (.node (.leaf 2963) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf 15550) (.leaf (-8009))) (.node (.leaf 8388) (.leaf (-6135))))
          (.node (.node (.leaf 2724) (.leaf (-8084))) (.node (.leaf (-9021)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-6547)) (.leaf 6351)) (.node (.leaf 4046) (.leaf 11083)))
          (.node (.node (.leaf (-2925)) (.leaf 592)) (.node (.leaf 4994) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-768)) (.leaf (-1517))) (.node (.leaf (-1901)) (.leaf 7502)))
          (.node (.node (.leaf (-2660)) (.leaf 5637)) (.node (.leaf (-1758)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 8902) (.leaf 6255)) (.node (.leaf 11435) (.leaf 1860)))
          (.node (.node (.leaf (-8437)) (.leaf (-10236))) (.node (.leaf 6012) (.leaf 0)))))))
def certERow_55 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf 2510) (.leaf (-9023))) (.node (.leaf (-52)) (.leaf (-5009))))
          (.node (.node (.leaf (-2365)) (.leaf 3932)) (.node (.leaf 3837) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-3913)) (.leaf (-3345))) (.node (.leaf 4412) (.leaf (-4923))))
          (.node (.node (.leaf 4904) (.leaf 1448)) (.node (.leaf (-6215)) (.leaf 0)))))
      (.node
        (.node
          (.node (.node (.leaf (-6733)) (.leaf 2708)) (.node (.leaf (-9207)) (.leaf 12522)))
          (.node (.node (.leaf 697) (.leaf (-4868))) (.node (.leaf (-464)) (.leaf 0))))
        (.node
          (.node (.node (.leaf (-2716)) (.leaf (-275))) (.node (.leaf (-980)) (.leaf 1860)))
          (.node (.node (.leaf 547) (.leaf (-2557))) (.node (.leaf 4062) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (-1139)) (.leaf 6660)) (.node (.leaf (-1197)) (.leaf (-168))))
          (.node (.node (.leaf (-4076)) (.leaf (-6517))) (.node (.leaf 9590) (.leaf 0))))
        (.node
          (.node (.node (.leaf 3468) (.leaf 3516)) (.node (.leaf 2122) (.leaf 1151)))
          (.node (.node (.leaf (-1638)) (.leaf (-5795))) (.node (.leaf 2812) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-1694)) (.leaf (-8590)))
            (.node (.leaf (-4125)) (.leaf (-1984))))
          (.node (.node (.leaf 10927) (.leaf 12398)) (.node (.leaf (-5117)) (.leaf 0))))
        (.node
          (.node (.node (.leaf 8466) (.leaf (-7363))) (.node (.leaf (-8283)) (.leaf 1776644)))
          (.node (.node (.leaf 1295) (.leaf (-242))) (.node (.leaf 3315) (.leaf 0)))))))
def certETreeT0 : BTree (BTree Int) :=
  (.node
    (.node
      (.node
        (.node (.leaf certERow_0) (.leaf certERow_32))
        (.node (.leaf certERow_16) (.leaf certERow_48)))
      (.node
        (.node (.leaf certERow_8) (.leaf certERow_40))
        (.node (.leaf certERow_24) (.leaf (.leaf 0)))))
    (.node
      (.node
        (.node (.leaf certERow_4) (.leaf certERow_36))
        (.node (.leaf certERow_20) (.leaf certERow_52)))
      (.node
        (.node (.leaf certERow_12) (.leaf certERow_44))
        (.node (.leaf certERow_28) (.leaf (.leaf 0))))))
def certETreeT1 : BTree (BTree Int) :=
  (.node
    (.node
      (.node
        (.node (.leaf certERow_1) (.leaf certERow_33))
        (.node (.leaf certERow_17) (.leaf certERow_49)))
      (.node
        (.node (.leaf certERow_9) (.leaf certERow_41))
        (.node (.leaf certERow_25) (.leaf (.leaf 0)))))
    (.node
      (.node
        (.node (.leaf certERow_5) (.leaf certERow_37))
        (.node (.leaf certERow_21) (.leaf certERow_53)))
      (.node
        (.node (.leaf certERow_13) (.leaf certERow_45))
        (.node (.leaf certERow_29) (.leaf (.leaf 0))))))
def certETreeT2 : BTree (BTree Int) :=
  (.node
    (.node
      (.node
        (.node (.leaf certERow_2) (.leaf certERow_34))
        (.node (.leaf certERow_18) (.leaf certERow_50)))
      (.node
        (.node (.leaf certERow_10) (.leaf certERow_42))
        (.node (.leaf certERow_26) (.leaf (.leaf 0)))))
    (.node
      (.node
        (.node (.leaf certERow_6) (.leaf certERow_38))
        (.node (.leaf certERow_22) (.leaf certERow_54)))
      (.node
        (.node (.leaf certERow_14) (.leaf certERow_46))
        (.node (.leaf certERow_30) (.leaf (.leaf 0))))))
def certETreeT3 : BTree (BTree Int) :=
  (.node
    (.node
      (.node
        (.node (.leaf certERow_3) (.leaf certERow_35))
        (.node (.leaf certERow_19) (.leaf certERow_51)))
      (.node
        (.node (.leaf certERow_11) (.leaf certERow_43))
        (.node (.leaf certERow_27) (.leaf (.leaf 0)))))
    (.node
      (.node
        (.node (.leaf certERow_7) (.leaf certERow_39))
        (.node (.leaf certERow_23) (.leaf certERow_55)))
      (.node
        (.node (.leaf certERow_15) (.leaf certERow_47))
        (.node (.leaf certERow_31) (.leaf (.leaf 0))))))
def certETree : BTree (BTree Int) :=
  .node (.node certETreeT0 certETreeT2) (.node certETreeT1 certETreeT3)

def certGRow_0 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 491000000) (.leaf (-27241579)))
            (.node (.leaf 263349118) (.leaf 30391320)))
          (.node
            (.node (.leaf 115281348) (.leaf (-83060334)))
            (.node (.leaf 17932548) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-30000000)) (.leaf 35770188))
            (.node (.leaf 460000000) (.leaf (-2823146))))
          (.node
            (.node (.leaf (-46270013)) (.leaf (-58138553)))
            (.node (.leaf (-4578524)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 275179068) (.leaf 100965039))
            (.node (.leaf (-72376439)) (.leaf 218606940)))
          (.node
            (.node (.leaf (-168000000)) (.leaf (-11056626)))
            (.node (.leaf 24934499) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-3289200)) (.leaf (-85675873)))
            (.node (.leaf 105917114) (.leaf 157623201)))
          (.node
            (.node (.leaf (-7639734)) (.leaf 113049395))
            (.node (.leaf 346567180) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 332000000) (.leaf 18989711))
            (.node (.leaf 99850901) (.leaf (-27892426))))
          (.node
            (.node (.leaf (-34063877)) (.leaf 126381457))
            (.node (.leaf 165610862) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 19675988) (.leaf (-22487026)))
            (.node (.leaf 146898981) (.leaf (-61403684))))
          (.node
            (.node (.leaf 37118830) (.leaf (-57876273)))
            (.node (.leaf 73149539) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 59907617) (.leaf (-196000000)))
            (.node (.leaf (-42618828)) (.leaf 22650029)))
          (.node
            (.node (.leaf (-45772840)) (.leaf (-5253179)))
            (.node (.leaf 52821096) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 360572564) (.leaf (-44740273)))
            (.node (.leaf (-59194740)) (.leaf (-41844746))))
          (.node
            (.node (.leaf (-87193768)) (.leaf (-31407722)))
            (.node (.leaf 59922001) (.leaf 0)))))))
def certGRow_1 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 332000000) (.leaf (-8805943)))
            (.node (.leaf 221755770) (.leaf (-22878558))))
          (.node
            (.node (.leaf 258841228) (.leaf 11620373))
            (.node (.leaf (-46655544)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 33324012) (.leaf (-37238149)))
            (.node (.leaf 207101019) (.leaf (-9299936))))
          (.node (.node (.leaf 7962172) (.leaf 26426365)) (.node (.leaf (-18279553)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 338092383) (.leaf 87670449))
            (.node (.leaf 5616867) (.leaf 31897489)))
          (.node
            (.node (.leaf (-54227160)) (.leaf 70450209))
            (.node (.leaf 45450011) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 37446249) (.leaf (-105327913)))
            (.node (.leaf 32803051) (.leaf 10225010)))
          (.node (.node (.leaf 17468061) (.leaf 52618362)) (.node (.leaf 260219520) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 576641864) (.leaf 8420587))
            (.node (.leaf 209434400) (.leaf 49152417)))
          (.node (.node (.leaf 22910723) (.leaf (-6855430))) (.node (.leaf 68113191) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-32130217)) (.leaf 2791527))
            (.node (.leaf 275223083) (.leaf 10281376)))
          (.node (.node (.leaf 33124927) (.leaf 164939540)) (.node (.leaf 48962082) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 112147657) (.leaf 62229812))
            (.node (.leaf 24662415) (.leaf 63506429)))
          (.node
            (.node (.leaf (-121137263)) (.leaf 9442578))
            (.node (.leaf 21036867) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 243181648) (.leaf (-11075277)))
            (.node (.leaf 9103810) (.leaf (-2711755))))
          (.node
            (.node (.leaf (-14436855)) (.leaf (-91041460)))
            (.node (.leaf 175920834) (.leaf 0)))))))
def certGRow_2 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 275179068) (.leaf (-35542348)))
            (.node (.leaf 232016113) (.leaf 22965825)))
          (.node
            (.node (.leaf 138695737) (.leaf (-41483290)))
            (.node (.leaf 11583209) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-11580583)) (.leaf 40072795))
            (.node (.leaf 216859803) (.leaf (-18687734))))
          (.node
            (.node (.leaf (-43353133)) (.leaf (-26611497)))
            (.node (.leaf (-17229584)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 374704686) (.leaf 91450973))
            (.node (.leaf (-38997521)) (.leaf 110600888)))
          (.node
            (.node (.leaf (-80592724)) (.leaf 36248015))
            (.node (.leaf 43749808) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 9095519) (.leaf (-27339936)))
            (.node (.leaf 68119092) (.leaf 51799365)))
          (.node (.node (.leaf 25509756) (.leaf 85314076)) (.node (.leaf 289340985) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 338092383) (.leaf 8941939))
            (.node (.leaf 149749758) (.leaf (-9781734))))
          (.node
            (.node (.leaf (-14690780)) (.leaf 50203766))
            (.node (.leaf 101918601) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 10779821) (.leaf (-17400498)))
            (.node (.leaf 92112577) (.leaf (-9239859))))
          (.node (.node (.leaf 65767753) (.leaf 34945460)) (.node (.leaf 46577966) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 104000000) (.leaf (-44274825)))
            (.node (.leaf (-19621154)) (.leaf 51140001)))
          (.node
            (.node (.leaf (-49883518)) (.leaf (-30074810)))
            (.node (.leaf 52089112) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 256466892) (.leaf 9192424))
            (.node (.leaf (-35500253)) (.leaf (-25195577))))
          (.node
            (.node (.leaf (-65219692)) (.leaf (-40848010)))
            (.node (.leaf 93881483) (.leaf 0)))))))
def certGRow_3 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 59907617) (.leaf 8981039))
            (.node (.leaf 65435242) (.leaf 3103339)))
          (.node (.node (.leaf 91384311) (.leaf 3375803)) (.node (.leaf (-9734534)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 39773930) (.leaf 25400498))
            (.node (.leaf 57084372) (.leaf 10607504)))
          (.node (.node (.leaf 36000000) (.leaf 20228183)) (.node (.leaf (-7274578)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 104000000) (.leaf 33001474))
            (.node (.leaf 37322669) (.leaf 60470289)))
          (.node (.node (.leaf 3921346) (.leaf 34336997)) (.node (.leaf 21036482) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 40000000) (.leaf (-22611989)))
            (.node (.leaf (-8000000)) (.leaf 4581609)))
          (.node (.node (.leaf 13950286) (.leaf 1033717)) (.node (.leaf 75599430) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 112147657) (.leaf 21158380))
            (.node (.leaf 80660894) (.leaf 27165773)))
          (.node (.node (.leaf 30752553) (.leaf 15072323)) (.node (.leaf 9017165) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 15904481) (.leaf 44000000))
            (.node (.leaf 45880908) (.leaf (-2203519))))
          (.node (.node (.leaf 6167457) (.leaf 13641380)) (.node (.leaf 15875570) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 71000000) (.leaf 15135678))
            (.node (.leaf 16597904) (.leaf 26069400)))
          (.node (.node (.leaf 9353133) (.leaf 18005716)) (.node (.leaf 20243943) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 64471611) (.leaf 5618753))
            (.node (.leaf 5021646) (.leaf (-31055412))))
          (.node
            (.node (.leaf 23232584) (.leaf (-17348089)))
            (.node (.leaf 59353907) (.leaf 0)))))))
def certGRow_4 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-30000000)) (.leaf 233890258))
            (.node (.leaf (-61609585)) (.leaf 6279511)))
          (.node
            (.node (.leaf 88926184) (.leaf (-147859114)))
            (.node (.leaf 6817242) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 590854872) (.leaf (-88545979)))
            (.node (.leaf (-95805260)) (.leaf 207614532)))
          (.node (.node (.leaf 20106704) (.leaf 29873748)) (.node (.leaf 50931334) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-11580583)) (.leaf (-14672955)))
            (.node (.leaf 281288246) (.leaf 12094425)))
          (.node
            (.node (.leaf 100881170) (.leaf 41344188))
            (.node (.leaf (-4759792)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 219542573) (.leaf (-198448289)))
            (.node (.leaf (-41058253)) (.leaf (-82838554))))
          (.node
            (.node (.leaf 1863454) (.leaf (-89348238)))
            (.node (.leaf (-109731528)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 33324012) (.leaf (-19420990)))
            (.node (.leaf 2862695) (.leaf (-34379114))))
          (.node
            (.node (.leaf 331320732) (.leaf (-15875009)))
            (.node (.leaf (-76935898)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 178537004) (.leaf 18866061))
            (.node (.leaf 10266797) (.leaf (-39199526))))
          (.node
            (.node (.leaf (-119451240)) (.leaf (-50810835)))
            (.node (.leaf (-47240043)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 39773930) (.leaf (-80324127)))
            (.node (.leaf 58548592) (.leaf 10746550)))
          (.node (.node (.leaf 9299463) (.leaf 70246954)) (.node (.leaf (-14566412)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-60936123)) (.leaf 64546121))
            (.node (.leaf 288228982) (.leaf (-71838868))))
          (.node
            (.node (.leaf 102596418) (.leaf (-13538187)))
            (.node (.leaf 29652046) (.leaf 0)))))))
def certGRow_5 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 19675988) (.leaf 78593539))
            (.node (.leaf (-10108792)) (.leaf 17878189)))
          (.node (.node (.leaf 8801186) (.leaf (-75980023))) (.node (.leaf 98246445) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 178537004) (.leaf 2453832))
            (.node (.leaf 24696845) (.leaf 26836178)))
          (.node (.node (.leaf (-1875853)) (.leaf 16736382)) (.node (.leaf 27974736) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 10779821) (.leaf 6653783))
            (.node (.leaf 80791490) (.leaf 85473611)))
          (.node
            (.node (.leaf (-12784656)) (.leaf (-19507626)))
            (.node (.leaf 3707196) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 106832652) (.leaf 50382483))
            (.node (.leaf 11314903) (.leaf 401666)))
          (.node
            (.node (.leaf (-31141455)) (.leaf (-16673145)))
            (.node (.leaf (-75975)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-32130217)) (.leaf 22309207))
            (.node (.leaf (-12775495)) (.leaf (-39821877))))
          (.node (.node (.leaf 113766311) (.leaf 27180659)) (.node (.leaf 1928757) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 306298614) (.leaf 63820165))
            (.node (.leaf (-50893620)) (.leaf 8134597)))
          (.node
            (.node (.leaf (-28226524)) (.leaf (-134544133)))
            (.node (.leaf 11330324) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 15904481) (.leaf (-117385835)))
            (.node (.leaf (-735094)) (.leaf (-3606902))))
          (.node (.node (.leaf 44441215) (.leaf 58079325)) (.node (.leaf (-3140983)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 48163093) (.leaf (-23732186)))
            (.node (.leaf 49041098) (.leaf (-63892204))))
          (.node
            (.node (.leaf 37552336) (.leaf 67060628))
            (.node (.leaf (-41129069)) (.leaf 0)))))))
def certGRow_6 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-3289200)) (.leaf 150940787))
            (.node (.leaf (-14280432)) (.leaf (-22610155))))
          (.node
            (.node (.leaf 102247447) (.leaf (-48531851)))
            (.node (.leaf (-38857705)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 219542573) (.leaf (-14400600)))
            (.node (.leaf (-32892330)) (.leaf 71642426)))
          (.node (.node (.leaf 7049714) (.leaf 42743302)) (.node (.leaf 42706542) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 9095519) (.leaf (-15202237)))
            (.node (.leaf 188734519) (.leaf 18577514)))
          (.node (.node (.leaf 19216267) (.leaf 31398277)) (.node (.leaf 1056033) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 235231378) (.leaf (-38018943)))
            (.node (.leaf (-27265466)) (.leaf (-38806502))))
          (.node
            (.node (.leaf 24395717) (.leaf (-20613964)))
            (.node (.leaf (-42248562)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 37446249) (.leaf (-41630452)))
            (.node (.leaf 24824755) (.leaf 4853760)))
          (.node
            (.node (.leaf 174781036) (.leaf 12740393))
            (.node (.leaf (-46969090)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 106832652) (.leaf 17381247))
            (.node (.leaf 24080242) (.leaf (-1547548))))
          (.node
            (.node (.leaf (-30185565)) (.leaf (-10190102)))
            (.node (.leaf (-25923778)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 40000000) (.leaf 2095320))
            (.node (.leaf 39889716) (.leaf (-3191229))))
          (.node (.node (.leaf (-5801360)) (.leaf 61935363)) (.node (.leaf 16843823) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-9110406)) (.leaf 64139311))
            (.node (.leaf 83285037) (.leaf (-49096147))))
          (.node
            (.node (.leaf 68290866) (.leaf (-20386562)))
            (.node (.leaf 46040921) (.leaf 0)))))))
def certGRow_7 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 360572564) (.leaf (-81597874)))
            (.node (.leaf 255407929) (.leaf 31036534)))
          (.node
            (.node (.leaf 102233689) (.leaf (-132737399)))
            (.node (.leaf 14855944) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-60936123)) (.leaf 54972891))
            (.node (.leaf 351160156) (.leaf (-5648340))))
          (.node
            (.node (.leaf (-36719626)) (.leaf (-82563340)))
            (.node (.leaf (-19829501)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 256466892) (.leaf 102179040))
            (.node (.leaf (-101980618)) (.leaf 238739893)))
          (.node
            (.node (.leaf (-171354992)) (.leaf 13657039))
            (.node (.leaf 25993492) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-9110406)) (.leaf (-71002266)))
            (.node (.leaf 81331202) (.leaf 137047580)))
          (.node (.node (.leaf 2086597) (.leaf 87356026)) (.node (.leaf 340408052) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 243181648) (.leaf 5583147))
            (.node (.leaf 87984132) (.leaf (-10842584))))
          (.node
            (.node (.leaf (-61000000)) (.leaf 122258142))
            (.node (.leaf 164972766) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 48163093) (.leaf (-7868675)))
            (.node (.leaf 68655591) (.leaf (-24670234))))
          (.node
            (.node (.leaf 103156977) (.leaf (-92861582)))
            (.node (.leaf 36666269) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 64471611) (.leaf (-162491377)))
            (.node (.leaf (-76678137)) (.leaf 36756078)))
          (.node
            (.node (.leaf (-20990631)) (.leaf 19430964))
            (.node (.leaf 41319921) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 484358536) (.leaf (-58498596)))
            (.node (.leaf (-122348999)) (.leaf (-55183458))))
          (.node
            (.node (.leaf (-110230028)) (.leaf (-18811750)))
            (.node (.leaf 42884069) (.leaf 0)))))))
def certGRow_8 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 115281348) (.leaf 41463372))
            (.node (.leaf 105235551) (.leaf (-18574675))))
          (.node
            (.node (.leaf 318437928) (.leaf 35485123))
            (.node (.leaf (-48715211)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 88926184) (.leaf (-10896906)))
            (.node (.leaf 28372878) (.leaf 23904333)))
          (.node (.node (.leaf 44371699) (.leaf 47564718)) (.node (.leaf 19037123) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 138695737) (.leaf 24304659))
            (.node (.leaf 68795343) (.leaf 22155308)))
          (.node
            (.node (.leaf (-13209444)) (.leaf 66183295))
            (.node (.leaf 44778402) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 102247447) (.leaf (-84524609)))
            (.node (.leaf (-36159460)) (.leaf (-20551444))))
          (.node
            (.node (.leaf 37800300) (.leaf (-10020280)))
            (.node (.leaf 61484503) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 258841228) (.leaf (-2787216)))
            (.node (.leaf 161695725) (.leaf 57991335)))
          (.node
            (.node (.leaf 99000000) (.leaf 28221522))
            (.node (.leaf (-38521218)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 8801186) (.leaf 72484886))
            (.node (.leaf 117218715) (.leaf (-11037979))))
          (.node (.node (.leaf 11196072) (.leaf 79857798)) (.node (.leaf (-8343247)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 91384311) (.leaf 59478132))
            (.node (.leaf 38377268) (.leaf 50707964)))
          (.node
            (.node (.leaf (-52733662)) (.leaf 14363870))
            (.node (.leaf 35443368) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 102233689) (.leaf (-4842766)))
            (.node (.leaf 28297862) (.leaf (-32293420))))
          (.node
            (.node (.leaf 48406614) (.leaf (-57611967)))
            (.node (.leaf 127555326) (.leaf 0)))))))
def certGRow_9 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-34063877)) (.leaf 190854889))
            (.node (.leaf (-52170908)) (.leaf (-24892047))))
          (.node
            (.node (.leaf 99000000) (.leaf (-129000000)))
            (.node (.leaf (-16478782)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 331320732) (.leaf (-58996772)))
            (.node (.leaf (-69715103)) (.leaf 145183732)))
          (.node (.node (.leaf 30908834) (.leaf 50131555)) (.node (.leaf 55232041) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-14690780)) (.leaf (-23374539)))
            (.node (.leaf 230282285) (.leaf 4974413)))
          (.node (.node (.leaf 65246605) (.leaf 46336499)) (.node (.leaf 693184) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 174781036) (.leaf (-77262601)))
            (.node (.leaf (-40315699)) (.leaf (-89052906))))
          (.node
            (.node (.leaf 31593386) (.leaf (-53129196)))
            (.node (.leaf (-82026105)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 22910723) (.leaf (-11447112)))
            (.node (.leaf 28330208) (.leaf (-40838768))))
          (.node
            (.node (.leaf 316000000) (.leaf (-23524090)))
            (.node (.leaf (-100000000)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 113766311) (.leaf 16374617))
            (.node (.leaf (-9082563)) (.leaf (-10508376))))
          (.node
            (.node (.leaf (-93769972)) (.leaf (-64040994)))
            (.node (.leaf (-11925952)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 30752553) (.leaf (-44138620)))
            (.node (.leaf 62288555) (.leaf (-936176))))
          (.node (.node (.leaf 19164995) (.leaf 88432417)) (.node (.leaf 9558507) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-61000000)) (.leaf 64514877))
            (.node (.leaf 155027234) (.leaf (-63648228))))
          (.node (.node (.leaf 129000000) (.leaf 25940095)) (.node (.leaf 22927811) (.leaf 0)))))))
def certGRow_10 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-168000000)) (.leaf 7751388))
            (.node (.leaf (-173381172)) (.leaf 10267196)))
          (.node
            (.node (.leaf (-13209444)) (.leaf 80909021))
            (.node (.leaf (-11002235)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 100881170) (.leaf (-18525818)))
            (.node (.leaf (-42934499)) (.leaf (-48294804))))
          (.node
            (.node (.leaf 146196630) (.leaf 135341371))
            (.node (.leaf (-38288327)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-80592724)) (.leaf 30384848))
            (.node (.leaf 94887854) (.leaf (-109440933))))
          (.node (.node (.leaf 476301764) (.leaf 44207368)) (.node (.leaf 147628371) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 19216267) (.leaf (-30393267)))
            (.node (.leaf 8420992) (.leaf (-100725276))))
          (.node
            (.node (.leaf 10521067) (.leaf (-42507194)))
            (.node (.leaf (-47054614)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-54227160)) (.leaf 132437553))
            (.node (.leaf 12227676) (.leaf 1091477)))
          (.node
            (.node (.leaf 65246605) (.leaf (-184130443)))
            (.node (.leaf 35212137) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-12784656)) (.leaf 31076449))
            (.node (.leaf 34159413) (.leaf 83055911)))
          (.node
            (.node (.leaf (-81013976)) (.leaf 148343811))
            (.node (.leaf 84303023) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 3921346) (.leaf 179618543))
            (.node (.leaf 174888448) (.leaf (-9223326))))
          (.node
            (.node (.leaf 194393329) (.leaf (-36986736)))
            (.node (.leaf (-6341472)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-171354992)) (.leaf 19294792))
            (.node (.leaf 30383965) (.leaf 40031054)))
          (.node
            (.node (.leaf 259426299) (.leaf (-40709393)))
            (.node (.leaf 7734901) (.leaf 0)))))))
def certGRow_11 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-45772840)) (.leaf (-1816817)))
            (.node (.leaf (-38890091)) (.leaf 48116891)))
          (.node (.node (.leaf (-52733662)) (.leaf 18390008)) (.node (.leaf 2984984) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 9299463) (.leaf 63186304))
            (.node (.leaf 79569480) (.leaf (-1920605))))
          (.node
            (.node (.leaf 143815000) (.leaf 32388901))
            (.node (.leaf (-3423707)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-49883518)) (.leaf 39199449))
            (.node (.leaf 37006830) (.leaf 99560810)))
          (.node
            (.node (.leaf 194393329) (.leaf (-13275148)))
            (.node (.leaf 53417897) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-5801360)) (.leaf 19203106))
            (.node (.leaf 34423135) (.leaf 13938550)))
          (.node (.node (.leaf (-20387755)) (.leaf 27037758)) (.node (.leaf 8048718) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-121137263)) (.leaf 108587862))
            (.node (.leaf (-30413649)) (.leaf 2006967)))
          (.node (.node (.leaf 19164995) (.leaf 24120582)) (.node (.leaf 41934225) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 44441215) (.leaf 79922803))
            (.node (.leaf (-16173587)) (.leaf (-2146581))))
          (.node
            (.node (.leaf (-14891837)) (.leaf (-34384229)))
            (.node (.leaf 82041162) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 9353133) (.leaf (-11562126)))
            (.node (.leaf 66004745) (.leaf (-11880625))))
          (.node (.node (.leaf 320705714) (.leaf 8211357)) (.node (.leaf 47290641) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-20990631)) (.leaf 173376))
            (.node (.leaf (-17273532)) (.leaf (-50955465))))
          (.node
            (.node (.leaf 127195093) (.leaf 25708991))
            (.node (.leaf (-27562323)) (.leaf 0)))))))
def certGRow_12 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-46270013)) (.leaf (-8650737)))
            (.node (.leaf (-35965197)) (.leaf (-11182618))))
          (.node
            (.node (.leaf 44371699) (.leaf 58339029))
            (.node (.leaf (-10275986)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 20106704) (.leaf 32756859))
            (.node (.leaf 30965920) (.leaf 8521935)))
          (.node
            (.node (.leaf 199678212) (.leaf 81292255))
            (.node (.leaf (-5314272)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-43353133)) (.leaf 27210201))
            (.node (.leaf 65629502) (.leaf 25461031)))
          (.node (.node (.leaf 146196630) (.leaf 73354095)) (.node (.leaf 28738873) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 7049714) (.leaf (-8559456)))
            (.node (.leaf 1756057) (.leaf (-30224997))))
          (.node
            (.node (.leaf 14852576) (.leaf (-34840082)))
            (.node (.leaf (-26525626)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 7962172) (.leaf 97549725))
            (.node (.leaf 66402096) (.leaf 59557472)))
          (.node
            (.node (.leaf 30908834) (.leaf (-14859371)))
            (.node (.leaf 16218623) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-1875853)) (.leaf 91663003))
            (.node (.leaf 58451271) (.leaf 5955808)))
          (.node
            (.node (.leaf (-23558797)) (.leaf 39351043))
            (.node (.leaf 65122333) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 36000000) (.leaf 85083272))
            (.node (.leaf 101025004) (.leaf (-3294753))))
          (.node
            (.node (.leaf 143815000) (.leaf 18484159))
            (.node (.leaf (-11994620)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-36719626)) (.leaf 8468645))
            (.node (.leaf (-6504672)) (.leaf (-26645589))))
          (.node
            (.node (.leaf 153334281) (.leaf (-17584550)))
            (.node (.leaf 30820426) (.leaf 0)))))))
def certGRow_13 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 37118830) (.leaf (-50280155)))
            (.node (.leaf 115563554) (.leaf 53054552)))
          (.node (.node (.leaf 11196072) (.leaf 8653250)) (.node (.leaf 25284507) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-119451240)) (.leaf 42458133))
            (.node (.leaf (-43045649)) (.leaf (-32262417))))
          (.node
            (.node (.leaf (-23558797)) (.leaf (-69917109)))
            (.node (.leaf 55847909) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 65767753) (.leaf 1234202))
            (.node (.leaf (-110713825)) (.leaf (-22445307))))
          (.node
            (.node (.leaf (-81013976)) (.leaf 22323645))
            (.node (.leaf (-56835170)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-30185565)) (.leaf 61412419))
            (.node (.leaf 12804190) (.leaf (-18373005))))
          (.node (.node (.leaf 70793734) (.leaf 11860137)) (.node (.leaf 24684030) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 33124927) (.leaf (-63154294)))
            (.node (.leaf 21308864) (.leaf 6663762)))
          (.node (.node (.leaf (-93769972)) (.leaf 4981811)) (.node (.leaf 24839633) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-28226524)) (.leaf (-24021680)))
            (.node (.leaf 916350) (.leaf 17605945)))
          (.node
            (.node (.leaf 329755052) (.leaf 20984694))
            (.node (.leaf (-44964860)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 6167457) (.leaf (-478545)))
            (.node (.leaf (-65071628)) (.leaf 6628817)))
          (.node
            (.node (.leaf (-14891837)) (.leaf (-84610198)))
            (.node (.leaf 10948125) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 103156977) (.leaf 39316902))
            (.node (.leaf 24709100) (.leaf 13201567)))
          (.node
            (.node (.leaf (-114848474)) (.leaf (-4783373)))
            (.node (.leaf 24473980) (.leaf 0)))))))
def certGRow_14 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-7639734)) (.leaf 11916229))
            (.node (.leaf 6419400) (.leaf (-21014574))))
          (.node (.node (.leaf 37800300) (.leaf 13715591)) (.node (.leaf 39044880) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 1863454) (.leaf 11249803))
            (.node (.leaf (-7501814)) (.leaf 9127182)))
          (.node
            (.node (.leaf 14852576) (.leaf 42176015))
            (.node (.leaf (-29901605)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 25509756) (.leaf 11055952))
            (.node (.leaf 21601866) (.leaf (-3668893))))
          (.node (.node (.leaf 10521067) (.leaf 8263619)) (.node (.leaf 10997206) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 24395717) (.leaf 31542999))
            (.node (.leaf (-11293259)) (.leaf (-41761056))))
          (.node
            (.node (.leaf 218470950) (.leaf (-13260183)))
            (.node (.leaf 23519304) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 17468061) (.leaf 14272821))
            (.node (.leaf 50480782) (.leaf 14295236)))
          (.node
            (.node (.leaf 31593386) (.leaf (-15038476)))
            (.node (.leaf (-19763705)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-31141455)) (.leaf 16127362))
            (.node (.leaf (-25969968)) (.leaf (-12516943))))
          (.node
            (.node (.leaf 70793734) (.leaf (-2897435)))
            (.node (.leaf (-128182)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 13950286) (.leaf 23076544))
            (.node (.leaf 26900120) (.leaf 18070966)))
          (.node
            (.node (.leaf (-20387755)) (.leaf 55007803))
            (.node (.leaf (-24199666)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 2086597) (.leaf 59885408))
            (.node (.leaf 42367403) (.leaf (-19365151))))
          (.node (.node (.leaf 28874449) (.leaf 3647941)) (.node (.leaf 9153723) (.leaf 0)))))))
def certGRow_15 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-87193768)) (.leaf 30335005))
            (.node (.leaf (-116608038)) (.leaf (-24404575))))
          (.node
            (.node (.leaf 48406614) (.leaf 45567583))
            (.node (.leaf (-10831925)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 102596418) (.leaf 16792205))
            (.node (.leaf 58153937) (.leaf (-45885965))))
          (.node
            (.node (.leaf 153334281) (.leaf 145079549))
            (.node (.leaf (-27753896)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-65219692)) (.leaf 42029526))
            (.node (.leaf 218711445) (.leaf 28331155)))
          (.node (.node (.leaf 259426299) (.leaf 61285413)) (.node (.leaf 79254857) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 68290866) (.leaf 9439876))
            (.node (.leaf 28586587) (.leaf (-43769013))))
          (.node
            (.node (.leaf 28874449) (.leaf (-41411026)))
            (.node (.leaf (-20195162)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-14436855)) (.leaf 133021159))
            (.node (.leaf 38020866) (.leaf 58838241)))
          (.node
            (.node (.leaf 129000000) (.leaf (-72945735)))
            (.node (.leaf 74767959) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 37552336) (.leaf 73656905))
            (.node (.leaf 40340806) (.leaf 85194207)))
          (.node
            (.node (.leaf (-114848474)) (.leaf (-2841305)))
            (.node (.leaf 121177279) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 23232584) (.leaf 97173464))
            (.node (.leaf 184483821) (.leaf (-43861044))))
          (.node
            (.node (.leaf 127195093) (.leaf 66939363))
            (.node (.leaf (-25088953)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-110230028)) (.leaf 27584040))
            (.node (.leaf (-53703316)) (.leaf (-31777895))))
          (.node
            (.node (.leaf 510435430) (.leaf (-48868507)))
            (.node (.leaf (-7610060)) (.leaf 0)))))))
def certGRow_16 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 263349118) (.leaf (-54569604)))
            (.node (.leaf 363223104) (.leaf 65654269)))
          (.node
            (.node (.leaf 105235551) (.leaf (-54992290)))
            (.node (.leaf 11296262) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-61609585)) (.leaf 41084714))
            (.node (.leaf 171222090) (.leaf 20594888)))
          (.node
            (.node (.leaf (-35965197)) (.leaf (-112766732)))
            (.node (.leaf (-7374806)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 232016113) (.leaf 79277108))
            (.node (.leaf (-56928372)) (.leaf 158682654)))
          (.node
            (.node (.leaf (-173381172)) (.leaf 8963857))
            (.node (.leaf (-5579127)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-14280432)) (.leaf (-42528450)))
            (.node (.leaf 44307715) (.leaf 76866182)))
          (.node (.node (.leaf 6419400) (.leaf 58236013)) (.node (.leaf 235123142) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 221755770) (.leaf (-17811396)))
            (.node (.leaf 128995255) (.leaf (-3353535))))
          (.node
            (.node (.leaf (-52170908)) (.leaf 102251336))
            (.node (.leaf 59973035) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-10108792)) (.leaf (-11747676)))
            (.node (.leaf 42569907) (.leaf (-58479535))))
          (.node (.node (.leaf 115563554) (.leaf 9449339)) (.node (.leaf 29886998) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 65435242) (.leaf (-117731004)))
            (.node (.leaf (-66000000)) (.leaf 37711333)))
          (.node
            (.node (.leaf (-38890091)) (.leaf (-43858786)))
            (.node (.leaf 52125979) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 255407929) (.leaf (-10443497)))
            (.node (.leaf (-42022295)) (.leaf (-38801447))))
          (.node
            (.node (.leaf (-116608038)) (.leaf 20478773))
            (.node (.leaf 69983968) (.leaf 0)))))))
def certGRow_17 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 99850901) (.leaf (-10850803)))
            (.node (.leaf 128995255) (.leaf (-31485602))))
          (.node
            (.node (.leaf 161695725) (.leaf 48752361))
            (.node (.leaf (-8342088)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 2862695) (.leaf (-9506308)))
            (.node (.leaf 75391586) (.leaf (-39746196))))
          (.node
            (.node (.leaf 66402096) (.leaf 78941672))
            (.node (.leaf (-31660918)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 149749758) (.leaf 42923493))
            (.node (.leaf 10099880) (.leaf 42697596)))
          (.node (.node (.leaf 12227676) (.leaf 53139212)) (.node (.leaf 72033629) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 24824755) (.leaf (-9142567)))
            (.node (.leaf (-8880950)) (.leaf (-14216236))))
          (.node (.node (.leaf 50480782) (.leaf 6629247)) (.node (.leaf 124860201) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 209434400) (.leaf 44637518))
            (.node (.leaf 229949992) (.leaf 33665237)))
          (.node
            (.node (.leaf 28330208) (.leaf (-5212920)))
            (.node (.leaf (-2325538)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-12775495)) (.leaf 65417722))
            (.node (.leaf 66084805) (.leaf 17878703)))
          (.node (.node (.leaf 21308864) (.leaf 31194984)) (.node (.leaf 16929627) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 80660894) (.leaf 36160971))
            (.node (.leaf 41000000) (.leaf 46486909)))
          (.node
            (.node (.leaf (-30413649)) (.leaf 43420709))
            (.node (.leaf 34449916) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 87984132) (.leaf 2512769))
            (.node (.leaf 3334081) (.leaf (-21014375))))
          (.node
            (.node (.leaf 38020866) (.leaf (-13663868)))
            (.node (.leaf 104745019) (.leaf 0)))))))
def certGRow_18 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-72376439)) (.leaf 176441972))
            (.node (.leaf (-56928372)) (.leaf (-25210247))))
          (.node
            (.node (.leaf 68795343) (.leaf (-44070918)))
            (.node (.leaf (-36340657)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 281288246) (.leaf (-24646844)))
            (.node (.leaf (-50614165)) (.leaf 175319371)))
          (.node (.node (.leaf 65629502) (.leaf 56513648)) (.node (.leaf 104500747) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-38997521)) (.leaf (-8665364)))
            (.node (.leaf 452032358) (.leaf 22406999)))
          (.node
            (.node (.leaf 94887854) (.leaf 55549118))
            (.node (.leaf (-95888516)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 188734519) (.leaf (-82888437)))
            (.node (.leaf (-23220196)) (.leaf (-64378435))))
          (.node
            (.node (.leaf 21601866) (.leaf (-14777973)))
            (.node (.leaf (-87354309)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 5616867) (.leaf (-37618918)))
            (.node (.leaf 10099880) (.leaf 19775634)))
          (.node
            (.node (.leaf 230282285) (.leaf (-44961696)))
            (.node (.leaf (-23320152)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 80791490) (.leaf 15996151))
            (.node (.leaf 19517709) (.leaf (-37163536))))
          (.node
            (.node (.leaf (-110713825)) (.leaf 45356439))
            (.node (.leaf 20085509) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 37322669) (.leaf 13659627))
            (.node (.leaf 134000000) (.leaf (-32870034))))
          (.node
            (.node (.leaf 37006830) (.leaf 41646689))
            (.node (.leaf (-25112351)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-101980618)) (.leaf 63389705))
            (.node (.leaf 82257930) (.leaf (-77358642))))
          (.node
            (.node (.leaf 218711445) (.leaf (-12626585)))
            (.node (.leaf 32468784) (.leaf 0)))))))
def certGRow_19 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-42618828)) (.leaf 38845006))
            (.node (.leaf (-66000000)) (.leaf (-12846923))))
          (.node
            (.node (.leaf 38377268) (.leaf 59273762))
            (.node (.leaf (-19098549)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 58548592) (.leaf 7860162))
            (.node (.leaf 23276104) (.leaf (-21352819))))
          (.node
            (.node (.leaf 101025004) (.leaf 106000000))
            (.node (.leaf (-7085509)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-19621154)) (.leaf 19380531))
            (.node (.leaf 134000000) (.leaf (-23631437))))
          (.node (.node (.leaf 174888448) (.leaf 42058328)) (.node (.leaf 11113002) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 39889716) (.leaf (-27262409)))
            (.node (.leaf 19427751) (.leaf (-21157984))))
          (.node
            (.node (.leaf 26900120) (.leaf (-9400771)))
            (.node (.leaf (-28237226)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 24662415) (.leaf 66519006))
            (.node (.leaf 41000000) (.leaf 48636253)))
          (.node
            (.node (.leaf 62288555) (.leaf (-67233268)))
            (.node (.leaf 46321974) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-735094)) (.leaf 17568533))
            (.node (.leaf 71799230) (.leaf 21776777)))
          (.node
            (.node (.leaf (-65071628)) (.leaf 121797577))
            (.node (.leaf 95000000) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 16597904) (.leaf 112407293))
            (.node (.leaf 177000000) (.leaf (-20954214))))
          (.node
            (.node (.leaf 66004745) (.leaf (-38513648)))
            (.node (.leaf (-30929627)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-76678137)) (.leaf 22854158))
            (.node (.leaf 6228182) (.leaf 9666445)))
          (.node
            (.node (.leaf 184483821) (.leaf (-41178755)))
            (.node (.leaf 28644199) (.leaf 0)))))))
def certGRow_20 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 460000000) (.leaf (-79097777)))
            (.node (.leaf 171222090) (.leaf 25516059)))
          (.node
            (.node (.leaf 28372878) (.leaf (-45145868)))
            (.node (.leaf 36520432) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-95805260)) (.leaf 151560870))
            (.node (.leaf 845865640) (.leaf (-68632207))))
          (.node
            (.node (.leaf 30965920) (.leaf 26461776))
            (.node (.leaf (-41622937)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 216859803) (.leaf 187119266))
            (.node (.leaf (-50614165)) (.leaf 409041340)))
          (.node
            (.node (.leaf (-42934499)) (.leaf (-54927071)))
            (.node (.leaf 16064903) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-32892330)) (.leaf (-25815716)))
            (.node (.leaf 177005165) (.leaf 280720354)))
          (.node
            (.node (.leaf (-7501814)) (.leaf 129602838))
            (.node (.leaf 549034961) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 207101019) (.leaf 124900893))
            (.node (.leaf 75391586) (.leaf (-8373905))))
          (.node
            (.node (.leaf (-69715103)) (.leaf 122749227))
            (.node (.leaf 315539533) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 24696845) (.leaf 86210362))
            (.node (.leaf 201858479) (.leaf (-57391207))))
          (.node
            (.node (.leaf (-43045649)) (.leaf (-250255328)))
            (.node (.leaf 195616468) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 57084372) (.leaf (-214123727)))
            (.node (.leaf 23276104) (.leaf 1920039)))
          (.node (.node (.leaf 79569480) (.leaf 44350328)) (.node (.leaf 45489574) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 351160156) (.leaf (-103862292)))
            (.node (.leaf (-182026893)) (.leaf (-97261274))))
          (.node
            (.node (.leaf 58153937) (.leaf (-12024926)))
            (.node (.leaf 12090240) (.leaf 0)))))))
def certGRow_21 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 146898981) (.leaf 20999834))
            (.node (.leaf 42569907) (.leaf (-19257026))))
          (.node
            (.node (.leaf 117218715) (.leaf 56035770))
            (.node (.leaf (-78178496)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 10266797) (.leaf 7218574))
            (.node (.leaf 201858479) (.leaf 1244681)))
          (.node (.node (.leaf 58451271) (.leaf 34232088)) (.node (.leaf 38723739) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 92112577) (.leaf 60047384))
            (.node (.leaf 19517709) (.leaf (-21062315))))
          (.node (.node (.leaf 34159413) (.leaf 42946902)) (.node (.leaf (-3693780)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 24080242) (.leaf (-105455538)))
            (.node (.leaf 86519087) (.leaf 34398368)))
          (.node
            (.node (.leaf (-25969968)) (.leaf 12829958))
            (.node (.leaf 86239311) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 275223083) (.leaf 35521338))
            (.node (.leaf 66084805) (.leaf 109927058)))
          (.node (.node (.leaf (-9082563)) (.leaf 9149658)) (.node (.leaf 95402279) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-50893620)) (.leaf 41993575))
            (.node (.leaf 389466032) (.leaf (-885124))))
          (.node (.node (.leaf 916350) (.leaf 168273449)) (.node (.leaf 75966764) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 45880908) (.leaf 150450195))
            (.node (.leaf 71799230) (.leaf (-1030274))))
          (.node
            (.node (.leaf (-16173587)) (.leaf (-22786634)))
            (.node (.leaf (-10285889)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 68655591) (.leaf (-3511084)))
            (.node (.leaf (-11290560)) (.leaf 4301246)))
          (.node
            (.node (.leaf 40340806) (.leaf (-82514291)))
            (.node (.leaf 125703515) (.leaf 0)))))))
def certGRow_22 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 105917114) (.leaf (-15594633)))
            (.node (.leaf 44307715) (.leaf 48164612)))
          (.node
            (.node (.leaf (-36159460)) (.leaf (-14319384)))
            (.node (.leaf 32978040) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-41058253)) (.leaf 53050969))
            (.node (.leaf 177005165) (.leaf (-3795544))))
          (.node (.node (.leaf 1756057) (.leaf (-8198004))) (.node (.leaf 21874996) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 68119092) (.leaf 66538518))
            (.node (.leaf (-23220196)) (.leaf 45257213)))
          (.node (.node (.leaf 8420992) (.leaf (-17711504))) (.node (.leaf 1431899) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-27265466)) (.leaf (-6616142)))
            (.node (.leaf 152292186) (.leaf 47414829)))
          (.node
            (.node (.leaf (-11293259)) (.leaf 54214418))
            (.node (.leaf 106845512) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 32803051) (.leaf 50354641))
            (.node (.leaf (-8880950)) (.leaf (-7440075))))
          (.node
            (.node (.leaf (-40315699)) (.leaf 54459496))
            (.node (.leaf 133728931) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 11314903) (.leaf 10966283))
            (.node (.leaf 86519087) (.leaf (-22173937))))
          (.node
            (.node (.leaf 12804190) (.leaf (-23096425)))
            (.node (.leaf 82638767) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-8000000)) (.leaf (-28992758)))
            (.node (.leaf 19427751) (.leaf (-20530692))))
          (.node
            (.node (.leaf 34423135) (.leaf (-18386598)))
            (.node (.leaf 16021194) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 81331202) (.leaf (-15154684)))
            (.node (.leaf (-54901525)) (.leaf (-10731851))))
          (.node (.node (.leaf 28586587) (.leaf 2910556)) (.node (.leaf (-45001474)) (.leaf 0)))))))
def certGRow_23 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-59194740)) (.leaf 176034440))
            (.node (.leaf (-42022295)) (.leaf 33877976)))
          (.node
            (.node (.leaf 28297862) (.leaf (-31353875)))
            (.node (.leaf 53635610) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 288228982) (.leaf (-107780178)))
            (.node (.leaf (-182026893)) (.leaf 116958544)))
          (.node
            (.node (.leaf (-6504672)) (.leaf 15935815))
            (.node (.leaf (-10608894)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-35500253)) (.leaf (-50305127)))
            (.node (.leaf 82257930) (.leaf (-93153398))))
          (.node (.node (.leaf 30383965) (.leaf 8682390)) (.node (.leaf (-2391491)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 83285037) (.leaf (-63294764)))
            (.node (.leaf (-54901525)) (.leaf (-83699912))))
          (.node
            (.node (.leaf 42367403) (.leaf (-48789422)))
            (.node (.leaf (-149229268)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 9103810) (.leaf (-41610450)))
            (.node (.leaf 3334081) (.leaf (-57664539))))
          (.node
            (.node (.leaf 155027234) (.leaf 1027176))
            (.node (.leaf (-131376021)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 49041098) (.leaf (-19629509)))
            (.node (.leaf (-11290560)) (.leaf (-36764015))))
          (.node (.node (.leaf 24709100) (.leaf 4853216)) (.node (.leaf (-71651971)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 5021646) (.leaf (-35965727)))
            (.node (.leaf 6228182) (.leaf 16370447)))
          (.node
            (.node (.leaf (-17273532)) (.leaf (-34261760)))
            (.node (.leaf 9543205) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-122348999)) (.leaf 65507304))
            (.node (.leaf 390324314) (.leaf (-9091333))))
          (.node
            (.node (.leaf (-53703316)) (.leaf (-18224862)))
            (.node (.leaf 25453630) (.leaf 0)))))))
def certGRow_24 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 17932548) (.leaf (-24625361)))
            (.node (.leaf 11296262) (.leaf 17253062)))
          (.node
            (.node (.leaf (-48715211)) (.leaf (-19740767)))
            (.node (.leaf 175549912) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 6817242) (.leaf 3467992))
            (.node (.leaf 36520432) (.leaf 6751471)))
          (.node
            (.node (.leaf (-10275986)) (.leaf (-22880874)))
            (.node (.leaf (-12302644)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 11583209) (.leaf 23588614))
            (.node (.leaf (-36340657)) (.leaf 27358275)))
          (.node
            (.node (.leaf (-11002235)) (.leaf (-38019766)))
            (.node (.leaf 19247382) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-38857705)) (.leaf 66196052))
            (.node (.leaf 32978040) (.leaf (-2348738))))
          (.node (.node (.leaf 39044880) (.leaf 8129167)) (.node (.leaf 34892753) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-46655544)) (.leaf 49581057))
            (.node (.leaf (-8342088)) (.leaf (-47177027))))
          (.node
            (.node (.leaf (-16478782)) (.leaf (-1622108)))
            (.node (.leaf 45608817) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 98246445) (.leaf 17116737))
            (.node (.leaf (-78178496)) (.leaf (-35306382))))
          (.node
            (.node (.leaf 25284507) (.leaf (-91716870)))
            (.node (.leaf 22917048) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-9734534)) (.leaf (-89968161)))
            (.node (.leaf (-19098549)) (.leaf 1120105)))
          (.node (.node (.leaf 2984984) (.leaf 20882801)) (.node (.leaf (-2747530)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 14855944) (.leaf (-22324845)))
            (.node (.leaf 53635610) (.leaf (-17909542))))
          (.node
            (.node (.leaf (-10831925)) (.leaf 91652876))
            (.node (.leaf (-63203130)) (.leaf 0)))))))
def certGRow_25 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 165610862) (.leaf (-107625461)))
            (.node (.leaf 59973035) (.leaf 61117735)))
          (.node
            (.node (.leaf (-38521218)) (.leaf 16059905))
            (.node (.leaf 45608817) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-76935898)) (.leaf 59986422))
            (.node (.leaf 315539533) (.leaf (-69771290))))
          (.node (.node (.leaf 16218623) (.leaf (-16441880))) (.node (.leaf 4112107) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 101918601) (.leaf 117083032))
            (.node (.leaf (-23320152)) (.leaf 127080902)))
          (.node
            (.node (.leaf 35212137) (.leaf (-7943437)))
            (.node (.leaf (-40498936)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-46969090)) (.leaf (-35793381)))
            (.node (.leaf 133728931) (.leaf 125826516)))
          (.node
            (.node (.leaf (-19763705)) (.leaf 87832830))
            (.node (.leaf 229786520) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 68113191) (.leaf 79461459))
            (.node (.leaf (-2325538)) (.leaf 11905896)))
          (.node
            (.node (.leaf (-100000000)) (.leaf 5416313))
            (.node (.leaf 370290222) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 1928757) (.leaf (-42948929)))
            (.node (.leaf 95402279) (.leaf 4807585)))
          (.node
            (.node (.leaf 24839633) (.leaf (-1256289)))
            (.node (.leaf 140753588) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 9017165) (.leaf (-42159599)))
            (.node (.leaf 46321974) (.leaf (-45227368))))
          (.node (.node (.leaf 41934225) (.leaf (-70723494))) (.node (.leaf 6783691) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 164972766) (.leaf (-21518070)))
            (.node (.leaf (-131376021)) (.leaf 2382589)))
          (.node
            (.node (.leaf 74767959) (.leaf (-71925701)))
            (.node (.leaf (-25679298)) (.leaf 0)))))))
def certGRow_26 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 24934499) (.leaf (-29539697)))
            (.node (.leaf (-5579127)) (.leaf (-23784036))))
          (.node (.node (.leaf 44778402) (.leaf 23642523)) (.node (.leaf 19247382) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-4759792)) (.leaf (-10897774)))
            (.node (.leaf 16064903) (.leaf (-105415363))))
          (.node
            (.node (.leaf 28738873) (.leaf 50156643))
            (.node (.leaf (-79269822)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 43749808) (.leaf 28683912))
            (.node (.leaf (-95888516)) (.leaf (-21427525))))
          (.node (.node (.leaf 147628371) (.leaf 19745903)) (.node (.leaf 341645674) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 1056033) (.leaf 40855489))
            (.node (.leaf 1431899) (.leaf (-23915543))))
          (.node
            (.node (.leaf 10997206) (.leaf (-12156803)))
            (.node (.leaf 68714259) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 45450011) (.leaf 129403854))
            (.node (.leaf 72033629) (.leaf (-4032915))))
          (.node (.node (.leaf 693184) (.leaf 4190004)) (.node (.leaf (-40498936)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 3707196) (.leaf 44778229))
            (.node (.leaf (-3693780)) (.leaf 54548534)))
          (.node
            (.node (.leaf (-56835170)) (.leaf (-5354259)))
            (.node (.leaf 10048622) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 21036482) (.leaf 54515642))
            (.node (.leaf 11113002) (.leaf 44484216)))
          (.node (.node (.leaf 53417897) (.leaf 53947276)) (.node (.leaf 85601205) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 25993492) (.leaf (-1867857)))
            (.node (.leaf (-2391491)) (.leaf 14388152)))
          (.node (.node (.leaf 79254857) (.leaf 20584818)) (.node (.leaf 11858522) (.leaf 0)))))))
def certGRow_27 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 52821096) (.leaf 14217937))
            (.node (.leaf 52125979) (.leaf 54708238)))
          (.node
            (.node (.leaf 35443368) (.leaf (-18895262)))
            (.node (.leaf (-2747530)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-14566412)) (.leaf 22460747))
            (.node (.leaf 45489574) (.leaf (-26229794))))
          (.node
            (.node (.leaf (-11994620)) (.leaf (-15926916)))
            (.node (.leaf 15192150) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 52089112) (.leaf 20916103))
            (.node (.leaf (-25112351)) (.leaf 34610307)))
          (.node
            (.node (.leaf (-6341472)) (.leaf (-4022860)))
            (.node (.leaf 85601205) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 16843823) (.leaf 14717333))
            (.node (.leaf 16021194) (.leaf 14954686)))
          (.node
            (.node (.leaf (-24199666)) (.leaf 56729748))
            (.node (.leaf 59420691) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 21036867) (.leaf 13072116))
            (.node (.leaf 34449916) (.leaf (-50003561))))
          (.node (.node (.leaf 9558507) (.leaf 52161049)) (.node (.leaf 6783691) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-3140983)) (.leaf (-6551753)))
            (.node (.leaf (-10285889)) (.leaf 3370166)))
          (.node
            (.node (.leaf 10948125) (.leaf (-27698382)))
            (.node (.leaf 19718283) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 20243943) (.leaf (-43554832)))
            (.node (.leaf (-30929627)) (.leaf (-3729538))))
          (.node (.node (.leaf 47290641) (.leaf (-949924))) (.node (.leaf 156132978) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 41319921) (.leaf (-1719703)))
            (.node (.leaf 9543205) (.leaf (-1341118))))
          (.node
            (.node (.leaf (-25088953)) (.leaf 19086202))
            (.node (.leaf 12435158) (.leaf 0)))))))
def certGRow_28 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-4578524)) (.leaf 88509015))
            (.node (.leaf (-7374806)) (.leaf 33102627)))
          (.node
            (.node (.leaf 19037123) (.leaf (-29515952)))
            (.node (.leaf (-12302644)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 50931334) (.leaf 12326994))
            (.node (.leaf (-41622937)) (.leaf 98121707)))
          (.node
            (.node (.leaf (-5314272)) (.leaf (-26197418)))
            (.node (.leaf 237566562) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-17229584)) (.leaf (-35430161)))
            (.node (.leaf 104500747) (.leaf (-33191950))))
          (.node
            (.node (.leaf (-38288327)) (.leaf 17021552))
            (.node (.leaf (-79269822)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 42706542) (.leaf (-42208932)))
            (.node (.leaf 21874996) (.leaf (-35150084))))
          (.node
            (.node (.leaf (-29901605)) (.leaf 8750468))
            (.node (.leaf (-90084055)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-18279553)) (.leaf (-62287008)))
            (.node (.leaf (-31660918)) (.leaf (-11109766))))
          (.node (.node (.leaf 55232041) (.leaf 35286163)) (.node (.leaf 4112107) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 27974736) (.leaf (-10419045)))
            (.node (.leaf 38723739) (.leaf (-37042495))))
          (.node
            (.node (.leaf 55847909) (.leaf 42692496))
            (.node (.leaf (-31226088)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-7274578)) (.leaf (-787805)))
            (.node (.leaf (-7085509)) (.leaf (-33487943))))
          (.node
            (.node (.leaf (-3423707)) (.leaf (-7927378)))
            (.node (.leaf 15192150) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-19829501)) (.leaf 18293658))
            (.node (.leaf (-10608894)) (.leaf (-22305369))))
          (.node (.node (.leaf (-27753896)) (.leaf 29194010)) (.node (.leaf 3145054) (.leaf 0)))))))
def certGRow_29 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 73149539) (.leaf (-37047628)))
            (.node (.leaf 29886998) (.leaf 49473641)))
          (.node (.node (.leaf (-8343247)) (.leaf 7400418)) (.node (.leaf 22917048) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-47240043)) (.leaf 50313072))
            (.node (.leaf 195616468) (.leaf (-38930026))))
          (.node
            (.node (.leaf 65122333) (.leaf 51846923))
            (.node (.leaf (-31226088)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 46577966) (.leaf 89248410))
            (.node (.leaf 20085509) (.leaf 81011121)))
          (.node (.node (.leaf 84303023) (.leaf 2813289)) (.node (.leaf 10048622) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-25923778)) (.leaf 15940982))
            (.node (.leaf 82638767) (.leaf 43131099)))
          (.node (.node (.leaf (-128182)) (.leaf 39436549)) (.node (.leaf 118319038) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 48962082) (.leaf 137619469))
            (.node (.leaf 16929627) (.leaf 24153729)))
          (.node (.node (.leaf (-11925952)) (.leaf 391511)) (.node (.leaf 140753588) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 11330324) (.leaf 15774235))
            (.node (.leaf 75966764) (.leaf 3817811)))
          (.node (.node (.leaf (-44964860)) (.leaf 861110)) (.node (.leaf 196961988) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 15875570) (.leaf 9631685))
            (.node (.leaf 95000000) (.leaf (-24993350))))
          (.node
            (.node (.leaf 82041162) (.leaf (-17413580)))
            (.node (.leaf 19718283) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 36666269) (.leaf (-19734339)))
            (.node (.leaf (-71651971)) (.leaf (-12056269))))
          (.node
            (.node (.leaf 121177279) (.leaf 16502120))
            (.node (.leaf (-12995609)) (.leaf 0)))))))
def certGRow_30 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 346567180) (.leaf (-142694873)))
            (.node (.leaf 235123142) (.leaf 23648903)))
          (.node
            (.node (.leaf 61484503) (.leaf (-50618189)))
            (.node (.leaf 34892753) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-109731528)) (.leaf 77807499))
            (.node (.leaf 549034961) (.leaf (-104126410))))
          (.node
            (.node (.leaf (-26525626)) (.leaf (-24008570)))
            (.node (.leaf (-90084055)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 289340985) (.leaf 182000000))
            (.node (.leaf (-87354309)) (.leaf 315531893)))
          (.node
            (.node (.leaf (-47054614)) (.leaf (-40413980)))
            (.node (.leaf 68714259) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-42248562)) (.leaf (-1462169)))
            (.node (.leaf 106845512) (.leaf 205438347)))
          (.node (.node (.leaf 23519304) (.leaf 130147567)) (.node (.leaf 596761468) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 260219520) (.leaf 67316088))
            (.node (.leaf 124860201) (.leaf (-47999601))))
          (.node
            (.node (.leaf (-82026105)) (.leaf 19528038))
            (.node (.leaf 229786520) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-75975)) (.leaf 10822674))
            (.node (.leaf 86239311) (.leaf (-5993008))))
          (.node
            (.node (.leaf 24684030) (.leaf (-146190570)))
            (.node (.leaf 118319038) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 75599430) (.leaf (-165852246)))
            (.node (.leaf (-28237226)) (.leaf 47003991)))
          (.node (.node (.leaf 8048718) (.leaf 22835438)) (.node (.leaf 59420691) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 340408052) (.leaf (-90228434)))
            (.node (.leaf (-149229268)) (.leaf (-49649164))))
          (.node
            (.node (.leaf (-20195162)) (.leaf (-7121798)))
            (.node (.leaf 67952616) (.leaf 0)))))))
def certGRow_31 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 59922001) (.leaf 15411386))
            (.node (.leaf 69983968) (.leaf (-39554481))))
          (.node
            (.node (.leaf 127555326) (.leaf 37321971))
            (.node (.leaf (-63203130)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 29652046) (.leaf (-8774473)))
            (.node (.leaf 12090240) (.leaf (-7422906))))
          (.node (.node (.leaf 30820426) (.leaf 28706677)) (.node (.leaf 3145054) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 93881483) (.leaf (-2000000)))
            (.node (.leaf 32468784) (.leaf 9543678)))
          (.node (.node (.leaf 7734901) (.leaf 47723340)) (.node (.leaf 11858522) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 46040921) (.leaf (-52934201)))
            (.node (.leaf (-45001474)) (.leaf (-1784548))))
          (.node (.node (.leaf 9153723) (.leaf 1335863)) (.node (.leaf 67952616) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 175920834) (.leaf (-16916103)))
            (.node (.leaf 104745019) (.leaf 75145526)))
          (.node
            (.node (.leaf 22927811) (.leaf (-16852423)))
            (.node (.leaf (-25679298)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-41129069)) (.leaf 18619809))
            (.node (.leaf 125703515) (.leaf 14351829)))
          (.node
            (.node (.leaf 24473980) (.leaf 119548723))
            (.node (.leaf (-12995609)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 59353907) (.leaf 89163797))
            (.node (.leaf 28644199) (.leaf 34048653)))
          (.node
            (.node (.leaf (-27562323)) (.leaf (-1281736)))
            (.node (.leaf 12435158) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 42884069) (.leaf 7254723))
            (.node (.leaf 25453630) (.leaf (-5637349))))
          (.node
            (.node (.leaf (-7610060)) (.leaf (-61647160)))
            (.node (.leaf 185922964) (.leaf 0)))))))
def certGRow_32 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-27241579)) (.leaf 277833936))
            (.node (.leaf (-54569604)) (.leaf (-3867592))))
          (.node
            (.node (.leaf 41463372) (.leaf (-66235531)))
            (.node (.leaf (-24625361)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 233890258) (.leaf (-41994905)))
            (.node (.leaf (-79097777)) (.leaf 139763711)))
          (.node (.node (.leaf (-8650737)) (.leaf 46855672)) (.node (.leaf 88509015) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-35542348)) (.leaf (-36000000)))
            (.node (.leaf 176441972) (.leaf (-37579417))))
          (.node (.node (.leaf 7751388) (.leaf 7119314)) (.node (.leaf (-29539697)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 150940787) (.leaf (-39058076)))
            (.node (.leaf (-15594633)) (.leaf (-73438283))))
          (.node
            (.node (.leaf 11916229) (.leaf (-34210549)))
            (.node (.leaf (-142694873)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-8805943)) (.leaf (-39569839)))
            (.node (.leaf (-10850803)) (.leaf (-12038404))))
          (.node
            (.node (.leaf 190854889) (.leaf 36985266))
            (.node (.leaf (-107625461)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 78593539) (.leaf 24851794))
            (.node (.leaf 20999834) (.leaf (-37705118))))
          (.node
            (.node (.leaf (-50280155)) (.leaf (-30343396)))
            (.node (.leaf (-37047628)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 8981039) (.leaf (-23987007)))
            (.node (.leaf 38845006) (.leaf (-5196457))))
          (.node (.node (.leaf (-1816817)) (.leaf 56523549)) (.node (.leaf 14217937) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-81597874)) (.leaf 61200988))
            (.node (.leaf 176034440) (.leaf (-51059630))))
          (.node (.node (.leaf 30335005) (.leaf 16463524)) (.node (.leaf 15411386) (.leaf 0)))))))
def certGRow_33 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 18989711) (.leaf (-39569839)))
            (.node (.leaf (-17811396)) (.leaf 19714516)))
          (.node (.node (.leaf (-2787216)) (.leaf 30326465)) (.node (.leaf 49581057) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-19420990)) (.leaf 26371647))
            (.node (.leaf 124900893) (.leaf (-39276708))))
          (.node
            (.node (.leaf 97549725) (.leaf 71890106))
            (.node (.leaf (-62287008)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 8941939) (.leaf 82000000))
            (.node (.leaf (-37618918)) (.leaf 57236875)))
          (.node (.node (.leaf 132437553) (.leaf 2483299)) (.node (.leaf 129403854) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-41630452)) (.leaf 32360244))
            (.node (.leaf 50354641) (.leaf 2126133)))
          (.node
            (.node (.leaf 14272821) (.leaf (-14790324)))
            (.node (.leaf 67316088) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 8420587) (.leaf 216503180))
            (.node (.leaf 44637518) (.leaf 33129603)))
          (.node
            (.node (.leaf (-11447112)) (.leaf 12285031))
            (.node (.leaf 79461459) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 22309207) (.leaf 85824828))
            (.node (.leaf 35521338) (.leaf 7711071)))
          (.node
            (.node (.leaf (-63154294)) (.leaf (-59259069)))
            (.node (.leaf 137619469) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 21158380) (.leaf 15218685))
            (.node (.leaf 66519006) (.leaf 9112817)))
          (.node (.node (.leaf 108587862) (.leaf 55763947)) (.node (.leaf 13072116) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 5583147) (.leaf (-29222546)))
            (.node (.leaf (-41610450)) (.leaf (-25907904))))
          (.node
            (.node (.leaf 133021159) (.leaf 32485922))
            (.node (.leaf (-16916103)) (.leaf 0)))))))
def certGRow_34 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 100965039) (.leaf (-36000000)))
            (.node (.leaf 79277108) (.leaf 40870397)))
          (.node (.node (.leaf 24304659) (.leaf 1630580)) (.node (.leaf 23588614) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-14672955)) (.leaf 38376652))
            (.node (.leaf 187119266) (.leaf (-20948141))))
          (.node (.node (.leaf 27210201) (.leaf 3131755)) (.node (.leaf (-35430161)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 91450973) (.leaf 111000000))
            (.node (.leaf (-8665364)) (.leaf 108977150)))
          (.node (.node (.leaf 30384848) (.leaf (-7651634))) (.node (.leaf 28683912) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-15202237)) (.leaf (-18870267)))
            (.node (.leaf 66538518) (.leaf 58190406)))
          (.node (.node (.leaf 11055952) (.leaf 30854474)) (.node (.leaf 182000000) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 87670449) (.leaf 82000000))
            (.node (.leaf 42923493) (.leaf 10000000)))
          (.node
            (.node (.leaf (-23374539)) (.leaf 13643081))
            (.node (.leaf 117083032) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 6653783) (.leaf 36104212))
            (.node (.leaf 60047384) (.leaf (-14133532))))
          (.node (.node (.leaf 1234202) (.leaf (-34000399))) (.node (.leaf 89248410) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 33001474) (.leaf (-29435525)))
            (.node (.leaf 19380531) (.leaf 14040621)))
          (.node (.node (.leaf 39199449) (.leaf 14491436)) (.node (.leaf 20916103) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 102179040) (.leaf (-30965264)))
            (.node (.leaf (-50305127)) (.leaf (-30616107))))
          (.node
            (.node (.leaf 42029526) (.leaf (-2961596)))
            (.node (.leaf (-2000000)) (.leaf 0)))))))
def certGRow_35 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-196000000)) (.leaf (-23987007)))
            (.node (.leaf (-117731004)) (.leaf (-55955757))))
          (.node
            (.node (.leaf 59478132) (.leaf 220603065))
            (.node (.leaf (-89968161)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-80324127)) (.leaf 41452482))
            (.node (.leaf (-214123727)) (.leaf (-111378126))))
          (.node (.node (.leaf 85083272) (.leaf 143498780)) (.node (.leaf (-787805)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-44274825)) (.leaf (-29435525)))
            (.node (.leaf 13659627) (.leaf (-266155254))))
          (.node (.node (.leaf 179618543) (.leaf 99537936)) (.node (.leaf 54515642) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 2095320) (.leaf (-12271279)))
            (.node (.leaf (-28992758)) (.leaf (-145218701))))
          (.node
            (.node (.leaf 23076544) (.leaf (-84096845)))
            (.node (.leaf (-165852246)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 62229812) (.leaf 15218685))
            (.node (.leaf 36160971) (.leaf 187272401)))
          (.node
            (.node (.leaf (-44138620)) (.leaf (-121155383)))
            (.node (.leaf (-42159599)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-117385835)) (.leaf 77053490))
            (.node (.leaf 150450195) (.leaf 112246030)))
          (.node (.node (.leaf (-478545)) (.leaf 361335459)) (.node (.leaf 9631685) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 15135678) (.leaf 505786120))
            (.node (.leaf 112407293) (.leaf 36754704)))
          (.node
            (.node (.leaf (-11562126)) (.leaf (-25157201)))
            (.node (.leaf (-43554832)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-162491377)) (.leaf 50978619))
            (.node (.leaf (-35965727)) (.leaf 62728677)))
          (.node
            (.node (.leaf 97173464) (.leaf (-86542684)))
            (.node (.leaf 89163797) (.leaf 0)))))))
def certGRow_36 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 35770188) (.leaf (-41994905)))
            (.node (.leaf 41084714) (.leaf 34453754)))
          (.node (.node (.leaf (-10896906)) (.leaf 55379244)) (.node (.leaf 3467992) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-88545979)) (.leaf 257678386))
            (.node (.leaf 151560870) (.leaf (-61967997))))
          (.node (.node (.leaf 32756859) (.leaf 5765120)) (.node (.leaf 12326994) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 40072795) (.leaf 38376652))
            (.node (.leaf (-24646844)) (.leaf 185957051)))
          (.node
            (.node (.leaf (-18525818)) (.leaf 13364239))
            (.node (.leaf (-10897774)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-14400600)) (.leaf 52101156))
            (.node (.leaf 53050969) (.leaf 81918884)))
          (.node
            (.node (.leaf 11249803) (.leaf (-18032286)))
            (.node (.leaf 77807499) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-37238149)) (.leaf 26371647))
            (.node (.leaf (-9506308)) (.leaf 103683500)))
          (.node
            (.node (.leaf (-58996772)) (.leaf 69843204))
            (.node (.leaf 59986422) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 2453832) (.leaf 167389710))
            (.node (.leaf 7218574) (.leaf (-12185471))))
          (.node
            (.node (.leaf 42458133) (.leaf (-88985889)))
            (.node (.leaf 50313072) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 25400498) (.leaf 41452482))
            (.node (.leaf 7860162) (.leaf 26208403)))
          (.node (.node (.leaf 63186304) (.leaf 19659622)) (.node (.leaf 22460747) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 54972891) (.leaf (-22502138)))
            (.node (.leaf (-107780178)) (.leaf (-69569469))))
          (.node (.node (.leaf 16792205) (.leaf 33549068)) (.node (.leaf (-8774473)) (.leaf 0)))))))
def certGRow_37 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-22487026)) (.leaf 24851794))
            (.node (.leaf (-11747676)) (.leaf 25582933)))
          (.node (.node (.leaf 72484886) (.leaf 115029035)) (.node (.leaf 17116737) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 18866061) (.leaf 167389710))
            (.node (.leaf 86210362) (.leaf 3379296)))
          (.node
            (.node (.leaf 91663003) (.leaf 109899396))
            (.node (.leaf (-10419045)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-17400498)) (.leaf 36104212))
            (.node (.leaf 15996151) (.leaf 124987174)))
          (.node
            (.node (.leaf 31076449) (.leaf (-21501728)))
            (.node (.leaf 44778229) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 17381247) (.leaf (-780740)))
            (.node (.leaf 10966283) (.leaf (-28735955))))
          (.node
            (.node (.leaf 16127362) (.leaf (-109050917)))
            (.node (.leaf 10822674) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 2791527) (.leaf 85824828))
            (.node (.leaf 65417722) (.leaf 139707883)))
          (.node
            (.node (.leaf 16374617) (.leaf 42295214))
            (.node (.leaf (-42948929)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 63820165) (.leaf 332861200))
            (.node (.leaf 41993575) (.leaf (-8102741))))
          (.node
            (.node (.leaf (-24021680)) (.leaf (-134994018)))
            (.node (.leaf 15774235) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 44000000) (.leaf 77053490))
            (.node (.leaf 17568533) (.leaf 84055412)))
          (.node
            (.node (.leaf 79922803) (.leaf 168451422))
            (.node (.leaf (-6551753)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-7868675)) (.leaf (-66416275)))
            (.node (.leaf (-19629509)) (.leaf (-126776961))))
          (.node (.node (.leaf 73656905) (.leaf 68028750)) (.node (.leaf 18619809) (.leaf 0)))))))
def certGRow_38 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-85675873)) (.leaf (-39058076)))
            (.node (.leaf (-42528450)) (.leaf (-53008541))))
          (.node
            (.node (.leaf (-84524609)) (.leaf 16673927))
            (.node (.leaf 66196052) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-198448289)) (.leaf 52101156))
            (.node (.leaf (-25815716)) (.leaf (-156128494))))
          (.node
            (.node (.leaf (-8559456)) (.leaf 45232874))
            (.node (.leaf (-42208932)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-27339936)) (.leaf (-18870267)))
            (.node (.leaf (-82888437)) (.leaf (-1783006))))
          (.node
            (.node (.leaf (-30393267)) (.leaf (-7212692)))
            (.node (.leaf 40855489) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-38018943)) (.leaf 378085020))
            (.node (.leaf (-6616142)) (.leaf 8232444)))
          (.node (.node (.leaf 31542999) (.leaf 39519812)) (.node (.leaf (-1462169)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-105327913)) (.leaf 32360244))
            (.node (.leaf (-9142567)) (.leaf (-38328354))))
          (.node
            (.node (.leaf (-77262601)) (.leaf 14096838))
            (.node (.leaf (-35793381)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 50382483) (.leaf (-780740)))
            (.node (.leaf (-105455538)) (.leaf 63649983)))
          (.node
            (.node (.leaf 61412419) (.leaf (-101833157)))
            (.node (.leaf 15940982) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-22611989)) (.leaf (-12271279)))
            (.node (.leaf (-27262409)) (.leaf (-33115531))))
          (.node (.node (.leaf 19203106) (.leaf (-3055573))) (.node (.leaf 14717333) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-71002266)) (.leaf 17873192))
            (.node (.leaf (-63294764)) (.leaf 19358560)))
          (.node
            (.node (.leaf 9439876) (.leaf 102648609))
            (.node (.leaf (-52934201)) (.leaf 0)))))))
def certGRow_39 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-44740273)) (.leaf 61200988))
            (.node (.leaf (-10443497)) (.leaf (-21228882))))
          (.node
            (.node (.leaf (-4842766)) (.leaf (-17968157)))
            (.node (.leaf (-22324845)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 64546121) (.leaf (-22502138)))
            (.node (.leaf (-103862292)) (.leaf 73149076)))
          (.node (.node (.leaf 8468645) (.leaf (-16521472))) (.node (.leaf 18293658) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 9192424) (.leaf (-30965264)))
            (.node (.leaf 63389705) (.leaf (-107024268))))
          (.node (.node (.leaf 19294792) (.leaf 83503225)) (.node (.leaf (-1867857)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 64139311) (.leaf 17873192))
            (.node (.leaf (-15154684)) (.leaf (-90148184))))
          (.node
            (.node (.leaf 59885408) (.leaf (-6546809)))
            (.node (.leaf (-90228434)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-11075277)) (.leaf (-29222546)))
            (.node (.leaf 2512769) (.leaf (-12903593))))
          (.node (.node (.leaf 64514877) (.leaf 2379154)) (.node (.leaf (-21518070)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-23732186)) (.leaf (-66416275)))
            (.node (.leaf (-3511084)) (.leaf 6140218)))
          (.node
            (.node (.leaf 39316902) (.leaf 41556051))
            (.node (.leaf (-19734339)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 5618753) (.leaf 50978619))
            (.node (.leaf 22854158) (.leaf (-35283149))))
          (.node
            (.node (.leaf 173376) (.leaf (-16577800)))
            (.node (.leaf (-1719703)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-58498596)) (.leaf 185241150))
            (.node (.leaf 65507304) (.leaf 1187748)))
          (.node (.node (.leaf 27584040) (.leaf (-20371926))) (.node (.leaf 7254723) (.leaf 0)))))))
def certGRow_40 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-83060334)) (.leaf (-66235531)))
            (.node (.leaf (-54992290)) (.leaf 11271335)))
          (.node
            (.node (.leaf 35485123) (.leaf 342632536))
            (.node (.leaf (-19740767)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-147859114)) (.leaf 55379244))
            (.node (.leaf (-45145868)) (.leaf (-158351772))))
          (.node
            (.node (.leaf 58339029) (.leaf 139163711))
            (.node (.leaf (-29515952)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-41483290)) (.leaf 1630580))
            (.node (.leaf (-44070918)) (.leaf (-76688048))))
          (.node (.node (.leaf 80909021) (.leaf (-4650359))) (.node (.leaf 23642523) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-48531851)) (.leaf 16673927))
            (.node (.leaf (-14319384)) (.leaf (-28858841))))
          (.node
            (.node (.leaf 13715591) (.leaf (-31600733)))
            (.node (.leaf (-50618189)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 11620373) (.leaf 30326465))
            (.node (.leaf 48752361) (.leaf 134495445)))
          (.node
            (.node (.leaf (-129000000)) (.leaf (-44342931)))
            (.node (.leaf 16059905) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-75980023)) (.leaf 115029035))
            (.node (.leaf 56035770) (.leaf 53902616)))
          (.node (.node (.leaf 8653250) (.leaf 147264365)) (.node (.leaf 7400418) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 3375803) (.leaf 220603065))
            (.node (.leaf 59273762) (.leaf 40144344)))
          (.node
            (.node (.leaf 18390008) (.leaf 12394341))
            (.node (.leaf (-18895262)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-132737399)) (.leaf (-17968157)))
            (.node (.leaf (-31353875)) (.leaf 14492573)))
          (.node
            (.node (.leaf 45567583) (.leaf (-68175804)))
            (.node (.leaf 37321971) (.leaf 0)))))))
def certGRow_41 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 126381457) (.leaf 36985266))
            (.node (.leaf 102251336) (.leaf 72223958)))
          (.node
            (.node (.leaf 28221522) (.leaf (-44342931)))
            (.node (.leaf (-1622108)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-15875009)) (.leaf 69843204))
            (.node (.leaf 122749227) (.leaf 38474025)))
          (.node
            (.node (.leaf (-14859371)) (.leaf (-51889028)))
            (.node (.leaf 35286163) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 50203766) (.leaf 13643081))
            (.node (.leaf (-44961696)) (.leaf 181722916)))
          (.node
            (.node (.leaf (-184130443)) (.leaf (-8027468)))
            (.node (.leaf 4190004) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 12740393) (.leaf 14096838))
            (.node (.leaf 54459496) (.leaf 126367976)))
          (.node
            (.node (.leaf (-15038476)) (.leaf 61119625))
            (.node (.leaf 19528038) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-6855430)) (.leaf 12285031))
            (.node (.leaf (-5212920)) (.leaf 35064139)))
          (.node
            (.node (.leaf (-23524090)) (.leaf 343525310))
            (.node (.leaf 5416313) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 27180659) (.leaf 42295214))
            (.node (.leaf 9149658) (.leaf (-98796505))))
          (.node (.node (.leaf 4981811) (.leaf (-118500235))) (.node (.leaf 391511) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 15072323) (.leaf (-121155383)))
            (.node (.leaf (-67233268)) (.leaf (-16035974))))
          (.node (.node (.leaf 24120582) (.leaf 19159294)) (.node (.leaf 52161049) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 122258142) (.leaf 2379154))
            (.node (.leaf 1027176) (.leaf (-71267932))))
          (.node
            (.node (.leaf (-72945735)) (.leaf (-20279470)))
            (.node (.leaf (-16852423)) (.leaf 0)))))))
def certGRow_42 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-11056626)) (.leaf 7119314))
            (.node (.leaf 8963857) (.leaf (-15784073))))
          (.node
            (.node (.leaf 66183295) (.leaf (-4650359)))
            (.node (.leaf (-38019766)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 41344188) (.leaf 13364239))
            (.node (.leaf (-54927071)) (.leaf 27317217)))
          (.node (.node (.leaf 73354095) (.leaf 33075511)) (.node (.leaf 17021552) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 36248015) (.leaf (-7651634)))
            (.node (.leaf 55549118) (.leaf (-56823090))))
          (.node (.node (.leaf 44207368) (.leaf 171315774)) (.node (.leaf 19745903) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 31398277) (.leaf (-7212692)))
            (.node (.leaf (-17711504)) (.leaf (-79307939))))
          (.node
            (.node (.leaf 8263619) (.leaf (-30454461)))
            (.node (.leaf (-40413980)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 70450209) (.leaf 2483299))
            (.node (.leaf 53139212) (.leaf 30711713)))
          (.node
            (.node (.leaf 46336499) (.leaf (-8027468)))
            (.node (.leaf (-7943437)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-19507626)) (.leaf (-21501728)))
            (.node (.leaf 42946902) (.leaf 48185504)))
          (.node (.node (.leaf 22323645) (.leaf 54278672)) (.node (.leaf 2813289) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 34336997) (.leaf 99537936))
            (.node (.leaf 42058328) (.leaf (-9251670))))
          (.node
            (.node (.leaf (-13275148)) (.leaf (-31345355)))
            (.node (.leaf (-4022860)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 13657039) (.leaf 83503225))
            (.node (.leaf 8682390) (.leaf (-2914317))))
          (.node
            (.node (.leaf 61285413) (.leaf (-37453243)))
            (.node (.leaf 47723340) (.leaf 0)))))))
def certGRow_43 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-5253179)) (.leaf 56523549))
            (.node (.leaf (-43858786)) (.leaf (-38644832))))
          (.node (.node (.leaf 14363870) (.leaf 12394341)) (.node (.leaf 20882801) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 70246954) (.leaf 19659622))
            (.node (.leaf 44350328) (.leaf 45875279)))
          (.node (.node (.leaf 18484159) (.leaf 85516355)) (.node (.leaf (-7927378)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-30074810)) (.leaf 14491436))
            (.node (.leaf 41646689) (.leaf 102674425)))
          (.node
            (.node (.leaf (-36986736)) (.leaf (-31345355)))
            (.node (.leaf 53947276) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 61935363) (.leaf (-3055573)))
            (.node (.leaf (-18386598)) (.leaf (-70473526))))
          (.node
            (.node (.leaf 55007803) (.leaf (-52532700)))
            (.node (.leaf 22835438) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 9442578) (.leaf 55763947))
            (.node (.leaf 43420709) (.leaf 43879489)))
          (.node
            (.node (.leaf 88432417) (.leaf 19159294))
            (.node (.leaf (-70723494)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 58079325) (.leaf 168451422))
            (.node (.leaf (-22786634)) (.leaf 16055620)))
          (.node
            (.node (.leaf (-84610198)) (.leaf (-198967656)))
            (.node (.leaf (-17413580)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 18005716) (.leaf (-25157201)))
            (.node (.leaf (-38513648)) (.leaf 51907716)))
          (.node (.node (.leaf 8211357) (.leaf 382645422)) (.node (.leaf (-949924)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 19430964) (.leaf (-16577800)))
            (.node (.leaf (-34261760)) (.leaf (-125364573))))
          (.node (.node (.leaf 66939363) (.leaf 96568386)) (.node (.leaf (-1281736)) (.leaf 0)))))))
def certGRow_44 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-58138553)) (.leaf 46855672))
            (.node (.leaf (-112766732)) (.leaf (-10659827))))
          (.node
            (.node (.leaf 47564718) (.leaf 139163711))
            (.node (.leaf (-22880874)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 29873748) (.leaf 5765120))
            (.node (.leaf 26461776) (.leaf (-91696978))))
          (.node
            (.node (.leaf 81292255) (.leaf 247446446))
            (.node (.leaf (-26197418)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-26611497)) (.leaf 3131755))
            (.node (.leaf 56513648) (.leaf (-24402048))))
          (.node (.node (.leaf 135341371) (.leaf 33075511)) (.node (.leaf 50156643) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 42743302) (.leaf 45232874))
            (.node (.leaf (-8198004)) (.leaf (-60976715))))
          (.node
            (.node (.leaf 42176015) (.leaf (-44376507)))
            (.node (.leaf (-24008570)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 26426365) (.leaf 71890106))
            (.node (.leaf 78941672) (.leaf 64029696)))
          (.node
            (.node (.leaf 50131555) (.leaf (-51889028)))
            (.node (.leaf (-16441880)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 16736382) (.leaf 109899396))
            (.node (.leaf 34232088) (.leaf 98333555)))
          (.node
            (.node (.leaf (-69917109)) (.leaf 17350205))
            (.node (.leaf 51846923) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 20228183) (.leaf 143498780))
            (.node (.leaf 106000000) (.leaf 30828871)))
          (.node
            (.node (.leaf 32388901) (.leaf 85516355))
            (.node (.leaf (-15926916)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-82563340)) (.leaf (-16521472)))
            (.node (.leaf 15935815) (.leaf (-26916730))))
          (.node
            (.node (.leaf 145079549) (.leaf (-31004212)))
            (.node (.leaf 28706677) (.leaf 0)))))))
def certGRow_45 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-57876273)) (.leaf (-30343396)))
            (.node (.leaf 9449339) (.leaf (-16392463))))
          (.node
            (.node (.leaf 79857798) (.leaf 147264365))
            (.node (.leaf (-91716870)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-50810835)) (.leaf (-88985889)))
            (.node (.leaf (-250255328)) (.leaf (-55545848))))
          (.node (.node (.leaf 39351043) (.leaf 17350205)) (.node (.leaf 42692496) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 34945460) (.leaf (-34000399)))
            (.node (.leaf 45356439) (.leaf (-305520025))))
          (.node
            (.node (.leaf 148343811) (.leaf 54278672))
            (.node (.leaf (-5354259)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-10190102)) (.leaf (-101833157)))
            (.node (.leaf (-23096425)) (.leaf (-100839687))))
          (.node
            (.node (.leaf (-2897435)) (.leaf 42370463))
            (.node (.leaf (-146190570)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 164939540) (.leaf (-59259069)))
            (.node (.leaf 31194984) (.leaf 114584503)))
          (.node
            (.node (.leaf (-64040994)) (.leaf (-118500235)))
            (.node (.leaf (-1256289)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-134544133)) (.leaf (-134994018)))
            (.node (.leaf 168273449) (.leaf 35129617)))
          (.node (.node (.leaf 20984694) (.leaf 652950704)) (.node (.leaf 861110) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 13641380) (.leaf 361335459))
            (.node (.leaf 121797577) (.leaf (-11846026))))
          (.node
            (.node (.leaf (-34384229)) (.leaf (-198967656)))
            (.node (.leaf (-27698382)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-92861582)) (.leaf 41556051))
            (.node (.leaf 4853216) (.leaf 151251773)))
          (.node
            (.node (.leaf (-2841305)) (.leaf (-159265907)))
            (.node (.leaf 119548723) (.leaf 0)))))))
def certGRow_46 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 113049395) (.leaf (-34210549)))
            (.node (.leaf 58236013) (.leaf 5868955)))
          (.node
            (.node (.leaf (-10020280)) (.leaf (-31600733)))
            (.node (.leaf 8129167) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-89348238)) (.leaf (-18032286)))
            (.node (.leaf 129602838) (.leaf (-40651483))))
          (.node
            (.node (.leaf (-34840082)) (.leaf (-44376507)))
            (.node (.leaf 8750468) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 85314076) (.leaf 30854474))
            (.node (.leaf (-14777973)) (.leaf 71625896)))
          (.node
            (.node (.leaf (-42507194)) (.leaf (-30454461)))
            (.node (.leaf (-12156803)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-20613964)) (.leaf 39519812))
            (.node (.leaf 54214418) (.leaf 111676730)))
          (.node
            (.node (.leaf (-13260183)) (.leaf 183657270))
            (.node (.leaf 130147567) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 52618362) (.leaf (-14790324)))
            (.node (.leaf 6629247) (.leaf (-65256073))))
          (.node
            (.node (.leaf (-53129196)) (.leaf 61119625))
            (.node (.leaf 87832830) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-16673145)) (.leaf (-109050917)))
            (.node (.leaf 12829958) (.leaf (-25125158))))
          (.node (.node (.leaf 11860137) (.leaf 42370463)) (.node (.leaf 39436549) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 1033717) (.leaf (-84096845)))
            (.node (.leaf (-9400771)) (.leaf (-41532194))))
          (.node
            (.node (.leaf 27037758) (.leaf (-52532700)))
            (.node (.leaf 56729748) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 87356026) (.leaf (-6546809)))
            (.node (.leaf (-48789422)) (.leaf 20320539)))
          (.node
            (.node (.leaf (-41411026)) (.leaf (-30128306)))
            (.node (.leaf 1335863) (.leaf 0)))))))
def certGRow_47 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-31407722)) (.leaf 16463524))
            (.node (.leaf 20478773) (.leaf 5252421)))
          (.node
            (.node (.leaf (-57611967)) (.leaf (-68175804)))
            (.node (.leaf 91652876) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-13538187)) (.leaf 33549068))
            (.node (.leaf (-12024926)) (.leaf 73476252)))
          (.node
            (.node (.leaf (-17584550)) (.leaf (-31004212)))
            (.node (.leaf 29194010) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-40848010)) (.leaf (-2961596)))
            (.node (.leaf (-12626585)) (.leaf 46404737)))
          (.node
            (.node (.leaf (-40709393)) (.leaf (-37453243)))
            (.node (.leaf 20584818) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-20386562)) (.leaf 102648609))
            (.node (.leaf 2910556) (.leaf (-67553579))))
          (.node
            (.node (.leaf 3647941) (.leaf (-30128306)))
            (.node (.leaf (-7121798)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-91041460)) (.leaf 32485922))
            (.node (.leaf (-13663868)) (.leaf (-52613576))))
          (.node
            (.node (.leaf 25940095) (.leaf (-20279470)))
            (.node (.leaf (-71925701)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 67060628) (.leaf 68028750))
            (.node (.leaf (-82514291)) (.leaf (-35205116))))
          (.node
            (.node (.leaf (-4783373)) (.leaf (-159265907)))
            (.node (.leaf 16502120) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-17348089)) (.leaf (-86542684)))
            (.node (.leaf (-41178755)) (.leaf 22709209)))
          (.node (.node (.leaf 25708991) (.leaf 96568386)) (.node (.leaf 19086202) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-18811750)) (.leaf (-20371926)))
            (.node (.leaf (-18224862)) (.leaf (-66518245))))
          (.node
            (.node (.leaf (-48868507)) (.leaf 293828656))
            (.node (.leaf (-61647160)) (.leaf 0)))))))
def certGRow_48 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 30391320) (.leaf (-3867592)))
            (.node (.leaf 65654269) (.leaf 190256268)))
          (.node
            (.node (.leaf (-18574675)) (.leaf 11271335))
            (.node (.leaf 17253062) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 6279511) (.leaf 34453754))
            (.node (.leaf 25516059) (.leaf 1984011)))
          (.node
            (.node (.leaf (-11182618)) (.leaf (-10659827)))
            (.node (.leaf 33102627) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 22965825) (.leaf 40870397))
            (.node (.leaf (-25210247)) (.leaf 38114255)))
          (.node
            (.node (.leaf 10267196) (.leaf (-15784073)))
            (.node (.leaf (-23784036)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-22610155)) (.leaf (-53008541)))
            (.node (.leaf 48164612) (.leaf (-8468503))))
          (.node (.node (.leaf (-21014574)) (.leaf 5868955)) (.node (.leaf 23648903) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-22878558)) (.leaf 19714516))
            (.node (.leaf (-31485602)) (.leaf (-30992601))))
          (.node
            (.node (.leaf (-24892047)) (.leaf 72223958))
            (.node (.leaf 61117735) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 17878189) (.leaf 25582933))
            (.node (.leaf (-19257026)) (.leaf 13032984)))
          (.node
            (.node (.leaf 53054552) (.leaf (-16392463)))
            (.node (.leaf 49473641) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 3103339) (.leaf (-55955757)))
            (.node (.leaf (-12846923)) (.leaf (-8225785))))
          (.node
            (.node (.leaf 48116891) (.leaf (-38644832)))
            (.node (.leaf 54708238) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 31036534) (.leaf (-21228882)))
            (.node (.leaf 33877976) (.leaf (-18155915))))
          (.node
            (.node (.leaf (-24404575)) (.leaf 5252421))
            (.node (.leaf (-39554481)) (.leaf 0)))))))
def certGRow_49 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-27892426)) (.leaf (-12038404)))
            (.node (.leaf (-3353535)) (.leaf (-30992601))))
          (.node
            (.node (.leaf 57991335) (.leaf 134495445))
            (.node (.leaf (-47177027)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-34379114)) (.leaf 103683500))
            (.node (.leaf (-8373905)) (.leaf (-42386791))))
          (.node
            (.node (.leaf 59557472) (.leaf 64029696))
            (.node (.leaf (-11109766)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-9781734)) (.leaf 10000000))
            (.node (.leaf 19775634) (.leaf 26488851)))
          (.node (.node (.leaf 1091477) (.leaf 30711713)) (.node (.leaf (-4032915)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 4853760) (.leaf (-38328354)))
            (.node (.leaf (-7440075)) (.leaf (-6383893))))
          (.node
            (.node (.leaf 14295236) (.leaf (-65256073)))
            (.node (.leaf (-47999601)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 49152417) (.leaf 33129603))
            (.node (.leaf 33665237) (.leaf 246619188)))
          (.node
            (.node (.leaf (-40838768)) (.leaf 35064139))
            (.node (.leaf 11905896) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-39821877)) (.leaf 139707883))
            (.node (.leaf 109927058) (.leaf 4376407)))
          (.node (.node (.leaf 6663762) (.leaf 114584503)) (.node (.leaf 24153729) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 27165773) (.leaf 187272401))
            (.node (.leaf 48636253) (.leaf 46960619)))
          (.node (.node (.leaf 2006967) (.leaf 43879489)) (.node (.leaf (-50003561)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-10842584)) (.leaf (-12903593)))
            (.node (.leaf (-57664539)) (.leaf (-34575288))))
          (.node
            (.node (.leaf 58838241) (.leaf (-52613576)))
            (.node (.leaf 75145526) (.leaf 0)))))))
def certGRow_50 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 218606940) (.leaf (-37579417)))
            (.node (.leaf 158682654) (.leaf 38114255)))
          (.node
            (.node (.leaf 22155308) (.leaf (-76688048)))
            (.node (.leaf 27358275) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 12094425) (.leaf 185957051))
            (.node (.leaf 409041340) (.leaf (-26358560))))
          (.node
            (.node (.leaf 25461031) (.leaf (-24402048)))
            (.node (.leaf (-33191950)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 110600888) (.leaf 108977150))
            (.node (.leaf 22406999) (.leaf 591542646)))
          (.node
            (.node (.leaf (-109440933)) (.leaf (-56823090)))
            (.node (.leaf (-21427525)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 18577514) (.leaf (-1783006)))
            (.node (.leaf 45257213) (.leaf 321748227)))
          (.node
            (.node (.leaf (-3668893)) (.leaf 71625896))
            (.node (.leaf 315531893) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 31897489) (.leaf 57236875))
            (.node (.leaf 42697596) (.leaf 26488851)))
          (.node (.node (.leaf 4974413) (.leaf 181722916)) (.node (.leaf 127080902) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 85473611) (.leaf 124987174))
            (.node (.leaf (-21062315)) (.leaf (-96732068))))
          (.node
            (.node (.leaf (-22445307)) (.leaf (-305520025)))
            (.node (.leaf 81011121) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 60470289) (.leaf (-266155254)))
            (.node (.leaf (-23631437)) (.leaf 26569469)))
          (.node (.node (.leaf 99560810) (.leaf 102674425)) (.node (.leaf 34610307) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 238739893) (.leaf (-107024268)))
            (.node (.leaf (-93153398)) (.leaf (-170000000))))
          (.node (.node (.leaf 28331155) (.leaf 46404737)) (.node (.leaf 9543678) (.leaf 0)))))))
def certGRow_51 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 22650029) (.leaf (-5196457)))
            (.node (.leaf 37711333) (.leaf (-8225785))))
          (.node (.node (.leaf 50707964) (.leaf 40144344)) (.node (.leaf 1120105) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 10746550) (.leaf 26208403))
            (.node (.leaf 1920039) (.leaf 812252)))
          (.node
            (.node (.leaf (-3294753)) (.leaf 30828871))
            (.node (.leaf (-33487943)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 51140001) (.leaf 14040621))
            (.node (.leaf (-32870034)) (.leaf 26569469)))
          (.node
            (.node (.leaf (-9223326)) (.leaf (-9251670)))
            (.node (.leaf 44484216) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-3191229)) (.leaf (-33115531)))
            (.node (.leaf (-20530692)) (.leaf (-14320539))))
          (.node
            (.node (.leaf 18070966) (.leaf (-41532194)))
            (.node (.leaf 47003991) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 63506429) (.leaf 9112817))
            (.node (.leaf 46486909) (.leaf 46960619)))
          (.node
            (.node (.leaf (-936176)) (.leaf (-16035974)))
            (.node (.leaf (-45227368)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-3606902)) (.leaf 84055412))
            (.node (.leaf (-1030274)) (.leaf 7914317)))
          (.node
            (.node (.leaf 6628817) (.leaf (-11846026)))
            (.node (.leaf (-24993350)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 26069400) (.leaf 36754704))
            (.node (.leaf (-20954214)) (.leaf 81553922)))
          (.node
            (.node (.leaf (-11880625)) (.leaf 51907716))
            (.node (.leaf (-3729538)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 36756078) (.leaf (-35283149)))
            (.node (.leaf 16370447) (.leaf (-27000000))))
          (.node
            (.node (.leaf (-43861044)) (.leaf 22709209))
            (.node (.leaf 34048653) (.leaf 0)))))))
def certGRow_52 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-2823146)) (.leaf 139763711))
            (.node (.leaf 20594888) (.leaf 1984011)))
          (.node
            (.node (.leaf 23904333) (.leaf (-158351772)))
            (.node (.leaf 6751471) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 207614532) (.leaf (-61967997)))
            (.node (.leaf (-68632207)) (.leaf 373014854)))
          (.node (.node (.leaf 8521935) (.leaf (-91696978))) (.node (.leaf 98121707) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-18687734)) (.leaf (-20948141)))
            (.node (.leaf 175319371) (.leaf (-26358560))))
          (.node
            (.node (.leaf (-48294804)) (.leaf 27317217))
            (.node (.leaf (-105415363)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 71642426) (.leaf (-156128494)))
            (.node (.leaf (-3795544)) (.leaf (-116481755))))
          (.node
            (.node (.leaf 9127182) (.leaf (-40651483)))
            (.node (.leaf (-104126410)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-9299936)) (.leaf (-39276708)))
            (.node (.leaf (-39746196)) (.leaf (-42386791))))
          (.node
            (.node (.leaf 145183732) (.leaf 38474025))
            (.node (.leaf (-69771290)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 26836178) (.leaf 3379296))
            (.node (.leaf 1244681) (.leaf (-147635427))))
          (.node
            (.node (.leaf (-32262417)) (.leaf (-55545848)))
            (.node (.leaf (-38930026)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 10607504) (.leaf (-111378126)))
            (.node (.leaf (-21352819)) (.leaf 812252)))
          (.node
            (.node (.leaf (-1920605)) (.leaf 45875279))
            (.node (.leaf (-26229794)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-5648340)) (.leaf 73149076))
            (.node (.leaf 116958544) (.leaf (-85000000))))
          (.node
            (.node (.leaf (-45885965)) (.leaf 73476252))
            (.node (.leaf (-7422906)) (.leaf 0)))))))
def certGRow_53 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-61403684)) (.leaf (-37705118)))
            (.node (.leaf (-58479535)) (.leaf 13032984)))
          (.node
            (.node (.leaf (-11037979)) (.leaf 53902616))
            (.node (.leaf (-35306382)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-39199526)) (.leaf (-12185471)))
            (.node (.leaf (-57391207)) (.leaf (-147635427))))
          (.node (.node (.leaf 5955808) (.leaf 98333555)) (.node (.leaf (-37042495)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-9239859)) (.leaf (-14133532)))
            (.node (.leaf (-37163536)) (.leaf (-96732068))))
          (.node (.node (.leaf 83055911) (.leaf 48185504)) (.node (.leaf 54548534) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-1547548)) (.leaf 63649983))
            (.node (.leaf (-22173937)) (.leaf (-64844085))))
          (.node
            (.node (.leaf (-12516943)) (.leaf (-25125158)))
            (.node (.leaf (-5993008)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 10281376) (.leaf 7711071))
            (.node (.leaf 17878703) (.leaf 4376407)))
          (.node
            (.node (.leaf (-10508376)) (.leaf (-98796505)))
            (.node (.leaf 4807585) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 8134597) (.leaf (-8102741)))
            (.node (.leaf (-885124)) (.leaf 184833460)))
          (.node (.node (.leaf 17605945) (.leaf 35129617)) (.node (.leaf 3817811) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-2203519)) (.leaf 112246030))
            (.node (.leaf 21776777) (.leaf 7914317)))
          (.node (.node (.leaf (-2146581)) (.leaf 16055620)) (.node (.leaf 3370166) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-24670234)) (.leaf 6140218))
            (.node (.leaf (-36764015)) (.leaf 50000000)))
          (.node
            (.node (.leaf 85194207) (.leaf (-35205116)))
            (.node (.leaf 14351829) (.leaf 0)))))))
def certGRow_54 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 157623201) (.leaf (-73438283)))
            (.node (.leaf 76866182) (.leaf (-8468503))))
          (.node
            (.node (.leaf (-20551444)) (.leaf (-28858841)))
            (.node (.leaf (-2348738)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-82838554)) (.leaf 81918884))
            (.node (.leaf 280720354) (.leaf (-116481755))))
          (.node
            (.node (.leaf (-30224997)) (.leaf (-60976715)))
            (.node (.leaf (-35150084)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 51799365) (.leaf 58190406))
            (.node (.leaf (-64378435)) (.leaf 321748227)))
          (.node
            (.node (.leaf (-100725276)) (.leaf (-79307939)))
            (.node (.leaf (-23915543)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-38806502)) (.leaf 8232444))
            (.node (.leaf 47414829) (.leaf 335150576)))
          (.node
            (.node (.leaf (-41761056)) (.leaf 111676730))
            (.node (.leaf 205438347) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf 10225010) (.leaf 2126133))
            (.node (.leaf (-14216236)) (.leaf (-6383893))))
          (.node
            (.node (.leaf (-89052906)) (.leaf 126367976))
            (.node (.leaf 125826516) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 401666) (.leaf (-28735955)))
            (.node (.leaf 34398368) (.leaf (-64844085))))
          (.node
            (.node (.leaf (-18373005)) (.leaf (-100839687)))
            (.node (.leaf 43131099) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf 4581609) (.leaf (-145218701)))
            (.node (.leaf (-21157984)) (.leaf (-14320539))))
          (.node
            (.node (.leaf 13938550) (.leaf (-70473526)))
            (.node (.leaf 14954686) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf 137047580) (.leaf (-90148184)))
            (.node (.leaf (-83699912)) (.leaf (-7000000))))
          (.node
            (.node (.leaf (-43769013)) (.leaf (-67553579)))
            (.node (.leaf (-1784548)) (.leaf 0)))))))
def certGRow_55 : BTree Int :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-41844746)) (.leaf (-51059630)))
            (.node (.leaf (-38801447)) (.leaf (-18155915))))
          (.node
            (.node (.leaf (-32293420)) (.leaf 14492573))
            (.node (.leaf (-17909542)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-71838868)) (.leaf (-69569469)))
            (.node (.leaf (-97261274)) (.leaf (-85000000))))
          (.node
            (.node (.leaf (-26645589)) (.leaf (-26916730)))
            (.node (.leaf (-22305369)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-25195577)) (.leaf (-30616107)))
            (.node (.leaf (-77358642)) (.leaf (-170000000))))
          (.node (.node (.leaf 40031054) (.leaf (-2914317))) (.node (.leaf 14388152) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-49096147)) (.leaf 19358560))
            (.node (.leaf (-10731851)) (.leaf (-7000000))))
          (.node
            (.node (.leaf (-19365151)) (.leaf 20320539))
            (.node (.leaf (-49649164)) (.leaf 0))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (-2711755)) (.leaf (-25907904)))
            (.node (.leaf (-21014375)) (.leaf (-34575288))))
          (.node
            (.node (.leaf (-63648228)) (.leaf (-71267932)))
            (.node (.leaf 2382589) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-63892204)) (.leaf (-126776961)))
            (.node (.leaf 4301246) (.leaf 50000000)))
          (.node
            (.node (.leaf 13201567) (.leaf 151251773))
            (.node (.leaf (-12056269)) (.leaf 0)))))
      (.node
        (.node
          (.node
            (.node (.leaf (-31055412)) (.leaf 62728677))
            (.node (.leaf 9666445) (.leaf (-27000000))))
          (.node
            (.node (.leaf (-50955465)) (.leaf (-125364573)))
            (.node (.leaf (-1341118)) (.leaf 0))))
        (.node
          (.node
            (.node (.leaf (-55183458)) (.leaf 1187748))
            (.node (.leaf (-9091333)) (.leaf 153000000)))
          (.node
            (.node (.leaf (-31777895)) (.leaf (-66518245)))
            (.node (.leaf (-5637349)) (.leaf 0)))))))
def certGTreeT0 : BTree (BTree Int) :=
  (.node
    (.node
      (.node
        (.node (.leaf certGRow_0) (.leaf certGRow_32))
        (.node (.leaf certGRow_16) (.leaf certGRow_48)))
      (.node
        (.node (.leaf certGRow_8) (.leaf certGRow_40))
        (.node (.leaf certGRow_24) (.leaf (.leaf 0)))))
    (.node
      (.node
        (.node (.leaf certGRow_4) (.leaf certGRow_36))
        (.node (.leaf certGRow_20) (.leaf certGRow_52)))
      (.node
        (.node (.leaf certGRow_12) (.leaf certGRow_44))
        (.node (.leaf certGRow_28) (.leaf (.leaf 0))))))
def certGTreeT1 : BTree (BTree Int) :=
  (.node
    (.node
      (.node
        (.node (.leaf certGRow_1) (.leaf certGRow_33))
        (.node (.leaf certGRow_17) (.leaf certGRow_49)))
      (.node
        (.node (.leaf certGRow_9) (.leaf certGRow_41))
        (.node (.leaf certGRow_25) (.leaf (.leaf 0)))))
    (.node
      (.node
        (.node (.leaf certGRow_5) (.leaf certGRow_37))
        (.node (.leaf certGRow_21) (.leaf certGRow_53)))
      (.node
        (.node (.leaf certGRow_13) (.leaf certGRow_45))
        (.node (.leaf certGRow_29) (.leaf (.leaf 0))))))
def certGTreeT2 : BTree (BTree Int) :=
  (.node
    (.node
      (.node
        (.node (.leaf certGRow_2) (.leaf certGRow_34))
        (.node (.leaf certGRow_18) (.leaf certGRow_50)))
      (.node
        (.node (.leaf certGRow_10) (.leaf certGRow_42))
        (.node (.leaf certGRow_26) (.leaf (.leaf 0)))))
    (.node
      (.node
        (.node (.leaf certGRow_6) (.leaf certGRow_38))
        (.node (.leaf certGRow_22) (.leaf certGRow_54)))
      (.node
        (.node (.leaf certGRow_14) (.leaf certGRow_46))
        (.node (.leaf certGRow_30) (.leaf (.leaf 0))))))
def certGTreeT3 : BTree (BTree Int) :=
  (.node
    (.node
      (.node
        (.node (.leaf certGRow_3) (.leaf certGRow_35))
        (.node (.leaf certGRow_19) (.leaf certGRow_51)))
      (.node
        (.node (.leaf certGRow_11) (.leaf certGRow_43))
        (.node (.leaf certGRow_27) (.leaf (.leaf 0)))))
    (.node
      (.node
        (.node (.leaf certGRow_7) (.leaf certGRow_39))
        (.node (.leaf certGRow_23) (.leaf certGRow_55)))
      (.node
        (.node (.leaf certGRow_15) (.leaf certGRow_47))
        (.node (.leaf certGRow_31) (.leaf (.leaf 0))))))
def certGTree : BTree (BTree Int) :=
  .node (.node certGTreeT0 certGTreeT2) (.node certGTreeT1 certGTreeT3)

/-- Entry `(i, j)` of `certL`. -/
def certL (i j : Fin 56) : ℤ := (certLTree.get i.val).getD j.val 0

/-- Entry `(i, j)` of `certE`. -/
def certE (i j : Fin 56) : ℤ := (certETree.get i.val).get j.val

/-- Entry `(i, j)` of `certG`. -/
def certG (i j : Fin 56) : ℤ := (certGTree.get i.val).get j.val

private def dotList : List Int → List Int → Int → Int
  | x :: xs, y :: ys, acc => dotList xs ys (acc + x * y)
  | _, _, acc => acc

private def checkGRow (i : Nat) : Bool :=
  let li := certLTree.get i
  let ei := certETree.get i
  let gi := certGTree.get i
  (List.range 56).all fun j =>
    dotList li (certLTree.get j) 0 + ei.get j == gi.get j

private def checkERowDD (i : Nat) : Bool :=
  let ei := certETree.get i
  let off : Nat := (List.range 56).foldl (fun s j =>
    if j == i then s else s + (ei.get j).natAbs) 0
  (off : Int) ≤ ei.get i

private def checkERowSym (i : Nat) : Bool :=
  let ei := certETree.get i
  (List.range 56).all fun j => ei.get j == (certETree.get j).get i

private theorem checkG_c0 : (List.range' 0 4).all checkGRow = true := by decide
private theorem checkG_c1 : (List.range' 4 4).all checkGRow = true := by decide
private theorem checkG_c2 : (List.range' 8 4).all checkGRow = true := by decide
private theorem checkG_c3 : (List.range' 12 4).all checkGRow = true := by decide
private theorem checkG_c4 : (List.range' 16 4).all checkGRow = true := by decide
private theorem checkG_c5 : (List.range' 20 4).all checkGRow = true := by decide
private theorem checkG_c6 : (List.range' 24 4).all checkGRow = true := by decide
private theorem checkG_c7 : (List.range' 28 4).all checkGRow = true := by decide
private theorem checkG_c8 : (List.range' 32 4).all checkGRow = true := by decide
private theorem checkG_c9 : (List.range' 36 4).all checkGRow = true := by decide
private theorem checkG_c10 : (List.range' 40 4).all checkGRow = true := by decide
private theorem checkG_c11 : (List.range' 44 4).all checkGRow = true := by decide
private theorem checkG_c12 : (List.range' 48 4).all checkGRow = true := by decide
private theorem checkG_c13 : (List.range' 52 4).all checkGRow = true := by decide
private theorem checkE_dd_c0 : (List.range' 0 14).all checkERowDD = true := by decide
private theorem checkE_dd_c1 : (List.range' 14 14).all checkERowDD = true := by decide
private theorem checkE_dd_c2 : (List.range' 28 14).all checkERowDD = true := by decide
private theorem checkE_dd_c3 : (List.range' 42 14).all checkERowDD = true := by decide
private theorem checkE_sym_c0 : (List.range' 0 14).all checkERowSym = true := by decide
private theorem checkE_sym_c1 : (List.range' 14 14).all checkERowSym = true := by decide
private theorem checkE_sym_c2 : (List.range' 28 14).all checkERowSym = true := by decide
private theorem checkE_sym_c3 : (List.range' 42 14).all checkERowSym = true := by decide

private theorem checkG_all (i : Fin 56) : checkGRow i.val = true := by
  have hi : i.val < 56 := i.isLt
  have h : (List.range' (i.val / 4 * 4) 4).all checkGRow = true := by
    have hd : i.val / 4 < 14 := by omega
    interval_cases i.val / 4
    · exact checkG_c0
    · exact checkG_c1
    · exact checkG_c2
    · exact checkG_c3
    · exact checkG_c4
    · exact checkG_c5
    · exact checkG_c6
    · exact checkG_c7
    · exact checkG_c8
    · exact checkG_c9
    · exact checkG_c10
    · exact checkG_c11
    · exact checkG_c12
    · exact checkG_c13
  exact List.all_eq_true.mp h i.val (by
    rw [List.mem_range']; exact ⟨i.val % 4, by omega, by omega⟩)

private theorem checkE_dd_all (i : Fin 56) : checkERowDD i.val = true := by
  have hi : i.val < 56 := i.isLt
  have h : (List.range' (i.val / 14 * 14) 14).all checkERowDD = true := by
    have hd : i.val / 14 < 4 := by omega
    interval_cases i.val / 14
    · exact checkE_dd_c0
    · exact checkE_dd_c1
    · exact checkE_dd_c2
    · exact checkE_dd_c3
  exact List.all_eq_true.mp h i.val (by
    rw [List.mem_range']; exact ⟨i.val % 14, by omega, by omega⟩)

private theorem checkE_sym_all (i : Fin 56) : checkERowSym i.val = true := by
  have hi : i.val < 56 := i.isLt
  have h : (List.range' (i.val / 14 * 14) 14).all checkERowSym = true := by
    have hd : i.val / 14 < 4 := by omega
    interval_cases i.val / 14
    · exact checkE_sym_c0
    · exact checkE_sym_c1
    · exact checkE_sym_c2
    · exact checkE_sym_c3
  exact List.all_eq_true.mp h i.val (by
    rw [List.mem_range']; exact ⟨i.val % 14, by omega, by omega⟩)

theorem foldl_add_shift {α : Type*} (f : α → Int) (l : List α) (u : Int) :
    l.foldl (fun t r => t + f r) u = u + l.foldl (fun t r => t + f r) 0 := by
  induction l generalizing u with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (0 + f hd)]; ring

theorem foldl_add_shift_nat {α : Type*} (f : α → Nat) (l : List α) (u : Nat) :
    l.foldl (fun t r => t + f r) u = u + l.foldl (fun t r => t + f r) 0 := by
  induction l generalizing u with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (0 + f hd)]; omega

theorem certG_eq_LLt_add_E (i j : Fin 56) :
    certG i j = (∑ r : Fin 56, certL i r * certL j r) + certE i j := by
  have hrow := checkG_all i
  unfold checkGRow at hrow
  have hj := List.all_eq_true.mp hrow j.val (List.mem_range.mpr j.isLt)
  have heq : dotList (certLTree.get i.val) (certLTree.get j.val) 0 + certE i j = certG i j :=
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
  have hlenL : ∀ m : Fin 56, (certLTree.get m.val).length ≤ 56 := by decide
  have hd := hgen 56 (certLTree.get i.val) (certLTree.get j.val) 0 (hlenL i) (hlenL j)
  rw [zero_add] at hd
  have hfe : (List.range 56).foldl
      (fun s r => s + (certLTree.get i.val).getD r 0 * (certLTree.get j.val).getD r 0) 0 =
      ∑ r : Fin 56, certL i r * certL j r :=
    foldl_range_congr _ _ (by omega) fun r hr => by
      simp [certL, Nat.mod_eq_of_lt hr]
  rw [hd, hfe] at heq; exact heq.symm

theorem certE_sym (i j : Fin 56) : certE i j = certE j i := by
  have hrow := checkE_sym_all i
  unfold checkERowSym at hrow
  exact eq_of_beq (List.all_eq_true.mp hrow j.val (List.mem_range.mpr j.isLt))

theorem certE_dd (i : Fin 56) : ∑ j ∈ Finset.univ.erase i, |certE i j| ≤ certE i i := by
  have hrow := checkE_dd_all i
  unfold checkERowDD at hrow
  have hle : (((List.range 56).foldl
      (fun s j => if j == i.val then s else s + ((certETree.get i.val).get j).natAbs) 0 : Nat) :
      Int) ≤ certE i i := decide_eq_true_eq.mp hrow
  have hconv : ∀ (k : Nat) (hk : k ≤ 56) (s : Nat),
      (((List.range k).foldl (fun t j =>
        if j == i.val then t else t + ((certETree.get i.val).get j).natAbs) s : Nat) : Int) =
      (s : Int) + ∑ j ∈ (Finset.univ.filter fun j : Fin 56 => j.val < k).erase i, |certE i j| := by
    intro k; induction k with
    | zero => intro _ s; simp
    | succ k ih =>
      intro hk s
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hflt : Finset.univ.filter (fun j : Fin 56 => j.val < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter fun j : Fin 56 => j.val < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hflt]
      by_cases hki : k = i.val
      · have hfin : (⟨k, by omega⟩ : Fin 56) = i := Fin.ext hki
        split_ifs with hc
        · rw [hfin, Finset.erase_insert_eq_erase]
          exact ih (by omega) s
        · exact absurd (beq_iff_eq.mpr hki) hc
      · have hne : (⟨k, by omega⟩ : Fin 56) ≠ i := fun h => hki (congrArg Fin.val h)
        have hnotmem : (⟨k, by omega⟩ : Fin 56) ∉
            (Finset.univ.filter fun j : Fin 56 => j.val < k).erase i := by simp
        split_ifs with hc
        · exact absurd (beq_iff_eq.mp hc) hki
        · rw [Finset.erase_insert_of_ne hne, Finset.sum_insert hnotmem, Nat.cast_add,
            ih (by omega) s]
          change _ + (((certE i ⟨k, by omega⟩).natAbs : Nat) : Int) = _
          rw [Int.natCast_natAbs]; ring
  have h56 := hconv 56 le_rfl 0
  have huniv : Finset.univ.filter (fun j : Fin 56 => j.val < 56) = Finset.univ := by
    ext j; simp
  rw [huniv, Nat.cast_zero, zero_add] at h56
  linarith

end POVM10C4.GeneralPOVM10C4
