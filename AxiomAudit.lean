/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import POVM10C4
public import Palomar.Solution

@[expose] public section

-- Palomar challenge targets (Palomar/Solution.lean)
#print axioms POVM10C4Challenge.exists_strict_pure_state_IC_povm_10_C4
#print axioms POVM10C4Challenge.exists_phase_retrievable_11_vectors_C4

-- General 10-outcome pure-state IC POVM in C^4 (m_gen(4) <= 10)
#print axioms POVM10C4.GeneralPOVM10C4.povm10_isStrictPOVM
#print axioms POVM10C4.GeneralPOVM10C4.povm10_ker_decomp
#print axioms POVM10C4.GeneralPOVM10C4.certG_eq_LLt_add_E
#print axioms POVM10C4.GeneralPOVM10C4.certE_dd
#print axioms POVM10C4.GeneralPOVM10C4.certG_quad_eq_target
#print axioms POVM10C4.GeneralPOVM10C4.sumMinorSq_QParam_ge_norm_pow_six
#print axioms POVM10C4.GeneralPOVM10C4.sumMinorSq_QParam_ge_froNorm_pow_six
#print axioms POVM10C4.GeneralPOVM10C4.kerBasis_no_nonzero_rank_le_two
#print axioms POVM10C4.GeneralPOVM10C4.povm10_quantitative_stability_rank2
#print axioms POVM10C4.GeneralPOVM10C4.povm10_phase_retrievable_C4
#print axioms POVM10C4.GeneralPOVM10C4.povm10_pure_state_IC_C4
#print axioms POVM10C4.GeneralPOVM10C4.povm10_perturbation_ball_posDef
#print axioms POVM10C4.GeneralPOVM10C4.povm10_perturbation_ball_stability
#print axioms POVM10C4.GeneralPOVM10C4.povm10_perturbation_ball_phase_retrievable
#print axioms POVM10C4.GeneralPOVM10C4.general_povm_10_C4_capstone

-- Comparison: Vinzant's minimal 11-vector rank-one phase-retrievable frame in C^4
#print axioms POVM10C4.VinzantPhaseRetrievalC4.sum_sq_add_quad_eq_quad
#print axioms POVM10C4.VinzantPhaseRetrievalC4.diagDom_quadForm_nonneg
#print axioms POVM10C4.VinzantPhaseRetrievalC4.outer4_eq_iff_phase
#print axioms POVM10C4.VinzantPhaseRetrievalC4.vinzant_ker_decomp
#print axioms POVM10C4.VinzantPhaseRetrievalC4.certG_eq_LLt_add_E
#print axioms POVM10C4.VinzantPhaseRetrievalC4.certE_dd
#print axioms POVM10C4.VinzantPhaseRetrievalC4.certG_quad_eq_target
#print axioms POVM10C4.VinzantPhaseRetrievalC4.sumMinorSq_QParam_ge_norm_pow_six
#print axioms POVM10C4.VinzantPhaseRetrievalC4.sumMinorSq_QParam_ge_froNorm_pow_six
#print axioms POVM10C4.VinzantPhaseRetrievalC4.vinzant_quantitative_stability_rank2
#print axioms POVM10C4.VinzantPhaseRetrievalC4.vinzant_11_vectors_phase_retrievable_C4
#print axioms POVM10C4.VinzantPhaseRetrievalC4.vinzant_perturbation_ball_stability
#print axioms POVM10C4.VinzantPhaseRetrievalC4.vinzant_perturbation_ball_phase_retrievable
#print axioms POVM10C4.VinzantPhaseRetrievalC4.vinzant_phase_retrieval_C4_capstone
