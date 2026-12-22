# Ten Outcomes Suffice: Explicit Pure-State Informationally Complete 10-Outcome POVM in $\mathbb{C}^4$ (Lean 4)

Author: Skyler Niedzielski ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone Mathlib-only package, 2026-12-21.

> **AI disclosure.** The Lean proofs, exact integer SOS certificates, manuscript, and verification scripts in this package were developed with AI assistance under the author's direction. Every proof in `Palomar/Solution.lean` and `POVM10C4/*` is checked from scratch by the Lean 4 kernel (`#print axioms` shows strictly Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound` — zero `sorry` in proof-bearing files, zero `native_decide`, zero custom axioms; `Palomar/Challenge.lean` is the statement file with two deliberate `sorry` placeholders), and the standalone exact-integer script `paper/verify_povm10_c4.py` independently checks the algebraic construction and SOS certificate for the 10-outcome POVM in 0.7 seconds with zero floating point.

## The theorems

Combined with the topological lower bound $m_{\mathrm{gen}}(4) \ge 10$ of Heinosaari–Mazzarella–Wolf (2013, via $\mathbb{CP}^3 \not\hookrightarrow \mathbb{R}^8$) and the 2026 rank-one lower bound $m_{\mathrm{rank1}}(4) \ge 11$ of Huang–Kim (`arXiv:2607.27719v3`) and Grinko (`hexagon:2609.00126v1`), this package proves:

$$m_{\mathrm{gen}}(4) = 10 \;<\; 11 = m_{\mathrm{rank1}}(4),$$

establishing the strict separation between general and rank-one pure-state quantum tomography in $\mathbb{C}^4$ — the smallest complex dimension where such a separation can occur.

```lean
-- Main theorem: 10-outcome strictly positive-definite pure-state IC POVM in C^4
theorem POVM10C4.GeneralPOVM10C4.general_povm_10_C4_capstone :
    -- (1) Strict POVM: sum_{r=0}^9 E_r = I_4 and x* E_r x >= (1/50) ||x||^2
    -- (2) Exact 6-dim rank->=3 kernel V = span{H_0..H_5} with P(Q) >= (1/64000) ||Q||_F^6
    -- (3) Uniform lower bound relative to zero on all Hermitian rank-<=2 matrices Q:
    --     cPOVM10 ||Q||_F <= ||Phi_E(Q)||_2 (cPOVM10 = 1 / 36,000,000),
    --     yielding pairwise Frobenius stability on rank-one outer products x x* - y y*
    -- (4) Phase retrievability and pure-state informational completeness on C^4
    -- (5) Open Frobenius perturbation ball of radius rPOVM10 = 1 / 288,000,000
    --     preserving strict positive definiteness, rank-<=2 stability relative to zero,
    --     and phase retrievability

-- Comparison benchmark: Vinzant's minimal 11-vector rank-one frame (SampTA 2015)
theorem POVM10C4.VinzantPhaseRetrievalC4.vinzant_phase_retrieval_C4_capstone : ...
```

### Comparison with Vinzant's 11-vector rank-one frame

| Property | Vinzant (2015), Rank-1 | This work ($\mathcal{E}^\star$), General POVM |
| --- | :---: | :---: |
| Number of outcomes $m$ | $11$ (minimal rank-1) | **$10$** (minimal general) |
| Kernel dimension $\dim_{\mathbb{R}} V$ | $5$ | $6$ |
| Effect rank | $1$ | $4$ (strictly PD, $\lambda_{\min} \ge 0.0502$) |
| $\min_{Q \in V\setminus\{0\}} \sigma_3(Q)/\|Q\|_F$ | $9.00 \times 10^{-4}$ | **$6.79 \times 10^{-2}$** ($75\times$ larger) |
| Empirical secant $\min \|\Phi(xx^*-yy^*)\|_2 / \|xx^*-yy^*\|_F$ | $1.10 \times 10^{-3}$ | **$1.48 \times 10^{-3}$** |
| Certified stability constant $c_0$ | $1 / 2.7 \times 10^{11}$ | $1 / 3.6 \times 10^7$ |
| Lean 4 module | `POVM10C4/VinzantPhaseRetrievalC4.lean` | `POVM10C4/GeneralPOVM10C4.lean` |

### Honest scope

- **Pure-among-pure (UDP / PSI-complete), not pure-among-all (UDA / strictly complete):** This POVM uniquely distinguishes every pure state from every other *pure* state. It does not distinguish pure states from all mixed states ($\det(Q)$ attains both positive and negative signs on $V \setminus \{0\}$).
- **Rank-$\le 2$ bound vs.\ pairwise stability:** The linear map $\Phi_{\mathcal{E}^\star}$ has a nonzero $6$-dimensional kernel $V$ (whose elements split spectrally as differences of two rank-$\le 2$ Hermitian matrices). Thus $c_0 \|Q\|_{\mathrm{F}} \le \|\Phi_{\mathcal{E}^\star}(Q)\|_2$ is a **uniform lower bound relative to zero** on all Hermitian matrices of rank $\le 2$, which implies **pairwise stability on rank-one outer products** $c_0 \|x x^* - y y^*\|_{\mathrm{F}} \le \|\Phi_{\mathcal{E}^\star}(x x^*) - \Phi_{\mathcal{E}^\star}(y y^*)\|_2$ in Frobenius distance.
- **Verification layers and cited bounds:**
  - *Lean 4 (`POVM10C4/`):* machine-checks the constructive upper bounds $m_{\mathrm{gen}}(4) \le 10$ and $m_{\mathrm{rank1}}(4) \le 11$, strict positive definiteness, the exact degree-6 SOS certificate, the quantitative rank-$\le 2$ lower bound $c_0$, phase retrievability / pure-state IC, and the explicit open perturbation balls ($r_0$). (The two compared statements in `Palomar/Challenge.lean` quantify existentially over $c_0 > 0$ and $r_0 > 0$, while the explicit named constructions and numerical constants are proved in `POVM10C4.GeneralPOVM10C4` and `POVM10C4.VinzantPhaseRetrievalC4`.)
  - *Python (`paper/verify_povm10_c4.py`):* independently checks the algebraic construction and exact integer SOS certificate (orthogonality, Gram determinants, Sylvester minors, diagonal dominance, and all 462 degree-6 monomial coefficients), not the analytic stability constant $c_0$ or perturbation radius $r_0$.
  - *Cited literature (not formalized):* the external lower bounds $m_{\mathrm{gen}}(4) \ge 10$ (Heinosaari–Mazzarella–Wolf 2013) and $m_{\mathrm{rank1}}(4) \ge 11$ (Huang–Kim 2026; Grinko 2026) combine with the Lean upper bounds to give $m_{\mathrm{gen}}(4) = 10 < 11 = m_{\mathrm{rank1}}(4)$.

## Quick Verification

### 1. Zero-dependency exact-integer certificate check (< 1 second, no Lean needed)

```bash
python3 paper/verify_povm10_c4.py
```

Uses only Python 3's standard library (`int` and `fractions.Fraction`, zero floating point) to verify all 6 exact-integer checks from first principles, including recomputing all 16 symbolic $3\times 3$ minors from $H_0,\dots,H_5$ and matching all **462/462** degree-6 monomial coefficients of the SOS certificate $v(t)^\top (L L^\top + E) v(t) = 10^6(P(t) - \|t\|_2^6)$.

### 2. Full Lean 4 + manifest + axiom verification (`leanprover/lean4:v4.36.0`, Mathlib only)

```bash
python3 check.py
```

Runs `MANIFEST.sha256` verification, `paper/verify_povm10_c4.py`, `lake exe cache get`, `lake build POVM10C4 Palomar.Solution`, and `lake build AxiomAudit` (checking all 31 declarations in `AUDIT.txt`, including the two `Palomar.Solution` targets, depend strictly on `{propext, Classical.choice, Quot.sound}`).

## Palomar Registry Scaffold

This repository includes a complete [Palomar Registry](https://github.com/PalomarRegistry/PalomarSubmission) mechanical preflight scaffold (`Palomar/Challenge.lean`, `Palomar/Solution.lean`, `Palomar/comparator.json`, `Palomar/formalization.yaml`, and `.github/workflows/palomar-preflight.yml`) exposing two self-contained Mathlib-only target theorems (`POVM10C4Challenge.exists_strict_pure_state_IC_povm_10_C4` and `POVM10C4Challenge.exists_phase_retrievable_11_vectors_C4`) with `enable_nanoda: true` and `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`.

## Repository Layout

- `POVM10C4/GeneralPOVM10C4Cert.lean` — 10-outcome POVM definitions, effects, orthogonal complement, and `56 × 56` Gram/Cholesky/diagonal-dominance tables (`7,943` lines).
- `POVM10C4/GeneralPOVM10C4.lean` — 462-monomial bucket SOS proof, 56-dim minor certificate, quantitative stability, open ball, and capstone (`2,706` lines).
- `POVM10C4/VinzantPhaseRetrievalC4.lean` — Vinzant's 11-vector rank-one frame with exact SOS proof (`3,671` lines).
- `POVM10C4.lean` — Root library import.
- `Palomar/` — Palomar Registry scaffold (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`).
- `AxiomAudit.lean`, `AUDIT.txt`, `check.py`, `MANIFEST.sha256` — Automated verification & cryptographic manifest.
- `paper/main.tex`, `paper/povm10_c4_cert.json`, `paper/verify_povm10_c4.py` — Complete manuscript and 27 KB standalone integer certificate.
- `LICENSE`, `NOTICE` — Apache 2.0 license and attribution.
