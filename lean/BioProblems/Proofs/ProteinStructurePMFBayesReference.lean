import BioProblems.Statements.ProteinStructurePMFBayesReference

/-!
# Formal Proofs for Potentials of Mean Force for Protein Structure Prediction

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites for
Hamelryck, Borg, Paluszewski, Paulsen, Frellsen, Andreetta, Boomsma, Bottaro, and
Ferkinghoff-Borg (2010, *PLoS ONE* 5(11):e13714, `arXiv:1008.4006`, `ratio_final_bib.tex`).
-/

namespace BioProblems.ProteinStructurePMFBayesReference

noncomputable section

open Finset

/-! ### Suite 1: Boltzmann PMF Additive Free Energy & Partition Offset Invariance (`Eqs. eq:classic-eq:sippl`) -/

theorem solution_pmf_boltzmann_additive_free_energy :
    (∀ kT P1 Q1 P2 Q2 Z ZR : ℝ,
      classicDeltaF kT P1 Q1 Z ZR - classicDeltaF kT P2 Q2 Z ZR =
        -kT * Real.log (P1 / Q1) - (-kT * Real.log (P2 / Q2))) ∧
    (∀ {K : ℕ} (kT : ℝ) (r : Fin K → ℝ), (∀ i, 0 < r i) →
      -kT * ∑ i : Fin K, Real.log (r i) = -kT * Real.log (∏ i : Fin K, r i)) := by
  refine ⟨fun _ _ _ _ _ _ _ => by unfold classicDeltaF; ring, ?_⟩
  intro K kT r hr
  congr 1
  exact (Real.log_prod fun i _ => ne_of_gt (hr i)).symm

/-! ### Suite 2: Bayes Reference-Ratio Exact Marginal Recovery & Normalization (`Eqs. eq:ratio, eq:BH`) -/

theorem solution_bayes_reference_ratio_exact_normalization_and_marginal :
    (∀ {N M : ℕ} (Y : Fin N → Fin M) (P : Fin M → ℝ) (Q : Fin N → ℝ) (y : Fin M),
      refMarginal Y Q y ≠ 0 →
      refMarginal Y (pmfDist Y P Q) y = P y) ∧
    (∀ {N M : ℕ} (Y : Fin N → Fin M) (P : Fin M → ℝ) (Q : Fin N → ℝ),
      (∀ y, refMarginal Y Q y ≠ 0) → (∑ y : Fin M, P y = 1) →
      ∑ x : Fin N, pmfDist Y P Q x = 1) := by
  have hmarg : ∀ {N M : ℕ} (Y : Fin N → Fin M) (P : Fin M → ℝ) (Q : Fin N → ℝ) (y : Fin M),
      refMarginal Y Q y ≠ 0 →
      refMarginal Y (pmfDist Y P Q) y = P y := by
    intro N M Y P Q y hQR
    unfold refMarginal pmfDist
    have hconst : ∑ x ∈ Finset.univ.filter (fun x => Y x = y), (P (Y x) / refMarginal Y Q (Y x)) * Q x =
        ∑ x ∈ Finset.univ.filter (fun x => Y x = y), (P y / refMarginal Y Q y) * Q x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hy : Y x = y := (Finset.mem_filter.mp hx).2
      rw [hy]
    rw [hconst, ← Finset.mul_sum]
    exact div_mul_cancel₀ (P y) hQR
  refine ⟨hmarg, ?_⟩
  intro N M Y P Q hQR hP1
  have hfiber : ∑ x : Fin N, pmfDist Y P Q x = ∑ y : Fin M, refMarginal Y (pmfDist Y P Q) y := by
    unfold refMarginal
    exact (Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (Y x)) (pmfDist Y P Q)).symm
  rw [hfiber]
  have hrep : ∑ y : Fin M, refMarginal Y (pmfDist Y P Q) y = ∑ y : Fin M, P y :=
    Finset.sum_congr rfl fun y _ => hmarg Y P Q y (hQR y)
  rw [hrep, hP1]

/-! ### Suite 3: One-Step Convergence & Fixed-Point Characterization of Iterative PMF (`Eq. eq:hbond_iterative`) -/

theorem solution_iterative_pmf_fixed_point_and_one_step_convergence :
    -- One iterative update `P_{i+1}(x) = (P(H(x)) / P_{R,i}(H(x))) * P_i(x)` immediately recovers marginal `P`
    (∀ {N M : ℕ} (H : Fin N → Fin M) (P : Fin M → ℝ) (Pi : Fin N → ℝ) (h : Fin M),
      refMarginal H Pi h ≠ 0 →
      refMarginal H (pmfDist H P Pi) h = P h) ∧
    -- Exact fixed-point invariance: `P_{i+1} = P_i` whenever `P_{R,i}(H(x)) = P(H(x)) != 0`
    (∀ {N M : ℕ} (H : Fin N → Fin M) (P : Fin M → ℝ) (Pi : Fin N → ℝ),
      (∀ h, refMarginal H Pi h = P h ∧ P h ≠ 0) →
      ∀ x : Fin N, pmfDist H P Pi x = Pi x) := by
  refine ⟨fun H P Pi h hne => solution_bayes_reference_ratio_exact_normalization_and_marginal.1 H P Pi h hne, ?_⟩
  intro N M H P Pi hEq x
  unfold pmfDist
  rw [(hEq (H x)).1, div_self (hEq (H x)).2, one_mul]

/-! ### Suite 4: Metropolis-Hastings Proposal Cancellation & Detailed Balance (`Eqs. eq:MetHas, eq:MHratio`) -/

theorem solution_metropolis_hastings_detailed_balance_reduction :
    -- Proposal `Q(X')` cancels `Q(X)` and `Q(X')` identically, leaving `mhRatio = (P(y')/P(y)) * (Q_R(y)/Q_R(y'))`
    (∀ Py Py' QRy QRy' Qx Qx' : ℝ, Py ≠ 0 → QRy ≠ 0 → QRy' ≠ 0 → Qx ≠ 0 → Qx' ≠ 0 →
      (((Py' / QRy') * Qx') / ((Py / QRy) * Qx)) * (Qx / Qx') = mhRatio Py Py' QRy QRy') ∧
    -- Exact Metropolis-Hastings detailed balance: `Pi(x) * Q(x') * min(1, r) = Pi(x') * Q(x) * min(1, 1/r)`
    (∀ Py Py' QRy QRy' Qx Qx' : ℝ,
      0 < Py → 0 < Py' → 0 < QRy → 0 < QRy' → 0 < Qx → 0 < Qx' →
      ((Py / QRy) * Qx) * Qx' * min 1 (mhRatio Py Py' QRy QRy') =
        ((Py' / QRy') * Qx') * Qx * min 1 (mhRatio Py' Py QRy' QRy)) := by
  refine ⟨?_, ?_⟩
  · intro Py Py' QRy QRy' Qx Qx' hPy hQRy hQRy' hQx hQx'
    unfold mhRatio
    field_simp [hPy, hQRy, hQRy', hQx, hQx']
  · intro Py Py' QRy QRy' Qx Qx' hPy hPy' hQRy hQRy' hQx hQx'
    unfold mhRatio
    set r := (Py' / Py) * (QRy / QRy')
    have hrPos : 0 < r := by positivity
    have hinv : (Py / Py') * (QRy' / QRy) = 1 / r := by
      dsimp only [r]; field_simp [ne_of_gt hPy, ne_of_gt hPy', ne_of_gt hQRy, ne_of_gt hQRy']
    rw [hinv]
    by_cases hle : r ≤ 1
    · have hge : 1 ≤ 1 / r := (one_le_div hrPos).mpr hle
      rw [min_eq_right hle, min_eq_left hge, mul_one]
      dsimp only [r]; field_simp [ne_of_gt hPy, ne_of_gt hQRy, ne_of_gt hQRy']
    · push Not at hle
      have hlt : 1 / r ≤ 1 := (div_le_one hrPos).mpr (le_of_lt hle)
      rw [min_eq_left (le_of_lt hle), min_eq_right hlt, mul_one]
      dsimp only [r]; field_simp [ne_of_gt hPy, ne_of_gt hPy', ne_of_gt hQRy, ne_of_gt hQRy']

/-! ### Suite 5: Exact KL-Divergence Pythagorean I-Projection Optimality of Generalized PMFs -/

theorem solution_pmf_kl_optimality_and_audit :
    -- For ANY positive distribution `R` sharing target feature marginal `P = refMarginal Y R`,
    -- `KL(R || Q) = KL(R || P_PMF) + KL(P || Q_R)` identically (exact I-projection Pythagorean theorem)!
    ∀ {N M : ℕ} (Y : Fin N → Fin M) (R Q : Fin N → ℝ),
      (∀ x, 0 < R x) → (∀ x, 0 < Q x) →
      (∀ y, 0 < refMarginal Y R y) → (∀ y, 0 < refMarginal Y Q y) →
      klDiv R Q = klDiv R (pmfDist Y (refMarginal Y R) Q) + klDiv (refMarginal Y R) (refMarginal Y Q) := by
  intro N M Y R Q hR hQ hPR hQR
  unfold klDiv
  have hsplit : ∀ x : Fin N,
      R x * Real.log (R x / Q x) =
        R x * Real.log (R x / pmfDist Y (refMarginal Y R) Q x) +
          R x * Real.log (refMarginal Y R (Y x) / refMarginal Y Q (Y x)) := by
    intro x
    unfold pmfDist
    have hPRx : 0 < refMarginal Y R (Y x) := hPR (Y x)
    have hQRx : 0 < refMarginal Y Q (Y x) := hQR (Y x)
    have hpmf : 0 < (refMarginal Y R (Y x) / refMarginal Y Q (Y x)) * Q x :=
      mul_pos (div_pos hPRx hQRx) (hQ x)
    have hprod : R x / Q x =
        (R x / ((refMarginal Y R (Y x) / refMarginal Y Q (Y x)) * Q x)) *
          (refMarginal Y R (Y x) / refMarginal Y Q (Y x)) := by
      field_simp [ne_of_gt (hQ x), ne_of_gt hPRx, ne_of_gt hQRx]
    rw [hprod, Real.log_mul (ne_of_gt (div_pos (hR x) hpmf)) (ne_of_gt (div_pos hPRx hQRx)), mul_add]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  congr 1
  have hfiber : ∑ x : Fin N, R x * Real.log (refMarginal Y R (Y x) / refMarginal Y Q (Y x)) =
      ∑ y : Fin M, ∑ x ∈ Finset.univ.filter (fun x => Y x = y),
        R x * Real.log (refMarginal Y R (Y x) / refMarginal Y Q (Y x)) :=
    (Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (Y x)) _).symm
  rw [hfiber]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hconst : ∑ x ∈ Finset.univ.filter (fun x => Y x = y),
      R x * Real.log (refMarginal Y R (Y x) / refMarginal Y Q (Y x)) =
      ∑ x ∈ Finset.univ.filter (fun x => Y x = y),
        R x * Real.log (refMarginal Y R y / refMarginal Y Q y) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, ← Finset.sum_mul]
  rfl

end

end BioProblems.ProteinStructurePMFBayesReference
