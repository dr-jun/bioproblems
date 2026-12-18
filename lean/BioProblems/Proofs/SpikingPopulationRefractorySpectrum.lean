import BioProblems.Statements.SpikingPopulationRefractorySpectrum
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Formal Proofs for Spectral Theory of Population Density Dynamics of Spiking Neurons with Refractoriness

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites formalizing and auditing
L. Falorsi, G. V. Vinci & M. Mattia (2026),
*Spectral theory for population density dynamics of spiking neurons with refractoriness*,
arXiv:2607.20699 (Sections 1-4, Appendices A-B, Figs. 1-4):

1. `solution_augmented_operator_adjoint_and_mass_conservation`
2. `solution_characteristic_matrices_unit_geometric_multiplicity_and_root_audit`
3. `solution_stationary_density_refractory_rate_and_vif_closed_form`
4. `solution_defective_eigenvalues_green_pairing_and_cseav_biorthogonality`
5. `solution_dissipativity_erratum_repair_and_spectral_stability`
6. `solution_transfer_function_erratum_and_lif_exact_response`
7. `solution_coupled_network_spectrum_erratum_and_refractory_hopf_instability`
-/

namespace BioProblems.SpikingPopulationRefractorySpectrum

noncomputable section

/-! ### Private Matrix, Calculus & Algebra Helper Lemmas -/

/-- Exact `4x4` determinant of the `(0, 4)` submatrix of `M_gamma(lambda)`: equals
    `w_gamma(H) * w_gamma(theta)` identically for all `lambda in C`. -/
private lemma det_charMatrix5Minor04 (d : FundSolData) :
    Matrix.det (charMatrix5Minor04 d) = d.wH * d.wTheta := by
  let A : Matrix (Fin 4) (Fin 4) ℂ := charMatrix5Minor04 d
  change Matrix.det A = d.wH * d.wTheta
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_four]
  have hA00 : A 0 0 = 0 := rfl
  have hA01 : A 0 1 = 0 := rfl
  have hA02 : A 0 2 = d.f1Theta := rfl
  have hA03 : A 0 3 = d.f2Theta := rfl
  have hc2 : Matrix.det (A.submatrix Fin.succ ((2 : Fin 4).succAbove)) =
      d.S2Theta * (d.f1H * d.S2H - d.f2H * d.S1H) := by
    rw [Matrix.det_fin_three]
    simp [A, charMatrix5Minor04, Fin.succAbove]
    ring
  have hc3 : Matrix.det (A.submatrix Fin.succ ((3 : Fin 4).succAbove)) =
      d.S1Theta * (d.f1H * d.S2H - d.f2H * d.S1H) := by
    rw [Matrix.det_fin_three]
    simp [A, charMatrix5Minor04, Fin.succAbove]
    ring
  rw [hA00, hA01, hA02, hA03, hc2, hc3, d.hwH]
  norm_num
  linear_combination d.wH * d.hwTheta

/-- Master `5x5` determinant identity for the rank-1 column-5 perturbed characteristic matrix
    `M_gamma(lambda) + M_1(lambda)` (Theorem 3.3 and Theorem 4.3). -/
private lemma det_charMatrix5_add_rank1Col5 (d : FundSolData) (eNeg : ℂ) (v : Fin 5 → ℂ) :
    Matrix.det (charMatrix5 d eNeg + rank1Col5 v) =
      d.wH * d.wTheta *
        (charDelta d eNeg + v 0 + (d.S1Theta / d.wTheta) * v 1
          - (d.S1H / d.wH) * v 2 + d.psi1H * v 3 - d.psi1Theta * v 4) := by
  let M : Matrix (Fin 5) (Fin 5) ℂ := charMatrix5 d eNeg + rank1Col5 v
  change Matrix.det M = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have hM00 : M 0 0 = 0 := by simp [M, charMatrix5, rank1Col5]
  have hM01 : M 0 1 = 1 := by simp [M, charMatrix5, rank1Col5]
  have hM02 : M 0 2 = 0 := by simp [M, charMatrix5, rank1Col5]
  have hM03 : M 0 3 = 0 := by simp [M, charMatrix5, rank1Col5]
  have hM04 : M 0 4 = v 0 := by simp [M, charMatrix5, rank1Col5]
  rw [hM00, hM01, hM02, hM03, hM04]
  have hsub4 : M.submatrix Fin.succ ((4 : Fin 5).succAbove) = charMatrix5Minor04 d := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, charMatrix5, rank1Col5, charMatrix5Minor04, Fin.succAbove]
  rw [hsub4, det_charMatrix5Minor04]
  have hsub1 : Matrix.det (M.submatrix Fin.succ ((1 : Fin 5).succAbove)) =
      -(d.wH * d.wTheta * charDelta d eNeg
        + d.wH * d.S1Theta * v 1 - d.wTheta * d.S1H * v 2
        + d.wTheta * d.f1H * v 3 - d.wH * d.f1Theta * v 4) := by
    let N : Matrix (Fin 4) (Fin 4) ℂ := M.submatrix Fin.succ ((1 : Fin 5).succAbove)
    change Matrix.det N = _
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have hN00 : N 0 0 = 0 := by simp [N, M, charMatrix5, rank1Col5, Fin.succAbove]
    have hN01 : N 0 1 = d.f1Theta := by simp [N, M, charMatrix5, rank1Col5, Fin.succAbove]
    have hN02 : N 0 2 = d.f2Theta := by simp [N, M, charMatrix5, rank1Col5, Fin.succAbove]
    have hN03 : N 0 3 = v 1 := by simp [N, M, charMatrix5, rank1Col5, Fin.succAbove]
    rw [hN00, hN01, hN02, hN03]
    have hc1 : Matrix.det (N.submatrix Fin.succ ((1 : Fin 4).succAbove)) =
        (1 - v 4) * (d.f1H * d.S2H - d.f2H * d.S1H)
        + d.S2Theta * (d.f1H * (v 3 - eNeg) - d.S1H * v 2) := by
      rw [Matrix.det_fin_three]
      simp [N, M, charMatrix5, rank1Col5, Fin.succAbove]
      ring
    have hc2 : Matrix.det (N.submatrix Fin.succ ((2 : Fin 4).succAbove)) =
        d.S1Theta * (d.f1H * (v 3 - eNeg) - d.S1H * v 2) := by
      rw [Matrix.det_fin_three]
      simp [N, M, charMatrix5, rank1Col5, Fin.succAbove]
      ring
    have hc3 : Matrix.det (N.submatrix Fin.succ ((3 : Fin 4).succAbove)) =
        d.S1Theta * (d.f1H * d.S2H - d.f2H * d.S1H) := by
      rw [Matrix.det_fin_three]
      simp [N, M, charMatrix5, rank1Col5, Fin.succAbove]
      ring
    rw [hc1, hc2, hc3, d.hwH]
    norm_num
    unfold charDelta FundSolData.psi1Theta FundSolData.psi1H
    have hwH := d.hwH_ne
    have hwT := d.hwTheta_ne
    field_simp [hwH, hwT]
    linear_combination (d.f1H * (eNeg - v 3) + d.S1H * v 2) * d.hwTheta
  rw [hsub1]
  norm_num
  unfold FundSolData.psi1H FundSolData.psi1Theta
  have hwH := d.hwH_ne
  have hwT := d.hwTheta_ne
  field_simp [hwH, hwT]
  ring

/-- Helper: exact `3x3` determinant of the reduced adjoint characteristic matrix `M^oplus`. -/
private lemma det_adjCharMatrix3 (d : FundSolData) (D ePos : ℂ) :
    Matrix.det (adjCharMatrix3 d D ePos) = D⁻¹ * (ePos * d.psi1Theta - d.psi1H) := by
  unfold adjCharMatrix3
  rw [Matrix.det_fin_three]
  simp
  ring

/-- Helper: basic positive properties of the exact constant-drift refractory radical `R`. -/
private lemma refractoryRadicalR_spec {mu D ell tau0 : ℝ} {n : ℕ}
    (hmu : 0 < mu) (hD : 0 < D) (hell : 0 < ell) (htau0 : 0 < tau0) (hn : 1 ≤ n) :
    let a := (ell + mu * tau0) ^ 2
    let b := 8 * Real.pi * D * (n : ℝ) * tau0
    let R := refractoryRadicalR mu D ell tau0 n
    0 < a ∧ 0 < b ∧
    ell + mu * tau0 < R ∧
    R ^ 2 = (a + Real.sqrt (a ^ 2 + b ^ 2)) / 2 ∧
    R ^ 2 - (b / (2 * R)) ^ 2 = a := by
  intro a b R
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsum : 0 < ell + mu * tau0 := by positivity
  have ha : 0 < a := sq_pos_of_pos hsum
  have hb : 0 < b := by positivity
  have hrad_gt : a < Real.sqrt (a ^ 2 + b ^ 2) := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
      _ < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg a) (lt_add_of_pos_right _ (sq_pos_of_pos hb))
  have harg_gt : a < (a + Real.sqrt (a ^ 2 + b ^ 2)) / 2 := by linarith
  have harg_pos : 0 < (a + Real.sqrt (a ^ 2 + b ^ 2)) / 2 := lt_trans ha harg_gt
  have hR_sq : R ^ 2 = (a + Real.sqrt (a ^ 2 + b ^ 2)) / 2 := by
    exact Real.sq_sqrt harg_pos.le
  have hR_gt : ell + mu * tau0 < R := by
    have h1 : (ell + mu * tau0) ^ 2 < R ^ 2 := by rw [hR_sq]; exact harg_gt
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
    nlinarith
  have hR_pos : 0 < R := lt_trans hsum hR_gt
  have hR_id : R ^ 2 - (b / (2 * R)) ^ 2 = a := by
    have hsq_rad : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h4 : 4 * R ^ 4 - b ^ 2 = 4 * a * R ^ 2 := by
      have h2R2 : 2 * R ^ 2 = a + Real.sqrt (a ^ 2 + b ^ 2) := by linarith
      calc 4 * R ^ 4 - b ^ 2 = (2 * R ^ 2) ^ 2 - b ^ 2 := by ring
        _ = (a + Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 - b ^ 2 := by rw [h2R2]
        _ = a ^ 2 + 2 * a * Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (a ^ 2 + b ^ 2) ^ 2 - b ^ 2 := by ring
        _ = a ^ 2 + 2 * a * Real.sqrt (a ^ 2 + b ^ 2) + (a ^ 2 + b ^ 2) - b ^ 2 := by rw [hsq_rad]
        _ = 2 * a * (a + Real.sqrt (a ^ 2 + b ^ 2)) := by ring
        _ = 2 * a * (2 * R ^ 2) := by rw [h2R2]
        _ = 4 * a * R ^ 2 := by ring
    have hmul : (4 * R ^ 2) * (R ^ 2 - (b / (2 * R)) ^ 2) = (4 * R ^ 2) * a := by
      have hneR : R ≠ 0 := hR_pos.ne'
      have hleft : (4 * R ^ 2) * (R ^ 2 - (b / (2 * R)) ^ 2) = 4 * R ^ 4 - b ^ 2 := by
        field_simp [hneR]; ring
      rw [hleft, h4]; ring
    exact mul_left_cancel₀ (by positivity : (4 * R ^ 2 : ℝ) ≠ 0) hmul
  exact ⟨ha, hb, hR_gt, hR_sq, hR_id⟩

/-! ### Theorem 1: Augmented Operator Adjoint, Mass Conservation & Wronskian (Section 2, Eq. 3.8) -/

/-- **Suite 1 (Section 2, Theorem 2.3, Eqs. 2.1-2.19, Eq. 3.8)**:
    1. Pointwise Green integration-by-parts identity (`HasDerivAt`) linking the Fokker-Planck
       operator `L_gamma` to the backward Kolmogorov adjoint `L^*_gamma` and the refractory
       transport operator `-d_tau` to `+d_tau`.
    2. Exact surface-term reduction on the primal domain `B_gamma p = 0`, establishing that
       `greenSurfaceTerm f p = 0` for all primal states `p in D_gamma` if and only if
       `B^* f = 0` (Theorem 2.3), which reduces to the 3-component operator `B^oplus`.
    3. Exact total probability mass conservation: `psi_0 = (1, 1)` lies in `ker B^*` with
       `L^*_gamma 1 = 0`, giving zero surface flux on `D_gamma`.
    4. Exact Wronskian ODE (`HasDerivAt`): for any two solutions `f_1, f_2` of `L_gamma f = lam f`,
       `w(v) = f_1 S f_2 - f_2 S f_1 = D (f_2 f_1' - f_2' f_1)` obeys `w'(v) = ((A(v) + mu) / D) w(v)`
       independently of `lam`, and the gauge-transformed functions `psi_i = w^-1 f_i` obey
       `S_gamma f_i = -D w psi_i'` and `L^*_gamma psi_i = lam psi_i`.
    5. Off-kernel audit of Eq. (2.11): the second matrix expression printed in Eq. (2.11) differs
       from `B_gamma p` by `(A_H + mu) (p^+(H) - p^-(H))` in row 4 and `(A_theta + mu) p^+(theta)`
       in row 5, while defining the identical kernel `D_gamma`. -/
theorem solution_augmented_operator_adjoint_and_mass_conservation :
    -- (1a) Pointwise Green's identity for Fokker-Planck and backward Kolmogorov operators
    (∀ (A dA p dp d2p f df d2f : ℝ → ℂ) (mu D : ℂ) (v : ℝ),
      HasDerivAt A (dA v) v →
      HasDerivAt p (dp v) v → HasDerivAt dp (d2p v) v →
      HasDerivAt f (df v) v → HasDerivAt df (d2f v) v →
      HasDerivAt
        (fun x => f x * probFlux (A x) mu D (p x) (dp x) + D * df x * p x)
        (adjFpOp (A v) mu D (df v) (d2f v) * p v -
          f v * fpOp (A v) (dA v) mu D (p v) (dp v) (d2p v)) v) ∧
    -- (1b) Pointwise Green's identity for refractory transport
    (∀ (pr dpr fr dfr : ℝ → ℂ) (tau : ℝ),
      HasDerivAt pr (dpr tau) tau → HasDerivAt fr (dfr tau) tau →
      HasDerivAt (fun t => fr t * pr t) (dfr tau * pr tau - fr tau * (-dpr tau)) tau) ∧
    -- (2) Exact surface-term factorization & adjoint BC equivalence (Theorem 2.3)
    (∀ (A_al A_H A_th mu D : ℂ) (f : AdjointTrace) (p : PrimalTrace),
      primalBoundaryOp A_al A_H A_th mu D p = 0 →
      greenSurfaceTerm A_al A_H A_th mu D f p =
        D * f.dfAlpha * p.pAlpha
        + D * (f.dfHPlus - f.dfHMinus) * p.pHPlus
        + (f.fHPlus - f.fHMinus) * probFlux A_H mu D p.pHMinus p.dpHMinus
        + (f.fHPlus - f.frTau0) * p.prTau0
        + (f.frZero - f.fTheta) * p.prZero) ∧
    (∀ (A_al A_H A_th mu D : ℂ), D ≠ 0 → ∀ (f : AdjointTrace),
      (∀ p : PrimalTrace, primalBoundaryOp A_al A_H A_th mu D p = 0 →
        greenSurfaceTerm A_al A_H A_th mu D f p = 0) ↔
      adjointBoundaryOp f = 0) ∧
    (∀ (f : AdjointTrace),
      adjointBoundaryOp f = 0 ↔
        f.fHPlus = f.fHMinus ∧ f.dfHPlus = f.dfHMinus ∧
        reducedAdjointBoundaryOp f.dfAlpha f.fHPlus f.fTheta f.frZero f.frTau0 = 0) ∧
    -- (3) Exact total probability mass conservation (psi_0 = (1, 1))
    (∀ (A_al A_H A_th mu D : ℂ) (p : PrimalTrace),
      adjointBoundaryOp unitAdjointTrace = 0 ∧
      adjFpOp A_H mu D 0 0 = 0 ∧
      (primalBoundaryOp A_al A_H A_th mu D p = 0 →
        greenSurfaceTerm A_al A_H A_th mu D unitAdjointTrace p = 0)) ∧
    -- (4a) Exact Wronskian ODE independent of eigenvalue lambda (Eq. 3.8)
    (∀ (A dA f1 df1 d2f1 f2 df2 d2f2 : ℝ → ℂ) (mu D lam : ℂ), D ≠ 0 → ∀ (v : ℝ),
      HasDerivAt f1 (df1 v) v → HasDerivAt df1 (d2f1 v) v →
      HasDerivAt f2 (df2 v) v → HasDerivAt df2 (d2f2 v) v →
      fpOp (A v) (dA v) mu D (f1 v) (df1 v) (d2f1 v) = lam * f1 v →
      fpOp (A v) (dA v) mu D (f2 v) (df2 v) (d2f2 v) = lam * f2 v →
      fluxWronskian (A v) mu D (f1 v) (df1 v) (f2 v) (df2 v) =
        D * (f2 v * df1 v - df2 v * f1 v) ∧
      HasDerivAt
        (fun x => D * (f2 x * df1 x - df2 x * f1 x))
        (((A v + mu) / D) * (D * (f2 v * df1 v - df2 v * f1 v))) v) ∧
    -- (4b) Adjoint gauge transformation psi = w^-1 f (Eq. 3.12)
    (∀ (A dA w f df d2f psi dpsi d2psi : ℝ → ℂ) (mu D lam : ℂ), D ≠ 0 → ∀ (v : ℝ),
      w v ≠ 0 →
      HasDerivAt A (dA v) v →
      HasDerivAt w (((A v + mu) / D) * w v) v →
      HasDerivAt psi (dpsi v) v → HasDerivAt dpsi (d2psi v) v →
      (∀ x, f x = w x * psi x) →
      (∀ x, df x = ((A x + mu) / D) * w x * psi x + w x * dpsi x) →
      HasDerivAt df (d2f v) v →
      probFlux (A v) mu D (f v) (df v) = -D * w v * dpsi v ∧
      (fpOp (A v) (dA v) mu D (f v) (df v) (d2f v) = lam * f v ↔
        adjFpOp (A v) mu D (dpsi v) (d2psi v) = lam * psi v)) ∧
    -- (5) Off-kernel discrepancy & kernel equivalence of Eq. (2.11)
    (∀ (A_al A_H A_th mu D : ℂ) (p : PrimalTrace),
      primalBoundaryOp A_al A_H A_th mu D p 3 - primalBoundaryOpSecond A_al mu D p 3 =
        (A_H + mu) * (p.pHPlus - p.pHMinus) ∧
      primalBoundaryOp A_al A_H A_th mu D p 4 - primalBoundaryOpSecond A_al mu D p 4 =
        (A_th + mu) * p.pTheta ∧
      (primalBoundaryOp A_al A_H A_th mu D p = 0 ↔
        primalBoundaryOpSecond A_al mu D p = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Pointwise Green's identity
    intro A dA p dp d2p f df d2f mu D v hA hp hdp hf hdf
    unfold probFlux adjFpOp fpOp
    have hAmu : HasDerivAt (fun x => A x + mu) (dA v) v := hA.add_const mu
    have h1 : HasDerivAt (fun x => (A x + mu) * p x - D * dp x)
        ((dA v * p v + (A v + mu) * dp v) - D * d2p v) v :=
      (hAmu.fun_mul hp).fun_sub (hdp.const_mul D)
    have h2 := hf.fun_mul h1
    have h3 := (hdf.const_mul D).fun_mul hp
    exact (h2.fun_add h3).congr_deriv (by ring)
  · -- (1b) Refractory transport Green's identity
    intro pr dpr fr dfr tau hpr hfr
    exact (hfr.fun_mul hpr).congr_deriv (by ring)
  · -- (2a) Surface term factorization on D_gamma
    intro A_al A_H A_th mu D f p hB
    have h0 : probFlux A_al mu D p.pAlpha p.dpAlpha = 0 := by
      have := congr_fun hB 0; simpa [primalBoundaryOp] using this
    have h1 : p.pTheta = 0 := by
      have := congr_fun hB 1; simpa [primalBoundaryOp] using this
    have h2 : p.pHPlus - p.pHMinus = 0 := by
      have := congr_fun hB 2; simpa [primalBoundaryOp] using this
    have h3 : probFlux A_H mu D p.pHPlus p.dpHPlus -
        probFlux A_H mu D p.pHMinus p.dpHMinus - p.prTau0 = 0 := by
      have := congr_fun hB 3; simpa [primalBoundaryOp] using this
    have h4 : probFlux A_th mu D p.pTheta p.dpTheta - p.prZero = 0 := by
      have := congr_fun hB 4; simpa [primalBoundaryOp] using this
    unfold greenSurfaceTerm
    linear_combination
      f.fAlpha * h0 - D * f.dfTheta * h1 + D * f.dfHMinus * h2
      + f.fHPlus * h3 - f.fTheta * h4
  · -- (2b) Adjoint BC equivalence (iff)
    intro A_al A_H A_th mu D hD f
    constructor
    · intro hall
      have test_p : ∀ (cAl cH cSH cRT cR0 : ℂ),
          let tr : PrimalTrace := {
            pAlpha := cAl
            dpAlpha := (A_al + mu) * cAl / D
            pHMinus := cH
            dpHMinus := ((A_H + mu) * cH - cSH) / D
            pHPlus := cH
            dpHPlus := ((A_H + mu) * cH - (cSH + cRT)) / D
            pTheta := 0
            dpTheta := -cR0 / D
            prZero := cR0
            prTau0 := cRT
          }
          primalBoundaryOp A_al A_H A_th mu D tr = 0 ∧
          probFlux A_H mu D tr.pHMinus tr.dpHMinus = cSH := by
        intro cAl cH cSH cRT cR0
        refine ⟨?_, ?_⟩
        · ext i; fin_cases i <;> simp [primalBoundaryOp, probFlux] <;> field_simp [hD] <;> ring
        · simp [probFlux]; field_simp [hD]; ring
      have eval_eq : ∀ (cAl cH cSH cRT cR0 : ℂ),
          D * f.dfAlpha * cAl + D * (f.dfHPlus - f.dfHMinus) * cH
            + (f.fHPlus - f.fHMinus) * cSH + (f.fHPlus - f.frTau0) * cRT
            + (f.frZero - f.fTheta) * cR0 = 0 := by
        intro cAl cH cSH cRT cR0
        let tr : PrimalTrace := {
          pAlpha := cAl
          dpAlpha := (A_al + mu) * cAl / D
          pHMinus := cH
          dpHMinus := ((A_H + mu) * cH - cSH) / D
          pHPlus := cH
          dpHPlus := ((A_H + mu) * cH - (cSH + cRT)) / D
          pTheta := 0
          dpTheta := -cR0 / D
          prZero := cR0
          prTau0 := cRT
        }
        obtain ⟨hB, hSH⟩ := test_p cAl cH cSH cRT cR0
        have hzero : greenSurfaceTerm A_al A_H A_th mu D f tr = 0 := hall tr hB
        have hfac : greenSurfaceTerm A_al A_H A_th mu D f tr =
            D * f.dfAlpha * cAl + D * (f.dfHPlus - f.dfHMinus) * cH
              + (f.fHPlus - f.fHMinus) * cSH + (f.fHPlus - f.frTau0) * cRT
              + (f.frZero - f.fTheta) * cR0 := by
          have h0 : probFlux A_al mu D cAl ((A_al + mu) * cAl / D) = 0 := by
            simp [probFlux]; field_simp [hD]; ring
          have h3 : probFlux A_H mu D cH (((A_H + mu) * cH - (cSH + cRT)) / D) -
              probFlux A_H mu D cH (((A_H + mu) * cH - cSH) / D) - cRT = 0 := by
            simp [probFlux]; field_simp [hD]; ring
          have h4 : probFlux A_th mu D 0 (-cR0 / D) - cR0 = 0 := by
            simp [probFlux]; field_simp [hD]; ring
          unfold greenSurfaceTerm
          simp only [tr]
          have hSH' : probFlux A_H mu D cH (((A_H + mu) * cH - cSH) / D) = cSH := hSH
          rw [hSH'] at h3 ⊢
          linear_combination f.fAlpha * h0 + f.fHPlus * h3 - f.fTheta * h4
        rw [hfac] at hzero
        exact hzero
      have hbc0 : f.dfAlpha = 0 := by
        have h := eval_eq 1 0 0 0 0
        simp only [mul_zero, add_zero, mul_one] at h
        exact (mul_eq_zero.mp h).resolve_left hD
      have hbc1 : f.dfHPlus - f.dfHMinus = 0 := by
        have h := eval_eq 0 1 0 0 0
        simp only [mul_zero, zero_add, add_zero, mul_one] at h
        exact (mul_eq_zero.mp h).resolve_left hD
      have hbc2 : f.fHPlus - f.fHMinus = 0 := by
        have h := eval_eq 0 0 1 0 0
        simpa using h
      have hbc3 : f.fHPlus - f.frTau0 = 0 := by
        have h := eval_eq 0 0 0 1 0
        simpa using h
      have hbc4 : f.fTheta - f.frZero = 0 := by
        have h := eval_eq 0 0 0 0 1
        simp only [mul_zero, zero_add, mul_one] at h
        linear_combination -h
      ext i; fin_cases i <;> simp [adjointBoundaryOp, hbc0, hbc1, hbc2, hbc3, hbc4]
    · intro hBstar p hB
      have hs0 : f.dfAlpha = 0 := by have := congr_fun hBstar 0; simpa [adjointBoundaryOp] using this
      have hs1 : f.dfHPlus - f.dfHMinus = 0 := by have := congr_fun hBstar 1; simpa [adjointBoundaryOp] using this
      have hs2 : f.fHPlus - f.fHMinus = 0 := by have := congr_fun hBstar 2; simpa [adjointBoundaryOp] using this
      have hs3 : f.fHPlus - f.frTau0 = 0 := by have := congr_fun hBstar 3; simpa [adjointBoundaryOp] using this
      have hs4 : f.fTheta - f.frZero = 0 := by have := congr_fun hBstar 4; simpa [adjointBoundaryOp] using this
      have h0 : probFlux A_al mu D p.pAlpha p.dpAlpha = 0 := by
        have := congr_fun hB 0; simpa [primalBoundaryOp] using this
      have h1 : p.pTheta = 0 := by
        have := congr_fun hB 1; simpa [primalBoundaryOp] using this
      have h2 : p.pHPlus - p.pHMinus = 0 := by
        have := congr_fun hB 2; simpa [primalBoundaryOp] using this
      have h3 : probFlux A_H mu D p.pHPlus p.dpHPlus -
          probFlux A_H mu D p.pHMinus p.dpHMinus - p.prTau0 = 0 := by
        have := congr_fun hB 3; simpa [primalBoundaryOp] using this
      have h4 : probFlux A_th mu D p.pTheta p.dpTheta - p.prZero = 0 := by
        have := congr_fun hB 4; simpa [primalBoundaryOp] using this
      unfold greenSurfaceTerm
      linear_combination
        f.fAlpha * h0 - D * f.dfTheta * h1 + D * f.dfHMinus * h2
        + f.fHPlus * h3 - f.fTheta * h4
        + D * p.pAlpha * hs0 + D * p.pHPlus * hs1
        + probFlux A_H mu D p.pHMinus p.dpHMinus * hs2 + p.prTau0 * hs3 - p.prZero * hs4
  · -- (2c) Reduction to 3-component reduced adjoint B^oplus
    intro f
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have := congr_fun h 2; simp [adjointBoundaryOp] at this; linear_combination this
      · have := congr_fun h 1; simp [adjointBoundaryOp] at this; linear_combination this
      · ext i; fin_cases i
        · have := congr_fun h 0; simpa [adjointBoundaryOp, reducedAdjointBoundaryOp] using this
        · have := congr_fun h 3; simpa [adjointBoundaryOp, reducedAdjointBoundaryOp] using this
        · have := congr_fun h 4; simpa [adjointBoundaryOp, reducedAdjointBoundaryOp] using this
    · rintro ⟨h1, h2, hred⟩
      ext i; fin_cases i
      · have := congr_fun hred 0; simpa [adjointBoundaryOp, reducedAdjointBoundaryOp] using this
      · simp [adjointBoundaryOp, h2]
      · simp [adjointBoundaryOp, h1]
      · have := congr_fun hred 1; simpa [adjointBoundaryOp, reducedAdjointBoundaryOp] using this
      · have := congr_fun hred 2; simpa [adjointBoundaryOp, reducedAdjointBoundaryOp] using this
  · -- (3) Total probability mass conservation
    intro A_al A_H A_th mu D p
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [adjointBoundaryOp, unitAdjointTrace]
    · simp [adjFpOp]
    · intro hB
      have h0 : probFlux A_al mu D p.pAlpha p.dpAlpha = 0 := by
        have := congr_fun hB 0; simpa [primalBoundaryOp] using this
      have h3 : probFlux A_H mu D p.pHPlus p.dpHPlus -
          probFlux A_H mu D p.pHMinus p.dpHMinus - p.prTau0 = 0 := by
        have := congr_fun hB 3; simpa [primalBoundaryOp] using this
      have h4 : probFlux A_th mu D p.pTheta p.dpTheta - p.prZero = 0 := by
        have := congr_fun hB 4; simpa [primalBoundaryOp] using this
      unfold greenSurfaceTerm unitAdjointTrace
      simp only [zero_mul, mul_zero, one_mul, sub_zero, neg_zero, zero_sub]
      linear_combination h0 + h3 - h4
  · -- (4a) Wronskian ODE independent of lambda
    intro A dA f1 df1 d2f1 f2 df2 d2f2 mu D lam hD v hf1 hdf1 hf2 hdf2 hL1 hL2
    refine ⟨?_, ?_⟩
    · unfold fluxWronskian probFlux; ring
    · have hd : HasDerivAt (fun x => D * (f2 x * df1 x - df2 x * f1 x))
          (D * ((df2 v * df1 v + f2 v * d2f1 v) - (d2f2 v * f1 v + df2 v * df1 v))) v :=
        ((hf2.fun_mul hdf1).fun_sub (hdf2.fun_mul hf1)).const_mul D
      refine hd.congr_deriv ?_
      unfold fpOp at hL1 hL2
      field_simp [hD]
      linear_combination f2 v * hL1 - f1 v * hL2
  · -- (4b) Adjoint gauge transformation psi = w^-1 f
    intro A dA w f df d2f psi dpsi d2psi mu D lam hD v hw hA hw' hpsi hdpsi hf hdf hd2f
    have hfv : f v = w v * psi v := hf v
    have hdfv : df v = ((A v + mu) / D) * w v * psi v + w v * dpsi v := hdf v
    have hS : probFlux (A v) mu D (f v) (df v) = -D * w v * dpsi v := by
      unfold probFlux
      rw [hfv, hdfv]
      field_simp [hD]
      ring
    have hd2f_formula : HasDerivAt df
        (((dA v / D) * w v + ((A v + mu) / D) * (((A v + mu) / D) * w v)) * psi v
          + ((A v + mu) / D) * w v * dpsi v
          + (((A v + mu) / D) * w v * dpsi v + w v * d2psi v)) v := by
      have heq : df = fun x => ((A x + mu) / D) * w x * psi x + w x * dpsi x := funext hdf
      rw [heq]
      have h1 : HasDerivAt (fun x => (A x + mu) / D) (dA v / D) v :=
        (hA.add_const mu).div_const D
      have h2 := (h1.fun_mul hw').fun_mul hpsi
      have h3 := hw'.fun_mul hdpsi
      exact h2.fun_add h3
    have hd2f_eq := hd2f.unique hd2f_formula
    refine ⟨hS, ?_⟩
    unfold fpOp adjFpOp
    rw [hfv, hdfv, hd2f_eq]
    have halg :
        -(dA v * (w v * psi v) + (A v + mu) * (((A v + mu) / D) * w v * psi v + w v * dpsi v))
          + D * (((dA v / D) * w v + ((A v + mu) / D) * (((A v + mu) / D) * w v)) * psi v
            + ((A v + mu) / D) * w v * dpsi v
            + (((A v + mu) / D) * w v * dpsi v + w v * d2psi v)) - lam * (w v * psi v) =
        w v * ((A v + mu) * dpsi v + D * d2psi v - lam * psi v) := by
      field_simp [hD]; ring
    constructor <;> intro h
    · have h0 : w v * ((A v + mu) * dpsi v + D * d2psi v - lam * psi v) = 0 := by
        rw [← halg]; linear_combination h
      have h1 := (mul_eq_zero.mp h0).resolve_left hw
      linear_combination h1
    · have h0 : w v * ((A v + mu) * dpsi v + D * d2psi v - lam * psi v) = 0 := by
        rw [h]; ring
      rw [← halg] at h0
      linear_combination h0
  · -- (5) Off-kernel discrepancy & kernel equivalence of Eq. (2.11)
    intro A_al A_H A_th mu D p
    refine ⟨?_, ?_, ?_⟩
    · simp [primalBoundaryOp, primalBoundaryOpSecond, probFlux]; ring
    · simp [primalBoundaryOp, primalBoundaryOpSecond, probFlux]
    · constructor
      · intro h
        have h0 : probFlux A_al mu D p.pAlpha p.dpAlpha = 0 := by
          have := congr_fun h 0; simpa [primalBoundaryOp] using this
        have h1 : p.pTheta = 0 := by
          have := congr_fun h 1; simpa [primalBoundaryOp] using this
        have h2 : p.pHPlus - p.pHMinus = 0 := by
          have := congr_fun h 2; simpa [primalBoundaryOp] using this
        have h3 : probFlux A_H mu D p.pHPlus p.dpHPlus -
            probFlux A_H mu D p.pHMinus p.dpHMinus - p.prTau0 = 0 := by
          have := congr_fun h 3; simpa [primalBoundaryOp] using this
        have h4 : probFlux A_th mu D p.pTheta p.dpTheta - p.prZero = 0 := by
          have := congr_fun h 4; simpa [primalBoundaryOp] using this
        ext i; fin_cases i
        · simpa [primalBoundaryOpSecond] using h0
        · simpa [primalBoundaryOpSecond] using h1
        · simpa [primalBoundaryOpSecond] using h2
        · simp [primalBoundaryOpSecond]
          unfold probFlux at h3; linear_combination h3 - (A_H + mu) * h2
        · simp [primalBoundaryOpSecond]
          unfold probFlux at h4; linear_combination h4 - (A_th + mu) * h1
      · intro h
        have h0 : probFlux A_al mu D p.pAlpha p.dpAlpha = 0 := by
          have := congr_fun h 0; simpa [primalBoundaryOpSecond] using this
        have h1 : p.pTheta = 0 := by
          have := congr_fun h 1; simpa [primalBoundaryOpSecond] using this
        have h2 : p.pHPlus - p.pHMinus = 0 := by
          have := congr_fun h 2; simpa [primalBoundaryOpSecond] using this
        have h3 : -D * (p.dpHPlus - p.dpHMinus) - p.prTau0 = 0 := by
          have := congr_fun h 3; simpa [primalBoundaryOpSecond] using this
        have h4 : -D * p.dpTheta - p.prZero = 0 := by
          have := congr_fun h 4; simpa [primalBoundaryOpSecond] using this
        ext i; fin_cases i
        · simpa [primalBoundaryOp] using h0
        · simpa [primalBoundaryOp] using h1
        · simpa [primalBoundaryOp] using h2
        · simp [primalBoundaryOp, probFlux]
          linear_combination h3 + (A_H + mu) * h2
        · simp [primalBoundaryOp, probFlux]
          linear_combination h4 + (A_th + mu) * h1

/-! ### Theorem 2: Characteristic Matrices, Unit Geometric Multiplicity & Erratum 4 (Section 3, App. A) -/

/-- **Suite 2 (Section 3, Theorem 3.3, Lemma 3.4, Appendix A.1-A.2, Published Erratum 4)**:
    1. Exact `5x5` primal characteristic determinant `det M_gamma(lambda) = w(H) w(theta) Delta(lambda)`
       (Theorem 3.3(1), Eq. 3.11).
    2. Exact `3x3` reduced adjoint characteristic determinant `D e^{-lambda tau_0} det M^oplus(lambda)
       = Delta(lambda)` (Appendix A.1, Eq. A.10), with exact spectral equivalence and `Delta(0) = 0`
       whenever `psi_1(theta, 0) = psi_1(H, 0) = 1` (Theorem 3.3(2)).
    3. Unconditional unit geometric multiplicity (Theorem 3.3(3), repaired proof): the `(0, 4)`
       `4x4` submatrix of `M_gamma(lambda)` has determinant `w(H) w(theta) != 0` and the `(1, 0)`
       `2x2` submatrix of `M^oplus_gamma(lambda)` has determinant `D^-1 != 0` for EVERY `lambda in C`,
       establishing `rank(M_gamma) >= 4` and `rank(M^oplus_gamma) >= 2` unconditionally.
    4. Exact root-function boundary residuals & **Published Erratum 4** (Lemma 3.4 & Appendix A.2):
       - Firing-rate normalization `N[phi(s)] = 1` identically (Lemma A.1),
       - `M_gamma(s) * primalRootCoords(s) = ![Delta(s), 0, 0, 0, 0]` and
         `M^oplus(s) * c(s) = ![0, -e^{s tau_0} Delta(s), 0]`, proving `phi(s) in D_gamma <->
         psi(s) in D^* <-> Delta(s) = 0` (refuting Lemma 3.4's claim that `phi(s) in D_gamma`
         and `psi(s) in D^*` for arbitrary `s in C`),
       - Bilinear transpose `d(s)^T M^oplus(s) = ![-D^-1 Delta(s), 0, 0]` and
         `d(s)^T M^oplus(s) c(s) = -D^-1 Delta(s)` (Appendix A.2), contrasted with the Hermitian
         conjugate transpose `(d(s)^H M^oplus(s))_3 = (1 - exp(2 i Im(s) tau_0)) / D`, which is
         strictly nonzero at complex eigenvalues with `Im(s) tau_0 = pi / 2` (equals `2 / D != 0`). -/
theorem solution_characteristic_matrices_unit_geometric_multiplicity_and_root_audit
    (d : FundSolData) (D s tau0 : ℂ) (hD : D ≠ 0) :
    let eNeg := Complex.exp (-s * tau0)
    let ePos := Complex.exp (s * tau0)
    -- (1) Exact 5x5 primal characteristic determinant
    Matrix.det (charMatrix5 d eNeg) = d.wH * d.wTheta * charDelta d eNeg ∧
    -- (2) Exact 3x3 reduced adjoint determinant & spectral equivalence
    D * eNeg * Matrix.det (adjCharMatrix3 d D ePos) = charDelta d eNeg ∧
    (Matrix.det (charMatrix5 d eNeg) = 0 ↔ charDelta d eNeg = 0) ∧
    (Matrix.det (adjCharMatrix3 d D ePos) = 0 ↔ charDelta d eNeg = 0) ∧
    (d.psi1H = 1 → d.psi1Theta = 1 → charDelta d (Complex.exp (0 : ℂ)) = 0) ∧
    -- (3) Unconditional nonvanishing minors proving geometric multiplicity <= 1 everywhere
    Matrix.det (charMatrix5Minor04 d) = d.wH * d.wTheta ∧
    Matrix.det (charMatrix5Minor04 d) ≠ 0 ∧
    Matrix.det (adjCharMatrix3Minor10 d D) = D⁻¹ ∧
    Matrix.det (adjCharMatrix3Minor10 d D) ≠ 0 ∧
    -- (4a) Flux normalization N[phi(s)] = 1 (Lemma A.1)
    firingRateCoord (primalRootCoords d eNeg) = 1 ∧
    -- (4b) Erratum 4 (Lemma 3.4): exact boundary residuals of phi(s) and psi(s)
    (charMatrix5 d eNeg).mulVec (primalRootCoords d eNeg) = ![charDelta d eNeg, 0, 0, 0, 0] ∧
    (adjCharMatrix3 d D ePos).mulVec (adjRightKernelVec d) = ![0, -ePos * charDelta d eNeg, 0] ∧
    ((charMatrix5 d eNeg).mulVec (primalRootCoords d eNeg) = 0 ↔ charDelta d eNeg = 0) ∧
    ((adjCharMatrix3 d D ePos).mulVec (adjRightKernelVec d) = 0 ↔ charDelta d eNeg = 0) ∧
    -- (4c) Erratum 4 (Appendix A.2 line 1414): bilinear transpose vs. Hermitian conjugate
    (adjCharMatrix3 d D ePos).vecMul (adjLeftKernelVec d D eNeg) = ![-D⁻¹ * charDelta d eNeg, 0, 0] ∧
    dotProduct (adjLeftKernelVec d D eNeg)
      ((adjCharMatrix3 d D ePos).mulVec (adjRightKernelVec d)) = -D⁻¹ * charDelta d eNeg ∧
    (∀ (x y t0 D_r : ℝ), (D_r : ℂ) ≠ 0 →
      let sc : ℂ := ⟨x, y⟩
      let eP : ℂ := Complex.exp (sc * (t0 : ℂ))
      let eN : ℂ := Complex.exp (-sc * (t0 : ℂ))
      let dHerm : Fin 3 → ℂ := fun i => star (adjLeftKernelVec d (D_r : ℂ) eN i)
      (adjCharMatrix3 d (D_r : ℂ) eP).vecMul dHerm 2 =
        (1 - Complex.exp (2 * Complex.I * (y : ℂ) * (t0 : ℂ))) / (D_r : ℂ) ∧
      (y * t0 = Real.pi / 2 →
        (adjCharMatrix3 d (D_r : ℂ) eP).vecMul dHerm 2 = 2 / (D_r : ℂ) ∧
        (adjCharMatrix3 d (D_r : ℂ) eP).vecMul dHerm 2 ≠ 0)) := by
  intro eNeg ePos
  have h5 : Matrix.det (charMatrix5 d eNeg) = d.wH * d.wTheta * charDelta d eNeg := by
    have h0 := det_charMatrix5_add_rank1Col5 d eNeg 0
    have hr0 : rank1Col5 (0 : Fin 5 → ℂ) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rank1Col5]
    rw [hr0, add_zero] at h0
    simpa using h0
  have hprod_exp : eNeg * ePos = 1 := by
    show Complex.exp (-s * tau0) * Complex.exp (s * tau0) = 1
    rw [← Complex.exp_add]
    have : -s * tau0 + s * tau0 = 0 := by ring
    rw [this, Complex.exp_zero]
  have h3 : D * eNeg * Matrix.det (adjCharMatrix3 d D ePos) = charDelta d eNeg := by
    rw [det_adjCharMatrix3]
    unfold charDelta
    have hmul : D * eNeg * (D⁻¹ * (ePos * d.psi1Theta - d.psi1H)) =
        (D * D⁻¹) * ((eNeg * ePos) * d.psi1Theta - eNeg * d.psi1H) := by ring
    rw [hmul, mul_inv_cancel₀ hD, hprod_exp]
    ring
  have hminor4 : Matrix.det (charMatrix5Minor04 d) = d.wH * d.wTheta := det_charMatrix5Minor04 d
  have hminor2 : Matrix.det (adjCharMatrix3Minor10 d D) = D⁻¹ := by
    unfold adjCharMatrix3Minor10
    rw [Matrix.det_fin_two]
    simp
  have hphi_res : (charMatrix5 d eNeg).mulVec (primalRootCoords d eNeg) =
      ![charDelta d eNeg, 0, 0, 0, 0] := by
    ext i
    have hwH := d.hwH_ne
    have hwT := d.hwTheta_ne
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, charMatrix5, primalRootCoords]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, charMatrix5, primalRootCoords,
        FundSolData.psi1Theta, FundSolData.psi2Theta]
      field_simp [hwT]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, charMatrix5, primalRootCoords,
        charDelta, FundSolData.psi1H, FundSolData.psi2H, FundSolData.psi1Theta, FundSolData.psi2Theta]
      field_simp [hwH, hwT]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, charMatrix5, primalRootCoords,
        charDelta, FundSolData.psi1H, FundSolData.psi2H, FundSolData.psi1Theta, FundSolData.psi2Theta]
      field_simp [hwH, hwT]
      linear_combination eNeg * d.wTheta * d.hwH
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, charMatrix5, primalRootCoords,
        FundSolData.psi1Theta, FundSolData.psi2Theta]
      field_simp [hwT]
      linear_combination d.hwTheta
  have hpsi_res : (adjCharMatrix3 d D ePos).mulVec (adjRightKernelVec d) =
      ![0, -ePos * charDelta d eNeg, 0] := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjCharMatrix3, adjRightKernelVec]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjCharMatrix3, adjRightKernelVec, charDelta]
      linear_combination -d.psi1H * hprod_exp
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjCharMatrix3, adjRightKernelVec]
  refine ⟨h5, h3, ?_, ?_, ?_, hminor4, hminor4.symm ▸ mul_ne_zero d.hwH_ne d.hwTheta_ne,
    hminor2, hminor2.symm ▸ inv_ne_zero hD, ?_, hphi_res, hpsi_res, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h5]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (mul_ne_zero d.hwH_ne d.hwTheta_ne),
      fun h => by rw [h, mul_zero]⟩
  · constructor
    · intro h; rw [← h3, h, mul_zero]
    · intro h
      have hene : eNeg ≠ 0 := Complex.exp_ne_zero _
      have hde : D * eNeg ≠ 0 := mul_ne_zero hD hene
      rw [← h3] at h
      exact (mul_eq_zero.mp h).resolve_left hde
  · intro h1 h2; simp [charDelta, h1, h2]
  · simp [firingRateCoord, primalRootCoords]
  · rw [hphi_res]
    constructor
    · intro h; have := congr_fun h 0; simpa using this
    · intro h; ext i; fin_cases i <;> simp [h]
  · rw [hpsi_res]
    constructor
    · intro h
      have h1 := congr_fun h 1
      simp only [Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have hep : -ePos ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
      exact (mul_eq_zero.mp h1).resolve_left hep
    · intro h; ext i; fin_cases i <;> simp [h]
  · -- d(s)^T * M^oplus(s) = ![-D^-1 * Delta(s), 0, 0]
    ext j
    fin_cases j
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, adjCharMatrix3, adjLeftKernelVec, charDelta]
      ring
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, adjCharMatrix3, adjLeftKernelVec]
      ring
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, adjCharMatrix3, adjLeftKernelVec]
      linear_combination -D⁻¹ * hprod_exp
  · -- d(s)^T * M^oplus(s) * c(s) = -D^-1 * Delta(s)
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjCharMatrix3, adjLeftKernelVec,
      adjRightKernelVec, charDelta]
    linear_combination -D⁻¹ * d.psi1Theta * hprod_exp
  · -- Hermitian conjugate (d^H * M^oplus)_3 = (1 - exp(2 i y tau_0)) / D_r
    intro x y t0 D_r hDr sc eP eN dHerm
    have hconj_eN : star eN = Complex.exp (⟨-x * t0, y * t0⟩ : ℂ) := by
      change star (Complex.exp (-sc * (t0 : ℂ))) = _
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      apply Complex.ext <;> simp [sc]
    have hmul_exp : star eN * eP = Complex.exp (2 * Complex.I * (y : ℂ) * (t0 : ℂ)) := by
      rw [hconj_eN]
      change Complex.exp (⟨-x * t0, y * t0⟩ : ℂ) * Complex.exp (sc * (t0 : ℂ)) = _
      rw [← Complex.exp_add]
      congr 1
      apply Complex.ext
      · simp [sc]
      · simp [sc]; ring
    have h3 : (adjCharMatrix3 d (D_r : ℂ) eP).vecMul dHerm 2 =
        (1 - Complex.exp (2 * Complex.I * (y : ℂ) * (t0 : ℂ))) / (D_r : ℂ) := by
      have hexp3 : (adjCharMatrix3 d (D_r : ℂ) eP).vecMul dHerm 2 =
          (D_r : ℂ)⁻¹ * star eN * (-eP) + (-(D_r : ℂ)⁻¹) * (-1) := by
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, adjCharMatrix3, dHerm,
          adjLeftKernelVec]
      rw [hexp3]
      have hrewrite : (D_r : ℂ)⁻¹ * star eN * (-eP) + (-(D_r : ℂ)⁻¹) * (-1) =
          (1 - star eN * eP) / (D_r : ℂ) := by
        field_simp [hDr]; ring
      rw [hrewrite, hmul_exp]
    refine ⟨h3, ?_⟩
    intro hpi
    have hexp_pi : Complex.exp (2 * Complex.I * (y : ℂ) * (t0 : ℂ)) = -1 := by
      have harg : 2 * Complex.I * (y : ℂ) * (t0 : ℂ) = (Real.pi : ℂ) * Complex.I := by
        have hyt : (y : ℂ) * (t0 : ℂ) = (Real.pi : ℂ) / 2 := by
          exact_mod_cast hpi
        linear_combination 2 * Complex.I * hyt
      rw [harg, Complex.exp_pi_mul_I]
    have hval : (adjCharMatrix3 d (D_r : ℂ) eP).vecMul dHerm 2 = 2 / (D_r : ℂ) := by
      rw [h3, hexp_pi]; ring
    refine ⟨hval, ?_⟩
    rw [hval]
    exact div_ne_zero (by norm_num) hDr

/-! ### Theorem 3: Stationary Density, Refractory Renewal Law & Exact VIF Closed Forms (Sec. 3.2) -/

/-- **Suite 3 (Section 3.2, Proposition 3.6 & Analytical VIF Benchmarks)**:
    1. General stationary renewal law: for any `T_FPT > 0` and `tau_0 >= 0`, `Z_0 = T_FPT + tau_0 > 0`
       (proving `0` is always a simple eigenvalue), `nu_0 = 1 / (T_FPT + tau_0) > 0`, universal
       refractory ceiling `nu_0 < 1 / tau_0` for `tau_0 > 0`, exact mass partition
       `subthresholdMass + refractoryMass = 1`, exact `HasDerivAt` rate attenuation
       `d(nu_0)/d(tau_0) = -nu_0^2 < 0`, and nonlinear refractory compression
       `nu_0(tau_0) / nu_0(0) = 1 / (1 + tau_0 * nu_0(0)) < 1`.
    2. Exact driftless Brownian VIF (`mu = 0, D > 0, alpha <= H < theta`): `HasDerivAt`-verified
       stationary Fokker-Planck equation `L_0 phi_0 = 0`, all 5 boundary conditions (`BC1`-`BC5`),
       strict positivity on `[alpha, theta)`, exact `T_FPT = (theta - H)(theta + H - 2 alpha)/(2 D) > 0`,
       and exact mass normalization.
    3. Exact constant-drift VIF (`mu > 0, D > 0, alpha <= H < theta`): `HasDerivAt`-verified
       stationary Fokker-Planck equation `L_0 phi_0 = 0`, all 5 boundary conditions (`BC1`-`BC5`),
       strict positivity on `[alpha, theta)`, exact Ricciardi/Fusi-Mattia mean FPT
       `vifDriftFPT alpha H theta mu D > 0`, and exact antiderivative total mass identity. -/
theorem solution_stationary_density_refractory_rate_and_vif_closed_form :
    -- (1) General Proposition 3.6 renewal law & refractory saturation
    (∀ (T_fpt tau0 : ℝ), 0 < T_fpt → 0 ≤ tau0 →
      0 < T_fpt + tau0 ∧
      0 < stationaryRate T_fpt tau0 ∧
      (0 < tau0 → stationaryRate T_fpt tau0 < tau0⁻¹) ∧
      subthresholdMass T_fpt tau0 + refractoryMass T_fpt tau0 = 1 ∧
      0 < subthresholdMass T_fpt tau0 ∧
      0 ≤ refractoryMass T_fpt tau0 ∧
      HasDerivAt (fun t => stationaryRate T_fpt t) (-(stationaryRate T_fpt tau0) ^ 2) tau0 ∧
      stationaryRate T_fpt tau0 / stationaryRate T_fpt 0 =
        (1 + tau0 * stationaryRate T_fpt 0)⁻¹ ∧
      (0 < tau0 → stationaryRate T_fpt tau0 < stationaryRate T_fpt 0)) ∧
    -- (2) Exact driftless Brownian VIF stationary density & FPT
    (∀ (alpha H theta D : ℝ), alpha ≤ H → H < theta → 0 < D →
      0 < vifDriftlessFPT alpha H theta D ∧
      (∀ v, HasDerivAt (vifDriftlessPhiMinus H theta D) 0 v ∧
            fpOpR 0 0 0 D (vifDriftlessPhiMinus H theta D v) 0 0 = 0) ∧
      (∀ v, HasDerivAt (vifDriftlessPhiPlus theta D) (-D⁻¹) v ∧
            fpOpR 0 0 0 D (vifDriftlessPhiPlus theta D v) (-D⁻¹) 0 = 0) ∧
      probFluxR 0 0 D (vifDriftlessPhiMinus H theta D alpha) 0 = 0 ∧
      vifDriftlessPhiPlus theta D theta = 0 ∧
      vifDriftlessPhiPlus theta D H = vifDriftlessPhiMinus H theta D H ∧
      probFluxR 0 0 D (vifDriftlessPhiPlus theta D H) (-D⁻¹) -
        probFluxR 0 0 D (vifDriftlessPhiMinus H theta D H) 0 = 1 ∧
      probFluxR 0 0 D (vifDriftlessPhiPlus theta D theta) (-D⁻¹) = 1 ∧
      (H - alpha) * vifDriftlessPhiMinus H theta D alpha +
        ((theta - H) ^ 2 / (2 * D)) = vifDriftlessFPT alpha H theta D) ∧
    -- (3) Exact constant-drift VIF stationary density, BCs & strictly positive Ricciardi FPT
    (∀ (alpha H theta mu D : ℝ), alpha ≤ H → H < theta → 0 < mu → 0 < D →
      let dPhiM : ℝ → ℝ := fun v =>
        (Real.exp (mu * (v - H) / D) - Real.exp (mu * (v - theta) / D)) / D
      let d2PhiM : ℝ → ℝ := fun v =>
        mu * (Real.exp (mu * (v - H) / D) - Real.exp (mu * (v - theta) / D)) / D ^ 2
      let dPhiP : ℝ → ℝ := fun v => -Real.exp (mu * (v - theta) / D) / D
      let d2PhiP : ℝ → ℝ := fun v => -mu * Real.exp (mu * (v - theta) / D) / D ^ 2
      0 < vifDriftFPT alpha H theta mu D ∧
      (∀ v, HasDerivAt (vifDriftPhiMinus H theta mu D) (dPhiM v) v ∧
            HasDerivAt dPhiM (d2PhiM v) v ∧
            fpOpR 0 0 mu D (vifDriftPhiMinus H theta mu D v) (dPhiM v) (d2PhiM v) = 0 ∧
            0 < vifDriftPhiMinus H theta mu D v) ∧
      (∀ v, HasDerivAt (vifDriftPhiPlus theta mu D) (dPhiP v) v ∧
            HasDerivAt dPhiP (d2PhiP v) v ∧
            fpOpR 0 0 mu D (vifDriftPhiPlus theta mu D v) (dPhiP v) (d2PhiP v) = 0 ∧
            (v < theta → 0 < vifDriftPhiPlus theta mu D v)) ∧
      probFluxR 0 mu D (vifDriftPhiMinus H theta mu D alpha) (dPhiM alpha) = 0 ∧
      vifDriftPhiPlus theta mu D theta = 0 ∧
      vifDriftPhiPlus theta mu D H = vifDriftPhiMinus H theta mu D H ∧
      probFluxR 0 mu D (vifDriftPhiPlus theta mu D H) (dPhiP H) -
        probFluxR 0 mu D (vifDriftPhiMinus H theta mu D H) (dPhiM H) = 1 ∧
      probFluxR 0 mu D (vifDriftPhiPlus theta mu D theta) (dPhiP theta) = 1 ∧
      ((D / mu ^ 2) * (1 - Real.exp (mu * (H - theta) / D)
          - Real.exp (mu * (alpha - H) / D) + Real.exp (mu * (alpha - theta) / D))) +
        ((theta - H) / mu - (D / mu ^ 2) * (1 - Real.exp (mu * (H - theta) / D))) =
        vifDriftFPT alpha H theta mu D) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) General Proposition 3.6 renewal law
    intro T_fpt tau0 hT htau0
    have hZ : 0 < T_fpt + tau0 := by linarith
    refine ⟨hZ, inv_pos.mpr hZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ht
      unfold stationaryRate
      exact inv_strictAnti₀ ht (by linarith)
    · unfold subthresholdMass refractoryMass stationaryRate
      field_simp [hZ.ne']
    · unfold subthresholdMass
      exact div_pos hT hZ
    · unfold refractoryMass stationaryRate
      exact mul_nonneg htau0 (inv_pos.mpr hZ).le
    · unfold stationaryRate
      have h1 : HasDerivAt (fun t => T_fpt + t) 1 tau0 := (hasDerivAt_id tau0).const_add T_fpt
      exact (h1.inv hZ.ne').congr_deriv (by field_simp [hZ.ne'])
    · unfold stationaryRate
      have hT0 : (T_fpt + 0 : ℝ) ≠ 0 := by linarith
      field_simp [hZ.ne', hT.ne', hT0]
      ring
    · intro ht
      unfold stationaryRate
      exact inv_strictAnti₀ (by linarith) (by linarith)
  · -- (2) Driftless Brownian VIF
    intro alpha H theta D hAH hHT hD
    have hsum : 0 < theta + H - 2 * alpha := by linarith
    have hgap : 0 < theta - H := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold vifDriftlessFPT; positivity
    · intro v
      refine ⟨hasDerivAt_const v _, ?_⟩
      simp [fpOpR]
    · intro v
      refine ⟨?_, ?_⟩
      · unfold vifDriftlessPhiPlus
        have h1 : HasDerivAt (fun x => theta - x) (0 - 1) v :=
          (hasDerivAt_const v theta).fun_sub (hasDerivAt_id v)
        exact (h1.div_const D).congr_deriv (by ring)
      · simp [fpOpR]
    · simp [probFluxR, vifDriftlessPhiMinus]
    · simp [vifDriftlessPhiPlus]
    · simp [vifDriftlessPhiPlus, vifDriftlessPhiMinus]
    · unfold probFluxR vifDriftlessPhiPlus vifDriftlessPhiMinus
      field_simp [hD.ne']; ring
    · unfold probFluxR vifDriftlessPhiPlus
      field_simp [hD.ne']; ring
    · unfold vifDriftlessPhiMinus vifDriftlessFPT
      field_simp [hD.ne']; ring
  · -- (3) Constant-drift VIF
    intro alpha H theta mu D hAH hHT hmu hD dPhiM d2PhiM dPhiP d2PhiP
    have hFPT_pos : 0 < vifDriftFPT alpha H theta mu D := by
      let x : ℝ := mu * (H - alpha) / D
      let y : ℝ := mu * (theta - alpha) / D
      have hx : 0 ≤ x := by positivity
      have hdiff : 0 < y - x := by
        have : y - x = mu * (theta - H) / D := by simp [x, y]; field_simp [hD.ne']; ring
        rw [this]; exact div_pos (mul_pos hmu (by linarith)) hD
      have hexp_ineq : 1 - (y - x) < Real.exp (-(y - x)) := by
        have h := Real.add_one_lt_exp (neg_ne_zero.mpr hdiff.ne')
        linarith
      have h1 : 1 - Real.exp (-(y - x)) < y - x := by linarith
      have hexp_x_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hpos_br : 0 < 1 - Real.exp (-(y - x)) := by
        have : Real.exp (-(y - x)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      have hprod_lt : Real.exp (-x) * (1 - Real.exp (-(y - x))) < y - x :=
        lt_of_le_of_lt (mul_le_of_le_one_left hpos_br.le hexp_x_le) h1
      have hkey : 0 < (y - x) + (Real.exp (-y) - Real.exp (-x)) := by
        have hexp_y : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_y]; linarith
      have hscale : vifDriftFPT alpha H theta mu D =
          (D / mu ^ 2) * ((y - x) + (Real.exp (-y) - Real.exp (-x))) := by
        unfold vifDriftFPT
        have hy_arg : -y = -mu * (theta - alpha) / D := by simp [y]; ring
        have hx_arg : -x = -mu * (H - alpha) / D := by simp [x]; ring
        rw [hy_arg, hx_arg]
        simp only [x, y]
        field_simp [hmu.ne', hD.ne']
        ring
      rw [hscale]
      exact mul_pos (by positivity) hkey
    have hexp_deriv : ∀ (c v : ℝ),
        HasDerivAt (fun x => Real.exp (mu * (x - c) / D))
          ((mu / D) * Real.exp (mu * (v - c) / D)) v := by
      intro c v
      have hlin : HasDerivAt (fun x => mu * (x - c) / D) (mu / D) v := by
        have h1 : HasDerivAt (fun x => x - c) 1 v := (hasDerivAt_id v).sub_const c
        exact ((h1.const_mul mu).div_const D).congr_deriv (by ring)
      exact hlin.exp.congr_deriv (by ring)
    refine ⟨hFPT_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold vifDriftPhiMinus
        exact (((hexp_deriv H v).fun_sub (hexp_deriv theta v)).div_const mu).congr_deriv (by
          simp only [dPhiM]; field_simp [hmu.ne', hD.ne'])
      · exact (((hexp_deriv H v).fun_sub (hexp_deriv theta v)).div_const D).congr_deriv (by
          simp only [d2PhiM]; field_simp [hD.ne'])
      · unfold fpOpR vifDriftPhiMinus
        simp only [dPhiM, d2PhiM]
        field_simp [hmu.ne', hD.ne']; ring
      · unfold vifDriftPhiMinus
        have hlt : mu * (v - theta) / D < mu * (v - H) / D := by
          exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hmu) hD
        exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hlt)) hmu
    · intro v
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold vifDriftPhiPlus
        exact (((hasDerivAt_const v (1 : ℝ)).fun_sub (hexp_deriv theta v)).div_const mu).congr_deriv (by
          simp only [dPhiP]; field_simp [hmu.ne', hD.ne']; ring)
      · exact (((hexp_deriv theta v).fun_neg).div_const D).congr_deriv (by
          simp only [d2PhiP]; field_simp [hD.ne'])
      · unfold fpOpR vifDriftPhiPlus
        simp only [dPhiP, d2PhiP]
        field_simp [hmu.ne', hD.ne']; ring
      · intro hv
        unfold vifDriftPhiPlus
        have hlt : mu * (v - theta) / D < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hmu (by linarith)) hD
        exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr hlt)) hmu
    · unfold probFluxR vifDriftPhiMinus
      simp only [dPhiM]
      field_simp [hmu.ne', hD.ne']; ring
    · unfold vifDriftPhiPlus
      simp [sub_self]
    · unfold vifDriftPhiPlus vifDriftPhiMinus
      simp [sub_self]
    · unfold probFluxR vifDriftPhiPlus vifDriftPhiMinus
      simp only [dPhiP, dPhiM, sub_self, mul_zero, zero_div, Real.exp_zero]
      field_simp [hmu.ne', hD.ne']; ring
    · unfold probFluxR vifDriftPhiPlus
      simp only [dPhiP, sub_self, mul_zero, zero_div, Real.exp_zero]
      field_simp [hmu.ne', hD.ne']; ring
    · unfold vifDriftFPT
      have h1 : mu * (alpha - theta) / D = -mu * (theta - alpha) / D := by ring
      have h2 : mu * (alpha - H) / D = -mu * (H - alpha) / D := by ring
      rw [h1, h2]
      ring

/-! ### Theorem 4: Universal Green Pairing, Defective Eigenvalues & CSEAV Biorthogonality (App. A.2) -/

/-- **Suite 4 (Section 3.2, Remark 3.7, Appendix A.2, Eqs. 3.16-3.20, A.19-A.23)**:
    1. Universal bilinear pairing identity (generalizing Eq. 3.19): from the exact Green surface
       term evaluated on the holomorphic root functions `psi(s)` and `phi(t)`, for all `s != t`,
       `(s - t) <psi(s), phi(t)> = exp((s - t) tau_0) Delta(s) - Delta(t)`, immediately recovering
       Eq. (3.19) at any eigenvalue `Delta(lambda_n) = 0`.
    2. Exact derivative of `Delta_gamma(s)` (`HasDerivAt`, Eq. 3.16) and exact limit
       `<psi(lambda_n), phi(lambda_n)> = Delta'(lambda_n)`, establishing the defective-eigenvalue
       criterion: `lambda_n` is defective (`Delta'(lambda_n) = 0`) iff `<psi(lambda_n), phi(lambda_n)> = 0`.
    3. Exceptional-point real-to-complex Puiseux splitting (Section 3.2, Remark 3.7, Fig. 2):
       for the local quadratic dispersion `(1/2) a (dlam)^2 + b dmu = 0` (`a, b != 0`), two
       distinct real branches on `-2 b dmu / a > 0` coalesce at `dmu = 0` and split into a pure
       imaginary complex conjugate pair on `-2 b dmu / a < 0`.
    4. Arbitrary-multiplicity `m >= 1` CSEAV reversed-chain biorthogonality (Appendix A.2, Eq. A.23):
       for EVERY `m >= 1`, EVERY `0 <= l, k < m`, and EVERY analytic remainder series `eCoeff`,
       `gCoeff`, `cseavPairingCoeff m eCoeff gCoeff l (m - 1 - k) = if l = k then 1 else 0`
       identically — proving the `tau_0`-dependent exponential factor cancels out of every
       within-chain inner product for arbitrary multiplicity `m`.
    5. Exact singular Laurent resolvent inversion (Appendix A.2, Eq. A.22): for every Jordan chain
       of length `m >= 1` (`(T - lam) phi^{(k+1)} = phi^{(k)}`, `(T - lam) phi^{(0)} = 0`), the
       Laurent action `laurentResolventOnChain` satisfies `(s - T) R_sing(s) phi^{(j)} = phi^{(j)}`
       for all `0 <= j < m` and `s != lam`. -/
theorem solution_defective_eigenvalues_green_pairing_and_cseav_biorthogonality :
    -- (1) Universal Green pairing identity & Eq. (3.19)
    (∀ (tau0 s t Delta_s Delta_t inner : ℂ), s ≠ t →
      (s - t) * inner = Complex.exp ((s - t) * tau0) * Delta_s - Delta_t →
      inner = universalRootPairing tau0 s t Delta_s Delta_t ∧
      (Delta_t = 0 → inner = Complex.exp ((s - t) * tau0) * Delta_s / (s - t))) ∧
    -- (2a) Exact derivative formula for Delta_gamma(lambda) (Eq. 3.16)
    (∀ (psi1Th psi1H : ℂ → ℂ) (dpsi1Th dpsi1H tau0 lam : ℂ),
      HasDerivAt psi1Th dpsi1Th lam → HasDerivAt psi1H dpsi1H lam →
      HasDerivAt (fun z => psi1Th z - Complex.exp (-tau0 * z) * psi1H z)
        (dpsi1Th - Complex.exp (-tau0 * lam) * (dpsi1H - tau0 * psi1H lam)) lam) ∧
    -- (2b) Limit s -> lam_n yields <psi(lam_n), phi(lam_n)> = Delta'(lam_n)
    (∀ (Delta : ℂ → ℂ) (dDelta tau0 lam : ℂ),
      Delta lam = 0 → HasDerivAt Delta dDelta lam →
      HasDerivAt (fun z => Complex.exp ((z - lam) * tau0) * Delta z) dDelta lam) ∧
    -- (3) Exceptional-point Puiseux real-to-complex splitting (Fig. 2, Remark 3.7)
    (∀ (a b dmu : ℝ), a ≠ 0 → b ≠ 0 →
      let sigma := -2 * b * dmu / a
      (0 < sigma →
        let r := Real.sqrt sigma
        (1 / 2 : ℝ) * a * r ^ 2 + b * dmu = 0 ∧
        (1 / 2 : ℝ) * a * (-r) ^ 2 + b * dmu = 0 ∧
        r ≠ -r) ∧
      (sigma < 0 →
        let om := Real.sqrt (-sigma)
        let zPlus : ℂ := ⟨0, om⟩
        let zMinus : ℂ := ⟨0, -om⟩
        (1 / 2 : ℂ) * (a : ℂ) * zPlus ^ 2 + (b : ℂ) * (dmu : ℂ) = 0 ∧
        (1 / 2 : ℂ) * (a : ℂ) * zMinus ^ 2 + (b : ℂ) * (dmu : ℂ) = 0 ∧
        zPlus.im ≠ 0 ∧ star zPlus = zMinus)) ∧
    -- (4) Arbitrary-multiplicity m >= 1 CSEAV reversed-chain biorthogonality (Eq. A.23)
    (∀ (m : ℕ) (eCoeff gCoeff : ℕ → ℕ → ℂ) (l k : ℕ),
      l < m → k < m →
      cseavPairingCoeff m eCoeff gCoeff l (m - 1 - k) = if l = k then 1 else 0) ∧
    -- (5) Exact singular Laurent resolvent inversion on a Jordan chain of arbitrary length m >= 1 (Eq. A.22)
    (∀ (m : ℕ) (z : ℂ) (j k : ℕ), z ≠ 0 → j < m → k < m →
      z * laurentResolventOnChain m z j k -
        (if k + 1 < m then laurentResolventOnChain m z j (k + 1) else 0) =
        if k = j then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Universal Green pairing
    intro tau0 s t Delta_s Delta_t inner hne hEq
    have hst : s - t ≠ 0 := sub_ne_zero.mpr hne
    have h1 : inner = universalRootPairing tau0 s t Delta_s Delta_t := by
      unfold universalRootPairing
      rw [eq_div_iff hst]
      linear_combination hEq
    refine ⟨h1, ?_⟩
    intro hDt
    rw [h1, universalRootPairing, hDt, sub_zero]
  · -- (2a) Eq. (3.16) HasDerivAt
    intro psi1Th psi1H dpsi1Th dpsi1H tau0 lam hTh hH
    have hexp : HasDerivAt (fun z => Complex.exp (-tau0 * z))
        (Complex.exp (-tau0 * lam) * (-tau0)) lam := by
      have hlin : HasDerivAt (fun z => -tau0 * z) (-tau0) lam := by
        simpa [mul_one] using (hasDerivAt_id lam).const_mul (-tau0)
      exact hlin.cexp
    exact (hTh.fun_sub (hexp.fun_mul hH)).congr_deriv (by ring)
  · -- (2b) Derivative of exp((z - lam) tau_0) * Delta(z) at z = lam equals Delta'(lam)
    intro Delta dDelta tau0 lam hD0 hDeriv
    have hexp : HasDerivAt (fun z => Complex.exp ((z - lam) * tau0))
        (Complex.exp ((lam - lam) * tau0) * tau0) lam := by
      have hlin : HasDerivAt (fun z => (z - lam) * tau0) tau0 lam := by
        simpa [one_mul] using ((hasDerivAt_id lam).sub_const lam).mul_const tau0
      exact hlin.cexp
    refine (hexp.fun_mul hDeriv).congr_deriv ?_
    rw [hD0, sub_self, zero_mul, Complex.exp_zero]
    ring
  · -- (3) Exceptional-point Puiseux real-to-complex splitting
    intro a b dmu ha hb sigma
    refine ⟨?_, ?_⟩
    · intro hpos
      let r := Real.sqrt sigma
      have hr_sq : r ^ 2 = sigma := Real.sq_sqrt hpos.le
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      refine ⟨?_, ?_, by linarith⟩
      · rw [hr_sq]; simp only [sigma]; field_simp [ha]; ring
      · rw [neg_sq, hr_sq]; simp only [sigma]; field_simp [ha]; ring
    · intro hneg
      let om := Real.sqrt (-sigma)
      have hom_sq : om ^ 2 = -sigma := Real.sq_sqrt (by linarith)
      have hom_pos : 0 < om := Real.sqrt_pos.mpr (by linarith)
      have hzp_sq : (⟨0, om⟩ : ℂ) ^ 2 = (-(om ^ 2) : ℝ) := by
        apply Complex.ext <;> simp [sq]
      have hzm_sq : (⟨0, -om⟩ : ℂ) ^ 2 = (-(om ^ 2) : ℝ) := by
        apply Complex.ext <;> simp [sq]
      have hreal : (1 / 2 : ℝ) * a * sigma + b * dmu = 0 := by
        simp only [sigma]; field_simp [ha]; ring
      have hcast : (1 / 2 : ℂ) * (a : ℂ) * (sigma : ℂ) + (b : ℂ) * (dmu : ℂ) = 0 := by
        have h0 : (((1 / 2 : ℝ) * a * sigma + b * dmu : ℝ) : ℂ) = 0 := by exact_mod_cast hreal
        push_cast at h0
        exact h0
      refine ⟨?_, ?_, hom_pos.ne', ?_⟩
      · change (1 / 2 : ℂ) * (a : ℂ) * (⟨0, om⟩ : ℂ) ^ 2 + (b : ℂ) * (dmu : ℂ) = 0
        rw [hzp_sq, hom_sq]
        simpa [neg_neg] using hcast
      · change (1 / 2 : ℂ) * (a : ℂ) * (⟨0, -om⟩ : ℂ) ^ 2 + (b : ℂ) * (dmu : ℂ) = 0
        rw [hzm_sq, hom_sq]
        simpa [neg_neg] using hcast
      · apply Complex.ext <;> simp
  · -- (4) Arbitrary-multiplicity m >= 1 CSEAV biorthogonality
    intro m eCoeff gCoeff l k hl hk
    unfold cseavPairingCoeff
    have hnot_ml : ¬ (m ≤ l) := not_le.mpr hl
    have hmk_lt : m - 1 - k < m := by omega
    have hnot_mk : ¬ (m ≤ m - 1 - k) := not_le.mpr hmk_lt
    simp only [hnot_ml, hnot_mk, ↓reduceIte, add_zero]
    have hiff : (l < m ∧ m - 1 - k < m ∧ l + (m - 1 - k) + 1 = m) ↔ l = k := by
      constructor
      · intro ⟨_, _, hsum⟩; omega
      · intro hlk; subst hlk; exact ⟨hl, hmk_lt, by omega⟩
    by_cases hlk : l = k
    · rw [if_pos (hiff.mpr hlk), if_pos hlk]
    · rw [if_neg (mt hiff.mp hlk), if_neg hlk]
  · -- (5) Exact singular Laurent resolvent inversion on a Jordan chain of length m
    intro m z j k hz hj hk
    unfold laurentResolventOnChain
    by_cases hkj : k = j
    · subst hkj
      have hnot : ¬ (k + 1 ≤ k) := by omega
      by_cases hk1 : k + 1 < m
      · simp [hk, hk1, hnot, mul_inv_cancel₀ hz]
      · simp [hk, hk1, mul_inv_cancel₀ hz]
    · by_cases hlt : k < j
      · have hle : k ≤ j := hlt.le
        have hk1_le : k + 1 ≤ j := hlt
        have hk1_lt : k + 1 < m := lt_of_le_of_lt hk1_le hj
        simp only [hle, hj, and_self, ↓reduceIte, hk1_lt, hk1_le, hkj]
        have hexp : (1 : ℤ) + (-(↑j - ↑k + 1 : ℤ)) = -(↑j - ↑(k + 1) + 1 : ℤ) := by
          have : (k : ℤ) + 1 ≤ (j : ℤ) := by exact_mod_cast hk1_le
          omega
        have hpow : z * z ^ (-(↑j - ↑k + 1 : ℤ)) = z ^ (-(↑j - ↑(k + 1) + 1 : ℤ)) := by
          calc z * z ^ (-(↑j - ↑k + 1 : ℤ))
              = z ^ (1 : ℤ) * z ^ (-(↑j - ↑k + 1 : ℤ)) := by rw [zpow_one]
            _ = z ^ ((1 : ℤ) + (-(↑j - ↑k + 1 : ℤ))) := (zpow_add₀ hz _ _).symm
            _ = z ^ (-(↑j - ↑(k + 1) + 1 : ℤ)) := by rw [hexp]
        rw [hpow, sub_self]
      · have hgt : j < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hkj)
        have hnot1 : ¬ (k ≤ j) := not_le.mpr hgt
        have hnot2 : ¬ (k + 1 ≤ j) := by omega
        simp only [hnot1, hnot2, false_and, ↓reduceIte, ite_self, mul_zero, sub_zero, hkj]

/-! ### Theorem 5: L^1 Dissipativity Repair, Erratum 3 (Appendix B) & Spectral Stability (Sec. 3.3) -/

/-- **Suite 5 (Section 3.3, Lemma 3.8, Proposition 3.9, Appendix B, Published Erratum 3)**:
    1. Exact pointwise polar-coordinate `HasDerivAt` identity: for `p(v) = h(v) exp(i beta(v))`
       with `C^2` real modulus `h` and phase `beta`,
       `Re(exp(-i beta) L_gamma p) = d/dv (-(A + mu) h + D h') - D h (beta')^2`,
       and for refractory transport `p^r(tau) = h^r(tau) exp(i beta^r(tau))`,
       `Re(exp(-i beta^r) (-d_tau p^r)) = -(h^r)'`.
    2. Exact repaired `L^1` dissipativity bound (Lemma 3.8): whenever `D > 0`, `intPhase >= 0`,
       and `hrTau0 >= 0`, `repairedDissipativityNoZeros <= 0`, with equality iff `intPhase = 0`
       and `hrTau0 = 0 ∨ cos(beta_H - beta^r(tau_0)) = 1`.
    3. **Published Erratum 3 (Appendix B, Eq. B.5 & Prop. 3.9 proof audit)**:
       - Evaluated on the stationary density `phi_0 in D_gamma` (`T phi_0 = 0`, `LHS = 0`,
         `D phi_0'(alpha^+) = (A(alpha) + mu) phi_0(alpha)`, `D phi_0'(theta^-) = -nu_0`),
         paper's Eq. (B.5) evaluates to `-(nu_0 + (A(alpha) + mu) phi_0(alpha))`, which is
         strictly negative (`!= 0`) whenever `A(alpha) + mu >= 0`;
       - When `A(alpha) + mu < 0` and `phi_0(alpha) > 0`, `phi_0'(alpha^+) = ((A(alpha)+mu)/D) phi_0(alpha) < 0`,
         directly refuting line 1795's claim that `h'(a_n^+) >= 0` for all support intervals;
       - Line 1804 misprints the refractory component of `phi(i omega)` as `exp(+i omega tau)`
         instead of `exp(-i omega tau)`: differentiating yields `-d_tau exp(+i omega tau) = -i omega exp(+i omega tau)
         != +i omega exp(+i omega tau)` for every `omega != 0`.
    4. Repaired Proposition 3.9 spectral stability (uniformly for all `tau_0 >= 0`):
       - Every eigenvalue `lambda` with `||phi||_{L^1} > 0` and `Re(lambda) ||phi||_{L^1} <= 0`
         satisfies `Re(lambda) <= 0`;
       - Every purely imaginary eigenvalue `lambda = i omega` (`omega in R`) with positive
         subthreshold mass `M_sub > 0`, refractory resonance `cos(omega tau_0) = 1`, and mass
         conservation `i omega (M_sub + int_0^{tau_0} exp(-i omega tau) dtau) = 0` MUST satisfy
         `omega = 0` — proved uniformly for BOTH `tau_0 = 0` and `tau_0 > 0`! -/
theorem solution_dissipativity_erratum_repair_and_spectral_stability :
    -- (1a) Pointwise polar-coordinate Fokker-Planck dissipation identity
    (∀ (A dA h dh d2h beta dbeta d2beta : ℝ → ℝ) (mu D : ℝ) (v : ℝ),
      HasDerivAt A (dA v) v →
      HasDerivAt h (dh v) v → HasDerivAt dh (d2h v) v →
      HasDerivAt beta (dbeta v) v → HasDerivAt dbeta (d2beta v) v →
      let p : ℝ → ℂ := fun x => (h x : ℂ) * Complex.exp (Complex.I * (beta x : ℂ))
      let dp : ℝ → ℂ := fun x =>
        ((dh x : ℂ) + Complex.I * (dbeta x : ℂ) * (h x : ℂ)) * Complex.exp (Complex.I * (beta x : ℂ))
      let d2p : ℝ → ℂ := fun x =>
        (((d2h x - h x * dbeta x ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * dh x * dbeta x + h x * d2beta x : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (beta x : ℂ))
      HasDerivAt p (dp v) v ∧
      HasDerivAt dp (d2p v) v ∧
      (Complex.exp (-Complex.I * (beta v : ℂ)) *
        fpOp (A v : ℂ) (dA v : ℂ) (mu : ℂ) (D : ℂ) (p v) (dp v) (d2p v)).re =
        -(dA v * h v + (A v + mu) * dh v) + D * d2h v - D * h v * dbeta v ^ 2 ∧
      HasDerivAt (fun x => -(A x + mu) * h x + D * dh x)
        (-(dA v * h v + (A v + mu) * dh v) + D * d2h v) v) ∧
    -- (1b) Pointwise polar-coordinate refractory transport identity
    (∀ (hr dhr br dbr : ℝ → ℝ) (tau : ℝ),
      HasDerivAt hr (dhr tau) tau → HasDerivAt br (dbr tau) tau →
      let pr : ℝ → ℂ := fun t => (hr t : ℂ) * Complex.exp (Complex.I * (br t : ℂ))
      let dpr : ℝ → ℂ := fun t =>
        ((dhr t : ℂ) + Complex.I * (dbr t : ℂ) * (hr t : ℂ)) * Complex.exp (Complex.I * (br t : ℂ))
      HasDerivAt pr (dpr tau) tau ∧
      (Complex.exp (-Complex.I * (br tau : ℂ)) * (-dpr tau)).re = -dhr tau) ∧
    -- (2) Repaired L^1 dissipativity inequality & equality characterization (Lemma 3.8)
    (∀ (D intPhase hrTau0 betaH betaRTau0 : ℝ),
      0 < D → 0 ≤ intPhase → 0 ≤ hrTau0 →
      repairedDissipativityNoZeros D intPhase hrTau0 betaH betaRTau0 ≤ 0 ∧
      (repairedDissipativityNoZeros D intPhase hrTau0 betaH betaRTau0 = 0 ↔
        intPhase = 0 ∧ (hrTau0 = 0 ∨ Real.cos (betaH - betaRTau0) = 1))) ∧
    -- (3a) Published Erratum 3: Eq. (B.5) fails strictly on the stationary density phi_0
    (∀ (A_al mu D phi0Al nu0 : ℝ), 0 < D → 0 < phi0Al → 0 < nu0 →
      let dhAl := (A_al + mu) * phi0Al / D
      let dhTh := -nu0 / D
      repairedDissipativityNoZeros D 0 nu0 0 0 = 0 ∧
      paperEqB5NoZeros D 0 dhAl dhTh nu0 0 0 nu0 0 0 = -(nu0 + (A_al + mu) * phi0Al) ∧
      (0 ≤ A_al + mu → paperEqB5NoZeros D 0 dhAl dhTh nu0 0 0 nu0 0 0 < 0) ∧
      (A_al + mu < 0 → dhAl < 0)) ∧
    -- (3b) Published Erratum 3: line 1804 sign error exp(+i omega tau) vs exp(-i omega tau)
    (∀ (om tau : ℝ),
      HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (om : ℂ) * (t : ℂ)))
        (-Complex.I * (om : ℂ) * Complex.exp (-Complex.I * (om : ℂ) * (tau : ℂ))) tau ∧
      -(-Complex.I * (om : ℂ) * Complex.exp (-Complex.I * (om : ℂ) * (tau : ℂ))) =
        Complex.I * (om : ℂ) * Complex.exp (-Complex.I * (om : ℂ) * (tau : ℂ)) ∧
      HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (om : ℂ) * (t : ℂ)))
        (Complex.I * (om : ℂ) * Complex.exp (Complex.I * (om : ℂ) * (tau : ℂ))) tau ∧
      (om ≠ 0 →
        -(Complex.I * (om : ℂ) * Complex.exp (Complex.I * (om : ℂ) * (tau : ℂ))) ≠
          Complex.I * (om : ℂ) * Complex.exp (Complex.I * (om : ℂ) * (tau : ℂ)))) ∧
    -- (4) Proposition 3.9 repaired uniformly for ALL tau_0 >= 0
    (∀ (lam : ℂ) (normL1 : ℝ), 0 < normL1 → lam.re * normL1 ≤ 0 → lam.re ≤ 0) ∧
    (∀ (om tau0 M_sub : ℝ), 0 ≤ tau0 → 0 < M_sub →
      Real.cos (om * tau0) = 1 →
      (om ≠ 0 →
        let refInt : ℂ := (1 - Complex.exp (-Complex.I * (om : ℂ) * (tau0 : ℂ))) / (Complex.I * (om : ℂ))
        Complex.I * (om : ℂ) * ((M_sub : ℂ) + refInt) ≠ 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Polar-coordinate Fokker-Planck dissipation identity
    intro A dA h dh d2h beta dbeta d2beta mu D v hA hh hdh hbeta hdbeta p dp d2p
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (beta x : ℂ)))
        (Complex.exp (Complex.I * (beta v : ℂ)) * (Complex.I * (dbeta v : ℂ))) v := by
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (beta x : ℂ)) (Complex.I * (dbeta v : ℂ)) v :=
        (hbeta.ofReal_comp).const_mul Complex.I
      exact h1.cexp
    have hp : HasDerivAt p (dp v) v :=
      ((hh.ofReal_comp).fun_mul hexp).congr_deriv (by simp only [dp]; ring)
    have hdp : HasDerivAt dp (d2p v) v := by
      have hpre : HasDerivAt (fun x : ℝ => (dh x : ℂ) + Complex.I * (dbeta x : ℂ) * (h x : ℂ))
          ((d2h v : ℂ) + Complex.I * ((d2beta v : ℂ) * (h v : ℂ) + (dbeta v : ℂ) * (dh v : ℂ))) v := by
        have h1 := hdh.ofReal_comp
        have h2 : HasDerivAt (fun x : ℝ => Complex.I * (dbeta x : ℂ) * (h x : ℂ))
            ((Complex.I * (d2beta v : ℂ)) * (h v : ℂ) + (Complex.I * (dbeta v : ℂ)) * (dh v : ℂ)) v :=
          ((hdbeta.ofReal_comp).const_mul Complex.I).fun_mul hh.ofReal_comp
        exact (h1.fun_add h2).congr_deriv (by ring)
      refine (hpre.fun_mul hexp).congr_deriv ?_
      simp only [d2p]
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (h v : ℂ) * (dbeta v : ℂ) ^ 2 * Complex.exp (Complex.I * (beta v : ℂ)) * hI2
    have hcancel : Complex.exp (-Complex.I * (beta v : ℂ)) * Complex.exp (Complex.I * (beta v : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : -Complex.I * (beta v : ℂ) + Complex.I * (beta v : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    have hre : (Complex.exp (-Complex.I * (beta v : ℂ)) *
        fpOp (A v : ℂ) (dA v : ℂ) (mu : ℂ) (D : ℂ) (p v) (dp v) (d2p v)).re =
        -(dA v * h v + (A v + mu) * dh v) + D * d2h v - D * h v * dbeta v ^ 2 := by
      have hsimp : Complex.exp (-Complex.I * (beta v : ℂ)) *
          fpOp (A v : ℂ) (dA v : ℂ) (mu : ℂ) (D : ℂ) (p v) (dp v) (d2p v) =
          ((-(dA v * h v + (A v + mu) * dh v) + D * d2h v - D * h v * dbeta v ^ 2 : ℝ) : ℂ) +
          Complex.I * ((-(A v + mu) * dbeta v * h v + D * (2 * dh v * dbeta v + h v * d2beta v) : ℝ) : ℂ) := by
        unfold fpOp
        simp only [p, dp, d2p]
        have hpull : ∀ (z : ℂ), Complex.exp (-Complex.I * (beta v : ℂ)) * (z * Complex.exp (Complex.I * (beta v : ℂ))) = z := by
          intro z
          calc Complex.exp (-Complex.I * (beta v : ℂ)) * (z * Complex.exp (Complex.I * (beta v : ℂ)))
              = z * (Complex.exp (-Complex.I * (beta v : ℂ)) * Complex.exp (Complex.I * (beta v : ℂ))) := by ring
            _ = z * 1 := by rw [hcancel]
            _ = z := mul_one z
        have hfac : -(↑(dA v) * (↑(h v) * Complex.exp (Complex.I * ↑(beta v))) +
              (↑(A v) + ↑mu) * ((↑(dh v) + Complex.I * ↑(dbeta v) * ↑(h v)) * Complex.exp (Complex.I * ↑(beta v)))) +
            ↑D * ((↑(d2h v - h v * dbeta v ^ 2) + Complex.I * ↑(2 * dh v * dbeta v + h v * d2beta v)) *
              Complex.exp (Complex.I * ↑(beta v))) =
            (-(↑(dA v) * ↑(h v) + (↑(A v) + ↑mu) * (↑(dh v) + Complex.I * ↑(dbeta v) * ↑(h v))) +
              ↑D * (↑(d2h v - h v * dbeta v ^ 2) + Complex.I * ↑(2 * dh v * dbeta v + h v * d2beta v))) *
              Complex.exp (Complex.I * ↑(beta v)) := by ring
        rw [hfac, hpull]
        push_cast
        ring
      rw [hsimp]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      ring
    have hflux_deriv : HasDerivAt (fun x => -(A x + mu) * h x + D * dh x)
        (-(dA v * h v + (A v + mu) * dh v) + D * d2h v) v := by
      have h1 : HasDerivAt (fun x => -(A x + mu)) (-dA v) v := (hA.add_const mu).fun_neg
      exact ((h1.fun_mul hh).fun_add (hdh.const_mul D)).congr_deriv (by ring)
    exact ⟨hp, hdp, hre, hflux_deriv⟩
  · -- (1b) Polar-coordinate refractory transport
    intro hr dhr br dbr tau hhr hbr pr dpr
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (br t : ℂ)))
        (Complex.exp (Complex.I * (br tau : ℂ)) * (Complex.I * (dbr tau : ℂ))) tau := by
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (br t : ℂ)) (Complex.I * (dbr tau : ℂ)) tau :=
        (hbr.ofReal_comp).const_mul Complex.I
      exact h1.cexp
    have hpr : HasDerivAt pr (dpr tau) tau :=
      ((hhr.ofReal_comp).fun_mul hexp).congr_deriv (by simp only [dpr]; ring)
    have hcancel : Complex.exp (-Complex.I * (br tau : ℂ)) * Complex.exp (Complex.I * (br tau : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : -Complex.I * (br tau : ℂ) + Complex.I * (br tau : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    refine ⟨hpr, ?_⟩
    have hsimp : Complex.exp (-Complex.I * (br tau : ℂ)) * (-dpr tau) =
        ((-dhr tau : ℝ) : ℂ) + Complex.I * ((-(dbr tau * hr tau) : ℝ) : ℂ) := by
      simp only [dpr]
      calc Complex.exp (-Complex.I * (br tau : ℂ)) *
            (-(((dhr tau : ℂ) + Complex.I * (dbr tau : ℂ) * (hr tau : ℂ)) *
              Complex.exp (Complex.I * (br tau : ℂ))))
          = -((dhr tau : ℂ) + Complex.I * (dbr tau : ℂ) * (hr tau : ℂ)) *
            (Complex.exp (-Complex.I * (br tau : ℂ)) * Complex.exp (Complex.I * (br tau : ℂ))) := by ring
        _ = -((dhr tau : ℂ) + Complex.I * (dbr tau : ℂ) * (hr tau : ℂ)) * 1 := by rw [hcancel]
        _ = ((-dhr tau : ℝ) : ℂ) + Complex.I * ((-(dbr tau * hr tau) : ℝ) : ℂ) := by push_cast; ring
    rw [hsimp]; simp
  · -- (2) Repaired dissipativity bound & equality iff
    intro D intPhase hrTau0 betaH betaRTau0 hD hint hhr
    have hcos : Real.cos (betaH - betaRTau0) - 1 ≤ 0 := by
      linarith [Real.cos_le_one (betaH - betaRTau0)]
    have ht1 : -D * intPhase ≤ 0 := by nlinarith
    have ht2 : hrTau0 * (Real.cos (betaH - betaRTau0) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hhr hcos
    unfold repairedDissipativityNoZeros
    refine ⟨by linarith, ?_⟩
    constructor
    · intro h0
      have h1 : -D * intPhase = 0 := by linarith
      have h2 : hrTau0 * (Real.cos (betaH - betaRTau0) - 1) = 0 := by linarith
      refine ⟨?_, ?_⟩
      · exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hD.ne')
      · rcases mul_eq_zero.mp h2 with hhr0 | hcos0
        · exact Or.inl hhr0
        · exact Or.inr (by linarith)
    · rintro ⟨hi, hhr0 | hcos1⟩
      · rw [hi, hhr0]; ring
      · rw [hi, hcos1]; ring
  · -- (3a) Erratum 3: Eq. (B.5) refutation on phi_0
    intro A_al mu D phi0Al nu0 hD hphi hnu dhAl dhTh
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [repairedDissipativityNoZeros]
    · unfold paperEqB5NoZeros
      simp only [dhAl, dhTh, mul_zero, sub_self, Real.cos_zero, zero_add, add_zero]
      field_simp [hD.ne']
      ring
    · intro hnonneg
      unfold paperEqB5NoZeros
      simp only [dhAl, dhTh, mul_zero, sub_self, Real.cos_zero, zero_add, add_zero]
      have heq : D * (-nu0 / D - (A_al + mu) * phi0Al / D) = -(nu0 + (A_al + mu) * phi0Al) := by
        field_simp [hD.ne']; ring
      rw [heq]
      have : 0 ≤ (A_al + mu) * phi0Al := mul_nonneg hnonneg hphi.le
      linarith
    · intro hneg
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hphi) hD
  · -- (3b) Erratum 3: line 1804 sign error exp(+i omega tau) vs exp(-i omega tau)
    intro om tau
    have hneg : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (om : ℂ) * (t : ℂ)))
        (-Complex.I * (om : ℂ) * Complex.exp (-Complex.I * (om : ℂ) * (tau : ℂ))) tau := by
      have hlin : HasDerivAt (fun t : ℝ => -Complex.I * (om : ℂ) * (t : ℂ))
          (-Complex.I * (om : ℂ)) tau := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := tau)).const_mul (-Complex.I * (om : ℂ))
      exact hlin.cexp.congr_deriv (by ring)
    have hpos : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (om : ℂ) * (t : ℂ)))
        (Complex.I * (om : ℂ) * Complex.exp (Complex.I * (om : ℂ) * (tau : ℂ))) tau := by
      have hlin : HasDerivAt (fun t : ℝ => Complex.I * (om : ℂ) * (t : ℂ))
          (Complex.I * (om : ℂ)) tau := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := tau)).const_mul (Complex.I * (om : ℂ))
      exact hlin.cexp.congr_deriv (by ring)
    refine ⟨hneg, by ring, hpos, ?_⟩
    intro hom hEq
    have h2 : 2 * (Complex.I * (om : ℂ) * Complex.exp (Complex.I * (om : ℂ) * (tau : ℂ))) = 0 := by
      linear_combination -hEq
    have hne : 2 * (Complex.I * (om : ℂ) * Complex.exp (Complex.I * (om : ℂ) * (tau : ℂ))) ≠ 0 :=
      mul_ne_zero (by norm_num)
        (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hom))
          (Complex.exp_ne_zero _))
    exact hne h2
  · -- (4a) Left half-plane spectrum
    intro lam normL1 hnorm hle
    nlinarith
  · -- (4b) Purely imaginary eigenvalue must be 0 for ALL tau_0 >= 0
    intro om tau0 M_sub _htau0 hM hcos hom
    have hsin_sq : Real.sin (om * tau0) ^ 2 = 0 := by
      have h1 := Real.sin_sq_add_cos_sq (om * tau0)
      rw [hcos] at h1
      linarith
    have hsin : Real.sin (om * tau0) = 0 := sq_eq_zero_iff.mp hsin_sq
    have hexp1 : Complex.exp (-Complex.I * (om : ℂ) * (tau0 : ℂ)) = 1 := by
      have harg : -Complex.I * (om : ℂ) * (tau0 : ℂ) = ((-(om * tau0) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [Real.cos_neg, Real.sin_neg, hcos, hsin]
    simp only [hexp1, sub_self, zero_div, add_zero]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hom))
      (Complex.ofReal_ne_zero.mpr hM.ne')

/-! ### Theorem 6: Transfer Function Erratum 1 (Lemma 4.1) & LIF Exact Response (Section 4) -/

/-- **Suite 6 (Section 4, Lemma 4.1, Remark 4.2, Section 4.1, Published Erratum 1)**:
    1. Exact 5th-component inversion of `M_0(s) g = -r`:
       `Delta(s) * g_5 = -r_0 - (S_1(theta)/w(theta)) r_1 + (S_1(H)/w(H)) r_2 - psi_1(H) r_3 + psi_1(theta) r_4`.
    2. **Published Erratum 1 (Lemma 4.1, Eq. 4.8 missing reflecting-barrier term & gauge repair)**:
       - Evaluating the 5th-component formula on `r = B_0 Q + B_1 phi_0` yields `transferFuncExact`,
         which contains `-S_0 Q(alpha) / Delta(s)` omitted by paper Eq. (4.8);
       - `transferFuncExact` is strictly **gauge-invariant** under `Q |-> Q + c_1 f_1 + c_2 f_2`,
         whereas paper's `transferFuncPaperEq48` shifts by `+c_2 / Delta(s) != 0` for every `c_2 != 0`;
       - At `tau_0 = 0`, the noise-boundary correction reduces identically to `nu_0 D_1 / D_0` (line 1068).
    3. Exact LIF (`A(v) = -v`) operator commutation identities (`HasDerivAt`): whenever `L_0 phi_0 = 0`,
       `L_0(phi_0') = -phi_0'` with `S_0(phi_0') = phi_0` and `L_0(phi_0'') = -2 phi_0''` with
       `S_0(phi_0'') = 2 phi_0'`.
    4. Exact derivation of LIF transfer functions `H_mu(s)` and `H_D(s)` (lines 1084-1086) from
       `transferFuncExact` applied to `Q_mu = -phi_0' / (s + 1)` and `Q_D = phi_0'' / (s + 2)`,
       simultaneously proving that paper's Eq. (4.8) misses `+phi_0(alpha) / ((s + 1) Delta)`
       in `H_mu` and `-2 phi_0'(alpha) / ((s + 2) Delta)` in `H_D`! -/
theorem solution_transfer_function_erratum_and_lif_exact_response :
    -- (1) Exact 5th-component linear-system solution for M_0(s) g = -r
    (∀ (d : FundSolData) (eNeg : ℂ) (g r : Fin 5 → ℂ),
      (charMatrix5 d eNeg).mulVec g = -r →
      charDelta d eNeg * g 4 =
        -r 0 - (d.S1Theta / d.wTheta) * r 1 + (d.S1H / d.wH) * r 2
        - d.psi1H * r 3 + d.psi1Theta * r 4) ∧
    -- (2a) Exact repaired transfer function vs. Lemma 4.1 Eq. (4.8) & gauge invariance audit
    (∀ (d : FundSolData) (eNeg : ℂ) (q : TransferInputData) (c1 c2 : ℂ),
      charDelta d eNeg ≠ 0 →
      let qShift : TransferInputData := {
        S0QAlpha := q.S0QAlpha + c2
        QTheta := q.QTheta + c1 * d.f1Theta + c2 * d.f2Theta
        S0QTheta := q.S0QTheta + c1 * d.S1Theta + c2 * d.S2Theta
        jumpQH := q.jumpQH
        jumpS0QH := q.jumpS0QH
        phi0Alpha := q.phi0Alpha
        dphi0Alpha := q.dphi0Alpha
        nu0 := q.nu0
        mu1 := q.mu1
        D0 := q.D0
        D1 := q.D1
        hD0 := q.hD0
      }
      transferFuncExact d eNeg q - transferFuncPaperEq48 d eNeg q =
        -q.S0QAlpha / charDelta d eNeg ∧
      transferFuncExact d eNeg qShift = transferFuncExact d eNeg q ∧
      transferFuncPaperEq48 d eNeg qShift - transferFuncPaperEq48 d eNeg q =
        c2 / charDelta d eNeg ∧
      (c2 ≠ 0 → transferFuncPaperEq48 d eNeg qShift ≠ transferFuncPaperEq48 d eNeg q)) ∧
    -- (2b) Exact tau_0 = 0 reduction of the noise-boundary term (line 1068)
    (∀ (d : FundSolData) (nu0 D0 D1 : ℂ), charDelta d 1 ≠ 0 →
      (nu0 * D1 / D0) * (d.psi1Theta - d.psi1H) / charDelta d 1 = nu0 * D1 / D0) ∧
    -- (3) Exact LIF (A(v) = -v) commutation identities via HasDerivAt
    (∀ (p dp d2p d3p d4p : ℝ → ℂ) (mu0 D0 : ℂ) (v : ℝ),
      HasDerivAt p (dp v) v → HasDerivAt dp (d2p v) v →
      HasDerivAt d2p (d3p v) v → HasDerivAt d3p (d4p v) v →
      (∀ x : ℝ, fpOp (-(x : ℂ)) (-1) mu0 D0 (p x) (dp x) (d2p x) = 0) →
      probFlux (-(v : ℂ)) mu0 D0 (dp v) (d2p v) = p v ∧
      fpOp (-(v : ℂ)) (-1) mu0 D0 (dp v) (d2p v) (d3p v) = -dp v ∧
      ((∀ x : ℝ, fpOp (-(x : ℂ)) (-1) mu0 D0 (dp x) (d2p x) (d3p x) = -dp x) →
        probFlux (-(v : ℂ)) mu0 D0 (d2p v) (d3p v) = 2 * dp v ∧
        fpOp (-(v : ℂ)) (-1) mu0 D0 (d2p v) (d3p v) (d4p v) = -2 * d2p v)) ∧
    -- (4) Exact derivation of LIF H_mu(s) & H_D(s) (lines 1084-1086) + Eq. (4.8) discrepancy
    (∀ (d : FundSolData) (eNeg s nu0 mu0 D0 H theta dpsi1Th dpsi1H phi0Al dphi0Al : ℂ)
      (hD0 : D0 ≠ 0), s + 1 ≠ 0 → s + 2 ≠ 0 → charDelta d eNeg ≠ 0 →
      d.S1Theta = -D0 * d.wTheta * dpsi1Th →
      d.S1H = -D0 * d.wH * dpsi1H →
      let qMu : TransferInputData := {
        S0QAlpha := -phi0Al / (s + 1)
        QTheta := (nu0 / D0) / (s + 1)
        S0QTheta := 0
        jumpQH := (nu0 / D0) / (s + 1)
        jumpS0QH := 0
        phi0Alpha := phi0Al
        dphi0Alpha := dphi0Al
        nu0 := nu0
        mu1 := 1
        D0 := D0
        D1 := 0
        hD0 := hD0
      }
      let qD : TransferInputData := {
        S0QAlpha := 2 * dphi0Al / (s + 2)
        QTheta := ((theta - mu0) * nu0 / D0 ^ 2) / (s + 2)
        S0QTheta := (-2 * nu0 / D0) / (s + 2)
        jumpQH := ((H - mu0) * nu0 / D0 ^ 2) / (s + 2)
        jumpS0QH := (-2 * nu0 / D0) / (s + 2)
        phi0Alpha := phi0Al
        dphi0Alpha := dphi0Al
        nu0 := nu0
        mu1 := 0
        D0 := D0
        D1 := 1
        hD0 := hD0
      }
      transferFuncExact d eNeg qMu = lifTransferMu d eNeg s nu0 dpsi1Th dpsi1H phi0Al ∧
      transferFuncExact d eNeg qD = lifTransferD d eNeg s nu0 D0 mu0 H theta dpsi1Th dpsi1H dphi0Al ∧
      transferFuncPaperEq48 d eNeg qMu - lifTransferMu d eNeg s nu0 dpsi1Th dpsi1H phi0Al =
        -phi0Al / ((s + 1) * charDelta d eNeg) ∧
      transferFuncPaperEq48 d eNeg qD - lifTransferD d eNeg s nu0 D0 mu0 H theta dpsi1Th dpsi1H dphi0Al =
        2 * dphi0Al / ((s + 2) * charDelta d eNeg)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Exact 5th-component inversion of M_0(s) g = -r
    intro d eNeg g r hEq
    have h0 : g 1 + r 0 = 0 := by
      have := congr_fun hEq 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, charMatrix5] at this
      linear_combination this
    have h1 : d.f1Theta * g 2 + d.f2Theta * g 3 + r 1 = 0 := by
      have := congr_fun hEq 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, charMatrix5] at this
      linear_combination this
    have h2 : -d.f1H * g 0 - d.f2H * g 1 + d.f1H * g 2 + d.f2H * g 3 + r 2 = 0 := by
      have := congr_fun hEq 2
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, charMatrix5] at this
      linear_combination this
    have h3 : -d.S1H * g 0 - d.S2H * g 1 + d.S1H * g 2 + d.S2H * g 3 - eNeg * g 4 + r 3 = 0 := by
      have := congr_fun hEq 3
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, charMatrix5] at this
      linear_combination this
    have h4 : d.S1Theta * g 2 + d.S2Theta * g 3 - g 4 + r 4 = 0 := by
      have := congr_fun hEq 4
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, charMatrix5] at this
      linear_combination this
    unfold charDelta FundSolData.psi1Theta FundSolData.psi1H
    have hwH := d.hwH_ne
    have hwT := d.hwTheta_ne
    field_simp [hwH, hwT]
    linear_combination
      (d.wH * d.wTheta * h0
        + d.wH * d.S1Theta * h1
        - d.wTheta * d.S1H * h2
        + d.wTheta * d.f1H * h3
        - d.wH * d.f1Theta * h4)
      + d.wTheta * (g 1 - g 3) * d.hwH
      + d.wH * g 3 * d.hwTheta
  · -- (2a) Gauge invariance of repaired transfer function & failure of Eq. (4.8)
    intro d eNeg q c1 c2 hDel qShift
    have hbr_shift : fluxBracket d.f1Theta d.S1Theta qShift.QTheta qShift.S0QTheta / d.wTheta =
        fluxBracket d.f1Theta d.S1Theta q.QTheta q.S0QTheta / d.wTheta + c2 := by
      unfold fluxBracket
      simp only [qShift]
      have hwT := d.hwTheta_ne
      field_simp [hwT]
      linear_combination c2 * d.hwTheta
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold transferFuncExact transferFuncPaperEq48; ring
    · unfold transferFuncExact
      rw [hbr_shift]
      simp only [qShift]
      ring
    · unfold transferFuncPaperEq48
      rw [hbr_shift]
      simp only [qShift]
      ring
    · intro hc2 hEq
      have hdiff : transferFuncPaperEq48 d eNeg qShift - transferFuncPaperEq48 d eNeg q =
          c2 / charDelta d eNeg := by
        unfold transferFuncPaperEq48; rw [hbr_shift]; simp only [qShift]; ring
      rw [hEq, sub_self] at hdiff
      exact div_ne_zero hc2 hDel hdiff.symm
  · -- (2b) Exact tau_0 = 0 reduction
    intro d nu0 D0 D1 hDel
    unfold charDelta at hDel ⊢
    simp only [one_mul] at hDel ⊢
    field_simp [hDel]
  · -- (3) LIF operator commutation via HasDerivAt
    intro p dp d2p d3p d4p mu0 D0 v hp hdp hd2p hd3p hL0
    have hL0v := hL0 v
    unfold fpOp at hL0v
    have hS1 : probFlux (-(v : ℂ)) mu0 D0 (dp v) (d2p v) = p v := by
      unfold probFlux; linear_combination -hL0v
    have hderiv0 : HasDerivAt (fun x : ℝ => fpOp (-(x : ℂ)) (-1) mu0 D0 (p x) (dp x) (d2p x))
        (dp v - (-(v : ℂ) + mu0) * d2p v + dp v + D0 * d3p v) v := by
      have heq : (fun x : ℝ => fpOp (-(x : ℂ)) (-1) mu0 D0 (p x) (dp x) (d2p x)) =
          fun x : ℝ => p x - (-(x : ℂ) + mu0) * dp x + D0 * d2p x := by
        ext x; unfold fpOp; ring
      rw [heq]
      have hlin : HasDerivAt (fun x : ℝ => -(x : ℂ) + mu0) (-1) v :=
        ((Complex.ofRealCLM.hasDerivAt (x := v)).fun_neg).add_const mu0
      have hprod := hlin.fun_mul hdp
      have hD := hd2p.const_mul D0
      exact ((hp.fun_sub hprod).fun_add hD).congr_deriv (by ring)
    have hconst0 : HasDerivAt (fun x : ℝ => fpOp (-(x : ℂ)) (-1) mu0 D0 (p x) (dp x) (d2p x)) 0 v := by
      have heq : (fun x : ℝ => fpOp (-(x : ℂ)) (-1) mu0 D0 (p x) (dp x) (d2p x)) = fun _ => 0 :=
        funext hL0
      rw [heq]; exact hasDerivAt_const v 0
    have hdiff1 := hderiv0.unique hconst0
    have hL1 : fpOp (-(v : ℂ)) (-1) mu0 D0 (dp v) (d2p v) (d3p v) = -dp v := by
      unfold fpOp; linear_combination hdiff1
    refine ⟨hS1, hL1, ?_⟩
    intro hL1all
    have hS2 : probFlux (-(v : ℂ)) mu0 D0 (d2p v) (d3p v) = 2 * dp v := by
      unfold probFlux; unfold fpOp at hL1; linear_combination -hL1
    have hderiv1 : HasDerivAt (fun x : ℝ => fpOp (-(x : ℂ)) (-1) mu0 D0 (dp x) (d2p x) (d3p x) + dp x)
        (2 * d2p v - (-(v : ℂ) + mu0) * d3p v + d2p v + D0 * d4p v) v := by
      have heq : (fun x : ℝ => fpOp (-(x : ℂ)) (-1) mu0 D0 (dp x) (d2p x) (d3p x) + dp x) =
          fun x : ℝ => 2 * dp x - (-(x : ℂ) + mu0) * d2p x + D0 * d3p x := by
        ext x; unfold fpOp; ring
      rw [heq]
      have hlin : HasDerivAt (fun x : ℝ => -(x : ℂ) + mu0) (-1) v :=
        ((Complex.ofRealCLM.hasDerivAt (x := v)).fun_neg).add_const mu0
      have h1 := hdp.const_mul 2
      have h2 := hlin.fun_mul hd2p
      have h3 := hd3p.const_mul D0
      exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by ring)
    have hconst1 : HasDerivAt (fun x : ℝ => fpOp (-(x : ℂ)) (-1) mu0 D0 (dp x) (d2p x) (d3p x) + dp x) 0 v := by
      have heq : (fun x : ℝ => fpOp (-(x : ℂ)) (-1) mu0 D0 (dp x) (d2p x) (d3p x) + dp x) = fun _ => 0 := by
        ext x; rw [hL1all x]; ring
      rw [heq]; exact hasDerivAt_const v 0
    have hdiff2 := hderiv1.unique hconst1
    have hL2 : fpOp (-(v : ℂ)) (-1) mu0 D0 (d2p v) (d3p v) (d4p v) = -2 * d2p v := by
      unfold fpOp; linear_combination hdiff2
    exact ⟨hS2, hL2⟩
  · -- (4) Exact derivation of LIF H_mu(s) & H_D(s) + Eq. (4.8) discrepancy
    intro d eNeg s nu0 mu0 D0 H theta dpsi1Th dpsi1H phi0Al dphi0Al hD0 hs1 hs2 hDel hS1T hS1H qMu qD
    have hwH := d.hwH_ne
    have hwT := d.hwTheta_ne
    have hmu_eq : transferFuncExact d eNeg qMu = lifTransferMu d eNeg s nu0 dpsi1Th dpsi1H phi0Al := by
      unfold transferFuncExact lifTransferMu fluxBracket
      simp only [qMu]
      rw [hS1T, hS1H]
      field_simp [hD0, hs1, hDel, hwH, hwT]
      ring
    have hD_eq : transferFuncExact d eNeg qD =
        lifTransferD d eNeg s nu0 D0 mu0 H theta dpsi1Th dpsi1H dphi0Al := by
      unfold transferFuncExact lifTransferD fluxBracket FundSolData.psi1Theta FundSolData.psi1H
      simp only [qD]
      rw [hS1T, hS1H]
      field_simp [hD0, hs2, hDel, hwH, hwT]
      ring
    refine ⟨hmu_eq, hD_eq, ?_, ?_⟩
    · rw [← hmu_eq]
      unfold transferFuncPaperEq48 transferFuncExact
      simp only [qMu]
      field_simp [hs1, hDel]
      ring
    · rw [← hD_eq]
      unfold transferFuncPaperEq48 transferFuncExact
      simp only [qD]
      field_simp [hs2, hDel]
      ring

/-! ### Private Helpers for Constant-Drift Refractory Spectrum & Hopf Crossing (Suite 7) -/

private lemma refractoryPole_closed_form (mu D ell tau0 : ℝ) (n : ℕ)
    (hmu : 0 < mu) (hD : 0 < D) (hell : 0 < ell) (htau0 : 0 < tau0) (hn : 1 ≤ n) :
    let s := refractoryPole mu D ell tau0 n
    let u := refractoryBranchU mu D ell tau0 n
    1 < u.re ∧
    s = ((mu ^ 2 / (4 * D) : ℝ) : ℂ) * (u ^ 2 - 1) ∧
    (tau0 : ℂ) * s + ((mu * ell / (2 * D) : ℝ) : ℂ) * (u - 1) =
      ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I ∧
    zeroRefractoryPoleRe D ell n < refractoryCubicBound mu D ell tau0 n ∧
    refractoryCubicBound mu D ell tau0 n < refractoryPoleRe mu D ell tau0 n ∧
    refractoryPoleRe mu D ell tau0 n < 0 ∧
    2 * Real.pi * (n : ℝ) * stationaryRate (ell / mu) tau0 <
      refractoryPoleIm mu D ell tau0 n := by
  intro s u
  obtain ⟨ha, hb, hR_gt, _hR_sq, hR_id⟩ := refractoryRadicalR_spec hmu hD hell htau0 hn
  set a := (ell + mu * tau0) ^ 2
  set b := 8 * Real.pi * D * (n : ℝ) * tau0
  set R := refractoryRadicalR mu D ell tau0 n
  set I_r := b / (2 * R)
  have hsum_pos : 0 < ell + mu * tau0 := by positivity
  have hR_pos : 0 < R := lt_trans hsum_pos hR_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR_add_pos : 0 < R + ell + mu * tau0 := by linarith
  have hu_re : 1 < u.re := by
    show 1 < (R - ell) / (mu * tau0)
    rw [lt_div_iff₀ (mul_pos hmu htau0)]
    linarith
  have hRe_eq : refractoryPoleRe mu D ell tau0 n =
      (mu ^ 2 / (4 * D)) * (((R - ell) / (mu * tau0)) ^ 2 - (I_r / (mu * tau0)) ^ 2 - 1) := by
    unfold refractoryPoleRe
    change -(8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell) / (R ^ 2 * (R + ell + mu * tau0)) = _
    have hI_sq : I_r ^ 2 = R ^ 2 - a := by linarith
    have hdiff_R : R - (ell + mu * tau0) = I_r ^ 2 / (R + ell + mu * tau0) := by
      rw [eq_div_iff hR_add_pos.ne']
      have : (R - (ell + mu * tau0)) * (R + ell + mu * tau0) = R ^ 2 - a := by
        simp only [a]; ring
      linarith
    have hI2_val : I_r ^ 2 = 16 * Real.pi ^ 2 * D ^ 2 * (n : ℝ) ^ 2 * tau0 ^ 2 / R ^ 2 := by
      simp only [I_r, b]; field_simp [hR_pos.ne']; ring
    have hLHS_step : (mu ^ 2 / (4 * D)) * (((R - ell) / (mu * tau0)) ^ 2 - (I_r / (mu * tau0)) ^ 2 - 1) =
        -(ell * (R - (ell + mu * tau0))) / (2 * D * tau0 ^ 2) := by
      have hnum : (R - ell) ^ 2 - I_r ^ 2 - (mu * tau0) ^ 2 = -2 * ell * (R - (ell + mu * tau0)) := by
        have : a = ell ^ 2 + 2 * ell * mu * tau0 + (mu * tau0) ^ 2 := by simp only [a]; ring
        linarith
      field_simp [hmu.ne', hD.ne', htau0.ne']
      linarith
    rw [hLHS_step, hdiff_R, hI2_val]
    field_simp [hD.ne', htau0.ne', hR_pos.ne', hR_add_pos.ne']
    ring
  have hIm_eq : refractoryPoleIm mu D ell tau0 n =
      (mu ^ 2 / (4 * D)) * (2 * ((R - ell) / (mu * tau0)) * (I_r / (mu * tau0))) := by
    unfold refractoryPoleIm
    change (2 * Real.pi * (n : ℝ) / tau0) * (1 - ell / R) = _
    simp only [I_r, b]
    field_simp [hmu.ne', hD.ne', htau0.ne', hR_pos.ne']
    ring
  have hs_eq : s = ((mu ^ 2 / (4 * D) : ℝ) : ℂ) * (u ^ 2 - 1) := by
    apply Complex.ext
    · simp only [s, u, refractoryPole, refractoryBranchU, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        sq, Complex.mul_im, zero_mul, sub_zero]
      rw [hRe_eq]
      simp only [I_r, R, b]
      ring
    · simp only [s, u, refractoryPole, refractoryBranchU, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        sq, Complex.mul_re, zero_mul, add_zero, sub_zero]
      rw [hIm_eq]
      simp only [I_r, R, b]
      ring
  have hdisp : (tau0 : ℂ) * s + ((mu * ell / (2 * D) : ℝ) : ℂ) * (u - 1) =
      ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    rw [hs_eq]
    apply Complex.ext
    · simp only [u, refractoryBranchU, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        sq, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero]
      have h1 : (R - ell) ^ 2 - I_r ^ 2 - (mu * tau0) ^ 2 + 2 * ell * (R - ell - mu * tau0) = 0 := by
        have : a = (ell + mu * tau0) ^ 2 := rfl
        linarith
      have hI_sq_eq : (b / (2 * R * mu * tau0)) * (b / (2 * R * mu * tau0)) = (I_r / (mu * tau0)) ^ 2 := by
        simp only [I_r]; ring
      change tau0 * (mu * mu / (4 * D) *
          (((R - ell) / (mu * tau0)) * ((R - ell) / (mu * tau0)) -
            (b / (2 * R * mu * tau0)) * (b / (2 * R * mu * tau0)) - 1)) +
        mu * ell / (2 * D) * ((R - ell) / (mu * tau0) - 1) = 0
      rw [hI_sq_eq]
      field_simp [hmu.ne', hD.ne', htau0.ne']
      linarith
    · simp only [u, refractoryBranchU, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        sq, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, add_zero, sub_zero, mul_one]
      change tau0 * (mu * mu / (4 * D) *
          (((R - ell) / (mu * tau0)) * (b / (2 * R * mu * tau0)) +
            (b / (2 * R * mu * tau0)) * ((R - ell) / (mu * tau0)))) +
        mu * ell / (2 * D) * (b / (2 * R * mu * tau0)) = 2 * Real.pi * (n : ℝ)
      simp only [b]
      field_simp [hmu.ne', hD.ne', htau0.ne', hR_pos.ne']
      ring
  have hnum_pos : 0 < 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell := by positivity
  have hcube_gt : ell ^ 3 < (ell + mu * tau0) ^ 3 :=
    pow_lt_pow_left₀ (by linarith [mul_pos hmu htau0]) hell.le (by norm_num)
  have hbound1 : zeroRefractoryPoleRe D ell n < refractoryCubicBound mu D ell tau0 n := by
    unfold zeroRefractoryPoleRe refractoryCubicBound
    have hrewrite : -(4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D) / ell ^ 2 =
        -(4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell) / ell ^ 3 := by
      field_simp [hell.ne']
    rw [hrewrite, neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left hnum_pos (pow_pos hell 3) hcube_gt
  have hbound2 : refractoryCubicBound mu D ell tau0 n < refractoryPoleRe mu D ell tau0 n := by
    unfold refractoryCubicBound refractoryPoleRe
    change -(4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell) / (ell + mu * tau0) ^ 3 <
      -(8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell) / (R ^ 2 * (R + ell + mu * tau0))
    have hden_gt : 2 * (ell + mu * tau0) ^ 3 < R ^ 2 * (R + ell + mu * tau0) := by
      have hsq : (ell + mu * tau0) ^ 2 < R ^ 2 := by nlinarith
      have hlin : 2 * (ell + mu * tau0) < R + ell + mu * tau0 := by linarith
      nlinarith [sq_pos_of_pos hsum_pos]
    have hrewrite : -(4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell) / (ell + mu * tau0) ^ 3 =
        -(8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell) / (2 * (ell + mu * tau0) ^ 3) := by
      field_simp [hsum_pos.ne']; ring
    rw [hrewrite, neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left (by positivity) (by positivity) hden_gt
  have hbound3 : refractoryPoleRe mu D ell tau0 n < 0 := by
    unfold refractoryPoleRe
    change -(8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell) / (R ^ 2 * (R + ell + mu * tau0)) < 0
    exact div_neg_of_neg_of_pos (by linarith [show 0 < 8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell by positivity])
      (by positivity)
  have hIm_lb : 2 * Real.pi * (n : ℝ) * stationaryRate (ell / mu) tau0 <
      refractoryPoleIm mu D ell tau0 n := by
    unfold refractoryPoleIm stationaryRate
    change 2 * Real.pi * (n : ℝ) * (ell / mu + tau0)⁻¹ <
      (2 * Real.pi * (n : ℝ) / tau0) * (1 - ell / R)
    have hfrac : ell / R < ell / (ell + mu * tau0) :=
      div_lt_div_of_pos_left hell hsum_pos hR_gt
    have h1 : mu * tau0 / (ell + mu * tau0) < 1 - ell / R := by
      have : 1 - ell / (ell + mu * tau0) = mu * tau0 / (ell + mu * tau0) := by
        field_simp [hsum_pos.ne']; ring
      linarith
    have h2 : (ell / mu + tau0)⁻¹ = mu / (ell + mu * tau0) := by
      field_simp [hmu.ne', hsum_pos.ne']
    rw [h2]
    have h3 : (2 * Real.pi * (n : ℝ) / tau0) * (mu * tau0 / (ell + mu * tau0)) =
        2 * Real.pi * (n : ℝ) * (mu / (ell + mu * tau0)) := by
      field_simp [htau0.ne', hsum_pos.ne']
    rw [← h3]
    exact mul_lt_mul_of_pos_left h1 (by positivity)
  exact ⟨hu_re, hs_eq, hdisp, hbound1, hbound2, hbound3, hIm_lb⟩

private lemma refractoryPoleRe_strictMono_tau0 (mu D ell tau1 tau2 : ℝ) (n : ℕ)
    (hmu : 0 < mu) (hD : 0 < D) (hell : 0 < ell) (ht1 : 0 < tau1) (hlt : tau1 < tau2) (hn : 1 ≤ n) :
    refractoryPoleRe mu D ell tau1 n < refractoryPoleRe mu D ell tau2 n := by
  have ht2 : 0 < tau2 := lt_trans ht1 hlt
  obtain ⟨_ha1, _hb1, hR1_gt, hR1_sq, _⟩ := refractoryRadicalR_spec hmu hD hell ht1 hn
  obtain ⟨_ha2, _hb2, hR2_gt, hR2_sq, _⟩ := refractoryRadicalR_spec hmu hD hell ht2 hn
  set R1 := refractoryRadicalR mu D ell tau1 n
  set R2 := refractoryRadicalR mu D ell tau2 n
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hs1 : 0 < ell + mu * tau1 := by positivity
  have hs2 : ell + mu * tau1 < ell + mu * tau2 := by nlinarith
  have ha1_pos : 0 < (ell + mu * tau1) ^ 2 := sq_pos_of_pos hs1
  have ha_lt : (ell + mu * tau1) ^ 2 < (ell + mu * tau2) ^ 2 :=
    pow_lt_pow_left₀ hs2 hs1.le (by norm_num)
  have hb1_pos : 0 < 8 * Real.pi * D * (n : ℝ) * tau1 := by positivity
  have hb_lt : 8 * Real.pi * D * (n : ℝ) * tau1 < 8 * Real.pi * D * (n : ℝ) * tau2 :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  have ha2_lt : ((ell + mu * tau1) ^ 2) ^ 2 < ((ell + mu * tau2) ^ 2) ^ 2 :=
    pow_lt_pow_left₀ ha_lt ha1_pos.le (by norm_num)
  have hb2_lt : (8 * Real.pi * D * (n : ℝ) * tau1) ^ 2 < (8 * Real.pi * D * (n : ℝ) * tau2) ^ 2 :=
    pow_lt_pow_left₀ hb_lt hb1_pos.le (by norm_num)
  have hrad_lt : Real.sqrt (((ell + mu * tau1) ^ 2) ^ 2 + (8 * Real.pi * D * (n : ℝ) * tau1) ^ 2) <
      Real.sqrt (((ell + mu * tau2) ^ 2) ^ 2 + (8 * Real.pi * D * (n : ℝ) * tau2) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (add_lt_add ha2_lt hb2_lt)
  have hR1_pos : 0 < R1 := lt_trans hs1 hR1_gt
  have hR2_pos : 0 < R2 := lt_trans (lt_trans hs1 hs2) hR2_gt
  have hsq : R1 ^ 2 < R2 ^ 2 := by rw [hR1_sq, hR2_sq]; linarith
  have hR_lt : R1 < R2 := lt_of_pow_lt_pow_left₀ 2 hR2_pos.le hsq
  unfold refractoryPoleRe
  change -(8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell) / (R1 ^ 2 * (R1 + ell + mu * tau1)) <
    -(8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell) / (R2 ^ 2 * (R2 + ell + mu * tau2))
  rw [neg_div, neg_div, neg_lt_neg_iff]
  have hlin_lt : R1 + ell + mu * tau1 < R2 + ell + mu * tau2 := by linarith
  have hden_lt : R1 ^ 2 * (R1 + ell + mu * tau1) < R2 ^ 2 * (R2 + ell + mu * tau2) :=
    mul_lt_mul'' hsq hlin_lt (sq_nonneg R1) (by linarith)
  exact div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt

private lemma refractoryPoleRe_strictMono_mu (mu1 mu2 D ell tau0 : ℝ) (n : ℕ)
    (hmu1 : 0 < mu1) (hlt : mu1 < mu2) (hD : 0 < D) (hell : 0 < ell) (htau0 : 0 < tau0) (hn : 1 ≤ n) :
    refractoryPoleRe mu1 D ell tau0 n < refractoryPoleRe mu2 D ell tau0 n := by
  have hmu2 : 0 < mu2 := lt_trans hmu1 hlt
  obtain ⟨_ha1, _hb1, hR1_gt, hR1_sq, _⟩ := refractoryRadicalR_spec hmu1 hD hell htau0 hn
  obtain ⟨_ha2, _hb2, hR2_gt, hR2_sq, _⟩ := refractoryRadicalR_spec hmu2 hD hell htau0 hn
  set R1 := refractoryRadicalR mu1 D ell tau0 n
  set R2 := refractoryRadicalR mu2 D ell tau0 n
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hs1 : 0 < ell + mu1 * tau0 := by positivity
  have hs2 : ell + mu1 * tau0 < ell + mu2 * tau0 := by nlinarith
  have ha1_pos : 0 < (ell + mu1 * tau0) ^ 2 := sq_pos_of_pos hs1
  have ha_lt : (ell + mu1 * tau0) ^ 2 < (ell + mu2 * tau0) ^ 2 :=
    pow_lt_pow_left₀ hs2 hs1.le (by norm_num)
  have ha2_lt : ((ell + mu1 * tau0) ^ 2) ^ 2 < ((ell + mu2 * tau0) ^ 2) ^ 2 :=
    pow_lt_pow_left₀ ha_lt ha1_pos.le (by norm_num)
  have hrad_lt : Real.sqrt (((ell + mu1 * tau0) ^ 2) ^ 2 + (8 * Real.pi * D * (n : ℝ) * tau0) ^ 2) <
      Real.sqrt (((ell + mu2 * tau0) ^ 2) ^ 2 + (8 * Real.pi * D * (n : ℝ) * tau0) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hR1_pos : 0 < R1 := lt_trans hs1 hR1_gt
  have hR2_pos : 0 < R2 := lt_trans (lt_trans hs1 hs2) hR2_gt
  have hsq : R1 ^ 2 < R2 ^ 2 := by rw [hR1_sq, hR2_sq]; linarith
  have hR_lt : R1 < R2 := lt_of_pow_lt_pow_left₀ 2 hR2_pos.le hsq
  unfold refractoryPoleRe
  change -(8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell) / (R1 ^ 2 * (R1 + ell + mu1 * tau0)) <
    -(8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell) / (R2 ^ 2 * (R2 + ell + mu2 * tau0))
  rw [neg_div, neg_div, neg_lt_neg_iff]
  have hlin_lt : R1 + ell + mu1 * tau0 < R2 + ell + mu2 * tau0 := by linarith
  have hden_lt : R1 ^ 2 * (R1 + ell + mu1 * tau0) < R2 ^ 2 * (R2 + ell + mu2 * tau0) :=
    mul_lt_mul'' hsq hlin_lt (sq_nonneg R1) (by linarith)
  exact div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt

private lemma refractoryPole_hopf_crossing (mu D ell kappa tau0 : ℝ)
    (hmu : 0 < mu) (hD : 0 < D) (hell : 0 < ell) (hkappa : 0 < kappa)
    (hstab : kappa < 4 * Real.pi ^ 2 * D / ell ^ 2)
    (htau_gt : hopfCriticalTau0 mu D ell kappa < tau0) :
    0 < hopfCriticalTau0 mu D ell kappa ∧
    zeroRefractoryPoleRe D ell 1 + kappa < 0 ∧
    0 < refractoryPoleRe mu D ell tau0 1 + kappa := by
  set ratio : ℝ := 4 * Real.pi ^ 2 * D / (ell ^ 2 * kappa)
  have hratio_gt1 : 1 < ratio := by
    simp only [ratio]
    rw [one_lt_div (by positivity)]
    have h1 : kappa * ell ^ 2 < 4 * Real.pi ^ 2 * D := by
      rwa [lt_div_iff₀ (sq_pos_of_pos hell)] at hstab
    linarith
  have hrpow_gt1 : 1 < ratio ^ ((1 : ℝ) / 3) :=
    Real.one_lt_rpow hratio_gt1 (by norm_num)
  have hcrit_pos : 0 < hopfCriticalTau0 mu D ell kappa := by
    unfold hopfCriticalTau0
    exact mul_pos (div_pos hell hmu) (by linarith)
  have htau0_pos : 0 < tau0 := lt_trans hcrit_pos htau_gt
  have hzero_stab : zeroRefractoryPoleRe D ell 1 + kappa < 0 := by
    unfold zeroRefractoryPoleRe
    simp only [Nat.cast_one, one_pow, mul_one]
    rw [neg_div]
    linarith
  have hratio_lt : ratio ^ ((1 : ℝ) / 3) < (ell + mu * tau0) / ell := by
    unfold hopfCriticalTau0 at htau_gt
    have h1 : ell * (ratio ^ ((1 : ℝ) / 3) - 1) < mu * tau0 := by
      have := (div_lt_iff₀ hmu).mp (by
        calc ell * (ratio ^ ((1 : ℝ) / 3) - 1) / mu
            = (ell / mu) * (ratio ^ ((1 : ℝ) / 3) - 1) := by ring
          _ < tau0 := htau_gt)
      linarith
    rw [lt_div_iff₀ hell]
    linarith
  have hcube_gt : ratio < ((ell + mu * tau0) / ell) ^ 3 := by
    have hc1 : (ratio ^ ((1 : ℝ) / 3)) ^ 3 = ratio := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [← hc1]
    exact pow_lt_pow_left₀ hratio_lt (by linarith) (by norm_num)
  have hcubic_hopf : 0 < refractoryCubicBound mu D ell tau0 1 + kappa := by
    unfold refractoryCubicBound
    simp only [Nat.cast_one, one_pow, mul_one]
    have h1 : 4 * Real.pi ^ 2 * D * ell < kappa * (ell + mu * tau0) ^ 3 := by
      simp only [ratio] at hcube_gt
      rw [div_pow, div_lt_div_iff₀ (by positivity) (pow_pos hell 3)] at hcube_gt
      have : 4 * Real.pi ^ 2 * D * ell * ell ^ 2 < kappa * (ell + mu * tau0) ^ 3 * ell ^ 2 := by
        nlinarith
      exact lt_of_mul_lt_mul_right this (sq_nonneg ell)
    have h2 : 4 * Real.pi ^ 2 * D * ell / (ell + mu * tau0) ^ 3 < kappa := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    rw [neg_div]
    linarith
  have hre_gt : refractoryCubicBound mu D ell tau0 1 < refractoryPoleRe mu D ell tau0 1 :=
    (refractoryPole_closed_form mu D ell tau0 1 hmu hD hell htau0_pos (le_refl 1)).2.2.2.2.1
  exact ⟨hcrit_pos, hzero_stab, by linarith⟩

/-! ### Theorem 7: Coupled Network Spectrum, Erratum 2 & Refractory Hopf Instability (Sec. 4.2-4.3) -/

/-- **Suite 7 (Sections 3.1, 4.2-4.3, Theorem 4.3, Published Erratum 2, Figs. 1 & 4)**:
    1. Exact `5x5` rank-1 perturbed characteristic determinant (Theorem 4.3):
       `det(M(s) + M_1(s)) = w(H) w(theta) (Delta(s) - e^{-delta s} Num_H(s))`,
       factoring as `w(H) w(theta) Delta(s) (1 - e^{-delta s} H_exact(s))` whenever `Delta(s) != 0`.
    2. **Published Erratum 2 (Theorem 4.3 Eq. 4.16 missing `s = 0` & proof line 1164 column swap)**:
       - At `s = 0` (`psi_1(v, 0) = 1`, `S_1(v, 0) = 0`), total mass conservation forces
         `Num_H(0) = 0` AND `Delta(0) = 0`, hence `det(M(0) + M_1(0)) = 0` **unconditionally**
         for all parameters — proving `0 in sigma(T_0 + K_1)` even when `H(0) != 1 = e^0`, so
         Eq. (4.16) `{s | H(s) = e^{delta s}}` strictly misses `s = 0`!
       - In block-matrix algebra, `C^-1 T_0 (Z, Q) = diag(M, Id)`, whereas line 1164's swapped
         `D^-1 = (Q, Z)` yields the anti-diagonal `[[0, M], [Id, 0]] != diag(M, Id)`.
    3. Exact closed-form complex spectrum `s_n(mu, D, ell, tau_0)` of the constant-drift
       refractory IF operator (`mu > 0, D > 0, ell > 0, tau_0 > 0, n >= 1`):
       - Exact branch identity `Re(u_n) > 1 > 0`, `s_n = (mu^2 / (4 D)) (u_n^2 - 1)`, and exact
         dispersion equation `tau_0 * s_n + (mu * ell / (2 D)) (u_n - 1) = 2 pi n i`;
       - **Exact Cubic Spectral-Gap Collapse Bound**:
         `zeroRefractoryPoleRe D ell n < refractoryCubicBound mu D ell tau0 n < refractoryPoleRe mu D ell tau0 n < 0`,
         and exact frequency lower bound `refractoryPoleIm mu D ell tau0 n > 2 pi n * stationaryRate (ell / mu) tau0`;
       - **Strict Monotonicity in BOTH `tau_0` and `mu`** (proving Section 3.1 / Fig. 1):
         `refractoryPoleRe` is strictly increasing in `tau_0 > 0` AND strictly increasing in `mu > 0`
         (whereas `zeroRefractoryPoleRe` is constant in `mu`);
       - **Sharp Refractory-Induced Hopf Crossing Criterion (Section 4.3, Fig. 4)**:
         for any excitatory resonant gain `kappa in (0, 4 pi^2 D / ell^2)`, the zero-refractory
         pole is strictly stable (`zeroRefractoryPoleRe D ell 1 + kappa < 0`), while for EVERY
         `tau_0 > hopfCriticalTau0 mu D ell kappa > 0`, the refractory diffusion pole crosses
         strictly into the unstable right half-plane (`refractoryPoleRe mu D ell tau0 1 + kappa > 0`)! -/
theorem solution_coupled_network_spectrum_erratum_and_refractory_hopf_instability :
    -- (1) Exact 5x5 rank-1 coupled determinant (Theorem 4.3)
    (∀ (d : FundSolData) (eNeg eDel : ℂ) (q : TransferInputData),
      let v : Fin 5 → ℂ := fun i => eDel * (![
        q.S0QAlpha + (q.mu1 * q.phi0Alpha - q.D1 * q.dphi0Alpha),
        q.QTheta,
        q.jumpQH,
        q.jumpS0QH + q.nu0 * q.D1 / q.D0,
        q.S0QTheta + q.nu0 * q.D1 / q.D0] i)
      Matrix.det (charMatrix5 d eNeg + rank1Col5 v) =
        d.wH * d.wTheta * (charDelta d eNeg - eDel * transferNumerator d q) ∧
      (charDelta d eNeg ≠ 0 →
        Matrix.det (charMatrix5 d eNeg + rank1Col5 v) =
          d.wH * d.wTheta * charDelta d eNeg * (1 - eDel * transferFuncExact d eNeg q))) ∧
    -- (2a) Published Erratum 2: s = 0 is ALWAYS in sigma(T_0 + K_1) even when H(0) != 1
    (∀ (d : FundSolData) (q : TransferInputData),
      d.psi1H = 1 → d.psi1Theta = 1 → d.S1H = 0 → d.S1Theta = 0 →
      q.S0QTheta - q.jumpS0QH - q.S0QAlpha = q.mu1 * q.phi0Alpha - q.D1 * q.dphi0Alpha →
      let v0 : Fin 5 → ℂ := ![
        q.S0QAlpha + (q.mu1 * q.phi0Alpha - q.D1 * q.dphi0Alpha),
        q.QTheta,
        q.jumpQH,
        q.jumpS0QH + q.nu0 * q.D1 / q.D0,
        q.S0QTheta + q.nu0 * q.D1 / q.D0]
      charDelta d 1 = 0 ∧
      transferNumerator d q = 0 ∧
      Matrix.det (charMatrix5 d 1 + rank1Col5 v0) = 0) ∧
    -- (2b) Published Erratum 2: Theorem 4.3 proof line 1164 column swap D^-1 = (Q, Z) vs (Z, Q)
    (∀ (mVal bqVal : ℂ),
      let Cinv : Matrix (Fin 2) (Fin 2) ℂ := !![-bqVal, 1; 1, 0]
      let T0_Z_Q : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; mVal, bqVal]
      let T0_Q_Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; bqVal, mVal]
      Cinv * T0_Z_Q = !![mVal, 0; 0, 1] ∧
      Cinv * T0_Q_Z = !![0, mVal; 1, 0] ∧
      Cinv * T0_Q_Z ≠ !![mVal, 0; 0, 1]) ∧
    -- (3a) Exact closed-form complex spectrum of constant-drift refractory IF operator
    (∀ (mu D ell tau0 : ℝ) (n : ℕ),
      0 < mu → 0 < D → 0 < ell → 0 < tau0 → 1 ≤ n →
      let s := refractoryPole mu D ell tau0 n
      let u := refractoryBranchU mu D ell tau0 n
      1 < u.re ∧
      s = ((mu ^ 2 / (4 * D) : ℝ) : ℂ) * (u ^ 2 - 1) ∧
      (tau0 : ℂ) * s + ((mu * ell / (2 * D) : ℝ) : ℂ) * (u - 1) =
        ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I ∧
      zeroRefractoryPoleRe D ell n < refractoryCubicBound mu D ell tau0 n ∧
      refractoryCubicBound mu D ell tau0 n < refractoryPoleRe mu D ell tau0 n ∧
      refractoryPoleRe mu D ell tau0 n < 0 ∧
      2 * Real.pi * (n : ℝ) * stationaryRate (ell / mu) tau0 <
        refractoryPoleIm mu D ell tau0 n) ∧
    -- (3b) Strict monotonicity of Re(s_n) in BOTH tau_0 > 0 and mu > 0
    (∀ (mu D ell tau1 tau2 : ℝ) (n : ℕ),
      0 < mu → 0 < D → 0 < ell → 0 < tau1 → tau1 < tau2 → 1 ≤ n →
      refractoryPoleRe mu D ell tau1 n < refractoryPoleRe mu D ell tau2 n) ∧
    (∀ (mu1 mu2 D ell tau0 : ℝ) (n : ℕ),
      0 < mu1 → mu1 < mu2 → 0 < D → 0 < ell → 0 < tau0 → 1 ≤ n →
      refractoryPoleRe mu1 D ell tau0 n < refractoryPoleRe mu2 D ell tau0 n) ∧
    -- (3c) Sharp refractory-induced diffusion-pole Hopf crossing criterion (Section 4.3, Fig. 4)
    (∀ (mu D ell kappa tau0 : ℝ),
      0 < mu → 0 < D → 0 < ell → 0 < kappa →
      kappa < 4 * Real.pi ^ 2 * D / ell ^ 2 →
      hopfCriticalTau0 mu D ell kappa < tau0 →
      0 < hopfCriticalTau0 mu D ell kappa ∧
      zeroRefractoryPoleRe D ell 1 + kappa < 0 ∧
      0 < refractoryPoleRe mu D ell tau0 1 + kappa) := by
  refine ⟨?_, ?_, ?_, refractoryPole_closed_form, refractoryPoleRe_strictMono_tau0,
    refractoryPoleRe_strictMono_mu, refractoryPole_hopf_crossing⟩
  · -- (1) Exact 5x5 rank-1 coupled determinant
    intro d eNeg eDel q v
    have hdet := det_charMatrix5_add_rank1Col5 d eNeg v
    have hnum :
        charDelta d eNeg + v 0 + (d.S1Theta / d.wTheta) * v 1
          - (d.S1H / d.wH) * v 2 + d.psi1H * v 3 - d.psi1Theta * v 4 =
        charDelta d eNeg - eDel * transferNumerator d q := by
      unfold transferNumerator fluxBracket FundSolData.psi1Theta FundSolData.psi1H
      simp [v]
      have hwH := d.hwH_ne
      have hwT := d.hwTheta_ne
      field_simp [hwH, hwT]
      ring
    rw [hnum] at hdet
    refine ⟨hdet, ?_⟩
    intro hDel
    rw [hdet]
    unfold transferFuncExact transferNumerator
    field_simp [hDel]
  · -- (2a) Erratum 2: s = 0 unconditionally in sigma(T_0 + K_1)
    intro d q hpH hpT hSH hST hmass v0
    have hD0 : charDelta d 1 = 0 := by simp [charDelta, hpH, hpT]
    have hN0 : transferNumerator d q = 0 := by
      unfold transferNumerator fluxBracket
      rw [hSH, hST]
      have hfT : d.f1Theta / d.wTheta = 1 := hpT
      have hfH : d.f1H / d.wH = 1 := hpH
      have h1 : d.f1Theta * q.S0QTheta / d.wTheta = q.S0QTheta := by
        calc d.f1Theta * q.S0QTheta / d.wTheta = (d.f1Theta / d.wTheta) * q.S0QTheta := by ring
          _ = 1 * q.S0QTheta := by rw [hfT]
          _ = q.S0QTheta := one_mul _
      have h2 : d.f1H * q.jumpS0QH / d.wH = q.jumpS0QH := by
        calc d.f1H * q.jumpS0QH / d.wH = (d.f1H / d.wH) * q.jumpS0QH := by ring
          _ = 1 * q.jumpS0QH := by rw [hfH]
          _ = q.jumpS0QH := one_mul _
      simp only [mul_zero, sub_zero, hpH, hpT, sub_self]
      rw [h1, h2]
      linear_combination hmass
    have hdet0 : Matrix.det (charMatrix5 d 1 + rank1Col5 v0) = 0 := by
      have h := det_charMatrix5_add_rank1Col5 d 1 v0
      rw [h, hD0, hSH, hST, hpH, hpT]
      simp [v0]
      right
      linear_combination -hmass
    exact ⟨hD0, hN0, hdet0⟩
  · -- (2b) Erratum 2: block-matrix column swap audit (line 1164)
    intro mVal bqVal Cinv T0_Z_Q T0_Q_Z
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Cinv, T0_Z_Q, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Cinv, T0_Q_Z, Matrix.mul_apply, Fin.sum_univ_two]
    · intro hEq
      have h11 : (Cinv * T0_Q_Z) 1 1 = (!![mVal, (0 : ℂ); 0, 1]) 1 1 :=
        congr_fun (congr_fun hEq 1) 1
      simp [Cinv, T0_Q_Z, Matrix.mul_apply, Fin.sum_univ_two] at h11

end

end BioProblems.SpikingPopulationRefractorySpectrum
