import BioProblems.Statements.LargeScaleConductanceQIFNetwork
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for Dynamics of a Large-Scale Spiking Neural Network with QIF Neurons

Complete machine-verified Lean 4 proofs for the conductance-based two-population (E-I) QIF
network and its exact Ott-Antonsen / Lorentzian-ansatz mean-field reduction from
Ye (2021), *Neural Plasticity* 2021:6623926 (`DOI:10.1155/2021/6623926`, `PMC7925051`,
`PMID:33679968`), Eqs. (1)–(11), including formal audits of three published mathematical errata:
Eq. (3) (`+ I_k^syn` sign flip), Eq. (10) (missing `π` in the `arctan` denominator), and
Eq. (11) (omitted cross-population shunting conductances `- J_i r_e S_i` and `- J_e r_i S_e`).
-/

namespace BioProblems.LargeScaleConductanceQIFNetwork

noncomputable section

/-! ### Private helper lemmas for `arctan`, `sqrt`, `synActExact`, and `rOfDrive` -/

private lemma arctan_inv_eq_pi_div_two_sub {u : ℝ} (hu : 0 < u) :
    Real.pi / 2 - Real.arctan u = Real.arctan u⁻¹ := by
  have h := Real.arctan_inv_of_pos hu
  linarith

private lemma lt_sqrt_sq_add_one {x : ℝ} (hx : 0 ≤ x) :
    x < Real.sqrt (x ^ 2 + 1 ^ 2) := by
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ < Real.sqrt (x ^ 2 + 1 ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

private lemma sqrt_sq_add_one_lt_add_one {x : ℝ} (hx : 0 < x) :
    Real.sqrt (x ^ 2 + 1 ^ 2) < x + 1 := by
  calc Real.sqrt (x ^ 2 + 1 ^ 2) < Real.sqrt ((x + 1) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    _ = x + 1 := Real.sqrt_sq (by linarith)

private lemma arctan_lt_self_of_pos {t : ℝ} (ht : 0 < t) : Real.arctan t < t := by
  set f : ℝ → ℝ := fun s => s - Real.arctan s
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (1 - 1 / (1 + s ^ 2)) s := by
    intro s _
    exact (hasDerivAt_id s).sub (Real.hasDerivAt_arctan s)
  have hcont : ContinuousOn f (Set.Icc 0 t) :=
    fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope f (fun s => 1 - 1 / (1 + s ^ 2)) ht hcont
      (fun s hs => hderiv s (Set.Ioo_subset_Icc_self hs)) with ⟨c, ⟨hc0, _⟩, hslope⟩
  have hpos : 0 < 1 - 1 / (1 + c ^ 2) := by
    have h1 : (1 : ℝ) < 1 + c ^ 2 := by nlinarith
    have h2 : 1 / (1 + c ^ 2) < 1 := (div_lt_one (by positivity)).mpr h1
    linarith
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, sub_zero] at hslope
  have hft : 0 < f t := (div_pos_iff_of_pos_right ht).mp (hslope ▸ hpos)
  unfold f at hft
  linarith

private lemma sub_cube_div_three_lt_arctan_of_pos {t : ℝ} (ht : 0 < t) :
    t - t ^ 3 / 3 < Real.arctan t := by
  set f : ℝ → ℝ := fun s => Real.arctan s - (s - s ^ 3 / 3)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (1 / (1 + s ^ 2) - (1 - s ^ 2)) s := by
    intro s _
    have hd1 : HasDerivAt Real.arctan (1 / (1 + s ^ 2)) s := Real.hasDerivAt_arctan s
    have hd2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 3) (1 - s ^ 2) s := by
      refine ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 3)).congr_deriv ?_
      ring
    exact hd1.sub hd2
  have hcont : ContinuousOn f (Set.Icc 0 t) :=
    fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope f (fun s => 1 / (1 + s ^ 2) - (1 - s ^ 2)) ht hcont
      (fun s hs => hderiv s (Set.Ioo_subset_Icc_self hs)) with ⟨c, ⟨hc0, _⟩, hslope⟩
  have hpos : 0 < 1 / (1 + c ^ 2) - (1 - c ^ 2) := by
    have hden : 0 < 1 + c ^ 2 := by positivity
    have hEq : 1 / (1 + c ^ 2) - (1 - c ^ 2) = c ^ 4 / (1 + c ^ 2) := by
      field_simp [ne_of_gt hden]; ring
    rw [hEq]
    positivity
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, sub_zero] at hslope
  have hft : 0 < f t := (div_pos_iff_of_pos_right ht).mp (hslope ▸ hpos)
  unfold f at hft
  linarith

private lemma synActExact_bounds {Vth r v : ℝ} :
    0 < synActExact Vth r v ∧ synActExact Vth r v < 1 := by
  unfold synActExact
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlt : Real.arctan ((Vth - v) / (Real.pi * r)) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hgt : -(Real.pi / 2) < Real.arctan ((Vth - v) / (Real.pi * r)) := Real.neg_pi_div_two_lt_arctan _
  constructor
  · apply mul_pos (div_pos zero_lt_one hpi); linarith
  · rw [one_div, inv_mul_lt_iff₀ hpi]; linarith

private lemma synActExact_hasDerivAt_r {Vth r v : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => synActExact Vth x v) (dSynActDr Vth r v) r := by
  unfold synActExact
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hu : HasDerivAt (fun x : ℝ => (Vth - v) / (Real.pi * x))
      (-((Vth - v) / (Real.pi * r ^ 2))) r := by
    have h1 : (fun x : ℝ => (Vth - v) / (Real.pi * x)) =
        (fun x : ℝ => ((Vth - v) / Real.pi) * x⁻¹) := by
      ext x; ring
    rw [h1]
    refine ((hasDerivAt_inv hr_ne).const_mul ((Vth - v) / Real.pi)).congr_deriv ?_
    field_simp [hpi_ne, hr_ne]
  have hatan : HasDerivAt (fun x : ℝ => Real.arctan ((Vth - v) / (Real.pi * x)))
      (1 / (1 + ((Vth - v) / (Real.pi * r)) ^ 2) * (-((Vth - v) / (Real.pi * r ^ 2)))) r :=
    (Real.hasDerivAt_arctan _).comp r hu
  have hsub := (hasDerivAt_const r (Real.pi / 2)).sub hatan
  refine (hsub.const_mul (1 / Real.pi)).congr_deriv ?_
  unfold dSynActDr
  have hden : (Vth - v) ^ 2 + Real.pi ^ 2 * r ^ 2 ≠ 0 := by positivity
  have h1u : 1 + ((Vth - v) / (Real.pi * r)) ^ 2 ≠ 0 := by positivity
  field_simp [hpi_ne, hr_ne, hden, h1u]
  ring

private lemma synActExact_hasDerivAt_v {Vth r v : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y => synActExact Vth r y) (dSynActDv Vth r v) v := by
  unfold synActExact
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hu : HasDerivAt (fun y : ℝ => (Vth - y) / (Real.pi * r))
      (-(1 / (Real.pi * r))) v := by
    refine (((hasDerivAt_const v Vth).sub (hasDerivAt_id v)).div_const (Real.pi * r)).congr_deriv ?_
    ring
  have hatan : HasDerivAt (fun y : ℝ => Real.arctan ((Vth - y) / (Real.pi * r)))
      (1 / (1 + ((Vth - v) / (Real.pi * r)) ^ 2) * (-(1 / (Real.pi * r)))) v :=
    (Real.hasDerivAt_arctan _).comp v hu
  have hsub := (hasDerivAt_const v (Real.pi / 2)).sub hatan
  refine (hsub.const_mul (1 / Real.pi)).congr_deriv ?_
  unfold dSynActDv
  have hden : (Vth - v) ^ 2 + Real.pi ^ 2 * r ^ 2 ≠ 0 := by positivity
  have h1u : 1 + ((Vth - v) / (Real.pi * r)) ^ 2 ≠ 0 := by positivity
  field_simp [hpi_ne, hr_ne, hden, h1u]
  ring

private lemma rOfDrive_pos {Delta Ieff : ℝ} (hD : 0 < Delta) : 0 < rOfDrive Delta Ieff := by
  unfold rOfDrive
  have hsq : |Ieff| < Real.sqrt (Ieff ^ 2 + Delta ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg Ieff) (by nlinarith)
  have hnum : 0 < (Ieff + Real.sqrt (Ieff ^ 2 + Delta ^ 2)) / 2 := by
    linarith [neg_le_abs Ieff]
  exact mul_pos (div_pos zero_lt_one Real.pi_pos) (Real.sqrt_pos.mpr hnum)

private lemma pi_mul_rOfDrive_sq {Delta Ieff : ℝ} (hD : 0 < Delta) :
    (Real.pi * rOfDrive Delta Ieff) ^ 2 = (Ieff + Real.sqrt (Ieff ^ 2 + Delta ^ 2)) / 2 := by
  unfold rOfDrive
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsq : |Ieff| < Real.sqrt (Ieff ^ 2 + Delta ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg Ieff) (by nlinarith)
  have hnum : 0 ≤ (Ieff + Real.sqrt (Ieff ^ 2 + Delta ^ 2)) / 2 := by
    linarith [neg_le_abs Ieff]
  have hcancel : Real.pi * ((1 / Real.pi) * Real.sqrt ((Ieff + Real.sqrt (Ieff ^ 2 + Delta ^ 2)) / 2)) =
      Real.sqrt ((Ieff + Real.sqrt (Ieff ^ 2 + Delta ^ 2)) / 2) := by
    field_simp [hpi_ne]
  rw [hcancel, Real.sq_sqrt hnum]

private lemma rOfDrive_strictMono {Delta : ℝ} (hD : 0 < Delta) :
    StrictMono (rOfDrive Delta) := by
  intro x y hxy
  unfold rOfDrive
  apply mul_lt_mul_of_pos_left _ (div_pos zero_lt_one Real.pi_pos)
  apply Real.sqrt_lt_sqrt
  · have hsq : |x| < Real.sqrt (x ^ 2 + Delta ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith)
    linarith [neg_le_abs x]
  · have hden_pos : 0 < Real.sqrt (y ^ 2 + Delta ^ 2) + Real.sqrt (x ^ 2 + Delta ^ 2) := by
      have h1 : 0 < Real.sqrt (y ^ 2 + Delta ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have h2 : 0 < Real.sqrt (x ^ 2 + Delta ^ 2) := Real.sqrt_pos.mpr (by positivity)
      linarith
    have hden : Real.sqrt (y ^ 2 + Delta ^ 2) + Real.sqrt (x ^ 2 + Delta ^ 2) ≠ 0 :=
      ne_of_gt hden_pos
    have hdiff : (y + Real.sqrt (y ^ 2 + Delta ^ 2)) - (x + Real.sqrt (x ^ 2 + Delta ^ 2)) =
        (y - x) * (Real.sqrt (y ^ 2 + Delta ^ 2) + y + (Real.sqrt (x ^ 2 + Delta ^ 2) + x)) /
          (Real.sqrt (y ^ 2 + Delta ^ 2) + Real.sqrt (x ^ 2 + Delta ^ 2)) := by
      have hsy : Real.sqrt (y ^ 2 + Delta ^ 2) ^ 2 = y ^ 2 + Delta ^ 2 := Real.sq_sqrt (by positivity)
      have hsx : Real.sqrt (x ^ 2 + Delta ^ 2) ^ 2 = x ^ 2 + Delta ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hden]
      nlinarith [hsy, hsx]
    have hpy : 0 < Real.sqrt (y ^ 2 + Delta ^ 2) + y := by
      have : |y| < Real.sqrt (y ^ 2 + Delta ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg y) (by nlinarith)
      linarith [neg_le_abs y]
    have hpx : 0 < Real.sqrt (x ^ 2 + Delta ^ 2) + x := by
      have : |x| < Real.sqrt (x ^ 2 + Delta ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith)
      linarith [neg_le_abs x]
    have hpos : 0 < (y + Real.sqrt (y ^ 2 + Delta ^ 2)) - (x + Real.sqrt (x ^ 2 + Delta ^ 2)) := by
      rw [hdiff]
      exact div_pos (mul_pos (sub_pos.mpr hxy) (by linarith)) hden_pos
    linarith

private lemma biquadratic_unique_pos {Delta Ieff pr : ℝ} (hD : 0 < Delta) (hpr : 0 < pr)
    (heq : pr ^ 4 - Ieff * pr ^ 2 - Delta ^ 2 / 4 = 0) :
    pr = Real.pi * rOfDrive Delta Ieff := by
  have hsq_eq : pr ^ 2 = (Ieff + Real.sqrt (Ieff ^ 2 + Delta ^ 2)) / 2 := by
    have hcomp : (2 * pr ^ 2 - Ieff) ^ 2 = Ieff ^ 2 + Delta ^ 2 := by nlinarith
    have hsq_s : (Real.sqrt (Ieff ^ 2 + Delta ^ 2)) ^ 2 = Ieff ^ 2 + Delta ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hpm : (2 * pr ^ 2 - Ieff - Real.sqrt (Ieff ^ 2 + Delta ^ 2)) *
        (2 * pr ^ 2 - Ieff + Real.sqrt (Ieff ^ 2 + Delta ^ 2)) = 0 := by
      nlinarith [hcomp, hsq_s]
    have hgt : |Ieff| < Real.sqrt (Ieff ^ 2 + Delta ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg Ieff) (by nlinarith)
    have h2 : 0 < 2 * pr ^ 2 - Ieff + Real.sqrt (Ieff ^ 2 + Delta ^ 2) := by
      have : 0 < 2 * pr ^ 2 := by positivity
      linarith [le_abs_self Ieff]
    have h1 := (mul_eq_zero.mp hpm).resolve_right (ne_of_gt h2)
    linarith
  have htarget_sq : (Real.pi * rOfDrive Delta Ieff) ^ 2 = pr ^ 2 := by
    rw [pi_mul_rOfDrive_sq hD, hsq_eq]
  have htarget_pos : 0 < Real.pi * rOfDrive Delta Ieff := mul_pos Real.pi_pos (rOfDrive_pos hD)
  nlinarith [htarget_sq]

/-! ### Theorem 1: Exact Lorentzian Continuity PDE Reduction & Eq. (3) Sign-Flip Erratum Audit -/

/-- **Theorem 1 (Lorentzian Continuity PDE Reduction & Published Eq. (3) Sign-Flip Erratum Audit)**:
    1. For `x > 0` and any `V ∈ ℝ`, let `xdot = (riccatiRhs ...).re = 2 x y - (J_e S_e + J_i S_i) x`
       and `ydot = (riccatiRhs ...).im = η + I_ext,k + y^2 - x^2 - J_e (y - E_e) S_e - J_i (y - E_i) S_i`.
       Then the Lorentzian ansatz `ρ(V) = (1/π) x / ((V - y)^2 + x^2)` (Eq. 4) satisfies the exact
       continuity PDE `∂_t ρ + ∂_V (ρ F_correct) = 0` identically for ALL `V ∈ ℝ`.
    2. **Published Eq. (3) Erratum Audit**: Under Eq. (3) as literally printed (`+ I_k^syn` instead
       of `- I_k^syn`), evaluating the continuity PDE residual at `V = y` under the Eq. (7) dynamics
       yields the strictly nonzero defect `2 (J_e S_e + J_i S_i) / (π x)` (strictly positive whenever
       `J_e S_e + J_i S_i > 0`), while forcing printed Eq. (3) to vanish flips conductance damping
       into anti-damping `+ (J_e S_e + J_i S_i) x` and reverses reversal-potential drives. -/
theorem solution_lorentzian_continuity_reduction_and_eq3_erratum
    (P : CondQIFParams) (eta Iextk Se Si x y : ℝ) (hx : 0 < x) :
    let w : ℂ := ⟨x, y⟩
    let xdot := (riccatiRhs P eta Iextk Se Si w).re
    let ydot := (riccatiRhs P eta Iextk Se Si w).im
    xdot = 2 * x * y - (P.Je * Se + P.Ji * Si) * x ∧
    ydot = eta + Iextk + y ^ 2 - x ^ 2 - P.Je * (y - P.Ee) * Se - P.Ji * (y - P.Ei) * Si ∧
    (∀ V : ℝ, ∃ drho_dx drho_dy dflux_c dflux_p : ℝ,
      HasDerivAt (fun x' => lorentzRho x' y V) drho_dx x ∧
      HasDerivAt (fun y' => lorentzRho x y' V) drho_dy y ∧
      HasDerivAt (fun V' => lorentzRho x y V' * driftCorrect P eta Iextk Se Si V') dflux_c V ∧
      HasDerivAt (fun V' => lorentzRho x y V' * driftPrintedEq3 P eta Iextk Se Si V') dflux_p V ∧
      drho_dx * xdot + drho_dy * ydot + dflux_c = 0 ∧
      drho_dx * (2 * x * y + (P.Je * Se + P.Ji * Si) * x) +
        drho_dy * (eta + Iextk + y ^ 2 - x ^ 2 + P.Je * (y - P.Ee) * Se + P.Ji * (y - P.Ei) * Si) +
        dflux_p = 0 ∧
      (V = y → drho_dx * xdot + drho_dy * ydot + dflux_p =
        2 * (P.Je * Se + P.Ji * Si) / (Real.pi * x))) := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hre : (riccatiRhs P eta Iextk Se Si ⟨x, y⟩).re = 2 * x * y - (P.Je * Se + P.Ji * Si) * x := by
    unfold riccatiRhs; simp [sq]; ring
  have him : (riccatiRhs P eta Iextk Se Si ⟨x, y⟩).im =
      eta + Iextk + y ^ 2 - x ^ 2 - P.Je * (y - P.Ee) * Se - P.Ji * (y - P.Ei) * Si := by
    unfold riccatiRhs; simp [sq]; ring
  refine ⟨hre, him, ?_⟩
  intro V
  set D : ℝ := (V - y) ^ 2 + x ^ 2
  have hD_pos : 0 < D := by unfold D; positivity
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  set drho_dx : ℝ := (1 / Real.pi) * (((V - y) ^ 2 - x ^ 2) / D ^ 2)
  set drho_dy : ℝ := (1 / Real.pi) * ((2 * x * (V - y)) / D ^ 2)
  set drho_dV : ℝ := (1 / Real.pi) * (-(2 * x * (V - y)) / D ^ 2)
  have hdx : HasDerivAt (fun x' => lorentzRho x' y V) drho_dx x := by
    unfold lorentzRho
    have hden : HasDerivAt (fun x' : ℝ => (V - y) ^ 2 + x' ^ 2) (2 * x) x := by
      refine ((hasDerivAt_const x ((V - y) ^ 2)).add (hasDerivAt_pow 2 x)).congr_deriv ?_; ring
    refine (((hasDerivAt_id x).div hden hD_ne).const_mul (1 / Real.pi)).congr_deriv ?_
    unfold drho_dx D
    simp only [id_eq]
    field_simp [hpi_ne, hD_ne]; ring
  have hdy : HasDerivAt (fun y' => lorentzRho x y' V) drho_dy y := by
    unfold lorentzRho
    have hsub : HasDerivAt (fun y' : ℝ => V - y') (-1) y := by
      refine ((hasDerivAt_const y V).sub (hasDerivAt_id y)).congr_deriv ?_; ring
    have hden : HasDerivAt (fun y' : ℝ => (V - y') ^ 2 + x ^ 2) (-(2 * (V - y))) y := by
      refine (((hasDerivAt_pow 2 (V - y)).comp y hsub).add (hasDerivAt_const y (x ^ 2))).congr_deriv ?_
      ring
    refine (((hasDerivAt_const y x).div hden hD_ne).const_mul (1 / Real.pi)).congr_deriv ?_
    unfold drho_dy D
    field_simp [hpi_ne, hD_ne]; ring
  have hdV_rho : HasDerivAt (fun V' => lorentzRho x y V') drho_dV V := by
    unfold lorentzRho
    have hsub : HasDerivAt (fun V' : ℝ => V' - y) 1 V := by
      refine ((hasDerivAt_id V).sub (hasDerivAt_const V y)).congr_deriv ?_; ring
    have hden : HasDerivAt (fun V' : ℝ => (V' - y) ^ 2 + x ^ 2) (2 * (V - y)) V := by
      refine (((hasDerivAt_pow 2 (V - y)).comp V hsub).add (hasDerivAt_const V (x ^ 2))).congr_deriv ?_
      ring
    refine (((hasDerivAt_const V x).div hden hD_ne).const_mul (1 / Real.pi)).congr_deriv ?_
    unfold drho_dV D
    field_simp [hpi_ne, hD_ne]; ring
  have hdV_Fc : HasDerivAt (fun V' => driftCorrect P eta Iextk Se Si V')
      (2 * V - P.Je * Se - P.Ji * Si) V := by
    unfold driftCorrect
    have h1 := ((hasDerivAt_pow 2 V).add (hasDerivAt_const V eta)).add (hasDerivAt_const V Iextk)
    have h2 : HasDerivAt (fun V' : ℝ => P.Je * (V' - P.Ee) * Se) (P.Je * Se) V := by
      refine ((((hasDerivAt_id V).sub (hasDerivAt_const V P.Ee)).const_mul P.Je).mul_const Se).congr_deriv ?_
      ring
    have h3 : HasDerivAt (fun V' : ℝ => P.Ji * (V' - P.Ei) * Si) (P.Ji * Si) V := by
      refine ((((hasDerivAt_id V).sub (hasDerivAt_const V P.Ei)).const_mul P.Ji).mul_const Si).congr_deriv ?_
      ring
    refine ((h1.sub h2).sub h3).congr_deriv ?_; ring
  have hdV_Fp : HasDerivAt (fun V' => driftPrintedEq3 P eta Iextk Se Si V')
      (2 * V + P.Je * Se + P.Ji * Si) V := by
    unfold driftPrintedEq3
    have h1 := ((hasDerivAt_pow 2 V).add (hasDerivAt_const V eta)).add (hasDerivAt_const V Iextk)
    have h2 : HasDerivAt (fun V' : ℝ => P.Je * (V' - P.Ee) * Se) (P.Je * Se) V := by
      refine ((((hasDerivAt_id V).sub (hasDerivAt_const V P.Ee)).const_mul P.Je).mul_const Se).congr_deriv ?_
      ring
    have h3 : HasDerivAt (fun V' : ℝ => P.Ji * (V' - P.Ei) * Si) (P.Ji * Si) V := by
      refine ((((hasDerivAt_id V).sub (hasDerivAt_const V P.Ei)).const_mul P.Ji).mul_const Si).congr_deriv ?_
      ring
    refine ((h1.add h2).add h3).congr_deriv ?_; ring
  have hflux_c := hdV_rho.mul hdV_Fc
  have hflux_p := hdV_rho.mul hdV_Fp
  refine ⟨drho_dx, drho_dy, _, _, hdx, hdy, hflux_c, hflux_p, ?_, ?_, ?_⟩
  · rw [hre, him]
    unfold drho_dx drho_dy drho_dV lorentzRho driftCorrect
    have hD_eq : (V - y) ^ 2 + x ^ 2 = D := rfl
    rw [hD_eq]
    field_simp [hpi_ne, hD_ne]
    unfold D; ring
  · unfold drho_dx drho_dy drho_dV lorentzRho driftPrintedEq3
    have hD_eq : (V - y) ^ 2 + x ^ 2 = D := rfl
    rw [hD_eq]
    field_simp [hpi_ne, hD_ne]
    unfold D; ring
  · intro hVy
    rw [hre, him]
    subst hVy
    unfold drho_dx drho_dy drho_dV lorentzRho driftPrintedEq3 D
    field_simp [hpi_ne, hx_ne]
    ring

/-! ### Theorem 2: Residue Closure & Published Eqs. (10)–(11) Errata Audits -/

/-- **Theorem 2 (Exact Residue Closure & Audits of Published Eqs. (10) and (11))**:
    1. Evaluating complex Riccati Eq. (7) at the Lorentzian pole `η = η̄ - i Δ` with
       `w_k = π r_k + i v_k` produces `rhsReExact`, `rhsVeExact`, `rhsRiExact`, `rhsViExact`
       identically.
    2. **Published Eq. (11) Missing Cross-Shunting Erratum**: Printed Eq. (11) differs from the
       exact residue closure by `- J_i r_e S_i < 0` in `dr_e/dt` and `- J_e r_i S_e < 0` in `dr_i/dt`,
       falsely breaking exact `e ↔ i` population symmetry at `I_ext = 0` whenever `J_e ≠ J_i`.
    3. **Published Eq. (10) Missing `π` Factor Erratum**:
       - `0 < S^exact(r, v) < 1`, with exact `HasDerivAt` partials `dSynActDr` and `dSynActDv > 0`.
       - Integrating the marginalized Lorentzian density of half-width `π r` over `[V_th, ∞)` gives
         `S^exact(r, v)` (verified via FTC antiderivative limit `R → ∞`).
       - For every `v < V_th` and `r > 0`, printed Eq. (10) strictly underestimates `S^exact`
         (`S^printed < S^exact`), with exact asymptotic ratio `S^exact(r, v) / S^printed(r, v) → π`
         as `r → 0+`. -/
theorem solution_residue_closure_and_eq10_eq11_errata (P : CondQIFParams) :
    (∀ r v Iextk Se Si : ℝ,
      let etaPole : ℂ := ⟨P.etaBar, -P.Delta⟩
      let w : ℂ := ⟨Real.pi * r, v⟩
      let rhs : ℂ := Complex.I * (etaPole + (Iextk : ℂ) - w ^ 2 +
        (P.Je : ℂ) * (Complex.I * w + (P.Ee : ℂ)) * (Se : ℂ) +
        (P.Ji : ℂ) * (Complex.I * w + (P.Ei : ℂ)) * (Si : ℂ))
      rhs.re / Real.pi = P.Delta / Real.pi + 2 * r * v - (P.Je * Se + P.Ji * Si) * r ∧
      rhs.im = P.etaBar + Iextk + v ^ 2 - Real.pi ^ 2 * r ^ 2 -
        P.Je * (v - P.Ee) * Se - P.Ji * (v - P.Ei) * Si) ∧
    (∀ re ve ri vi : ℝ,
      let Se := synActExact P.Vth re ve
      let Si := synActExact P.Vth ri vi
      rhsReExact P re ve ri vi - rhsRePrinted P re ve Se = -(P.Ji * re * Si) ∧
      rhsRiExact P re ve ri vi - rhsRiPrinted P ri vi Si = -(P.Je * ri * Se) ∧
      (ParamsPos P → 0 < re → 0 < ri →
        rhsReExact P re ve ri vi < rhsRePrinted P re ve Se ∧
        rhsRiExact P re ve ri vi < rhsRiPrinted P ri vi Si) ∧
      (re = ri → ve = vi →
        rhsRePrinted P re ve Se - rhsRiPrinted P ri vi Si = (P.Ji - P.Je) * re * Se)) ∧
    (∀ Vth r v : ℝ, 0 < r →
      0 < synActExact Vth r v ∧ synActExact Vth r v < 1 ∧
      HasDerivAt (fun x => synActExact Vth x v) (dSynActDr Vth r v) r ∧
      HasDerivAt (fun y => synActExact Vth r y) (dSynActDv Vth r v) v ∧
      0 < dSynActDv Vth r v ∧
      (∀ V : ℝ, HasDerivAt (fun u => (1 / Real.pi) * Real.arctan ((u - v) / (Real.pi * r)))
        (lorentzRho (Real.pi * r) v V) V) ∧
      Filter.Tendsto
        (fun R => (1 / Real.pi) * Real.arctan ((R - v) / (Real.pi * r)) -
          (1 / Real.pi) * Real.arctan ((Vth - v) / (Real.pi * r)))
        Filter.atTop (nhds (synActExact Vth r v)) ∧
      (v < Vth → synActPrinted Vth r v < synActExact Vth r v) ∧
      (Vth < v → synActExact Vth r v < synActPrinted Vth r v)) ∧
    (∀ Vth v : ℝ, v < Vth →
      Filter.Tendsto (fun r => synActExact Vth r v / synActPrinted Vth r v)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have hpi_gt1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r v Iextk Se Si
    dsimp only
    constructor
    · simp [sq]
      field_simp [hpi_ne]
      ring
    · simp [sq]
      ring
  · intro re ve ri vi
    dsimp only
    refine ⟨by unfold rhsReExact rhsRePrinted; ring,
            by unfold rhsRiExact rhsRiPrinted; ring, ?_, ?_⟩
    · intro hP hre hri
      have hSe : 0 < synActExact P.Vth re ve := synActExact_bounds.1
      have hSi : 0 < synActExact P.Vth ri vi := synActExact_bounds.1
      unfold rhsReExact rhsRePrinted rhsRiExact rhsRiPrinted
      have h1 : 0 < P.Ji * re * synActExact P.Vth ri vi := by
        have := hP.2.1; positivity
      have h2 : 0 < P.Je * ri * synActExact P.Vth re ve := by
        have := hP.1; positivity
      constructor <;> linarith
    · intro hrr hvv
      subst hrr; subst hvv
      unfold rhsRePrinted rhsRiPrinted; ring
  · intro Vth r v hr
    have hpir : 0 < Real.pi * r := mul_pos hpi hr
    have hpir_ne : Real.pi * r ≠ 0 := ne_of_gt hpir
    refine ⟨synActExact_bounds.1, synActExact_bounds.2,
            synActExact_hasDerivAt_r hr, synActExact_hasDerivAt_v hr, ?_, ?_, ?_, ?_, ?_⟩
    · unfold dSynActDv; exact div_pos hr (by positivity)
    · intro V
      have hu : HasDerivAt (fun u : ℝ => (u - v) / (Real.pi * r)) (1 / (Real.pi * r)) V := by
        refine (((hasDerivAt_id V).sub (hasDerivAt_const V v)).div_const (Real.pi * r)).congr_deriv ?_
        ring
      have hatan := ((Real.hasDerivAt_arctan _).comp V hu).const_mul (1 / Real.pi)
      refine hatan.congr_deriv ?_
      unfold lorentzRho
      have hden : (V - v) ^ 2 + (Real.pi * r) ^ 2 ≠ 0 := by positivity
      have h1u : 1 + ((V - v) / (Real.pi * r)) ^ 2 ≠ 0 := by positivity
      field_simp [hpi_ne, hpir_ne, hden, h1u]
      ring
    · have hlin : Filter.Tendsto (fun R : ℝ => (R - v) / (Real.pi * r)) Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun R : ℝ => R - v) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop (-v) Filter.tendsto_id
        exact h1.atTop_div_const hpir
      have hatan : Filter.Tendsto (fun R : ℝ => Real.arctan ((R - v) / (Real.pi * r)))
          Filter.atTop (nhds (Real.pi / 2)) :=
        (Filter.Tendsto.mono_right Real.tendsto_arctan_atTop nhdsWithin_le_nhds).comp hlin
      have htot := (hatan.const_mul (1 / Real.pi)).sub_const
        ((1 / Real.pi) * Real.arctan ((Vth - v) / (Real.pi * r)))
      have heq : (1 / Real.pi) * (Real.pi / 2) - (1 / Real.pi) * Real.arctan ((Vth - v) / (Real.pi * r)) =
          synActExact Vth r v := by unfold synActExact; ring
      rwa [heq] at htot
    · intro hv
      unfold synActPrinted synActExact
      apply mul_lt_mul_of_pos_left _ (div_pos zero_lt_one hpi)
      have harg : (Vth - v) / (Real.pi * r) < (Vth - v) / r := by
        rw [div_lt_div_iff₀ hpir hr]
        have hdv : 0 < Vth - v := sub_pos.mpr hv
        have hrr : r < Real.pi * r := by nlinarith
        exact mul_lt_mul_of_pos_left hrr hdv
      linarith [Real.arctan_strictMono harg]
    · intro hv
      unfold synActPrinted synActExact
      apply mul_lt_mul_of_pos_left _ (div_pos zero_lt_one hpi)
      have harg : (Vth - v) / r < (Vth - v) / (Real.pi * r) := by
        rw [div_lt_div_iff₀ hr hpir]
        have hdv : Vth - v < 0 := sub_neg.mpr hv
        have hrr : r < Real.pi * r := by nlinarith
        have : (v - Vth) * r < (v - Vth) * (Real.pi * r) :=
          mul_lt_mul_of_pos_left hrr (by linarith)
        linarith
      linarith [Real.arctan_strictMono harg]
  · intro Vth v hv
    set d : ℝ := Vth - v
    have hd : 0 < d := sub_pos.mpr hv
    have hd_ne : d ≠ 0 := ne_of_gt hd
    have hatan_slope : Filter.Tendsto (fun t : ℝ => Real.arctan t / t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      have h0 := (Real.hasDerivAt_arctan 0).tendsto_slope_zero
      simpa [Real.arctan_zero, smul_eq_mul, inv_mul_eq_div] using h0
    have h1 : Filter.Tendsto (fun r : ℝ => Real.pi * r / d)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : Continuous (fun r : ℝ => Real.pi * r / d) := by fun_prop
        have h0 : Filter.Tendsto (fun r : ℝ => Real.pi * r / d)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * 0 / d)) :=
          (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (div_pos (mul_pos hpi hr) hd))
    have h2 : Filter.Tendsto (fun r : ℝ => r / d)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : Continuous (fun r : ℝ => r / d) := by fun_prop
        have h0 : Filter.Tendsto (fun r : ℝ => r / d)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) / d)) :=
          (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (div_pos hr hd))
    have hnum := hatan_slope.comp h1
    have hden := hatan_slope.comp h2
    have hquot : Filter.Tendsto
        (fun r : ℝ => Real.pi * ((Real.arctan (Real.pi * r / d) / (Real.pi * r / d)) /
          (Real.arctan (r / d) / (r / d))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) := by
      have hq := (hnum.div hden one_ne_zero).const_mul Real.pi
      simpa using hq
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hu1 : 0 < d / (Real.pi * r) := div_pos hd (mul_pos hpi hr)
    have hu2 : 0 < d / r := div_pos hd hr
    unfold synActExact synActPrinted
    have heq1 : Real.pi / 2 - Real.arctan (d / (Real.pi * r)) = Real.arctan (Real.pi * r / d) := by
      rw [arctan_inv_eq_pi_div_two_sub hu1, inv_div]
    have heq2 : Real.pi / 2 - Real.arctan (d / r) = Real.arctan (r / d) := by
      rw [arctan_inv_eq_pi_div_two_sub hu2, inv_div]
    change Real.pi * ((Real.arctan (Real.pi * r / d) / (Real.pi * r / d)) /
        (Real.arctan (r / d) / (r / d))) =
      (1 / Real.pi * (Real.pi / 2 - Real.arctan (d / (Real.pi * r)))) /
        (1 / Real.pi * (Real.pi / 2 - Real.arctan (d / r)))
    rw [heq1, heq2]
    have ha2_ne : Real.arctan (r / d) ≠ 0 := by
      have hpos : 0 < Real.arctan (r / d) := by
        rw [← Real.arctan_zero]; exact Real.arctan_strictMono (div_pos hr hd)
      exact ne_of_gt hpos
    field_simp [hpi_ne, hr_ne, hd_ne, ha2_ne]

/-! ### Theorem 3: Rate Positivity Barrier, Biquadratic Reduction & Population Ordering -/

/-- **Theorem 3 (Positive-Rate Barrier, Exact Biquadratic Reduction & Forced Symmetry/Ordering)**:
    1. On `r_e = 0` or `r_i = 0`, `dr_k/dt = Δ/π > 0` strictly (ruling out zero-rate equilibria).
    2. At EVERY positive equilibrium `(re, ve, ri, vi)` of the exact 4D model (for arbitrary `I_ext`):
       `v_k = g/2 - Δ/(2 π r_k) < g/2`, `(π r_k)^4 - I_eff,k (π r_k)^2 - Δ^2/4 = 0`, and
       `r_k = rOfDrive Δ I_eff,k`, `v_k = vOfDrive Δ g I_eff,k`.
    3. **Exact Population Ordering & Symmetry-Forcing**:
       - `I_ext > 0 ⇒ ri < re ∧ vi < ve ∧ (g / 2 ≤ V_th → S_i < S_e)`,
       - `I_ext < 0 ⇒ re < ri ∧ ve < vi ∧ (g / 2 ≤ V_th → S_e < S_i)`,
       - `I_ext = 0 ⇒ re = ri ∧ ve = vi` (EVERY equilibrium at `I_ext = 0` is strictly symmetric!). -/
theorem solution_rate_positivity_and_biquadratic_equilibrium_reduction
    (P : CondQIFParams) (hD : 0 < P.Delta) :
    (∀ ve ri vi : ℝ, rhsReExact P 0 ve ri vi = P.Delta / Real.pi ∧ 0 < rhsReExact P 0 ve ri vi) ∧
    (∀ re ve vi : ℝ, rhsRiExact P re ve 0 vi = P.Delta / Real.pi ∧ 0 < rhsRiExact P re ve 0 vi) ∧
    (∀ re ve ri vi : ℝ, IsExact4DEq P re ve ri vi →
      let Se := synActExact P.Vth re ve
      let Si := synActExact P.Vth ri vi
      let g := P.Je * Se + P.Ji * Si
      let ce := P.etaBar + P.Iext + P.Je * P.Ee * Se + P.Ji * P.Ei * Si
      let ci := P.etaBar + P.Je * P.Ee * Se + P.Ji * P.Ei * Si
      ve = g / 2 - P.Delta / (2 * Real.pi * re) ∧ ve < g / 2 ∧
      vi = g / 2 - P.Delta / (2 * Real.pi * ri) ∧ vi < g / 2 ∧
      (Real.pi * re) ^ 4 - IeffDrive g ce * (Real.pi * re) ^ 2 - P.Delta ^ 2 / 4 = 0 ∧
      (Real.pi * ri) ^ 4 - IeffDrive g ci * (Real.pi * ri) ^ 2 - P.Delta ^ 2 / 4 = 0 ∧
      re = rOfDrive P.Delta (IeffDrive g ce) ∧ ve = vOfDrive P.Delta g (IeffDrive g ce) ∧
      ri = rOfDrive P.Delta (IeffDrive g ci) ∧ vi = vOfDrive P.Delta g (IeffDrive g ci) ∧
      (0 < P.Iext → ri < re ∧ vi < ve ∧ (g / 2 ≤ P.Vth → Si < Se)) ∧
      (P.Iext < 0 → re < ri ∧ ve < vi ∧ (g / 2 ≤ P.Vth → Se < Si)) ∧
      (P.Iext = 0 → re = ri ∧ ve = vi)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  refine ⟨?_, ?_, ?_⟩
  · intro ve ri vi; unfold rhsReExact; simp [div_pos hD hpi]
  · intro re ve vi; unfold rhsRiExact; simp [div_pos hD hpi]
  · intro re ve ri vi ⟨hre, hri, h1, h2, h3, h4⟩
    dsimp only
    set Se := synActExact P.Vth re ve
    set Si := synActExact P.Vth ri vi
    set g := P.Je * Se + P.Ji * Si
    set ce := P.etaBar + P.Iext + P.Je * P.Ee * Se + P.Ji * P.Ei * Si
    set ci := P.etaBar + P.Je * P.Ee * Se + P.Ji * P.Ei * Si
    have hre_ne : re ≠ 0 := ne_of_gt hre
    have hri_ne : ri ≠ 0 := ne_of_gt hri
    have hve : ve = g / 2 - P.Delta / (2 * Real.pi * re) := by
      have h1' : P.Delta / Real.pi + 2 * re * ve - g * re = 0 := h1
      field_simp [hpi_ne, hre_ne] at h1' ⊢
      linarith
    have hvi : vi = g / 2 - P.Delta / (2 * Real.pi * ri) := by
      have h3' : P.Delta / Real.pi + 2 * ri * vi - g * ri = 0 := h3
      field_simp [hpi_ne, hri_ne] at h3' ⊢
      linarith
    have hve_lt : ve < g / 2 := by
      rw [hve]; have : 0 < P.Delta / (2 * Real.pi * re) := by positivity
      linarith
    have hvi_lt : vi < g / 2 := by
      rw [hvi]; have : 0 < P.Delta / (2 * Real.pi * ri) := by positivity
      linarith
    have hbiq_e : (Real.pi * re) ^ 4 - IeffDrive g ce * (Real.pi * re) ^ 2 - P.Delta ^ 2 / 4 = 0 := by
      have h2' : ce + ve ^ 2 - Real.pi ^ 2 * re ^ 2 - g * ve = 0 := by
        unfold rhsVeExact at h2
        change P.etaBar + ve ^ 2 - Real.pi ^ 2 * re ^ 2 -
          P.Je * (ve - P.Ee) * Se - P.Ji * (ve - P.Ei) * Si + P.Iext = 0 at h2
        unfold g ce; linarith
      have hid : ce + (g / 2 - P.Delta / (2 * Real.pi * re)) ^ 2 - Real.pi ^ 2 * re ^ 2 -
          g * (g / 2 - P.Delta / (2 * Real.pi * re)) =
          -((Real.pi * re) ^ 4 - IeffDrive g ce * (Real.pi * re) ^ 2 - P.Delta ^ 2 / 4) /
            (Real.pi * re) ^ 2 := by
        unfold IeffDrive; field_simp [hpi_ne, hre_ne]; ring
      rw [hve, hid, div_eq_zero_iff] at h2'
      have hden_ne : (Real.pi * re) ^ 2 ≠ 0 := by positivity
      linarith [h2'.resolve_right hden_ne]
    have hbiq_i : (Real.pi * ri) ^ 4 - IeffDrive g ci * (Real.pi * ri) ^ 2 - P.Delta ^ 2 / 4 = 0 := by
      have h4' : ci + vi ^ 2 - Real.pi ^ 2 * ri ^ 2 - g * vi = 0 := by
        unfold rhsViExact at h4
        change P.etaBar + vi ^ 2 - Real.pi ^ 2 * ri ^ 2 -
          P.Je * (vi - P.Ee) * Se - P.Ji * (vi - P.Ei) * Si = 0 at h4
        unfold g ci; linarith
      have hid : ci + (g / 2 - P.Delta / (2 * Real.pi * ri)) ^ 2 - Real.pi ^ 2 * ri ^ 2 -
          g * (g / 2 - P.Delta / (2 * Real.pi * ri)) =
          -((Real.pi * ri) ^ 4 - IeffDrive g ci * (Real.pi * ri) ^ 2 - P.Delta ^ 2 / 4) /
            (Real.pi * ri) ^ 2 := by
        unfold IeffDrive; field_simp [hpi_ne, hri_ne]; ring
      rw [hvi, hid, div_eq_zero_iff] at h4'
      have hden_ne : (Real.pi * ri) ^ 2 ≠ 0 := by positivity
      linarith [h4'.resolve_right hden_ne]
    have hre_eq : re = rOfDrive P.Delta (IeffDrive g ce) := by
      have hpr := biquadratic_unique_pos hD (mul_pos hpi hre) hbiq_e
      exact mul_left_cancel₀ hpi_ne hpr
    have hri_eq : ri = rOfDrive P.Delta (IeffDrive g ci) := by
      have hpr := biquadratic_unique_pos hD (mul_pos hpi hri) hbiq_i
      exact mul_left_cancel₀ hpi_ne hpr
    have hve_eq : ve = vOfDrive P.Delta g (IeffDrive g ce) := by
      unfold vOfDrive; rw [← hre_eq]; exact hve
    have hvi_eq : vi = vOfDrive P.Delta g (IeffDrive g ci) := by
      unfold vOfDrive; rw [← hri_eq]; exact hvi
    have hS_ord : ∀ r1 v1 r2 v2 : ℝ, 0 < r1 → r1 < r2 →
        v1 = g / 2 - P.Delta / (2 * Real.pi * r1) →
        v2 = g / 2 - P.Delta / (2 * Real.pi * r2) →
        g / 2 ≤ P.Vth → synActExact P.Vth r1 v1 < synActExact P.Vth r2 v2 := by
      intro r1 v1 r2 v2 hr1 hr12 hv1 hv2 hgV
      have hr2 : 0 < r2 := lt_trans hr1 hr12
      unfold synActExact
      apply mul_lt_mul_of_pos_left _ (div_pos zero_lt_one hpi)
      have harg : (P.Vth - v2) / (Real.pi * r2) < (P.Vth - v1) / (Real.pi * r1) := by
        have h1 : (P.Vth - v1) / (Real.pi * r1) =
            (P.Vth - g / 2) / (Real.pi * r1) + P.Delta / (2 * (Real.pi * r1) ^ 2) := by
          rw [hv1]; field_simp [hpi_ne, ne_of_gt hr1]; ring
        have h2 : (P.Vth - v2) / (Real.pi * r2) =
            (P.Vth - g / 2) / (Real.pi * r2) + P.Delta / (2 * (Real.pi * r2) ^ 2) := by
          rw [hv2]; field_simp [hpi_ne, ne_of_gt hr2]; ring
        rw [h1, h2]
        have hpr1 : 0 < Real.pi * r1 := mul_pos hpi hr1
        have hpr12 : Real.pi * r1 < Real.pi * r2 := mul_lt_mul_of_pos_left hr12 hpi
        have ha : (P.Vth - g / 2) / (Real.pi * r2) ≤ (P.Vth - g / 2) / (Real.pi * r1) :=
          div_le_div_of_nonneg_left (by linarith) hpr1 (le_of_lt hpr12)
        have hb : P.Delta / (2 * (Real.pi * r2) ^ 2) < P.Delta / (2 * (Real.pi * r1) ^ 2) :=
          div_lt_div_of_pos_left hD (by positivity) (by nlinarith)
        linarith
      linarith [Real.arctan_strictMono harg]
    refine ⟨hve, hve_lt, hvi, hvi_lt, hbiq_e, hbiq_i, hre_eq, hve_eq, hri_eq, hvi_eq, ?_, ?_, ?_⟩
    · intro hIpos
      have hIdiff : IeffDrive g ci < IeffDrive g ce := by unfold IeffDrive ce ci; linarith
      have hr_lt : ri < re := by rw [hri_eq, hre_eq]; exact rOfDrive_strictMono hD hIdiff
      have hv_lt : vi < ve := by
        rw [hvi, hve]
        have h1 : P.Delta / (2 * Real.pi * re) < P.Delta / (2 * Real.pi * ri) :=
          div_lt_div_of_pos_left hD (by positivity) (by nlinarith)
        linarith
      exact ⟨hr_lt, hv_lt, fun hgV => hS_ord ri vi re ve hri hr_lt hvi hve hgV⟩
    · intro hIneg
      have hIdiff : IeffDrive g ce < IeffDrive g ci := by unfold IeffDrive ce ci; linarith
      have hr_lt : re < ri := by rw [hre_eq, hri_eq]; exact rOfDrive_strictMono hD hIdiff
      have hv_lt : ve < vi := by
        rw [hve, hvi]
        have h1 : P.Delta / (2 * Real.pi * ri) < P.Delta / (2 * Real.pi * re) :=
          div_lt_div_of_pos_left hD (by positivity) (by nlinarith)
        linarith
      exact ⟨hr_lt, hv_lt, fun hgV => hS_ord re ve ri vi hre hr_lt hve hvi hgV⟩
    · intro hI0
      have hce_ci : ce = ci := by unfold ce ci; rw [hI0]; ring
      have hrr : re = ri := by rw [hre_eq, hri_eq, hce_ci]
      have hvv : ve = vi := by rw [hve, hvi, hrr]
      exact ⟨hrr, hvv⟩

/-! ### Theorem 4: Unconditional Symmetric Equilibrium Existence & Decoupled Stability -/

private lemma symFixedPoint_gives_eq {P : CondQIFParams} (hD : 0 < P.Delta) (hI0 : P.Iext = 0)
    {S : ℝ} (hfix : symFixedPointMap P S = S) :
    let g := (P.Je + P.Ji) * S
    let c := P.etaBar + (P.Je * P.Ee + P.Ji * P.Ei) * S
    let r := rOfDrive P.Delta (IeffDrive g c)
    let v := vOfDrive P.Delta g (IeffDrive g c)
    IsExact4DEq P r v r v ∧ synActExact P.Vth r v = S := by
  dsimp only
  set g := (P.Je + P.Ji) * S
  set c := P.etaBar + (P.Je * P.Ee + P.Ji * P.Ei) * S
  set Ieff := IeffDrive g c
  set r := rOfDrive P.Delta Ieff
  set v := vOfDrive P.Delta g Ieff
  have hr : 0 < r := rOfDrive_pos hD
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hS : synActExact P.Vth r v = S := hfix
  have hpr_sq : (Real.pi * r) ^ 2 = (Ieff + Real.sqrt (Ieff ^ 2 + P.Delta ^ 2)) / 2 :=
    pi_mul_rOfDrive_sq hD
  have hbiq : (Real.pi * r) ^ 4 - Ieff * (Real.pi * r) ^ 2 - P.Delta ^ 2 / 4 = 0 := by
    have hsq : Real.sqrt (Ieff ^ 2 + P.Delta ^ 2) ^ 2 = Ieff ^ 2 + P.Delta ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h1 : (2 * (Real.pi * r) ^ 2 - Ieff) ^ 2 = Real.sqrt (Ieff ^ 2 + P.Delta ^ 2) ^ 2 := by
      have : 2 * (Real.pi * r) ^ 2 - Ieff = Real.sqrt (Ieff ^ 2 + P.Delta ^ 2) := by linarith
      rw [this]
    rw [hsq] at h1
    linarith [h1]
  have hv_def : v = g / 2 - P.Delta / (2 * Real.pi * r) := rfl
  have hr_eq : P.Delta / Real.pi + 2 * r * v - g * r = 0 := by
    rw [hv_def]; field_simp [hpi_ne, hr_ne]; ring
  have hv_eq : c + v ^ 2 - Real.pi ^ 2 * r ^ 2 - g * v = 0 := by
    rw [hv_def]
    have hid : c + (g / 2 - P.Delta / (2 * Real.pi * r)) ^ 2 - Real.pi ^ 2 * r ^ 2 -
        g * (g / 2 - P.Delta / (2 * Real.pi * r)) =
        -((Real.pi * r) ^ 4 - Ieff * (Real.pi * r) ^ 2 - P.Delta ^ 2 / 4) / (Real.pi * r) ^ 2 := by
      unfold Ieff IeffDrive; field_simp [hpi_ne, hr_ne]; ring
    rw [hid, hbiq]; simp
  refine ⟨⟨hr, hr, ?_, ?_, ?_, ?_⟩, hS⟩
  · unfold rhsReExact; rw [hS]; unfold g at hr_eq; linarith
  · unfold rhsVeExact; rw [hS, hI0]; unfold g c at hv_eq; linarith
  · unfold rhsRiExact; rw [hS]; unfold g at hr_eq; linarith
  · unfold rhsViExact; rw [hS]; unfold g c at hv_eq; linarith

private lemma symFixedPointMap_continuous (P : CondQIFParams) (hD : 0 < P.Delta) :
    Continuous (symFixedPointMap P) := by
  unfold symFixedPointMap synActExact vOfDrive rOfDrive IeffDrive
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr_cont : Continuous (fun S : ℝ =>
      1 / Real.pi * Real.sqrt
        ((P.etaBar + (P.Je * P.Ee + P.Ji * P.Ei) * S - ((P.Je + P.Ji) * S) ^ 2 / 4 +
          Real.sqrt ((P.etaBar + (P.Je * P.Ee + P.Ji * P.Ei) * S - ((P.Je + P.Ji) * S) ^ 2 / 4) ^ 2 +
            P.Delta ^ 2)) / 2)) := by
    fun_prop
  have hr_ne : ∀ S : ℝ,
      1 / Real.pi * Real.sqrt
        ((P.etaBar + (P.Je * P.Ee + P.Ji * P.Ei) * S - ((P.Je + P.Ji) * S) ^ 2 / 4 +
          Real.sqrt ((P.etaBar + (P.Je * P.Ee + P.Ji * P.Ei) * S - ((P.Je + P.Ji) * S) ^ 2 / 4) ^ 2 +
            P.Delta ^ 2)) / 2) ≠ 0 := by
    intro S
    exact ne_of_gt (rOfDrive_pos hD)
  refine Continuous.mul continuous_const (Continuous.sub continuous_const ?_)
  refine Real.continuous_arctan.comp (Continuous.div ?_ (continuous_const.mul hr_cont) ?_)
  · refine Continuous.sub continuous_const (Continuous.sub (by fun_prop) ?_)
    exact Continuous.div continuous_const (continuous_const.mul hr_cont)
      (fun S => mul_ne_zero (by positivity) (hr_ne S))
  · intro S; exact mul_ne_zero (ne_of_gt hpi) (hr_ne S)

/-- **Theorem 4 (Unconditional Symmetric Equilibrium Existence & Decoupled Focus Stability)**:
    1. For ANY admissible parameters (`J_e ≥ 0, J_i ≥ 0, Δ > 0`, arbitrary `E_e, E_i, η̄, V_th`)
       with `I_ext = 0`, there exists a strictly positive symmetric equilibrium `(r, v, r, v)`.
    2. In the decoupled network (`J_e = J_i = 0`, `Δ > 0`, arbitrary `η̄, I_ext`), the exact 4D
       system has a UNIQUE positive equilibrium `(re*, ve*, ri*, vi*)` with closed-form rates
       `rOfDrive Δ (η̄ + I_ext)` and `rOfDrive Δ η̄`, and every eigenvalue of its 4×4 Jacobian lies
       strictly in the open left half-plane (`Re(z) = -Δ/(π r_k*) < 0`). -/
theorem solution_symmetric_equilibrium_existence_and_decoupled_stability
    (P : CondQIFParams) (hD : 0 < P.Delta) :
    (P.Iext = 0 → ∃ r v : ℝ, IsExact4DEq P r v r v) ∧
    (P.Je = 0 → P.Ji = 0 →
      let re := rOfDrive P.Delta (P.etaBar + P.Iext)
      let ve := -(P.Delta / (2 * Real.pi * re))
      let ri := rOfDrive P.Delta P.etaBar
      let vi := -(P.Delta / (2 * Real.pi * ri))
      IsExact4DEq P re ve ri vi ∧
      (∀ re' ve' ri' vi' : ℝ, IsExact4DEq P re' ve' ri' vi' →
        re' = re ∧ ve' = ve ∧ ri' = ri ∧ vi' = vi) ∧
      (∀ lam : ℝ,
        Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - jac4Exact P re ve ri vi) =
          ((lam + P.Delta / (Real.pi * re)) ^ 2 + (2 * Real.pi * re) ^ 2) *
          ((lam + P.Delta / (Real.pi * ri)) ^ 2 + (2 * Real.pi * ri) ^ 2)) ∧
      (∀ z : ℂ,
        ((z + ((P.Delta / (Real.pi * re) : ℝ) : ℂ)) ^ 2 + ((2 * Real.pi * re : ℝ) : ℂ) ^ 2) *
        ((z + ((P.Delta / (Real.pi * ri) : ℝ) : ℂ)) ^ 2 + ((2 * Real.pi * ri : ℝ) : ℂ) ^ 2) = 0 →
        z.re < 0)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  constructor
  · intro hI0
    set f : ℝ → ℝ := fun S => S - symFixedPointMap P S
    have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
      (continuous_id.sub (symFixedPointMap_continuous P hD)).continuousOn
    have hf0 : f 0 < 0 := by
      unfold f symFixedPointMap; linarith [synActExact_bounds (Vth := P.Vth)
        (r := rOfDrive P.Delta (IeffDrive ((P.Je + P.Ji) * 0) (P.etaBar + (P.Je * P.Ee + P.Ji * P.Ei) * 0)))
        (v := vOfDrive P.Delta ((P.Je + P.Ji) * 0) (IeffDrive ((P.Je + P.Ji) * 0) (P.etaBar + (P.Je * P.Ee + P.Ji * P.Ei) * 0)))]
    have hf1 : 0 < f 1 := by
      unfold f symFixedPointMap; linarith [synActExact_bounds (Vth := P.Vth)
        (r := rOfDrive P.Delta (IeffDrive ((P.Je + P.Ji) * 1) (P.etaBar + (P.Je * P.Ee + P.Ji * P.Ei) * 1)))
        (v := vOfDrive P.Delta ((P.Je + P.Ji) * 1) (IeffDrive ((P.Je + P.Ji) * 1) (P.etaBar + (P.Je * P.Ee + P.Ji * P.Ei) * 1)))]
    rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf_cont ⟨le_of_lt hf0, le_of_lt hf1⟩ with
      ⟨S, _, hSf⟩
    have hfix : symFixedPointMap P S = S := by unfold f at hSf; linarith
    have heq := (symFixedPoint_gives_eq hD hI0 hfix).1
    exact ⟨_, _, heq⟩
  · intro hJe hJi
    dsimp only
    set re := rOfDrive P.Delta (P.etaBar + P.Iext)
    set ve := -(P.Delta / (2 * Real.pi * re))
    set ri := rOfDrive P.Delta P.etaBar
    set vi := -(P.Delta / (2 * Real.pi * ri))
    have hre : 0 < re := rOfDrive_pos hD
    have hri : 0 < ri := rOfDrive_pos hD
    have hre_ne : re ≠ 0 := ne_of_gt hre
    have hri_ne : ri ≠ 0 := ne_of_gt hri
    have hbiq_e : (Real.pi * re) ^ 4 - (P.etaBar + P.Iext) * (Real.pi * re) ^ 2 - P.Delta ^ 2 / 4 = 0 := by
      have hsq1 := pi_mul_rOfDrive_sq (Ieff := P.etaBar + P.Iext) hD
      have hsq2 : Real.sqrt ((P.etaBar + P.Iext) ^ 2 + P.Delta ^ 2) ^ 2 =
          (P.etaBar + P.Iext) ^ 2 + P.Delta ^ 2 := Real.sq_sqrt (by positivity)
      have h1 : (2 * (Real.pi * re) ^ 2 - (P.etaBar + P.Iext)) ^ 2 =
          Real.sqrt ((P.etaBar + P.Iext) ^ 2 + P.Delta ^ 2) ^ 2 := by
        have : 2 * (Real.pi * re) ^ 2 - (P.etaBar + P.Iext) =
            Real.sqrt ((P.etaBar + P.Iext) ^ 2 + P.Delta ^ 2) := by linarith
        rw [this]
      rw [hsq2] at h1; linarith
    have hbiq_i : (Real.pi * ri) ^ 4 - P.etaBar * (Real.pi * ri) ^ 2 - P.Delta ^ 2 / 4 = 0 := by
      have hsq1 := pi_mul_rOfDrive_sq (Ieff := P.etaBar) hD
      have hsq2 : Real.sqrt (P.etaBar ^ 2 + P.Delta ^ 2) ^ 2 = P.etaBar ^ 2 + P.Delta ^ 2 :=
        Real.sq_sqrt (by positivity)
      have h1 : (2 * (Real.pi * ri) ^ 2 - P.etaBar) ^ 2 =
          Real.sqrt (P.etaBar ^ 2 + P.Delta ^ 2) ^ 2 := by
        have : 2 * (Real.pi * ri) ^ 2 - P.etaBar =
            Real.sqrt (P.etaBar ^ 2 + P.Delta ^ 2) := by linarith
        rw [this]
      rw [hsq2] at h1; linarith
    refine ⟨⟨hre, hri, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · unfold rhsReExact; rw [hJe, hJi]; unfold ve; field_simp [hpi_ne, hre_ne]; ring
    · unfold rhsVeExact; rw [hJe, hJi]
      have hid : P.etaBar + ve ^ 2 - Real.pi ^ 2 * re ^ 2 - 0 * (ve - P.Ee) * synActExact P.Vth re ve -
          0 * (ve - P.Ei) * synActExact P.Vth ri vi + P.Iext =
          -((Real.pi * re) ^ 4 - (P.etaBar + P.Iext) * (Real.pi * re) ^ 2 - P.Delta ^ 2 / 4) /
            (Real.pi * re) ^ 2 := by
        unfold ve; field_simp [hpi_ne, hre_ne]; ring
      rw [hid, hbiq_e]; simp
    · unfold rhsRiExact; rw [hJe, hJi]; unfold vi; field_simp [hpi_ne, hri_ne]; ring
    · unfold rhsViExact; rw [hJe, hJi]
      have hid : P.etaBar + vi ^ 2 - Real.pi ^ 2 * ri ^ 2 - 0 * (vi - P.Ee) * synActExact P.Vth re ve -
          0 * (vi - P.Ei) * synActExact P.Vth ri vi =
          -((Real.pi * ri) ^ 4 - P.etaBar * (Real.pi * ri) ^ 2 - P.Delta ^ 2 / 4) /
            (Real.pi * ri) ^ 2 := by
        unfold vi; field_simp [hpi_ne, hri_ne]; ring
      rw [hid, hbiq_i]; simp
    · intro re' ve' ri' vi' hEq'
      have hred := (solution_rate_positivity_and_biquadratic_equilibrium_reduction P hD).2.2
        re' ve' ri' vi' hEq'
      have hg0 : P.Je * synActExact P.Vth re' ve' + P.Ji * synActExact P.Vth ri' vi' = 0 := by
        rw [hJe, hJi]; ring
      have hce : P.etaBar + P.Iext + P.Je * P.Ee * synActExact P.Vth re' ve' +
          P.Ji * P.Ei * synActExact P.Vth ri' vi' = P.etaBar + P.Iext := by
        rw [hJe, hJi]; ring
      have hci : P.etaBar + P.Je * P.Ee * synActExact P.Vth re' ve' +
          P.Ji * P.Ei * synActExact P.Vth ri' vi' = P.etaBar := by
        rw [hJe, hJi]; ring
      have hre' : re' = re := by
        have := hred.2.2.2.2.2.2.1; unfold IeffDrive at this; rw [hg0, hce] at this
        simpa [re] using this
      have hri' : ri' = ri := by
        have := hred.2.2.2.2.2.2.2.2.1; unfold IeffDrive at this; rw [hg0, hci] at this
        simpa [ri] using this
      have hve' : ve' = ve := by
        have := hred.1; rw [hg0, hre'] at this; unfold ve; linarith
      have hvi' : vi' = vi := by
        have := hred.2.2.1; rw [hg0, hri'] at this; unfold vi; linarith
      exact ⟨hre', hve', hri', hvi'⟩
    · intro lam
      have h2ve : 2 * ve = -(P.Delta / (Real.pi * re)) := by unfold ve; ring
      have h2vi : 2 * vi = -(P.Delta / (Real.pi * ri)) := by unfold vi; ring
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      dsimp only [Fin.succAbove]
      norm_num [Fin.lt_def]
      simp [jac4Exact, hJe, hJi, h2ve, h2vi]
      ring
    · intro z hz
      have hquad : ∀ a b : ℝ, 0 < a → 0 < b →
          (z + (a : ℂ)) ^ 2 + (b : ℂ) ^ 2 = 0 → z.re < 0 := by
        intro a b ha hb h0
        have hre0 := congrArg Complex.re h0
        have him0 := congrArg Complex.im h0
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re, Complex.zero_im, sq, Complex.mul_re, Complex.mul_im] at hre0 him0
        have hre_id : (z.re + a) ^ 2 - z.im ^ 2 + b ^ 2 = 0 := by linarith [hre0]
        have him_id : 2 * (z.re + a) * z.im = 0 := by linarith [him0]
        by_cases hzre : z.re + a = 0
        · linarith
        · have hzim : z.im = 0 := by
            rcases mul_eq_zero.mp him_id with h1 | h2
            · exfalso; exact hzre (by linarith)
            · exact h2
          rw [hzim] at hre_id
          nlinarith [sq_nonneg (z.re + a), sq_pos_of_pos hb]
      rcases mul_eq_zero.mp hz with h1 | h2
      · exact hquad _ _ (div_pos hD (mul_pos hpi hre)) (by positivity) h1
      · exact hquad _ _ (div_pos hD (mul_pos hpi hri)) (by positivity) h2

/-! ### Theorem 5: Exact 4×4 Jacobian Block Factorization, Transverse Stability & Trace Cancellation -/

/-- **Theorem 5 (Symmetric Jacobian Block Factorization, Transverse Stability & Exact Trace Identity)**:
    1. `symBasisPInv * symBasisP = 1` and `symBasisP * symBasisPInv = 1`.
    2. At ANY symmetric equilibrium `IsExact4DEq P r v r v` (`I_ext = 0`, `Δ > 0`), the similarity
       transform `symBasisPInv * jac4Exact P r v r v * symBasisP` is EXACTLY block upper-triangular
       with upper-left block `jacSymPar P r v`, lower-left block `0`, and lower-right transverse
       block `jacSymPerp P r = [[-Δ/(π r), 2 r], [-2 π^2 r, -Δ/(π r)]]`.
    3. `det(λ I - jacSymPerp P r) = (λ + Δ/(π r))^2 + (2 π r)^2`, so BOTH transverse eigenvalues
       have real part `-Δ/(π r) < 0` unconditionally (no symmetry-breaking bifurcation can occur).
    4. Exact cancellation of `- J_tot v` in `tr(J_∥)` AND in the full 4D equilibrium trace `tr(J_4)`
       for arbitrary `I_ext ∈ ℝ`. -/
theorem solution_symmetric_jacobian_block_factorization_and_transverse_stability
    (P : CondQIFParams) (hD : 0 < P.Delta) :
    symBasisPInv * symBasisP = 1 ∧
    symBasisP * symBasisPInv = 1 ∧
    (∀ r v : ℝ, IsExact4DEq P r v r v →
      let M := symBasisPInv * jac4Exact P r v r v * symBasisP
      (∀ i j : Fin 2, M (Fin.castAdd 2 i) (Fin.castAdd 2 j) = jacSymPar P r v i j) ∧
      (∀ i j : Fin 2, M (Fin.natAdd 2 i) (Fin.castAdd 2 j) = 0) ∧
      (∀ i j : Fin 2, M (Fin.natAdd 2 i) (Fin.natAdd 2 j) = jacSymPerp P r i j) ∧
      (∀ lam : ℝ,
        Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - jacSymPerp P r) =
          (lam + P.Delta / (Real.pi * r)) ^ 2 + (2 * Real.pi * r) ^ 2) ∧
      (∀ z : ℂ,
        (z + ((P.Delta / (Real.pi * r) : ℝ) : ℂ)) ^ 2 + ((2 * Real.pi * r : ℝ) : ℂ) ^ 2 = 0 →
        z.re = -(P.Delta / (Real.pi * r)) ∧ z.re < 0) ∧
      Matrix.trace (jacSymPar P r v) =
        -(2 * P.Delta / (Real.pi * r)) +
          revExcessSym P * r / ((P.Vth - v) ^ 2 + Real.pi ^ 2 * r ^ 2)) ∧
    (∀ re ve ri vi : ℝ, IsExact4DEq P re ve ri vi →
      Matrix.trace (jac4Exact P re ve ri vi) =
        -(2 * P.Delta / (Real.pi * re)) - (2 * P.Delta / (Real.pi * ri)) +
        P.Je * (P.Ee - P.Vth) * re / ((P.Vth - ve) ^ 2 + Real.pi ^ 2 * re ^ 2) +
        P.Ji * (P.Ei - P.Vth) * ri / ((P.Vth - vi) ^ 2 + Real.pi ^ 2 * ri ^ 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [symBasisPInv, symBasisP] <;> norm_num
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [symBasisPInv, symBasisP] <;> norm_num
  · intro r v hEq
    dsimp only
    have hr : 0 < r := hEq.1
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have h2v : 2 * v - (P.Je * synActExact P.Vth r v + P.Ji * synActExact P.Vth r v) =
        -(P.Delta / (Real.pi * r)) := by
      have h1 := hEq.2.2.1
      unfold rhsReExact at h1
      field_simp [hpi_ne, hr_ne] at h1 ⊢
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
        simp [symBasisPInv, symBasisP, jac4Exact, jacSymPar, h2v] <;> ring
    · intro i j
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j
      all_goals simp [symBasisPInv, symBasisP, jac4Exact, h2v]
      ring
    · intro i j
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
        simp [symBasisPInv, symBasisP, jac4Exact, jacSymPerp, h2v] <;> ring
    · intro lam
      simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      simp [jacSymPerp]
      ring
    · intro z hz
      have hre0 := congrArg Complex.re hz
      have him0 := congrArg Complex.im hz
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, Complex.zero_im, sq, Complex.mul_re, Complex.mul_im] at hre0 him0
      have hre_id : (z.re + P.Delta / (Real.pi * r)) ^ 2 - z.im ^ 2 + (2 * Real.pi * r) ^ 2 = 0 := by
        linarith [hre0]
      have him_id : 2 * (z.re + P.Delta / (Real.pi * r)) * z.im = 0 := by linarith [him0]
      have hdpos : 0 < P.Delta / (Real.pi * r) := div_pos hD (mul_pos hpi hr)
      have hbpos : 0 < 2 * Real.pi * r := by positivity
      by_cases h0 : z.re + P.Delta / (Real.pi * r) = 0
      · exact ⟨by linarith, by linarith⟩
      · exfalso
        have hzim : z.im = 0 := (mul_eq_zero.mp him_id).resolve_left (by intro h; exact h0 (by linarith))
        rw [hzim] at hre_id
        nlinarith [sq_nonneg (z.re + P.Delta / (Real.pi * r)), sq_pos_of_pos hbpos]
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, jacSymPar, dSynActDr, dSynActDv, revExcessSym]
      have hden : (P.Vth - v) ^ 2 + Real.pi ^ 2 * r ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
  · intro re ve ri vi hEq
    have hre : 0 < re := hEq.1
    have hri : 0 < ri := hEq.2.1
    have hre_ne : re ≠ 0 := ne_of_gt hre
    have hri_ne : ri ≠ 0 := ne_of_gt hri
    have h2ve : 2 * ve - (P.Je * synActExact P.Vth re ve + P.Ji * synActExact P.Vth ri vi) =
        -(P.Delta / (Real.pi * re)) := by
      have h1 := hEq.2.2.1; unfold rhsReExact at h1; field_simp [hpi_ne, hre_ne] at h1 ⊢; linarith
    have h2vi : 2 * vi - (P.Je * synActExact P.Vth re ve + P.Ji * synActExact P.Vth ri vi) =
        -(P.Delta / (Real.pi * ri)) := by
      have h3 := hEq.2.2.2.2.1; unfold rhsRiExact at h3; field_simp [hpi_ne, hri_ne] at h3 ⊢; linarith
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, jac4Exact, h2ve, h2vi, dSynActDr, dSynActDv]
    have hde : (P.Vth - ve) ^ 2 + Real.pi ^ 2 * re ^ 2 ≠ 0 := by positivity
    have hdi : (P.Vth - vi) ^ 2 + Real.pi ^ 2 * ri ^ 2 ≠ 0 := by positivity
    field_simp [hde, hdi]
    ring

/-! ### Theorem 6: Exact 2D & 4D Weighted Dulac Divergence & Universal No-Hopf Threshold -/

/-- **Theorem 6 (Exact 2D & 4D Bendixson-Dulac Divergence & Universal Sharp No-Hopf Bound)**:
    1. **Exact 2D Bendixson-Dulac Identity**: On the symmetric manifold (`r > 0, v ∈ ℝ`), with
       Dulac weight `B_2(r) = r^(-2)`:
       `∂/∂r (r^(-2) rhsSymR) + ∂/∂v (r^(-2) rhsSymV)
        = r^(-2) * (-2 Δ / (π r) + revExcessSym * r / ((V_th - v)^2 + π^2 r^2))`.
    2. **Exact Full 4D Weighted Divergence Identity**: For ARBITRARY `I_ext ∈ ℝ` and all
       `re, ri > 0, ve, vi ∈ ℝ`, with weight `B_4(re, ri) = (re * ri)^(-2)`:
       `∇ · (B_4 F_4) = B_4 * [(-2Δ/(π re) + J_e(E_e - V_th) re / D_e) +
                               (-2Δ/(π ri) + J_i(E_i - V_th) ri / D_i)]`.
    3. **Universal Sharp No-Hopf & No-Limit-Cycle Threshold**:
       Whenever `revExcessSym P < 2 π Δ` (or `revExcessSym P ≤ 2 π Δ ∧ v ≠ V_th`), BOTH
       `tr(J_∥) < 0` AND the 2D Dulac divergence are strictly negative everywhere on `(0, ∞) × ℝ`.
       At Ye (2021)'s defaults (`J_i = 8, E_e = 75, E_i = -75, V_th = 50, Δ = 1`), this gives
       `J_e < 40 + 2π/25 ≈ 40.251` (ruling out all symmetric Hopf bifurcations and symmetric
       limit cycles for every `J_e ≤ 40`).
    4. **Global 4D Volume Contraction**: Whenever `J_e (E_e - V_th) < 2 π Δ` and
       `J_i (E_i - V_th) ≤ 0`, the full 4D weighted divergence is strictly negative EVERYWHERE
       for ALL `I_ext ∈ ℝ`. -/
theorem solution_exact_dulac_divergence_and_universal_no_hopf_threshold
    (P : CondQIFParams) (hD : 0 < P.Delta) :
    (∀ r v : ℝ, 0 < r →
      ∃ d1 d2 : ℝ,
        HasDerivAt (fun x => x ^ (-2 : ℤ) * rhsSymR P x v) d1 r ∧
        HasDerivAt (fun y => r ^ (-2 : ℤ) * rhsSymV P r y) d2 v ∧
        d1 + d2 = (r ^ 2)⁻¹ * (-(2 * P.Delta / (Real.pi * r)) +
          revExcessSym P * r / ((P.Vth - v) ^ 2 + Real.pi ^ 2 * r ^ 2))) ∧
    (∀ re ve ri vi : ℝ, 0 < re → 0 < ri →
      ∃ d1 d2 d3 d4 : ℝ,
        HasDerivAt (fun x => (x * ri) ^ (-2 : ℤ) * rhsReExact P x ve ri vi) d1 re ∧
        HasDerivAt (fun y => (re * ri) ^ (-2 : ℤ) * rhsVeExact P re y ri vi) d2 ve ∧
        HasDerivAt (fun x => (re * x) ^ (-2 : ℤ) * rhsRiExact P re ve x vi) d3 ri ∧
        HasDerivAt (fun y => (re * ri) ^ (-2 : ℤ) * rhsViExact P re ve ri y) d4 vi ∧
        d1 + d2 + d3 + d4 = ((re * ri) ^ 2)⁻¹ *
          ((-(2 * P.Delta / (Real.pi * re)) +
              P.Je * (P.Ee - P.Vth) * re / ((P.Vth - ve) ^ 2 + Real.pi ^ 2 * re ^ 2)) +
           (-(2 * P.Delta / (Real.pi * ri)) +
              P.Ji * (P.Ei - P.Vth) * ri / ((P.Vth - vi) ^ 2 + Real.pi ^ 2 * ri ^ 2)))) ∧
    (∀ r v : ℝ, 0 < r →
      (revExcessSym P < 2 * Real.pi * P.Delta ∨ (revExcessSym P ≤ 2 * Real.pi * P.Delta ∧ v ≠ P.Vth)) →
      -(2 * P.Delta / (Real.pi * r)) +
        revExcessSym P * r / ((P.Vth - v) ^ 2 + Real.pi ^ 2 * r ^ 2) < 0) ∧
    (∀ Je : ℝ, revExcessSym (yeDefaultParams Je 0) < 2 * Real.pi * (yeDefaultParams Je 0).Delta ↔
      Je < 40 + 2 * Real.pi / 25) ∧
    (P.Je * (P.Ee - P.Vth) < 2 * Real.pi * P.Delta → P.Ji * (P.Ei - P.Vth) ≤ 0 →
      ∀ re ve ri vi : ℝ, 0 < re → 0 < ri →
        ((re * ri) ^ 2)⁻¹ *
          ((-(2 * P.Delta / (Real.pi * re)) +
              P.Je * (P.Ee - P.Vth) * re / ((P.Vth - ve) ^ 2 + Real.pi ^ 2 * re ^ 2)) +
           (-(2 * P.Delta / (Real.pi * ri)) +
              P.Ji * (P.Ei - P.Vth) * ri / ((P.Vth - vi) ^ 2 + Real.pi ^ 2 * ri ^ 2))) < 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have hbound_1d : ∀ M r v : ℝ, 0 < r →
      (M < 2 * Real.pi * P.Delta ∨ (M ≤ 2 * Real.pi * P.Delta ∧ v ≠ P.Vth)) →
      -(2 * P.Delta / (Real.pi * r)) + M * r / ((P.Vth - v) ^ 2 + Real.pi ^ 2 * r ^ 2) < 0 := by
    intro M r v hr hM
    have hD_pos : 0 < (P.Vth - v) ^ 2 + Real.pi ^ 2 * r ^ 2 := by positivity
    have hnum_eq : -(2 * P.Delta / (Real.pi * r)) + M * r / ((P.Vth - v) ^ 2 + Real.pi ^ 2 * r ^ 2) =
        (r ^ 2 * Real.pi * (M - 2 * Real.pi * P.Delta) - 2 * P.Delta * (P.Vth - v) ^ 2) /
          (Real.pi * r * ((P.Vth - v) ^ 2 + Real.pi ^ 2 * r ^ 2)) := by
      field_simp [hpi_ne, ne_of_gt hr, ne_of_gt hD_pos]; ring
    rw [hnum_eq]
    apply div_neg_of_neg_of_pos _ (by positivity)
    rcases hM with hlt | ⟨hle, hne⟩
    · have h1 : r ^ 2 * Real.pi * (M - 2 * Real.pi * P.Delta) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      have h2 : 0 ≤ 2 * P.Delta * (P.Vth - v) ^ 2 := by positivity
      linarith
    · have h1 : r ^ 2 * Real.pi * (M - 2 * Real.pi * P.Delta) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have hsq : 0 < (P.Vth - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
      have h2 : 0 < 2 * P.Delta * (P.Vth - v) ^ 2 := by positivity
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r v hr
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hSr := synActExact_hasDerivAt_r (Vth := P.Vth) (v := v) hr
    have hSv := synActExact_hasDerivAt_v (Vth := P.Vth) (v := v) hr
    have hinv2 : HasDerivAt (fun x : ℝ => x ^ (-2 : ℤ)) (-2 * r ^ (-3 : ℤ)) r := by
      refine (hasDerivAt_zpow (-2 : ℤ) r (Or.inl hr_ne)).congr_deriv ?_; norm_num
    have hd_r : HasDerivAt (fun x => x ^ (-2 : ℤ) * rhsSymR P x v)
        ((-2 * r ^ (-3 : ℤ)) * rhsSymR P r v +
          r ^ (-2 : ℤ) * (2 * v - (P.Je + P.Ji) * (dSynActDr P.Vth r v * r + synActExact P.Vth r v * 1))) r := by
      have hrhs : HasDerivAt (fun x => rhsSymR P x v)
          (2 * v - (P.Je + P.Ji) * (dSynActDr P.Vth r v * r + synActExact P.Vth r v * 1)) r := by
        unfold rhsSymR
        have h1 : HasDerivAt (fun x : ℝ => P.Delta / Real.pi + 2 * x * v) (2 * v) r := by
          refine ((hasDerivAt_const r (P.Delta / Real.pi)).add
            (((hasDerivAt_id r).const_mul 2).mul_const v)).congr_deriv ?_; ring
        have h2 : HasDerivAt (fun x : ℝ => (P.Je + P.Ji) * synActExact P.Vth x v * x)
            ((P.Je + P.Ji) * (dSynActDr P.Vth r v * r + synActExact P.Vth r v * 1)) r := by
          have hb := (hSr.mul (hasDerivAt_id r)).const_mul (P.Je + P.Ji)
          have hfun : (fun x : ℝ => (P.Je + P.Ji) * synActExact P.Vth x v * x) =
              (fun x : ℝ => (P.Je + P.Ji) * (synActExact P.Vth x v * x)) := by ext x; ring
          rw [hfun]; exact hb
        exact h1.sub h2
      exact hinv2.mul hrhs
    have hd_v : HasDerivAt (fun y => r ^ (-2 : ℤ) * rhsSymV P r y)
        (r ^ (-2 : ℤ) * (2 * v - (P.Je + P.Ji) * (1 * synActExact P.Vth r v + v * dSynActDv P.Vth r v) +
          (P.Je * P.Ee + P.Ji * P.Ei) * dSynActDv P.Vth r v)) v := by
      have hrhs : HasDerivAt (fun y => rhsSymV P r y)
          (2 * v - (P.Je + P.Ji) * (1 * synActExact P.Vth r v + v * dSynActDv P.Vth r v) +
            (P.Je * P.Ee + P.Ji * P.Ei) * dSynActDv P.Vth r v) v := by
        unfold rhsSymV
        have h1 : HasDerivAt (fun y : ℝ => P.etaBar + y ^ 2 - Real.pi ^ 2 * r ^ 2) (2 * v) v := by
          refine (((hasDerivAt_const v P.etaBar).add (hasDerivAt_pow 2 v)).sub
            (hasDerivAt_const v (Real.pi ^ 2 * r ^ 2))).congr_deriv ?_; ring
        have h2 : HasDerivAt (fun y : ℝ => (P.Je + P.Ji) * y * synActExact P.Vth r y)
            ((P.Je + P.Ji) * (1 * synActExact P.Vth r v + v * dSynActDv P.Vth r v)) v := by
          have hb := ((hasDerivAt_id v).mul hSv).const_mul (P.Je + P.Ji)
          have hfun : (fun y : ℝ => (P.Je + P.Ji) * y * synActExact P.Vth r y) =
              (fun y : ℝ => (P.Je + P.Ji) * (y * synActExact P.Vth r y)) := by ext y; ring
          rw [hfun]; exact hb
        have h3 := hSv.const_mul (P.Je * P.Ee + P.Ji * P.Ei)
        exact (h1.sub h2).add h3
      exact hrhs.const_mul (r ^ (-2 : ℤ))
    refine ⟨_, _, hd_r, hd_v, ?_⟩
    have hz2 : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    have hz3 : r ^ (-3 : ℤ) = (r ^ 3)⁻¹ := by
      rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
    rw [hz2, hz3]
    unfold rhsSymR dSynActDr dSynActDv revExcessSym
    have hden : (P.Vth - v) ^ 2 + Real.pi ^ 2 * r ^ 2 ≠ 0 := by positivity
    field_simp [hr_ne, hpi_ne, hden]
    ring
  · intro re ve ri vi hre hri
    have hre_ne : re ≠ 0 := ne_of_gt hre
    have hri_ne : ri ≠ 0 := ne_of_gt hri
    have hSre := synActExact_hasDerivAt_r (Vth := P.Vth) (v := ve) hre
    have hSve := synActExact_hasDerivAt_v (Vth := P.Vth) (v := ve) hre
    have hSri := synActExact_hasDerivAt_r (Vth := P.Vth) (v := vi) hri
    have hSvi := synActExact_hasDerivAt_v (Vth := P.Vth) (v := vi) hri
    have hz2e : HasDerivAt (fun x : ℝ => x ^ (-2 : ℤ)) (-2 * re ^ (-3 : ℤ)) re := by
      refine (hasDerivAt_zpow (-2 : ℤ) re (Or.inl hre_ne)).congr_deriv ?_; norm_num
    have hz2i : HasDerivAt (fun x : ℝ => x ^ (-2 : ℤ)) (-2 * ri ^ (-3 : ℤ)) ri := by
      refine (hasDerivAt_zpow (-2 : ℤ) ri (Or.inl hri_ne)).congr_deriv ?_; norm_num
    have hd1 : HasDerivAt (fun x => (x * ri) ^ (-2 : ℤ) * rhsReExact P x ve ri vi)
        (ri ^ (-2 : ℤ) * ((-2 * re ^ (-3 : ℤ)) * rhsReExact P re ve ri vi +
          re ^ (-2 : ℤ) * (2 * ve - (P.Je * dSynActDr P.Vth re ve * re +
            (P.Je * synActExact P.Vth re ve + P.Ji * synActExact P.Vth ri vi) * 1)))) re := by
      have hfun : (fun x : ℝ => (x * ri) ^ (-2 : ℤ) * rhsReExact P x ve ri vi) =
          (fun x : ℝ => ri ^ (-2 : ℤ) * (x ^ (-2 : ℤ) * rhsReExact P x ve ri vi)) := by
        ext x; rw [mul_zpow]; ring
      rw [hfun]
      have hrhs : HasDerivAt (fun x => rhsReExact P x ve ri vi)
          (2 * ve - (P.Je * dSynActDr P.Vth re ve * re +
            (P.Je * synActExact P.Vth re ve + P.Ji * synActExact P.Vth ri vi) * 1)) re := by
        unfold rhsReExact
        have h1 : HasDerivAt (fun x : ℝ => P.Delta / Real.pi + 2 * x * ve) (2 * ve) re := by
          refine ((hasDerivAt_const re (P.Delta / Real.pi)).add
            (((hasDerivAt_id re).const_mul 2).mul_const ve)).congr_deriv ?_; ring
        have hg : HasDerivAt (fun x : ℝ => P.Je * synActExact P.Vth x ve + P.Ji * synActExact P.Vth ri vi)
            (P.Je * dSynActDr P.Vth re ve) re := by
          refine ((hSre.const_mul P.Je).add (hasDerivAt_const re (P.Ji * synActExact P.Vth ri vi))).congr_deriv ?_
          ring
        exact h1.sub (hg.mul (hasDerivAt_id re))
      exact (hz2e.mul hrhs).const_mul (ri ^ (-2 : ℤ))
    have hd2 : HasDerivAt (fun y => (re * ri) ^ (-2 : ℤ) * rhsVeExact P re y ri vi)
        ((re * ri) ^ (-2 : ℤ) * (2 * ve - P.Je * (1 * synActExact P.Vth re ve + (ve - P.Ee) * dSynActDv P.Vth re ve) -
          P.Ji * synActExact P.Vth ri vi)) ve := by
      have hrhs : HasDerivAt (fun y => rhsVeExact P re y ri vi)
          (2 * ve - P.Je * (1 * synActExact P.Vth re ve + (ve - P.Ee) * dSynActDv P.Vth re ve) -
            P.Ji * synActExact P.Vth ri vi) ve := by
        unfold rhsVeExact
        have h1 : HasDerivAt (fun y : ℝ => P.etaBar + y ^ 2 - Real.pi ^ 2 * re ^ 2) (2 * ve) ve := by
          refine (((hasDerivAt_const ve P.etaBar).add (hasDerivAt_pow 2 ve)).sub
            (hasDerivAt_const ve (Real.pi ^ 2 * re ^ 2))).congr_deriv ?_; ring
        have h2 : HasDerivAt (fun y : ℝ => P.Je * (y - P.Ee) * synActExact P.Vth re y)
            (P.Je * (1 * synActExact P.Vth re ve + (ve - P.Ee) * dSynActDv P.Vth re ve)) ve := by
          have hsub : HasDerivAt (fun y : ℝ => y - P.Ee) 1 ve := by
            refine ((hasDerivAt_id ve).sub (hasDerivAt_const ve P.Ee)).congr_deriv ?_; ring
          have hb := (hsub.mul hSve).const_mul P.Je
          have hfun : (fun y : ℝ => P.Je * (y - P.Ee) * synActExact P.Vth re y) =
              (fun y : ℝ => P.Je * ((y - P.Ee) * synActExact P.Vth re y)) := by ext y; ring
          rw [hfun]; exact hb
        have h3 : HasDerivAt (fun y : ℝ => P.Ji * (y - P.Ei) * synActExact P.Vth ri vi)
            (P.Ji * synActExact P.Vth ri vi) ve := by
          refine ((((hasDerivAt_id ve).sub (hasDerivAt_const ve P.Ei)).const_mul P.Ji).mul_const
            (synActExact P.Vth ri vi)).congr_deriv ?_; ring
        refine (((h1.sub h2).sub h3).add (hasDerivAt_const ve P.Iext)).congr_deriv ?_; ring
      exact hrhs.const_mul ((re * ri) ^ (-2 : ℤ))
    have hd3 : HasDerivAt (fun x => (re * x) ^ (-2 : ℤ) * rhsRiExact P re ve x vi)
        (re ^ (-2 : ℤ) * ((-2 * ri ^ (-3 : ℤ)) * rhsRiExact P re ve ri vi +
          ri ^ (-2 : ℤ) * (2 * vi - (P.Ji * dSynActDr P.Vth ri vi * ri +
            (P.Je * synActExact P.Vth re ve + P.Ji * synActExact P.Vth ri vi) * 1)))) ri := by
      have hfun : (fun x : ℝ => (re * x) ^ (-2 : ℤ) * rhsRiExact P re ve x vi) =
          (fun x : ℝ => re ^ (-2 : ℤ) * (x ^ (-2 : ℤ) * rhsRiExact P re ve x vi)) := by
        ext x; rw [mul_zpow, mul_assoc]
      rw [hfun]
      have hrhs : HasDerivAt (fun x => rhsRiExact P re ve x vi)
          (2 * vi - (P.Ji * dSynActDr P.Vth ri vi * ri +
            (P.Je * synActExact P.Vth re ve + P.Ji * synActExact P.Vth ri vi) * 1)) ri := by
        unfold rhsRiExact
        have h1 : HasDerivAt (fun x : ℝ => P.Delta / Real.pi + 2 * x * vi) (2 * vi) ri := by
          refine ((hasDerivAt_const ri (P.Delta / Real.pi)).add
            (((hasDerivAt_id ri).const_mul 2).mul_const vi)).congr_deriv ?_; ring
        have hg : HasDerivAt (fun x : ℝ => P.Je * synActExact P.Vth re ve + P.Ji * synActExact P.Vth x vi)
            (P.Ji * dSynActDr P.Vth ri vi) ri := by
          refine ((hasDerivAt_const ri (P.Je * synActExact P.Vth re ve)).add (hSri.const_mul P.Ji)).congr_deriv ?_
          ring
        exact h1.sub (hg.mul (hasDerivAt_id ri))
      exact (hz2i.mul hrhs).const_mul (re ^ (-2 : ℤ))
    have hd4 : HasDerivAt (fun y => (re * ri) ^ (-2 : ℤ) * rhsViExact P re ve ri y)
        ((re * ri) ^ (-2 : ℤ) * (2 * vi - P.Je * synActExact P.Vth re ve -
          P.Ji * (1 * synActExact P.Vth ri vi + (vi - P.Ei) * dSynActDv P.Vth ri vi))) vi := by
      have hrhs : HasDerivAt (fun y => rhsViExact P re ve ri y)
          (2 * vi - P.Je * synActExact P.Vth re ve -
            P.Ji * (1 * synActExact P.Vth ri vi + (vi - P.Ei) * dSynActDv P.Vth ri vi)) vi := by
        unfold rhsViExact
        have h1 : HasDerivAt (fun y : ℝ => P.etaBar + y ^ 2 - Real.pi ^ 2 * ri ^ 2) (2 * vi) vi := by
          refine (((hasDerivAt_const vi P.etaBar).add (hasDerivAt_pow 2 vi)).sub
            (hasDerivAt_const vi (Real.pi ^ 2 * ri ^ 2))).congr_deriv ?_; ring
        have h2 : HasDerivAt (fun y : ℝ => P.Je * (y - P.Ee) * synActExact P.Vth re ve)
            (P.Je * synActExact P.Vth re ve) vi := by
          refine ((((hasDerivAt_id vi).sub (hasDerivAt_const vi P.Ee)).const_mul P.Je).mul_const
            (synActExact P.Vth re ve)).congr_deriv ?_; ring
        have h3 : HasDerivAt (fun y : ℝ => P.Ji * (y - P.Ei) * synActExact P.Vth ri y)
            (P.Ji * (1 * synActExact P.Vth ri vi + (vi - P.Ei) * dSynActDv P.Vth ri vi)) vi := by
          have hsub : HasDerivAt (fun y : ℝ => y - P.Ei) 1 vi := by
            refine ((hasDerivAt_id vi).sub (hasDerivAt_const vi P.Ei)).congr_deriv ?_; ring
          have hb := (hsub.mul hSvi).const_mul P.Ji
          have hfun : (fun y : ℝ => P.Ji * (y - P.Ei) * synActExact P.Vth ri y) =
              (fun y : ℝ => P.Ji * ((y - P.Ei) * synActExact P.Vth ri y)) := by ext y; ring
          rw [hfun]; exact hb
        exact (h1.sub h2).sub h3
      exact hrhs.const_mul ((re * ri) ^ (-2 : ℤ))
    refine ⟨_, _, _, _, hd1, hd2, hd3, hd4, ?_⟩
    have hze2 : re ^ (-2 : ℤ) = (re ^ 2)⁻¹ := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    have hzi2 : ri ^ (-2 : ℤ) = (ri ^ 2)⁻¹ := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    have hze3 : re ^ (-3 : ℤ) = (re ^ 3)⁻¹ := by
      rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
    have hzi3 : ri ^ (-3 : ℤ) = (ri ^ 3)⁻¹ := by
      rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
    have hzei2 : (re * ri) ^ (-2 : ℤ) = ((re * ri) ^ 2)⁻¹ := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    rw [hze2, hzi2, hze3, hzi3, hzei2, mul_pow]
    unfold rhsReExact rhsRiExact dSynActDr dSynActDv
    have hde : (P.Vth - ve) ^ 2 + Real.pi ^ 2 * re ^ 2 ≠ 0 := by positivity
    have hdi : (P.Vth - vi) ^ 2 + Real.pi ^ 2 * ri ^ 2 ≠ 0 := by positivity
    field_simp [hre_ne, hri_ne, hpi_ne, hde, hdi]
    ring
  · intro r v hr hM
    exact hbound_1d (revExcessSym P) r v hr hM
  · intro Je
    unfold revExcessSym yeDefaultParams
    constructor <;> intro h <;> linarith
  · intro hJe hJi re ve ri vi hre hri
    have he := hbound_1d (P.Je * (P.Ee - P.Vth)) re ve hre (Or.inl hJe)
    have hi := hbound_1d (P.Ji * (P.Ei - P.Vth)) ri vi hri (Or.inl (by linarith [mul_pos Real.pi_pos hD]))
    have hw : 0 < ((re * ri) ^ 2)⁻¹ := by positivity
    exact mul_neg_of_pos_of_neg hw (by linarith)

/-! ### Theorem 7: Exact Sharpness of `2 π Δ` & Ye (2021) Default Hopf-Instability Witness -/

/-- **Theorem 7 (Exact Sharpness of `2 π Δ` & Hopf-Unstable Equilibrium at `J_e = 50, I_ext = 0`)**:
    1. **Exact Boundary Sharpness**: `sharpHopfWitnessParams` satisfies `ParamsPos`, attains
       `revExcessSym = 2 π Δ` exactly, has exact symmetric equilibrium `(r*, v*) = (1/π, 1/2)`
       (`S* = 1/2`), exact zero symmetric trace `tr(J_∥) = 0`, and strictly positive determinant
       `det(J_∥) = 3 - 8/π > 0` (exact purely imaginary Hopf eigenvalues `± i sqrt(3 - 8/π)`).
    2. **Ye (2021) Default Slice (`I_ext = 0`)**: Every symmetric equilibrium at `J_e = 40` has
       `tr(J_∥) < 0` unconditionally, whereas at `J_e = 50` there exists a strictly positive
       symmetric equilibrium with `tr(J_∥) > 0` (Hopf-unstable). -/
theorem solution_sharpness_and_exact_hopf_witness :
    (revExcessSym sharpHopfWitnessParams = 2 * Real.pi * sharpHopfWitnessParams.Delta ∧
     IsExact4DEq sharpHopfWitnessParams (1 / Real.pi) (1 / 2) (1 / Real.pi) (1 / 2) ∧
     Matrix.trace (jacSymPar sharpHopfWitnessParams (1 / Real.pi) (1 / 2)) = 0 ∧
     Matrix.det (jacSymPar sharpHopfWitnessParams (1 / Real.pi) (1 / 2)) = 3 - 8 / Real.pi ∧
     0 < Matrix.det (jacSymPar sharpHopfWitnessParams (1 / Real.pi) (1 / 2))) ∧
    (∀ r v : ℝ, IsExact4DEq (yeDefaultParams 40 0) r v r v →
      Matrix.trace (jacSymPar (yeDefaultParams 40 0) r v) < 0) ∧
    (∃ r v : ℝ, IsExact4DEq (yeDefaultParams 50 0) r v r v ∧
      0 < Matrix.trace (jacSymPar (yeDefaultParams 50 0) r v)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have hS_half : synActExact (1 / 2) (1 / Real.pi) (1 / 2) = 1 / 2 := by
    unfold synActExact
    simp [Real.arctan_zero]
    field_simp [hpi_ne]
  have hdet_sharp : Matrix.det (jacSymPar sharpHopfWitnessParams (1 / Real.pi) (1 / 2)) =
      3 - 8 / Real.pi := by
    rw [Matrix.det_fin_two]
    simp [jacSymPar, sharpHopfWitnessParams, dSynActDr, dSynActDv]
    field_simp [hpi_ne]; ring
  refine ⟨⟨?_, ?_, ?_, hdet_sharp, ?_⟩, ?_, ?_⟩
  · unfold revExcessSym sharpHopfWitnessParams; ring
  · refine ⟨div_pos zero_lt_one hpi, div_pos zero_lt_one hpi, ?_, ?_, ?_, ?_⟩
    · unfold rhsReExact sharpHopfWitnessParams; dsimp only; rw [hS_half]; field_simp [hpi_ne]; ring
    · unfold rhsVeExact sharpHopfWitnessParams; dsimp only; rw [hS_half]; field_simp [hpi_ne]; ring
    · unfold rhsRiExact sharpHopfWitnessParams; dsimp only; rw [hS_half]; field_simp [hpi_ne]; ring
    · unfold rhsViExact sharpHopfWitnessParams; dsimp only; rw [hS_half]; field_simp [hpi_ne]; ring
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, jacSymPar, sharpHopfWitnessParams,
      dSynActDr, dSynActDv]
    field_simp [hpi_ne]; ring
  · rw [hdet_sharp]
    have hlt : 8 / Real.pi < 3 := by rw [div_lt_iff₀ hpi]; linarith
    linarith
  · intro r v hEq
    have hD : 0 < (yeDefaultParams 40 0).Delta := by unfold yeDefaultParams; norm_num
    have htr := ((solution_symmetric_jacobian_block_factorization_and_transverse_stability
      (yeDefaultParams 40 0) hD).2.2.1 r v hEq).2.2.2.2.2
    rw [htr]
    apply (solution_exact_dulac_divergence_and_universal_no_hopf_threshold
      (yeDefaultParams 40 0) hD).2.2.1 r v hEq.1
    left
    unfold revExcessSym yeDefaultParams
    linarith
  · set P50 := yeDefaultParams 50 0
    have hD50 : 0 < P50.Delta := by unfold P50 yeDefaultParams; norm_num
    have hD50_eq : P50.Delta = 1 := rfl
    have hI50 : P50.Iext = 0 := rfl
    set f : ℝ → ℝ := fun S => S - symFixedPointMap P50 S
    have hf_cont : ContinuousOn f (Set.Icc (1 / 10) (3 / 20)) :=
      (continuous_id.sub (symFixedPointMap_continuous P50 hD50)).continuousOn
    have hf_lo : f (1 / 10) < 0 := by
      unfold f symFixedPointMap P50 yeDefaultParams
      dsimp only
      set g1 := (50 + 8 : ℝ) * (1 / 10)
      set c1 := -5 + (50 * 75 + 8 * (-75) : ℝ) * (1 / 10)
      set I1 := IeffDrive g1 c1
      set r1 := rOfDrive 1 I1
      set v1 := vOfDrive 1 g1 I1
      have hI1 : (300 : ℝ) < I1 := by unfold I1 IeffDrive g1 c1; norm_num
      have hpr1_sq : (Real.pi * r1) ^ 2 = (I1 + Real.sqrt (I1 ^ 2 + 1 ^ 2)) / 2 :=
        pi_mul_rOfDrive_sq (by norm_num)
      have hr1_pos : 0 < r1 := rOfDrive_pos (by norm_num)
      have hpr1_pos : 0 < Real.pi * r1 := mul_pos hpi hr1_pos
      have hpr1_gt : (17 : ℝ) < Real.pi * r1 := by
        have hsq : I1 < Real.sqrt (I1 ^ 2 + 1 ^ 2) :=
          lt_sqrt_sq_add_one (by linarith only [hI1])
        have hsq_gt : (289 : ℝ) < (Real.pi * r1) ^ 2 := by
          rw [hpr1_sq]; simp only [one_pow] at hsq ⊢; linarith only [hI1, hsq]
        nlinarith only [hsq_gt, hpr1_pos]
      have hv1_gt : (2 : ℝ) < v1 := by
        unfold v1 vOfDrive g1
        have hdiv : 1 / (2 * Real.pi * r1) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpr1_gt]
        linarith only [hdiv]
      have hv1_lt : v1 < (3 : ℝ) := by
        unfold v1 vOfDrive g1
        have hpos : 0 < 1 / (2 * Real.pi * r1) := by positivity
        linarith only [hpos]
      have hu_pos : 0 < (50 - v1) / (Real.pi * r1) := div_pos (by linarith only [hv1_lt]) hpr1_pos
      have ht_gt : (17 / 48 : ℝ) < ((50 - v1) / (Real.pi * r1))⁻¹ := by
        rw [inv_div, lt_div_iff₀ (by linarith only [hv1_lt] : (0 : ℝ) < 50 - v1)]
        nlinarith only [hpr1_gt, hv1_gt]
      have hS_eq : synActExact 50 r1 v1 = (1 / Real.pi) * Real.arctan (((50 - v1) / (Real.pi * r1))⁻¹) := by
        unfold synActExact; rw [arctan_inv_eq_pi_div_two_sub hu_pos]
      rw [hS_eq]
      have hatan_gt : (17 / 48 : ℝ) - (17 / 48) ^ 3 / 3 < Real.arctan (((50 - v1) / (Real.pi * r1))⁻¹) :=
        lt_trans (sub_cube_div_three_lt_arctan_of_pos (t := 17 / 48) (by norm_num))
          (Real.arctan_strictMono ht_gt)
      have hS_gt : (1 / 10 : ℝ) < (1 / Real.pi) * Real.arctan (((50 - v1) / (Real.pi * r1))⁻¹) := by
        rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hpi]
        linarith only [hatan_gt, hpi_lt]
      linarith only [hS_gt]
    have hf_hi : 0 < f (3 / 20) := by
      unfold f symFixedPointMap P50 yeDefaultParams
      dsimp only
      set g2 := (50 + 8 : ℝ) * (3 / 20)
      set c2 := -5 + (50 * 75 + 8 * (-75) : ℝ) * (3 / 20)
      set I2 := IeffDrive g2 c2
      set r2 := rOfDrive 1 I2
      set v2 := vOfDrive 1 g2 I2
      have hI2_lt : I2 < 449 := by unfold I2 IeffDrive g2 c2; norm_num
      have hI2_gt : (5 : ℝ) < I2 := by unfold I2 IeffDrive g2 c2; norm_num
      have hpr2_sq : (Real.pi * r2) ^ 2 = (I2 + Real.sqrt (I2 ^ 2 + 1 ^ 2)) / 2 :=
        pi_mul_rOfDrive_sq (by norm_num)
      have hr2_pos : 0 < r2 := rOfDrive_pos (by norm_num)
      have hpr2_pos : 0 < Real.pi * r2 := mul_pos hpi hr2_pos
      have hpr2_lt : Real.pi * r2 < 212 / 10 := by
        have hsq : Real.sqrt (I2 ^ 2 + 1 ^ 2) < I2 + 1 / 10 := by
          calc Real.sqrt (I2 ^ 2 + 1 ^ 2) < Real.sqrt ((I2 + 1 / 10) ^ 2) :=
                Real.sqrt_lt_sqrt (by positivity) (by nlinarith only [hI2_gt])
            _ = I2 + 1 / 10 := Real.sqrt_sq (by linarith only [hI2_gt])
        have hsq_lt : (Real.pi * r2) ^ 2 < (212 / 10 : ℝ) ^ 2 := by
          rw [hpr2_sq]; linarith only [hI2_lt, hsq]
        nlinarith only [hsq_lt, hpr2_pos]
      have hv2_lt : v2 < 44 / 10 := by
        unfold v2 vOfDrive g2
        have hpos : 0 < 1 / (2 * Real.pi * r2) := by positivity
        linarith only [hpos]
      have hu_pos : 0 < (50 - v2) / (Real.pi * r2) := div_pos (by linarith only [hv2_lt]) hpr2_pos
      have ht_lt : ((50 - v2) / (Real.pi * r2))⁻¹ < 53 / 114 := by
        rw [inv_div, div_lt_div_iff₀ (by linarith only [hv2_lt] : (0 : ℝ) < 50 - v2) (by norm_num)]
        nlinarith only [hpr2_lt, hv2_lt]
      have hS_eq : synActExact 50 r2 v2 = (1 / Real.pi) * Real.arctan (((50 - v2) / (Real.pi * r2))⁻¹) := by
        unfold synActExact; rw [arctan_inv_eq_pi_div_two_sub hu_pos]
      rw [hS_eq]
      have hatan_lt : Real.arctan (((50 - v2) / (Real.pi * r2))⁻¹) < 53 / 114 :=
        lt_trans (arctan_lt_self_of_pos (inv_pos.mpr hu_pos)) ht_lt
      have hS_lt : (1 / Real.pi) * Real.arctan (((50 - v2) / (Real.pi * r2))⁻¹) < 3 / 20 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hpi]
        have h1 : (53 / 114 : ℝ) < (3 / 20 : ℝ) * (314 / 100) := by norm_num
        nlinarith only [hatan_lt, hpi_gt, h1]
      linarith only [hS_lt]
    rcases intermediate_value_Icc (by norm_num : (1 / 10 : ℝ) ≤ 3 / 20) hf_cont
        ⟨le_of_lt hf_lo, le_of_lt hf_hi⟩ with ⟨S, ⟨hS_lo, hS_hi⟩, hSf⟩
    have hfix : symFixedPointMap P50 S = S := by unfold f at hSf; linarith
    have heq := (symFixedPoint_gives_eq hD50 hI50 hfix).1
    set g := (P50.Je + P50.Ji) * S
    set c := P50.etaBar + (P50.Je * P50.Ee + P50.Ji * P50.Ei) * S
    set Ieff := IeffDrive g c
    set r := rOfDrive P50.Delta Ieff
    set v := vOfDrive P50.Delta g Ieff
    refine ⟨r, v, heq, ?_⟩
    have htr := ((solution_symmetric_jacobian_block_factorization_and_transverse_stability
      P50 hD50).2.2.1 r v heq).2.2.2.2.2
    rw [htr]
    have hI_lo : (280 : ℝ) < Ieff := by
      unfold Ieff IeffDrive g c P50 yeDefaultParams
      nlinarith only [hS_lo, hS_hi]
    have hI_hi : Ieff < 460 := by
      unfold Ieff IeffDrive g c P50 yeDefaultParams
      nlinarith only [hS_lo, hS_hi]
    have hpr_sq : (Real.pi * r) ^ 2 = (Ieff + Real.sqrt (Ieff ^ 2 + 1 ^ 2)) / 2 := by
      have h := pi_mul_rOfDrive_sq (Ieff := Ieff) hD50
      rw [hD50_eq] at h
      exact h
    have hr_pos : 0 < r := rOfDrive_pos hD50
    have hpr_pos : 0 < Real.pi * r := mul_pos hpi hr_pos
    have hpr_gt : (16 : ℝ) < Real.pi * r := by
      have hsq : Ieff < Real.sqrt (Ieff ^ 2 + 1 ^ 2) :=
        lt_sqrt_sq_add_one (by linarith only [hI_lo])
      have hsq_gt : (256 : ℝ) < (Real.pi * r) ^ 2 := by
        rw [hpr_sq]; simp only [one_pow] at hsq ⊢; linarith only [hI_lo, hsq]
      nlinarith only [hsq_gt, hpr_pos]
    have hpr_lt : Real.pi * r < 22 := by
      have hsq : Real.sqrt (Ieff ^ 2 + 1 ^ 2) < Ieff + 1 :=
        sqrt_sq_add_one_lt_add_one (by linarith only [hI_lo])
      have hsq_lt : (Real.pi * r) ^ 2 < 484 := by
        rw [hpr_sq]; simp only [one_pow] at hsq ⊢; linarith only [hI_hi, hsq]
      nlinarith only [hsq_lt, hpr_pos]
    have hv_eq_form : v = ((50 + 8 : ℝ) * S) / 2 - 1 / (2 * Real.pi * r) := by
      unfold v vOfDrive g P50 yeDefaultParams; rfl
    have hv_gt : (0 : ℝ) < v := by
      rw [hv_eq_form]
      have hdiv : 1 / (2 * Real.pi * r) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpr_gt]
      have hg_lo : 5 < (50 + 8 : ℝ) * S := by linarith only [hS_lo]
      linarith only [hdiv, hg_lo]
    have hv_lt : v < (5 : ℝ) := by
      rw [hv_eq_form]
      have hpos : 0 < 1 / (2 * Real.pi * r) := by positivity
      have hg_hi : (50 + 8 : ℝ) * S < 10 := by linarith only [hS_hi]
      linarith only [hpos, hg_hi]
    have hrev : revExcessSym P50 = 250 := by unfold revExcessSym P50 yeDefaultParams; norm_num
    rw [hrev, hD50_eq]
    have hD_lt : (P50.Vth - v) ^ 2 + Real.pi ^ 2 * r ^ 2 < 3000 := by
      have hV : P50.Vth = 50 := rfl
      rw [hV]
      have h1 : (50 - v) ^ 2 < 50 ^ 2 := by nlinarith only [hv_gt, hv_lt]
      have h2 : Real.pi ^ 2 * r ^ 2 = (Real.pi * r) ^ 2 := by ring
      nlinarith only [h1, h2, hpr_pos, hpr_lt]
    have hD_pos : 0 < (P50.Vth - v) ^ 2 + Real.pi ^ 2 * r ^ 2 := by positivity
    have hterm1 : 2 * 1 / (Real.pi * r) < 1 / 8 := by
      rw [div_lt_iff₀ hpr_pos]; linarith only [hpr_gt]
    have hterm2 : 1 / 4 < 250 * r / ((P50.Vth - v) ^ 2 + Real.pi ^ 2 * r ^ 2) := by
      rw [lt_div_iff₀ hD_pos]
      have hr_gt : (5 : ℝ) < r := by nlinarith only [hpr_gt, hpi_lt, hpi]
      nlinarith only [hr_gt, hD_lt]
    linarith only [hterm1, hterm2]

/-! ### Theorem 8: Rigorous 3-Equilibrium Bistability Witness at Ye (2021) Defaults (`J_e = 25, I_ext = 0`) -/

/-- **Theorem 8 (Rigorous Bistability / 3-Equilibrium Multiplicity at Ye (2021) Defaults)**:
    At Ye (2021)'s default parameters (`J_i = 8, E_e = 75, E_i = -75, η̄ = -5, Δ = 1, V_th = 50`)
    with `J_e = 25, I_ext = 0`, the exact conductance-based QIF mean-field system admits at least
    THREE distinct strictly positive symmetric equilibria `(r_1, v_1), (r_2, v_2), (r_3, v_3)`
    separated by `0 < S_1 < 1/500 < S_2 < 1/50 < S_3 < 1`, proving genuine fold-induced
    bistability directly in Lean 4 without numerical approximation axioms. -/
theorem solution_ye_default_bistability_witness :
    let P25 := yeDefaultParams 25 0
    ∃ r1 v1 r2 v2 r3 v3 : ℝ,
      IsExact4DEq P25 r1 v1 r1 v1 ∧
      IsExact4DEq P25 r2 v2 r2 v2 ∧
      IsExact4DEq P25 r3 v3 r3 v3 ∧
      synActExact P25.Vth r1 v1 < 1 / 500 ∧
      1 / 500 < synActExact P25.Vth r2 v2 ∧
      synActExact P25.Vth r2 v2 < 1 / 50 ∧
      1 / 50 < synActExact P25.Vth r3 v3 := by
  dsimp only
  set P25 := yeDefaultParams 25 0
  have hD25 : 0 < P25.Delta := by unfold P25 yeDefaultParams; norm_num
  have hI25 : P25.Iext = 0 := rfl
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  set f : ℝ → ℝ := fun S => S - symFixedPointMap P25 S
  have hf_cont : Continuous f := continuous_id.sub (symFixedPointMap_continuous P25 hD25)
  have hf0 : f 0 < 0 := by
    unfold f symFixedPointMap; linarith [synActExact_bounds (Vth := P25.Vth)
      (r := rOfDrive P25.Delta (IeffDrive ((P25.Je + P25.Ji) * 0) (P25.etaBar + (P25.Je * P25.Ee + P25.Ji * P25.Ei) * 0)))
      (v := vOfDrive P25.Delta ((P25.Je + P25.Ji) * 0) (IeffDrive ((P25.Je + P25.Ji) * 0) (P25.etaBar + (P25.Je * P25.Ee + P25.Ji * P25.Ei) * 0)))]
  have hf1 : 0 < f 1 := by
    unfold f symFixedPointMap; linarith [synActExact_bounds (Vth := P25.Vth)
      (r := rOfDrive P25.Delta (IeffDrive ((P25.Je + P25.Ji) * 1) (P25.etaBar + (P25.Je * P25.Ee + P25.Ji * P25.Ei) * 1)))
      (v := vOfDrive P25.Delta ((P25.Je + P25.Ji) * 1) (IeffDrive ((P25.Je + P25.Ji) * 1) (P25.etaBar + (P25.Je * P25.Ee + P25.Ji * P25.Ei) * 1)))]
  have hf_a : 0 < f (1 / 500) := by
    unfold f symFixedPointMap P25 yeDefaultParams
    dsimp only
    set g1 := (25 + 8 : ℝ) * (1 / 500)
    set c1 := -5 + (25 * 75 + 8 * (-75) : ℝ) * (1 / 500)
    set I1 := IeffDrive g1 c1
    set r1 := rOfDrive 1 I1
    set v1 := vOfDrive 1 g1 I1
    have hI1_lt : I1 < -245 / 100 := by unfold I1 IeffDrive g1 c1; norm_num
    have hpr1_sq : (Real.pi * r1) ^ 2 = (I1 + Real.sqrt (I1 ^ 2 + 1 ^ 2)) / 2 :=
      pi_mul_rOfDrive_sq (by norm_num)
    have hr1_pos : 0 < r1 := rOfDrive_pos (by norm_num)
    have hpr1_pos : 0 < Real.pi * r1 := mul_pos hpi hr1_pos
    have hpr1_lt : Real.pi * r1 < 316 / 1000 := by
      have hsq2 : Real.sqrt (I1 ^ 2 + 1 ^ 2) < -I1 + 199 / 1000 := by
        calc Real.sqrt (I1 ^ 2 + 1 ^ 2) < Real.sqrt ((-I1 + 199 / 1000) ^ 2) :=
              Real.sqrt_lt_sqrt (by positivity) (by nlinarith only [hI1_lt])
          _ = -I1 + 199 / 1000 := Real.sqrt_sq (by linarith only [hI1_lt])
      have hsq_lt : (Real.pi * r1) ^ 2 < (316 / 1000 : ℝ) ^ 2 := by linarith only [hpr1_sq, hsq2]
      nlinarith only [hsq_lt, hpr1_pos]
    have hv1_lt : v1 < -3 / 2 := by
      unfold v1 vOfDrive g1
      have hdiv : 1 / (2 * (316 / 1000)) < 1 / (2 * Real.pi * r1) :=
        div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith only [hpr1_lt])
      linarith only [hdiv]
    have hu_pos : 0 < (50 - v1) / (Real.pi * r1) := div_pos (by linarith only [hv1_lt]) hpr1_pos
    have ht_lt : ((50 - v1) / (Real.pi * r1))⁻¹ < 316 / 51500 := by
      rw [inv_div, div_lt_div_iff₀ (by linarith only [hv1_lt] : (0 : ℝ) < 50 - v1) (by norm_num)]
      nlinarith only [hpr1_lt, hv1_lt]
    have hS_eq : synActExact 50 r1 v1 = (1 / Real.pi) * Real.arctan (((50 - v1) / (Real.pi * r1))⁻¹) := by
      unfold synActExact; rw [arctan_inv_eq_pi_div_two_sub hu_pos]
    rw [hS_eq]
    have hatan_lt : Real.arctan (((50 - v1) / (Real.pi * r1))⁻¹) < 316 / 51500 :=
      lt_trans (arctan_lt_self_of_pos (inv_pos.mpr hu_pos)) ht_lt
    have hS_lt : (1 / Real.pi) * Real.arctan (((50 - v1) / (Real.pi * r1))⁻¹) < 1 / 500 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hpi]
      nlinarith only [hatan_lt, hpi_gt]
    linarith only [hS_lt]
  have hf_b : f (1 / 50) < 0 := by
    unfold f symFixedPointMap P25 yeDefaultParams
    dsimp only
    set g2 := (25 + 8 : ℝ) * (1 / 50)
    set c2 := -5 + (25 * 75 + 8 * (-75) : ℝ) * (1 / 50)
    set I2 := IeffDrive g2 c2
    set r2 := rOfDrive 1 I2
    set v2 := vOfDrive 1 g2 I2
    have hI2_gt : (20 : ℝ) < I2 := by unfold I2 IeffDrive g2 c2; norm_num
    have hpr2_sq : (Real.pi * r2) ^ 2 = (I2 + Real.sqrt (I2 ^ 2 + 1 ^ 2)) / 2 :=
      pi_mul_rOfDrive_sq (by norm_num)
    have hr2_pos : 0 < r2 := rOfDrive_pos (by norm_num)
    have hpr2_pos : 0 < Real.pi * r2 := mul_pos hpi hr2_pos
    have hpr2_gt : (44 / 10 : ℝ) < Real.pi * r2 := by
      have hsq : I2 < Real.sqrt (I2 ^ 2 + 1 ^ 2) :=
        lt_sqrt_sq_add_one (by linarith only [hI2_gt])
      have hsq_gt : (1936 / 100 : ℝ) < (Real.pi * r2) ^ 2 := by
        rw [hpr2_sq]; simp only [one_pow] at hsq ⊢; linarith only [hI2_gt, hsq]
      nlinarith only [hsq_gt, hpr2_pos]
    have hv2_gt : (0 : ℝ) < v2 := by
      unfold v2 vOfDrive g2
      have hdiv : 1 / (2 * Real.pi * r2) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpr2_gt]
      linarith only [hdiv]
    have hv2_lt : v2 < 1 := by
      unfold v2 vOfDrive g2
      have hpos : 0 < 1 / (2 * Real.pi * r2) := by positivity
      linarith only [hpos]
    have hu_pos : 0 < (50 - v2) / (Real.pi * r2) := div_pos (by linarith only [hv2_lt]) hpr2_pos
    have ht_gt : (44 / 500 : ℝ) < ((50 - v2) / (Real.pi * r2))⁻¹ := by
      rw [inv_div, lt_div_iff₀ (by linarith only [hv2_lt] : (0 : ℝ) < 50 - v2)]
      nlinarith only [hpr2_gt, hv2_gt]
    have hS_eq : synActExact 50 r2 v2 = (1 / Real.pi) * Real.arctan (((50 - v2) / (Real.pi * r2))⁻¹) := by
      unfold synActExact; rw [arctan_inv_eq_pi_div_two_sub hu_pos]
    rw [hS_eq]
    have hatan_gt : (44 / 500 : ℝ) - (44 / 500) ^ 3 / 3 < Real.arctan (((50 - v2) / (Real.pi * r2))⁻¹) :=
      lt_trans (sub_cube_div_three_lt_arctan_of_pos (t := 44 / 500) (by norm_num))
        (Real.arctan_strictMono ht_gt)
    have hS_gt : (1 / 50 : ℝ) < (1 / Real.pi) * Real.arctan (((50 - v2) / (Real.pi * r2))⁻¹) := by
      rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hpi]
      nlinarith only [hatan_gt, hpi_lt]
    linarith only [hS_gt]
  rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 500) hf_cont.continuousOn
      ⟨le_of_lt hf0, le_of_lt hf_a⟩ with ⟨S1, ⟨_, hS1_a⟩, hSf1⟩
  rcases intermediate_value_Icc' (by norm_num : (1 / 500 : ℝ) ≤ 1 / 50) hf_cont.continuousOn
      ⟨le_of_lt hf_b, le_of_lt hf_a⟩ with ⟨S2, ⟨hS2_a, hS2_b⟩, hSf2⟩
  rcases intermediate_value_Icc (by norm_num : (1 / 50 : ℝ) ≤ 1) hf_cont.continuousOn
      ⟨le_of_lt hf_b, le_of_lt hf1⟩ with ⟨S3, ⟨hS3_b, _⟩, hSf3⟩
  have hS1_lt : S1 < 1 / 500 := lt_of_le_of_ne hS1_a (fun h => by subst h; linarith)
  have hS2_gt : 1 / 500 < S2 := lt_of_le_of_ne hS2_a (fun h => by subst h; linarith)
  have hS2_lt : S2 < 1 / 50 := lt_of_le_of_ne hS2_b (fun h => by subst h; linarith)
  have hS3_gt : 1 / 50 < S3 := lt_of_le_of_ne hS3_b (fun h => by subst h; linarith)
  rcases symFixedPoint_gives_eq (S := S1) hD25 hI25 (by unfold f at hSf1; linarith) with ⟨heq1, hS1_eq⟩
  rcases symFixedPoint_gives_eq (S := S2) hD25 hI25 (by unfold f at hSf2; linarith) with ⟨heq2, hS2_eq⟩
  rcases symFixedPoint_gives_eq (S := S3) hD25 hI25 (by unfold f at hSf3; linarith) with ⟨heq3, hS3_eq⟩
  refine ⟨_, _, _, _, _, _, heq1, heq2, heq3, ?_, ?_, ?_, ?_⟩
  · rw [hS1_eq]; exact hS1_lt
  · rw [hS2_eq]; exact hS2_gt
  · rw [hS2_eq]; exact hS2_lt
  · rw [hS3_eq]; exact hS3_gt

end

end BioProblems.LargeScaleConductanceQIFNetwork
