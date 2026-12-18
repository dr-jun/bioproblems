import BioProblems.Statements.AdExElectricalStimMeanField
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for Biophysically Grounded Mean-Field Models of Neural Populations
# Under Electrical Stimulation

Complete machine-verified Lean 4.33.1 + Mathlib proofs for
Caglar Cakan & Klaus Obermayer (2020),
*Biophysically grounded mean-field models of neural populations under electrical stimulation*,
PLoS Computational Biology 16(4): e1007822 (PMC7200022, PMID:32324734,
DOI:10.1371/journal.pcbi.1007822).
-/

namespace BioProblems.AdExElectricalStimMeanField

noncomputable section

open Finset

/-! ### Private helper lemmas -/

private lemma hasDerivAt_adexIonCurrent {dT : ℝ} (hdT : dT ≠ 0) (gL EL VT IA V : ℝ) :
    HasDerivAt (adexIonCurrent gL EL dT VT IA) (adexIonDeriv gL dT VT V) V := by
  unfold adexIonCurrent adexIonDeriv
  have ha : HasDerivAt (fun x : ℝ => EL - x) (-1) V :=
    ((hasDerivAt_const V EL).sub (hasDerivAt_id' V)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun x : ℝ => gL * (EL - x)) (-gL) V :=
    (ha.const_mul gL).congr_deriv (by ring)
  have hb : HasDerivAt (fun x : ℝ => x - VT) 1 V :=
    ((hasDerivAt_id' V).sub (hasDerivAt_const V VT)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => (x - VT) / dT) (1 / dT) V :=
    (hb.div_const dT).congr_deriv (by ring)
  have h3 : HasDerivAt (fun x : ℝ => Real.exp ((x - VT) / dT))
      (Real.exp ((V - VT) / dT) * (1 / dT)) V :=
    h2.exp
  have h4 : HasDerivAt (fun x : ℝ => gL * dT * Real.exp ((x - VT) / dT))
      (gL * dT * (Real.exp ((V - VT) / dT) * (1 / dT))) V :=
    h3.const_mul (gL * dT)
  have h5 := (h1.add h4).sub (hasDerivAt_const V IA)
  refine h5.congr_deriv ?_
  field_simp [hdT]
  ring

private lemma hasDerivAt_adexIonDeriv {dT : ℝ} (hdT : dT ≠ 0) (gL VT V : ℝ) :
    HasDerivAt (adexIonDeriv gL dT VT) (adexIonSecondDeriv gL dT VT V) V := by
  unfold adexIonDeriv adexIonSecondDeriv
  have hb : HasDerivAt (fun x : ℝ => x - VT) 1 V :=
    ((hasDerivAt_id' V).sub (hasDerivAt_const V VT)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun x : ℝ => (x - VT) / dT) (1 / dT) V :=
    (hb.div_const dT).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp ((x - VT) / dT) - 1)
      (Real.exp ((V - VT) / dT) * (1 / dT)) V :=
    (h1.exp.sub (hasDerivAt_const V (1 : ℝ))).congr_deriv (by ring)
  refine (h2.const_mul gL).congr_deriv ?_
  field_simp [hdT]

private lemma quad_le_exp_nonneg {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_ge_one_add_strict {u : ℝ} (hu : u ≠ 0) :
    1 + u < Real.exp u := by
  have h := Real.add_one_lt_exp hu
  linarith

private lemma adexIonCurrent_eq_min_add {dT : ℝ} (hdT : dT ≠ 0) (gL EL VT IA V : ℝ) :
    adexIonCurrent gL EL dT VT IA V - adexIonCurrent gL EL dT VT IA VT =
      gL * dT * (Real.exp ((V - VT) / dT) - 1 - (V - VT) / dT) := by
  unfold adexIonCurrent
  have h0 : (VT - VT) / dT = 0 := by simp
  rw [h0, Real.exp_zero]
  field_simp [hdT]
  ring

private lemma hasDerivAt_synMeanSteady {tauS r : ℝ} (hden : 1 + tauS * r ≠ 0) :
    HasDerivAt (synMeanSteady tauS) (tauS / (1 + tauS * r) ^ 2) r := by
  unfold synMeanSteady
  have hnum : HasDerivAt (fun x : ℝ => tauS * x) tauS r :=
    ((hasDerivAt_id' r).const_mul tauS).congr_deriv (by ring)
  have hden' : HasDerivAt (fun x : ℝ => 1 + tauS * x) tauS r :=
    ((hasDerivAt_const r (1 : ℝ)).add hnum).congr_deriv (by ring)
  have hq := hnum.div hden' hden
  refine hq.congr_deriv ?_
  field_simp [hden]
  ring

private lemma cos_half_norm_exp_add (phi1 phi2 : ℝ) :
    (1 / 2 : ℝ) *
      ‖Complex.exp (Complex.I * (phi1 : ℂ)) + Complex.exp (Complex.I * (phi2 : ℂ))‖ =
      |Real.cos ((phi1 - phi2) / 2)| := by
  have hmid : (phi1 : ℂ) = ((phi1 + phi2) / 2 : ℝ) + ((phi1 - phi2) / 2 : ℝ) := by
    push_cast; ring
  have hmid2 : (phi2 : ℂ) = ((phi1 + phi2) / 2 : ℝ) - ((phi1 - phi2) / 2 : ℝ) := by
    push_cast; ring
  have hfac :
      Complex.exp (Complex.I * (phi1 : ℂ)) + Complex.exp (Complex.I * (phi2 : ℂ)) =
        Complex.exp (Complex.I * (((phi1 + phi2) / 2 : ℝ) : ℂ)) *
          (2 * (Real.cos ((phi1 - phi2) / 2) : ℂ)) := by
    have he1 : Complex.I * (phi1 : ℂ) =
        Complex.I * (((phi1 + phi2) / 2 : ℝ) : ℂ) +
        Complex.I * (((phi1 - phi2) / 2 : ℝ) : ℂ) := by
      rw [hmid]; ring
    have he2 : Complex.I * (phi2 : ℂ) =
        Complex.I * (((phi1 + phi2) / 2 : ℝ) : ℂ) +
        (-(Complex.I * (((phi1 - phi2) / 2 : ℝ) : ℂ))) := by
      rw [hmid2]; ring
    rw [he1, he2, Complex.exp_add, Complex.exp_add, ← mul_add]
    congr 1
    rw [Complex.ofReal_cos, Complex.cos]
    have hm1 : Complex.I * (((phi1 - phi2) / 2 : ℝ) : ℂ) =
        (((phi1 - phi2) / 2 : ℝ) : ℂ) * Complex.I := mul_comm _ _
    rw [hm1]
    ring
  rw [hfac, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  ring

private lemma abs_cos_eq_one_iff (x : ℝ) :
    |Real.cos x| = 1 ↔ ∃ k : ℤ, x = k * Real.pi := by
  constructor
  · intro h
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with hc | hc
    · rw [Real.cos_eq_one_iff] at hc
      rcases hc with ⟨k, hk⟩
      refine ⟨2 * k, ?_⟩
      push_cast
      linarith
    · rw [Real.cos_eq_neg_one_iff] at hc
      rcases hc with ⟨k, hk⟩
      refine ⟨2 * k + 1, ?_⟩
      push_cast
      linarith
  · rintro ⟨k, rfl⟩
    rw [Real.cos_int_mul_pi]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2 : m + m = 2 * m := by ring
      rw [h2, zpow_mul]
      norm_num
    · rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
      norm_num

private lemma abs_cos_eq_zero_iff (x : ℝ) :
    |Real.cos x| = 0 ↔ ∃ k : ℤ, x = Real.pi / 2 + k * Real.pi := by
  rw [abs_eq_zero, Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; linarith
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; linarith

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma tanh_half_eq_cosh_sub_one_div_sinh {x : ℝ} (hx : 0 < x) :
    (Real.cosh x - 1) / Real.sinh x = Real.tanh (x / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, Real.sinh_eq]
  have hp : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have hm : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hsh : Real.exp x - Real.exp (-x) ≠ 0 := by
    have : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hch : Real.exp (x / 2) + Real.exp (-(x / 2)) ≠ 0 := by
    have h1' := Real.exp_pos (x / 2)
    have h2' := Real.exp_pos (-(x / 2))
    linarith
  have hd1 : (Real.exp x - Real.exp (-x)) / 2 ≠ 0 := div_ne_zero hsh (by norm_num)
  have hd2 : (Real.exp (x / 2) + Real.exp (-(x / 2))) / 2 ≠ 0 := div_ne_zero hch (by norm_num)
  rw [div_eq_div_iff hd1 hd2]
  rw [← hp, ← hm]
  linear_combination ((Real.exp (x / 2) + Real.exp (-(x / 2))) / 2) * h1

private lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x)]
  rw [Real.sinh_eq, Real.cosh_eq]
  have hneg : 0 < Real.exp (-x) := Real.exp_pos (-x)
  linarith

/-! ### Theorem 1: Single AdEx Neuron Convexity, Rheobase & Subthreshold Adaptation (Eqs. 1, 2, 5, 10) -/

/-- **Theorem 1 (AdEx membrane convexity, exact saddle-node rheobase, 2D adaptation Jacobian &
    Table 1 Hopf witness — Eqs. 1, 2, 5, 10)**:
    1. `I_ion(V)` is strictly convex on `ℝ` (`I_ion''(V) > 0`) with unique global minimum at `V = V_T`.
    2. Exact saddle-node rheobase `I_rheo = g_L (V_T - E_L - Δ_T)` (`135 pA` at Table 1):
       - Superthreshold (`I_net > I_rheo`): `I_ion(V) + I_net ≥ I_net - I_rheo > 0` everywhere (no equilibrium);
       - Critical (`I_net = I_rheo`): unique tangent equilibrium at `V = V_T`;
       - Subthreshold (`I_net < I_rheo`): unique stable resting equilibrium `V_- < V_T` (`I_ion'(V_-) < 0`)
         and unique unstable spike-threshold separatrix `V_+ > V_T` (`I_ion'(V_+) > 0`).
    3. Subthreshold adaptation shifts the nullcline minimum to `V_T* = V_T + Δ_T log(1 + a / g_L) ≥ V_T`,
       and the 2D AdEx Jacobian exhibits a subthreshold Hopf bifurcation iff `a / g_L > τ_m / τ_A`
       (`3/2 > 1/10` for Table 1), while mean adaptation steady state `I_A*` (Eq. 10) increases
       monotonically with `a`, `b`, and `r_E`. -/
theorem solution_adex_ion_convexity_rheobase_and_adaptation
    {gL EL dT VT C a b EA tauA : ℝ}
    (hgL : 0 < gL) (hdT : 0 < dT) (hC : 0 < C) (ha : 0 ≤ a) (hb : 0 ≤ b) (htauA : 0 < tauA) :
    (∀ IA V : ℝ,
      HasDerivAt (adexIonCurrent gL EL dT VT IA) (adexIonDeriv gL dT VT V) V ∧
      HasDerivAt (adexIonDeriv gL dT VT) (adexIonSecondDeriv gL dT VT V) V ∧
      0 < adexIonSecondDeriv gL dT VT V) ∧
    (∀ IA V : ℝ,
      adexIonCurrent gL EL dT VT IA VT ≤ adexIonCurrent gL EL dT VT IA V ∧
      (V ≠ VT → adexIonCurrent gL EL dT VT IA VT < adexIonCurrent gL EL dT VT IA V)) ∧
    (∀ Inet : ℝ, adexRheobase gL EL dT VT < Inet →
      ∀ V : ℝ, Inet - adexRheobase gL EL dT VT ≤ adexIonCurrent gL EL dT VT 0 V + Inet ∧
        0 < adexIonCurrent gL EL dT VT 0 V + Inet) ∧
    (∀ V : ℝ, adexIonCurrent gL EL dT VT 0 V + adexRheobase gL EL dT VT = 0 ↔ V = VT) ∧
    (∀ Inet : ℝ, Inet < adexRheobase gL EL dT VT →
      (∃! Vm : ℝ, Vm < VT ∧ adexIonCurrent gL EL dT VT 0 Vm + Inet = 0) ∧
      (∃! Vp : ℝ, VT < Vp ∧ adexIonCurrent gL EL dT VT 0 Vp + Inet = 0) ∧
      (∀ V : ℝ, V < VT → adexIonDeriv gL dT VT V < 0) ∧
      (∀ V : ℝ, VT < V → 0 < adexIonDeriv gL dT VT V)) ∧
    (VT ≤ adexAdaptedThreshold gL dT VT a ∧
      ∀ V : ℝ,
        adexAdaptedNullcline gL EL dT VT a EA (adexAdaptedThreshold gL dT VT a) ≤
          adexAdaptedNullcline gL EL dT VT a EA V) ∧
    ((∀ x : ℝ, adex2DJacDet C gL a tauA x = 0 ↔ x = 1 + a / gL) ∧
      (∀ x : ℝ, adex2DJacTrace C gL tauA x = 0 ↔ x = 1 + (C / gL) / tauA) ∧
      (0 < adex2DJacDet C gL a tauA (1 + (C / gL) / tauA) ↔ a / gL > (C / gL) / tauA)) ∧
    (∀ VEbar rE1 rE2 : ℝ, rE1 ≤ rE2 →
      meanAdaptationSteadyState a b tauA VEbar EA rE1 ≤
        meanAdaptationSteadyState a b tauA VEbar EA rE2) ∧
    (adexRheobase 10 (-65) (3 / 2) (-50) = 135 ∧
      (15 : ℝ) / 10 > (200 / 10) / 200) := by
  have hdT_ne : dT ≠ 0 := ne_of_gt hdT
  have hgL_ne : gL ≠ 0 := ne_of_gt hgL
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have htauA_ne : tauA ≠ 0 := ne_of_gt htauA
  have hmin_val : ∀ IA : ℝ,
      adexIonCurrent gL EL dT VT IA VT = -adexRheobase gL EL dT VT - IA := by
    intro IA
    unfold adexIonCurrent adexRheobase
    have h0 : (VT - VT) / dT = 0 := by simp
    rw [h0, Real.exp_zero]
    ring
  have hglobal : ∀ IA V : ℝ,
      adexIonCurrent gL EL dT VT IA VT ≤ adexIonCurrent gL EL dT VT IA V ∧
      (V ≠ VT → adexIonCurrent gL EL dT VT IA VT < adexIonCurrent gL EL dT VT IA V) := by
    intro IA V
    have hdiff := adexIonCurrent_eq_min_add hdT_ne gL EL VT IA V
    constructor
    · have hexp : 0 ≤ Real.exp ((V - VT) / dT) - 1 - (V - VT) / dT := by
        have := Real.add_one_le_exp ((V - VT) / dT)
        linarith
      have hmul : 0 ≤ gL * dT * (Real.exp ((V - VT) / dT) - 1 - (V - VT) / dT) := by
        positivity
      linarith
    · intro hne
      have hu : (V - VT) / dT ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hdT_ne
      have hexp : 0 < Real.exp ((V - VT) / dT) - 1 - (V - VT) / dT := by
        have := exp_ge_one_add_strict hu
        linarith
      have hmul : 0 < gL * dT * (Real.exp ((V - VT) / dT) - 1 - (V - VT) / dT) := by
        positivity
      linarith
  refine ⟨?_, hglobal, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro IA V
    refine ⟨hasDerivAt_adexIonCurrent hdT_ne gL EL VT IA V, hasDerivAt_adexIonDeriv hdT_ne gL VT V, ?_⟩
    unfold adexIonSecondDeriv
    have hexp := Real.exp_pos ((V - VT) / dT)
    positivity
  · intro Inet hgt V
    have hle := (hglobal 0 V).1
    have hmv := hmin_val 0
    constructor <;> linarith
  · intro V
    constructor
    · intro heq
      by_contra hne
      have hlt := (hglobal 0 V).2 hne
      have hmv := hmin_val 0
      linarith
    · intro hV
      subst hV
      have hmv := hmin_val 0
      linarith
  · intro Inet hlt
    have hderiv_neg : ∀ V : ℝ, V < VT → adexIonDeriv gL dT VT V < 0 := by
      intro V hV
      unfold adexIonDeriv
      have hu : (V - VT) / dT < 0 := div_neg_of_neg_of_pos (by linarith) hdT
      have hexp : Real.exp ((V - VT) / dT) < 1 := Real.exp_lt_one_iff.mpr hu
      nlinarith
    have hderiv_pos : ∀ V : ℝ, VT < V → 0 < adexIonDeriv gL dT VT V := by
      intro V hV
      unfold adexIonDeriv
      have hu : 0 < (V - VT) / dT := div_pos (by linarith) hdT
      have hexp : 1 < Real.exp ((V - VT) / dT) := Real.one_lt_exp_iff.mpr hu
      nlinarith
    have hcont : Continuous (fun V : ℝ => adexIonCurrent gL EL dT VT 0 V + Inet) := by
      unfold adexIonCurrent
      fun_prop
    have hanti : StrictAntiOn (fun V : ℝ => adexIonCurrent gL EL dT VT 0 V + Inet) (Set.Iic VT) := by
      intro x _ y hy hxy
      rw [Set.mem_Iic] at hy
      unfold adexIonCurrent
      set u := (x - VT) / dT
      set v := (y - VT) / dT
      have huv : u < v := div_lt_div_of_pos_right (by linarith) hdT
      have hv0 : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith : y - VT ≤ 0) (le_of_lt hdT)
      have hexp_v : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv0
      have h1 : 1 + (u - v) < Real.exp (u - v) := exp_ge_one_add_strict (by linarith)
      have hmul : (1 + (u - v)) * Real.exp v < Real.exp u := by
        have := mul_lt_mul_of_pos_right h1 (Real.exp_pos v)
        rwa [← Real.exp_add, show u - v + v = u by ring] at this
      have hexp_diff : Real.exp v - Real.exp u < v - u := by nlinarith
      have hxy_eq : y - x = dT * (v - u) := by
        dsimp [u, v]; field_simp [hdT_ne]; ring
      have hgldT : 0 < gL * dT := mul_pos hgL hdT
      nlinarith
    have hmono : StrictMonoOn (fun V : ℝ => adexIonCurrent gL EL dT VT 0 V + Inet) (Set.Ici VT) := by
      intro x hx y _ hxy
      rw [Set.mem_Ici] at hx
      unfold adexIonCurrent
      set u := (x - VT) / dT
      set v := (y - VT) / dT
      have huv : u < v := div_lt_div_of_pos_right (by linarith) hdT
      have hu0 : 0 ≤ u := div_nonneg (by linarith : 0 ≤ x - VT) (le_of_lt hdT)
      have hexp_u : 1 ≤ Real.exp u := Real.one_le_exp hu0
      have h1 : 1 + (v - u) < Real.exp (v - u) := exp_ge_one_add_strict (by linarith)
      have hmul : (1 + (v - u)) * Real.exp u < Real.exp v := by
        have := mul_lt_mul_of_pos_right h1 (Real.exp_pos u)
        rwa [← Real.exp_add, show v - u + u = v by ring] at this
      have hexp_diff : v - u < Real.exp v - Real.exp u := by nlinarith
      have hxy_eq : y - x = dT * (v - u) := by
        dsimp [u, v]; field_simp [hdT_ne]; ring
      have hgldT : 0 < gL * dT := mul_pos hgL hdT
      nlinarith
    have hVT_neg : adexIonCurrent gL EL dT VT 0 VT + Inet < 0 := by
      rw [hmin_val 0]; linarith
    refine ⟨?_, ?_, hderiv_neg, hderiv_pos⟩
    · -- Existence and uniqueness of V_- < VT
      let Vlo := VT - (adexRheobase gL EL dT VT - Inet) / gL - dT
      have hVlo_lt : Vlo < VT := by
        dsimp [Vlo]
        have hpos : 0 < (adexRheobase gL EL dT VT - Inet) / gL := div_pos (by linarith) hgL
        linarith
      have hVlo_pos : 0 < adexIonCurrent gL EL dT VT 0 Vlo + Inet := by
        unfold adexIonCurrent
        have hlin : gL * (EL - Vlo) + Inet = 0 := by
          dsimp [Vlo]
          unfold adexRheobase
          field_simp [hgL_ne]
          ring
        have hexp : 0 < gL * dT * Real.exp ((Vlo - VT) / dT) := by
          have := Real.exp_pos ((Vlo - VT) / dT)
          positivity
        linarith
      have hmem : (0 : ℝ) ∈ Set.Icc (adexIonCurrent gL EL dT VT 0 VT + Inet)
          (adexIonCurrent gL EL dT VT 0 Vlo + Inet) := ⟨le_of_lt hVT_neg, le_of_lt hVlo_pos⟩
      rcases intermediate_value_Icc' (le_of_lt hVlo_lt) hcont.continuousOn hmem with
        ⟨Vm, hVm_mem, hVm_eq⟩
      have hVm_lt : Vm < VT := by
        rcases lt_or_eq_of_le hVm_mem.2 with h1 | h1
        · exact h1
        · exfalso; rw [h1] at hVm_eq; linarith
      refine ⟨Vm, ⟨hVm_lt, hVm_eq⟩, ?_⟩
      intro y ⟨hy_lt, hy_eq⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have := hanti (le_of_lt hy_lt) (le_of_lt hVm_lt) h1
        linarith
      · have := hanti (le_of_lt hVm_lt) (le_of_lt hy_lt) h1
        linarith
    · -- Existence and uniqueness of V_+ > VT
      let u : ℝ := 2 * ((adexRheobase gL EL dT VT - Inet) / (gL * dT) + 1)
      have hu_ge_two : 2 ≤ u := by
        dsimp [u]
        have hpos : 0 < (adexRheobase gL EL dT VT - Inet) / (gL * dT) :=
          div_pos (by linarith) (by positivity)
        linarith
      let Vhi := VT + dT * u
      have hVhi_gt : VT < Vhi := by
        dsimp [Vhi]
        have : 0 < dT * u := by nlinarith
        linarith
      have hVhi_pos : 0 < adexIonCurrent gL EL dT VT 0 Vhi + Inet := by
        have harg : (Vhi - VT) / dT = u := by
          dsimp [Vhi]
          field_simp [hdT_ne]
          ring
        have hdiff := adexIonCurrent_eq_min_add hdT_ne gL EL VT 0 Vhi
        rw [harg, hmin_val 0] at hdiff
        have hq := quad_le_exp_nonneg (by linarith : (0 : ℝ) ≤ u)
        have hu2 : u ≤ u ^ 2 / 2 := by nlinarith
        have hgap : (adexRheobase gL EL dT VT - Inet) / (gL * dT) < u ^ 2 / 2 := by
          dsimp [u] at hu_ge_two ⊢
          have hpos : 0 < (adexRheobase gL EL dT VT - Inet) / (gL * dT) :=
            div_pos (by linarith) (by positivity)
          linarith
        have hmul : adexRheobase gL EL dT VT - Inet < gL * dT * (u ^ 2 / 2) := by
          have := (div_lt_iff₀ (by positivity : 0 < gL * dT)).mp hgap
          linarith
        have hexp_ge : gL * dT * (u ^ 2 / 2) ≤ gL * dT * (Real.exp u - 1 - u) := by
          have hpos : 0 < gL * dT := by positivity
          nlinarith
        linarith
      have hmem : (0 : ℝ) ∈ Set.Icc (adexIonCurrent gL EL dT VT 0 VT + Inet)
          (adexIonCurrent gL EL dT VT 0 Vhi + Inet) := ⟨le_of_lt hVT_neg, le_of_lt hVhi_pos⟩
      rcases intermediate_value_Icc (le_of_lt hVhi_gt) hcont.continuousOn hmem with
        ⟨Vp, hVp_mem, hVp_eq⟩
      have hVp_gt : VT < Vp := by
        rcases lt_or_eq_of_le hVp_mem.1 with h1 | h1
        · exact h1
        · exfalso; rw [← h1] at hVp_eq; linarith
      refine ⟨Vp, ⟨hVp_gt, hVp_eq⟩, ?_⟩
      intro y ⟨hy_gt, hy_eq⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have := hmono (le_of_lt hy_gt) (le_of_lt hVp_gt) h1
        linarith
      · have := hmono (le_of_lt hVp_gt) (le_of_lt hy_gt) h1
        linarith
  · -- Subthreshold adaptation nullcline minimum at V_T* = V_T + dT log(1 + a/gL)
    have hratio : 0 ≤ a / gL := div_nonneg ha (le_of_lt hgL)
    have h1a : 1 ≤ 1 + a / gL := by linarith
    have h1a_pos : 0 < 1 + a / gL := by linarith
    have hlog_nn : 0 ≤ Real.log (1 + a / gL) := Real.log_nonneg h1a
    constructor
    · unfold adexAdaptedThreshold
      have : 0 ≤ dT * Real.log (1 + a / gL) := mul_nonneg (le_of_lt hdT) hlog_nn
      linarith
    · intro V
      unfold adexAdaptedNullcline adexAdaptedThreshold
      let u := (V - (VT + dT * Real.log (1 + a / gL))) / dT
      have harg1 : (VT + dT * Real.log (1 + a / gL) - VT) / dT = Real.log (1 + a / gL) := by
        field_simp [hdT_ne]
        ring
      have harg2 : (V - VT) / dT = u + Real.log (1 + a / gL) := by
        dsimp [u]
        field_simp [hdT_ne]
        ring
      rw [harg1, harg2, Real.exp_add, Real.exp_log h1a_pos]
      have hV : V - (VT + dT * Real.log (1 + a / gL)) = dT * u := by
        dsimp [u]
        field_simp [hdT_ne]
      have hexp : 1 + u ≤ Real.exp u := by
        have := Real.add_one_le_exp u; linarith
      have hcoeff : gL * dT * (1 + a / gL) = (gL + a) * dT := by
        field_simp [hgL_ne]
      have hdiff :
          (gL * (EL - V) + gL * dT * (Real.exp u * (1 + a / gL)) - a * (V - EA)) -
          (gL * (EL - (VT + dT * Real.log (1 + a / gL))) + gL * dT * (1 + a / gL) -
            a * (VT + dT * Real.log (1 + a / gL) - EA)) =
            (gL + a) * dT * (Real.exp u - 1 - u) := by
        have hmul : gL * dT * (Real.exp u * (1 + a / gL)) = (gL + a) * dT * Real.exp u := by
          calc gL * dT * (Real.exp u * (1 + a / gL))
              = (gL * dT * (1 + a / gL)) * Real.exp u := by ring
            _ = (gL + a) * dT * Real.exp u := by rw [hcoeff]
        rw [hmul, hcoeff]
        have hV' : V = VT + dT * Real.log (1 + a / gL) + dT * u := by linarith
        rw [hV']
        ring
      have hpos_coeff : 0 < (gL + a) * dT := by positivity
      have hnn : 0 ≤ (gL + a) * dT * (Real.exp u - 1 - u) := by nlinarith
      linarith
  · -- 2D AdEx Jacobian trace/determinant saddle-node & Hopf criteria
    refine ⟨?_, ?_, ?_⟩
    · intro x
      unfold adex2DJacDet
      rw [div_eq_zero_iff]
      have hden : C * tauA ≠ 0 := mul_ne_zero hC_ne htauA_ne
      simp only [hden, or_false]
      constructor
      · intro h
        have hx : gL * x = gL + a := by linarith
        field_simp [hgL_ne]
        linarith
      · intro hx
        rw [hx]
        field_simp [hgL_ne]
        ring
    · intro x
      unfold adex2DJacTrace
      constructor
      · intro h
        have h1 : gL * (x - 1) / C = 1 / tauA := by linarith
        have h2 : gL * (x - 1) * tauA = C := by
          have := (div_eq_div_iff hC_ne htauA_ne).mp h1
          linarith
        field_simp [hgL_ne, htauA_ne]
        linarith
      · intro hx
        rw [hx]
        field_simp [hgL_ne, hC_ne, htauA_ne]
        ring
    · unfold adex2DJacDet
      have hden_pos : 0 < C * tauA := by positivity
      rw [div_pos_iff_of_pos_right hden_pos]
      have hsimp : gL * (1 - (1 + C / gL / tauA)) + a = gL * (a / gL - C / gL / tauA) := by
        field_simp [hgL_ne, htauA_ne]
        ring
      rw [hsimp]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
  · intro VEbar rE1 rE2 hle
    unfold meanAdaptationSteadyState
    have hbt : 0 ≤ b * tauA := mul_nonneg hb (le_of_lt htauA)
    nlinarith
  · constructor
    · unfold adexRheobase; norm_num
    · norm_num

/-! ### Theorem 2: Synaptic Saturation, Invariance & Errata 1–2 (Eqs. 3, 4, 8, 11, 13, 14, 16) -/

/-- **Theorem 2 (Synaptic `[0, 1]` invariance, exact saturation, Eq. 8 bounds, and audit of
    Erratum 1 inhibitory sign error `c / J` & Erratum 2 Eq. 16 missing `τ_{s,β}`)**:
    1. For `0 ≤ q ≤ 1`, single-spike jump `s ↦ s + q(1 - s)` preserves `[0, 1]`; Eq. (11) drift
       points inward on `[0, 1]` with unique globally attracting steady state
       `s̄* = τ_s r / (1 + τ_s r) ∈ [0, 1)` (strictly increasing & concave), bounding Eq. (8)
       strictly inside `(J_{αI}, J_{αE})`.
    2. **Erratum 1 (Eqs. 4, 13, 14, 16 + Table 1)**: with `c_{αI} > 0` and `J_{αI} < 0`
       (`c_{EI}/J_{EI} = -5/33`, `c_{II}/J_{II} = -5/16`), a single inhibitory spike from `s = 0`
       drives `s` negative (leaving `[0, 1]`) and flips Eq. (3) current excitatory (`C c > 0`);
       Eq. (13) yields negative effective rate `r_{αI} < 0`, creating finite-rate poles and
       exponential instability in Eq. (11) at `r_I = 33/5000 ms⁻¹` (`6.6 Hz`, `E ← I`) and
       `r_I = 2/625 ms⁻¹` (`3.2 Hz`, `I ← I`).
    3. **Erratum 2 (Eq. 16)**: dropping `τ_{s,β}` on the RHS causes Eq. (16) to disagree with
       Eq. (11) by factor `(1 - τ_s) / τ_s` whenever `τ_s ≠ 1` (e.g. Table 1 `τ_{s,E} = 2 ms`,
       `τ_{s,I} = 5 ms`). -/
theorem solution_synaptic_saturation_invariance_and_sign_erratum :
    (∀ q s : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ s → s ≤ 1 →
      s ≤ synSpikeJump q s ∧ synSpikeJump q s ≤ 1) ∧
    (∀ tauS rEff : ℝ, 0 < tauS → 0 ≤ rEff →
      0 ≤ synMeanDrift tauS rEff 0 ∧
      synMeanDrift tauS rEff 1 < 0 ∧
      (∀ sBar : ℝ, synMeanDrift tauS rEff sBar = 0 ↔ sBar = synMeanSteady tauS rEff) ∧
      0 ≤ synMeanSteady tauS rEff ∧ synMeanSteady tauS rEff < 1 ∧
      HasDerivAt (synMeanSteady tauS) (tauS / (1 + tauS * rEff) ^ 2) rEff) ∧
    (∀ tauS r1 r2 : ℝ, 0 < tauS → 0 ≤ r1 → r1 < r2 →
      synMeanSteady tauS r1 < synMeanSteady tauS r2) ∧
    (∀ J_E J_I tauSE tauSI rEffE rEffI : ℝ,
      0 < J_E → J_I < 0 → 0 < tauSE → 0 < tauSI → 0 ≤ rEffE → 0 ≤ rEffI →
      J_I < synCurrentMeanSteady J_E J_I tauSE tauSI rEffE rEffI ∧
      synCurrentMeanSteady J_E J_I tauSE tauSI rEffE rEffI < J_E) ∧
    ((5 / 10 : ℝ) / (-33 / 10) = -5 / 33 ∧ (5 / 10 : ℝ) / (-16 / 10) = -5 / 16) ∧
    (∀ c J C K tauS rI : ℝ, 0 < c → J < 0 → 0 < C → 0 < K → 0 < tauS → 0 < rI →
      synSpikeJump (c / J) 0 < 0 ∧
      C * J * synSpikeJump (c / J) 0 = C * c ∧
      0 < C * c ∧
      effRatePublished c J K rI < 0 ∧
      synMeanDrift tauS (effRatePublished c J K rI) 0 < 0) ∧
    (1 + 5 * effRatePublished (5 / 10) (-33 / 10) 200 (33 / 5000) = 0 ∧
      (∀ rI : ℝ, 33 / 5000 < rI →
        0 < -(1 / 5) - effRatePublished (5 / 10) (-33 / 10) 200 rI) ∧
      1 + 5 * effRatePublished (5 / 10) (-16 / 10) 200 (2 / 625) = 0 ∧
      (∀ rI : ℝ, 2 / 625 < rI →
        0 < -(1 / 5) - effRatePublished (5 / 10) (-16 / 10) 200 rI)) ∧
    (∀ tauS c J K rBeta sBar : ℝ, tauS ≠ 0 →
      eq16PublishedMeanDrift tauS c J K rBeta sBar -
        synMeanDrift tauS (effRatePublished c J K rBeta) sBar =
        ((1 - tauS) / tauS) * (1 - sBar) * effRatePublished c J K rBeta) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q s hq0 hq1 hs0 hs1
    unfold synSpikeJump
    constructor <;> nlinarith
  · intro tauS rEff htau hr
    have htau_ne : tauS ≠ 0 := ne_of_gt htau
    have hden_pos : 0 < 1 + tauS * rEff := by nlinarith
    have hden_ne : 1 + tauS * rEff ≠ 0 := ne_of_gt hden_pos
    refine ⟨?_, ?_, ?_, ?_, ?_, hasDerivAt_synMeanSteady hden_ne⟩
    · unfold synMeanDrift; simp [hr]
    · unfold synMeanDrift
      have : -1 / tauS < 0 := div_neg_of_neg_of_pos (by norm_num) htau
      linarith
    · intro sBar
      unfold synMeanDrift synMeanSteady
      constructor
      · intro h
        have h1 : sBar * (1 + tauS * rEff) = tauS * rEff := by
          have h2 : (-sBar / tauS + (1 - sBar) * rEff) * tauS = 0 := by rw [h]; ring
          field_simp [htau_ne] at h2
          linarith
        exact (eq_div_iff hden_ne).mpr h1
      · intro hs
        rw [hs]
        field_simp [htau_ne, hden_ne]
        ring
    · unfold synMeanSteady
      exact div_nonneg (mul_nonneg (le_of_lt htau) hr) (le_of_lt hden_pos)
    · unfold synMeanSteady
      rw [div_lt_one hden_pos]
      linarith
  · intro tauS r1 r2 htau hr1 hlt
    unfold synMeanSteady
    have hd1 : 0 < 1 + tauS * r1 := by nlinarith
    have hd2 : 0 < 1 + tauS * r2 := by nlinarith
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith
  · intro J_E J_I tauSE tauSI rEffE rEffI hJE hJI htE htI hrE hrI
    unfold synCurrentMeanSteady synMeanSteady
    have hdE : 0 < 1 + tauSE * rEffE := by nlinarith
    have hdI : 0 < 1 + tauSI * rEffI := by nlinarith
    have hsE0 : 0 ≤ tauSE * rEffE / (1 + tauSE * rEffE) :=
      div_nonneg (by positivity) (le_of_lt hdE)
    have hsE1 : tauSE * rEffE / (1 + tauSE * rEffE) < 1 := by
      rw [div_lt_one hdE]; linarith
    have hsI0 : 0 ≤ tauSI * rEffI / (1 + tauSI * rEffI) :=
      div_nonneg (by positivity) (le_of_lt hdI)
    have hsI1 : tauSI * rEffI / (1 + tauSI * rEffI) < 1 := by
      rw [div_lt_one hdI]; linarith
    constructor <;> nlinarith
  · norm_num
  · intro c J C K tauS rI hc hJ hC hK _ hrI
    have hJ_ne : J ≠ 0 := ne_of_lt hJ
    have hq_neg : c / J < 0 := div_neg_of_pos_of_neg hc hJ
    have hrate_neg : effRatePublished c J K rI < 0 := by
      unfold effRatePublished
      have hKr : 0 < K * rI := mul_pos hK hrI
      have hmul : (c / J) * (K * rI) < 0 := mul_neg_of_neg_of_pos hq_neg hKr
      linarith
    refine ⟨?_, ?_, by positivity, hrate_neg, ?_⟩
    · unfold synSpikeJump; linarith
    · unfold synSpikeJump
      field_simp [hJ_ne]
      ring
    · unfold synMeanDrift
      simp [hrate_neg]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold effRatePublished; norm_num
    · intro rI hrI; unfold effRatePublished; linarith
    · unfold effRatePublished; norm_num
    · intro rI hrI; unfold effRatePublished; linarith
  · intro tauS c J K rBeta sBar htau
    unfold eq16PublishedMeanDrift synMeanDrift effRatePublished
    field_simp [htau]
    ring

/-! ### Theorem 3: Itô Synaptic & Current Variance and Errata 3–4 (Eqs. 9, 12, 19, 20, 21) -/

/-- **Theorem 3 (Exact Itô variance ODE, Popoviciu-tight bound, Campbell white-noise limit, and
    audit of Errata 3–4 in Eqs. 9, 12, 20, 21)**:
    1. Under the corrected Itô variance ODE with `ρ = q r` (`0 < q ≤ 2`), damping is strictly
       negative (`≤ -2 / τ_s`), `σ_s^2 ≥ 0` is positively invariant, and the unique steady-state
       variance `σ_s^{2*,true}` satisfies the sharp Popoviciu-tight biophysical bound
       `0 ≤ σ_s^{2*,true} ≤ (q / 2) s̄* (1 - s̄*) ≤ q / 8`.
    2. Exact Itô covariance matching (corrected Eqs. 20, 21, 9) yields
       `σ_{syn}^{2*,true} = 2 J^2 σ_s^2 τ_s τ_m / ((1 + τ_s r) τ_m + τ_s)`, whose explicit
       closed form equals `2 (c τ_s)^2 K r_β τ_m / ((1 + τ_s r)^2 (2 + (2 - q) τ_s r)((1 + τ_s r) τ_m + τ_s))`
       (recovering Campbell's white-noise shot-noise variance `(c τ_s)^2 K r_β` as `τ_s r → 0`, `τ_s ≪ τ_m`).
    3. **Erratum 3 (Eq. 12)**: published damping `τ_s^{-2} (ρ - 2 τ_s (ρ + 1))` becomes strictly
       positive (exponential blow-up!) for all `0 < τ_s < 1/2` and `ρ > 2 τ_s / (1 - 2 τ_s)`
       (SI Table 1 at `40 Hz`: `+124,499,000 s⁻¹`); even in ms at `40 Hz`, Eq. (12) overestimates
       `σ_{s,EE}^{2*}` by exact factor `68/11`.
    4. **Erratum 4 (Eqs. 9, 20, 21)**: published Eq. (9) omits `τ_{s,β}` in `(1 + r) τ_m + τ_s`
       (overestimating excitatory variance factor by `91/51` in ms and compounding with Eq. 12 to
       `364/33 > 11`; denominator error `40011/91 > 439` in SI seconds; turning strictly negative
       under Erratum 1 above `r_I = 41.25 Hz` for `E ← I` and `20 Hz` for `I ← I`), while published
       Eq. (20) multiplies by `σ_s^2` instead of `σ^2`, preventing steady-state solution for `σ^2`. -/
theorem solution_synaptic_variance_ito_and_eq12_eq9_eq20_eq21_errata :
    (∀ tauS q rEff : ℝ, 0 < tauS → 0 < q → q ≤ 2 → 0 ≤ rEff →
      synVarDampTrue tauS rEff (q * rEff) ≤ -2 / tauS ∧
      (∀ sBar : ℝ, 0 ≤ synVarDriftTrue tauS rEff (q * rEff) sBar 0) ∧
      (∀ sigS2 : ℝ,
        synVarDriftTrue tauS rEff (q * rEff) (synMeanSteady tauS rEff) sigS2 = 0 ↔
          sigS2 = synVarSteadyTrue tauS q rEff) ∧
      0 ≤ synVarSteadyTrue tauS q rEff ∧
      synVarSteadyTrue tauS q rEff ≤
        (q / 2) * (synMeanSteady tauS rEff * (1 - synMeanSteady tauS rEff)) ∧
      synVarSteadyTrue tauS q rEff ≤ q / 8) ∧
    (∀ J c K rBeta tauS tauM sigS2 sig2 : ℝ,
      J ≠ 0 → 0 < c → 0 < K → 0 ≤ rBeta → 0 < tauS → 0 < tauM →
      (currVarDriftTrue J tauS tauM (effRateCorrected c J K rBeta) sigS2 sig2 = 0 ↔
        sig2 = currVarTermTrue J tauS tauM (effRateCorrected c J K rBeta) sigS2) ∧
      (let rEff := effRateCorrected c J K rBeta
       let q := c / |J|
       currVarTermTrue J tauS tauM rEff (synVarSteadyTrue tauS q rEff) =
         (2 * (c * tauS) ^ 2 * K * rBeta * tauM) /
           ((1 + tauS * rEff) ^ 2 * (2 + (2 - q) * tauS * rEff) *
             ((1 + tauS * rEff) * tauM + tauS)))) ∧
    (∀ tauS rho : ℝ, 0 < tauS → tauS < 1 / 2 → 2 * tauS / (1 - 2 * tauS) < rho →
      0 < synVarDampPublished tauS rho) ∧
    (synVarDampPublished (1 / 500) 500 = 124499000 ∧
      synVarSteadyTrue 2 (1 / 8) 4 = 1 / 1377 ∧
      synVarSteadyPublished 2 4 (1 / 2) = 4 / 891 ∧
      synVarSteadyPublished 2 4 (1 / 2) / synVarSteadyTrue 2 (1 / 8) 4 = 68 / 11) ∧
    ((∀ sigS2 : ℝ, 0 < sigS2 →
      currVarTermPublished (24 / 10) 2 20 4 sigS2 /
        currVarTermTrue (24 / 10) 2 20 4 sigS2 = 91 / 51) ∧
      currVarTermPublished (24 / 10) 2 20 4 (synVarSteadyPublished 2 4 (1 / 2)) /
        currVarTermTrue (24 / 10) 2 20 4 (synVarSteadyTrue 2 (1 / 8) 4) = 364 / 33 ∧
      ((1 + (4000 : ℝ)) * (1 / 50) + 1 / 500) /
        ((1 + (1 / 500 : ℝ) * 4000) * (1 / 50) + 1 / 500) = 40011 / 91) ∧
    (((1 + effRatePublished (5 / 10) (-33 / 10) 200 (33 / 800)) * 20 + 5 = 0) ∧
      (∀ rI sigS2 : ℝ, 33 / 800 < rI → 0 < sigS2 →
        currVarTermPublished (-33 / 10) 5 20
          (effRatePublished (5 / 10) (-33 / 10) 200 rI) sigS2 < 0) ∧
      ((1 + effRatePublished (5 / 10) (-16 / 10) 200 (1 / 50)) * 20 + 5 = 0) ∧
      (∀ rI sigS2 : ℝ, 1 / 50 < rI → 0 < sigS2 →
        currVarTermPublished (-16 / 10) 5 20
          (effRatePublished (5 / 10) (-16 / 10) 200 rI) sigS2 < 0)) ∧
    (∀ J c tauAlpha tauS tauM K rAA sigS2 : ℝ,
      eq20PublishedDrift J c tauAlpha tauS tauM K rAA sigS2 =
        (2 * J ^ 2 - ((c * tauAlpha * K * rAA + 1) / tauS + 1 / tauM)) * sigS2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tauS q rEff htau hq0 hq2 hr
    have htau_ne : tauS ≠ 0 := ne_of_gt htau
    have htr_nn : 0 ≤ tauS * rEff := mul_nonneg (le_of_lt htau) hr
    have h1tr_pos : 0 < 1 + tauS * rEff := by linarith
    have h1tr_ne : 1 + tauS * rEff ≠ 0 := ne_of_gt h1tr_pos
    have h2mq_nn : 0 ≤ (2 - q) * (tauS * rEff) := mul_nonneg (by linarith) htr_nn
    have h2_pos : 0 < 2 + (2 - q) * tauS * rEff := by linarith
    have h2_ne : 2 + (2 - q) * tauS * rEff ≠ 0 := ne_of_gt h2_pos
    have hdamp_eq : synVarDampTrue tauS rEff (q * rEff) =
        -((2 + (2 - q) * tauS * rEff) / tauS) := by
      unfold synVarDampTrue
      field_simp [htau_ne]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold synVarDampTrue
      have hqr_le : q * rEff ≤ 2 * rEff := mul_le_mul_of_nonneg_right hq2 hr
      rw [neg_div]
      linarith
    · intro sBar
      unfold synVarDriftTrue
      have hsq : 0 ≤ (1 - sBar) ^ 2 := sq_nonneg _
      have hqr : 0 ≤ q * rEff := mul_nonneg (le_of_lt hq0) hr
      nlinarith
    · intro sigS2
      unfold synVarDriftTrue synMeanSteady synVarSteadyTrue
      rw [hdamp_eq]
      have h1ms : 1 - tauS * rEff / (1 + tauS * rEff) = 1 / (1 + tauS * rEff) := by
        field_simp [h1tr_ne]; ring
      rw [h1ms]
      have hden : (1 + tauS * rEff) ^ 2 * (2 + (2 - q) * tauS * rEff) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 h1tr_ne) h2_ne
      constructor
      · intro h
        have h1 : (2 + (2 - q) * tauS * rEff) / tauS * sigS2 =
            (1 / (1 + tauS * rEff)) ^ 2 * (q * rEff) := by linarith
        rw [eq_div_iff hden]
        have h2 := congrArg (fun z => z * (tauS * (1 + tauS * rEff) ^ 2)) h1
        have hlhs : (2 + (2 - q) * tauS * rEff) / tauS * sigS2 * (tauS * (1 + tauS * rEff) ^ 2) =
            sigS2 * ((1 + tauS * rEff) ^ 2 * (2 + (2 - q) * tauS * rEff)) := by
          field_simp [htau_ne]
        have hrhs : (1 / (1 + tauS * rEff)) ^ 2 * (q * rEff) * (tauS * (1 + tauS * rEff) ^ 2) =
            q * tauS * rEff := by
          field_simp [h1tr_ne]
        linarith
      · intro hs
        rw [hs]
        have hprod :
            (2 + (2 - q) * tauS * rEff) / tauS *
              (q * tauS * rEff / ((1 + tauS * rEff) ^ 2 * (2 + (2 - q) * tauS * rEff))) =
            (1 / (1 + tauS * rEff)) ^ 2 * (q * rEff) := by
          have h1 : (2 + (2 - q) * tauS * rEff) * (q * tauS * rEff) =
              (q * rEff) * (tauS * (2 + (2 - q) * tauS * rEff)) := by ring
          calc (2 + (2 - q) * tauS * rEff) / tauS *
                (q * tauS * rEff / ((1 + tauS * rEff) ^ 2 * (2 + (2 - q) * tauS * rEff)))
              = ((2 + (2 - q) * tauS * rEff) * (q * tauS * rEff)) /
                  (tauS * ((1 + tauS * rEff) ^ 2 * (2 + (2 - q) * tauS * rEff))) := by
                rw [div_mul_div_comm]
            _ = (q * rEff * (tauS * (2 + (2 - q) * tauS * rEff))) /
                  ((1 + tauS * rEff) ^ 2 * (tauS * (2 + (2 - q) * tauS * rEff))) := by
                rw [h1]; congr 1; ring
            _ = (q * rEff) / (1 + tauS * rEff) ^ 2 := by
                exact mul_div_mul_right _ _ (mul_ne_zero htau_ne h2_ne)
            _ = (1 / (1 + tauS * rEff)) ^ 2 * (q * rEff) := by
                field_simp [h1tr_ne]
        linarith
    · unfold synVarSteadyTrue
      positivity
    · unfold synVarSteadyTrue synMeanSteady
      have h1ms : 1 - tauS * rEff / (1 + tauS * rEff) = 1 / (1 + tauS * rEff) := by
        field_simp [h1tr_ne]; ring
      rw [h1ms]
      have hrhs : (q / 2) * (tauS * rEff / (1 + tauS * rEff) * (1 / (1 + tauS * rEff))) =
          (q * tauS * rEff) / ((1 + tauS * rEff) ^ 2 * 2) := by
        field_simp [h1tr_ne]
      rw [hrhs]
      have hnum_nn : 0 ≤ q * tauS * rEff := by positivity
      have hd_le : (1 + tauS * rEff) ^ 2 * 2 ≤
          (1 + tauS * rEff) ^ 2 * (2 + (2 - q) * tauS * rEff) := by
        have hsq : 0 ≤ (1 + tauS * rEff) ^ 2 := sq_nonneg _
        have hge : 2 ≤ 2 + (2 - q) * tauS * rEff := by linarith
        exact mul_le_mul_of_nonneg_left hge hsq
      exact div_le_div_of_nonneg_left hnum_nn (by positivity) hd_le
    · unfold synVarSteadyTrue
      have hden_pos : 0 < (1 + tauS * rEff) ^ 2 * (2 + (2 - q) * tauS * rEff) := by positivity
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 8)]
      have h4 : 4 * (tauS * rEff) ≤ (1 + tauS * rEff) ^ 2 := by
        nlinarith [sq_nonneg (1 - tauS * rEff)]
      have hge2 : 2 ≤ 2 + (2 - q) * tauS * rEff := by linarith
      have h8 : 8 * (tauS * rEff) ≤ (1 + tauS * rEff) ^ 2 * (2 + (2 - q) * tauS * rEff) := by
        nlinarith
      have hq8 := mul_le_mul_of_nonneg_left h8 (le_of_lt hq0)
      linarith
  · intro J c K rBeta tauS tauM sigS2 sig2 hJ hc hK hrB htauS htauM
    have htauS_ne : tauS ≠ 0 := ne_of_gt htauS
    have htauM_ne : tauM ≠ 0 := ne_of_gt htauM
    have hJabs_pos : 0 < |J| := abs_pos.mpr hJ
    have hJabs_ne : |J| ≠ 0 := ne_of_gt hJabs_pos
    have hrEff_nn : 0 ≤ effRateCorrected c J K rBeta := by
      unfold effRateCorrected; positivity
    have htr_nn : 0 ≤ tauS * effRateCorrected c J K rBeta := mul_nonneg (le_of_lt htauS) hrEff_nn
    have hden_pos : 0 < (1 + tauS * effRateCorrected c J K rBeta) * tauM + tauS := by
      have h1 : 0 < (1 + tauS * effRateCorrected c J K rBeta) * tauM := by positivity
      linarith
    have hden_ne : (1 + tauS * effRateCorrected c J K rBeta) * tauM + tauS ≠ 0 := ne_of_gt hden_pos
    constructor
    · unfold currVarDriftTrue currVarTermTrue
      have hcomb : (1 + tauS * effRateCorrected c J K rBeta) / tauS + 1 / tauM =
          ((1 + tauS * effRateCorrected c J K rBeta) * tauM + tauS) / (tauS * tauM) := by
        field_simp [htauS_ne, htauM_ne]
      rw [hcomb]
      constructor
      · intro h
        have h1 : ((1 + tauS * effRateCorrected c J K rBeta) * tauM + tauS) / (tauS * tauM) * sig2 =
            2 * J ^ 2 * sigS2 := by linarith
        rw [eq_div_iff hden_ne]
        have := congrArg (fun z => z * (tauS * tauM)) h1
        field_simp [htauS_ne, htauM_ne] at this
        linarith
      · intro hs
        rw [hs]
        field_simp [htauS_ne, htauM_ne, hden_ne]
        ring
    · dsimp only
      unfold currVarTermTrue synVarSteadyTrue effRateCorrected
      have hJsq : J ^ 2 = |J| ^ 2 := (sq_abs J).symm
      rw [hJsq]
      field_simp [hJabs_ne, hden_ne]
  · intro tauS rho htau hlt hrho
    unfold synVarDampPublished
    have h12 : 0 < 1 - 2 * tauS := by linarith
    have hbr : 0 < rho - 2 * tauS * (rho + 1) := by
      have h1 : 2 * tauS < rho * (1 - 2 * tauS) := (div_lt_iff₀ h12).mp hrho
      linarith
    have hpow : 0 < tauS ^ (-2 : ℤ) := zpow_pos htau (-2)
    exact mul_pos hpow hbr
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold synVarDampPublished; norm_num
    · unfold synVarSteadyTrue; norm_num
    · unfold synVarSteadyPublished synMeanSteady synVarDampPublished; norm_num
    · unfold synVarSteadyPublished synMeanSteady synVarDampPublished synVarSteadyTrue; norm_num
  · refine ⟨?_, ?_, ?_⟩
    · intro sigS2 hsig
      have hsig_ne : sigS2 ≠ 0 := ne_of_gt hsig
      unfold currVarTermPublished currVarTermTrue
      field_simp [hsig_ne]
      norm_num
    · unfold currVarTermPublished currVarTermTrue synVarSteadyPublished synMeanSteady
        synVarDampPublished synVarSteadyTrue
      norm_num
    · norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold effRatePublished; norm_num
    · intro rI sigS2 hrI hsig
      unfold currVarTermPublished effRatePublished
      have hnum : 0 < 2 * (-33 / 10 : ℝ) ^ 2 * sigS2 * 5 * 20 := by positivity
      have hden : (1 + (5 / 10 : ℝ) / (-33 / 10) * 200 * rI) * 20 + 5 < 0 := by linarith
      exact div_neg_of_pos_of_neg hnum hden
    · unfold effRatePublished; norm_num
    · intro rI sigS2 hrI hsig
      unfold currVarTermPublished effRatePublished
      have hnum : 0 < 2 * (-16 / 10 : ℝ) ^ 2 * sigS2 * 5 * 20 := by positivity
      have hden : (1 + (5 / 10 : ℝ) / (-16 / 10) * 200 * rI) * 20 + 5 < 0 := by linarith
      exact div_neg_of_pos_of_neg hnum hden
  · intro J c tauAlpha tauS tauM K rAA sigS2
    unfold eq20PublishedDrift
    ring

/-! ### Theorem 4: Eq. (6) Population Firing Rate Audit & Fokker-Planck Flux Bound (Eqs. 6, 15) -/

/-- **Theorem 4 (Eq. 6 index off-by-one erratum & Fokker-Planck steady-state flux / refractory
    rate ceiling underlying Eq. 15)**:
    1. **Erratum 5 (Eq. 6)**: summing `i = 0, ..., N_α` over a population indexed `i ∈ {1, ..., N_α}`
       has `N_α + 1` terms instead of `N_α`, inflating any uniform per-neuron spike count `S > 0`
       by the exact factor `(N_α + 1) / N_α > 1`.
    2. For the white-noise AdEx steady-state Fokker-Planck flux `J(V)` with zero sub-reset flux,
       constant suprathreshold flux `r`, absorbing boundary `p(V_s) = 0`, and refractory
       normalization `p_sub + r T_ref = 1`:
       - Absorbing threshold slope `p'(V_s^-) = -2 r / σ^2` (strictly negative when `r > 0`);
       - Universal refractory rate ceiling `r ≤ 1 / T_ref` (`2/3 ms⁻¹ = 2000/3 Hz` at Table 1
         `T_ref = 1.5 ms`). -/
theorem solution_firing_rate_eq6_and_fokker_planck_flux_bound :
    (∀ (N : ℕ) (dt S : ℝ), 0 < N → 0 < dt →
      popRateCorrected N dt (fun _ => S) = S / dt ∧
      popRatePublished N dt (fun _ => S) = (((N : ℝ) + 1) / (N : ℝ)) * (S / dt) ∧
      (0 < S → popRateCorrected N dt (fun _ => S) < popRatePublished N dt (fun _ => S))) ∧
    (∀ drift sigma pDeriv r : ℝ, sigma ≠ 0 →
      fpFlux drift sigma 0 pDeriv = r →
      pDeriv = -2 * r / sigma ^ 2 ∧ (0 < r → pDeriv < 0)) ∧
    (∀ pSub r Tref : ℝ, fpNormalization pSub r Tref → 0 ≤ pSub → 0 < Tref →
      r ≤ 1 / Tref ∧ (0 < pSub → r < 1 / Tref)) ∧
    (∀ pSub r : ℝ, fpNormalization pSub r (3 / 2) → 0 ≤ pSub → r ≤ 2 / 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N dt S hN hdt
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hdt_ne : dt ≠ 0 := ne_of_gt hdt
    have hcard_icc : (Finset.Icc 1 N).card = N := by
      rw [Nat.card_Icc]; omega
    have hcard_range : (Finset.range (N + 1)).card = N + 1 := Finset.card_range (N + 1)
    have hcorr : popRateCorrected N dt (fun _ => S) = S / dt := by
      unfold popRateCorrected
      rw [Finset.sum_const, hcard_icc, nsmul_eq_mul]
      field_simp [hN_ne, hdt_ne]
    have hpub : popRatePublished N dt (fun _ => S) = (((N : ℝ) + 1) / (N : ℝ)) * (S / dt) := by
      unfold popRatePublished
      rw [Finset.sum_const, hcard_range, nsmul_eq_mul]
      push_cast
      field_simp [hN_ne, hdt_ne]
    refine ⟨hcorr, hpub, ?_⟩
    intro hS
    rw [hcorr, hpub]
    have hSdt : 0 < S / dt := div_pos hS hdt
    have hgt1 : (1 : ℝ) < ((N : ℝ) + 1) / (N : ℝ) := by
      rw [one_lt_div hN_pos]; linarith
    nlinarith
  · intro drift sigma pDeriv r hsig hflux
    unfold fpFlux at hflux
    have hsig2 : 0 < sigma ^ 2 := sq_pos_of_ne_zero hsig
    have hsig2_ne : sigma ^ 2 ≠ 0 := ne_of_gt hsig2
    have hpd : pDeriv = -2 * r / sigma ^ 2 := by
      rw [eq_div_iff hsig2_ne]
      linarith
    refine ⟨hpd, ?_⟩
    intro hr
    rw [hpd]
    exact div_neg_of_neg_of_pos (by linarith) hsig2
  · intro pSub r Tref hnorm hpSub hTref
    unfold fpNormalization at hnorm
    constructor
    · rw [le_div_iff₀ hTref]; linarith
    · intro hp_pos
      rw [lt_div_iff₀ hTref]; linarith
  · intro pSub r hnorm hpSub
    unfold fpNormalization at hnorm
    linarith

/-! ### Theorem 5: E-I and Excitatory-Adaptation Bifurcations (Eqs. 7, 8, 10, 11, 15; Figs. 2–3) -/

/-- **Theorem 5 (2D E-I ISN necessity, Hopf vs. saddle-node Bogdanov-Takens separation, and
    somatic-adaptation slow oscillation mechanism `bi → LC_aE` — Figs. 2 & 3)**:
    1. **ISN Necessity**: in the 2D E-I neural mass `(μ_E, μ_I)`, whenever `w_EE ≤ 1` with
       positive E-I feedback (`w_EI w_IE > 0`), or whenever `w_EE < 1` (`w_EI, w_IE, w_II ≥ 0`),
       both `tr(J_EI) < 0` and `det(J_EI) > 0`; strong recurrent excitation `w_EE > 1` is strictly
       necessary for both bistability and fast oscillations `LC_EI`.
    2. **Exact E-I Bifurcation Boundaries**:
       - Saddle-node (`det = 0`): `w_EE = 1 + w_EI w_IE / (1 + w_II)`;
       - Hopf (`tr = 0`): `w_EE = 1 + (τ_E / τ_I)(1 + w_II)`, with positive Hopf frequency squared
         `det(J_EI)|_{tr=0} > 0` iff `w_EI w_IE > (τ_E / τ_I)(1 + w_II)^2` iff `w_Hopf < w_SN`.
    3. **Excitatory-Adaptation Slow Oscillation Mechanism (Eqs. 7 & 10)**:
       - Exact determinant cancellation `det(J_Ea) = (1 + g_A - w_E) / (τ_E τ_A)`;
       - Without adaptation (`g_A = 0`), Hopf bifurcation is impossible (`tr ≥ 0 → det < 0`);
       - With slow adaptation (`τ_E < τ_A`) and `g_A > τ_E / (τ_A - τ_E)`, the bistability
         threshold rises to `1 + g_A` while the Hopf threshold `w_H = 1 + (τ_E / τ_A)(1 + g_A)`
         opens a strictly positive oscillatory window `(w_H, 1 + g_A)` (`tr > 0, det > 0`),
         explaining the replacement of `bi` by `LC_aE` in Figs. 2c and 3. -/
theorem solution_ei_and_adaptation_bifurcations :
    (∀ tauE tauI wEE wEI wIE wII : ℝ,
      0 < tauE → 0 < tauI → 0 ≤ wEI → 0 ≤ wIE → 0 ≤ wII →
      (wEE < 1 → eiJacTrace tauE tauI wEE wII < 0 ∧ 0 < eiJacDet tauE tauI wEE wEI wIE wII) ∧
      (wEE ≤ 1 → 0 < wEI * wIE →
        eiJacTrace tauE tauI wEE wII < 0 ∧ 0 < eiJacDet tauE tauI wEE wEI wIE wII) ∧
      (eiJacDet tauE tauI wEE wEI wIE wII = 0 ↔ wEE = 1 + (wEI * wIE) / (1 + wII)) ∧
      (eiJacTrace tauE tauI wEE wII = 0 ↔ wEE = 1 + (tauE / tauI) * (1 + wII)) ∧
      (eiJacDet tauE tauI (1 + (tauE / tauI) * (1 + wII)) wEI wIE wII =
        (wEI * wIE - (tauE / tauI) * (1 + wII) ^ 2) / (tauE * tauI)) ∧
      (0 < eiJacDet tauE tauI (1 + (tauE / tauI) * (1 + wII)) wEI wIE wII ↔
        (tauE / tauI) * (1 + wII) ^ 2 < wEI * wIE) ∧
      (1 + (tauE / tauI) * (1 + wII) < 1 + (wEI * wIE) / (1 + wII) ↔
        (tauE / tauI) * (1 + wII) ^ 2 < wEI * wIE)) ∧
    (∀ tauE tauA wE gA : ℝ, 0 < tauE → 0 < tauA →
      eaJacDet tauE tauA wE gA = (1 + gA - wE) / (tauE * tauA) ∧
      (eaJacDet tauE tauA wE gA < 0 ↔ 1 + gA < wE) ∧
      (0 ≤ eaJacTrace tauE tauA wE 0 → eaJacDet tauE tauA wE 0 < 0)) ∧
    (∀ tauE tauA gA : ℝ, 0 < tauE → tauE < tauA → tauE / (tauA - tauE) < gA →
      let wH := 1 + (tauE / tauA) * (1 + gA)
      1 < wH ∧ wH < 1 + gA ∧
      eaJacTrace tauE tauA wH gA = 0 ∧
      0 < eaJacDet tauE tauA wH gA ∧
      ∀ wE : ℝ, wH < wE → wE < 1 + gA →
        0 < eaJacTrace tauE tauA wE gA ∧ 0 < eaJacDet tauE tauA wE gA) := by
  refine ⟨?_, ?_, ?_⟩
  · intro tauE tauI wEE wEI wIE wII htE htI hwEI hwIE hwII
    have htE_ne : tauE ≠ 0 := ne_of_gt htE
    have htI_ne : tauI ≠ 0 := ne_of_gt htI
    have hden_pos : 0 < tauE * tauI := by positivity
    have h1wII_pos : 0 < 1 + wII := by linarith
    have h1wII_ne : 1 + wII ≠ 0 := ne_of_gt h1wII_pos
    have hHopfDet :
        eiJacDet tauE tauI (1 + (tauE / tauI) * (1 + wII)) wEI wIE wII =
          (wEI * wIE - (tauE / tauI) * (1 + wII) ^ 2) / (tauE * tauI) := by
      unfold eiJacDet
      field_simp [htE_ne, htI_ne]
      ring
    refine ⟨?_, ?_, ?_, ?_, hHopfDet, ?_, ?_⟩
    · intro hlt
      unfold eiJacTrace eiJacDet
      constructor
      · have h1 : (wEE - 1) / tauE < 0 := div_neg_of_neg_of_pos (by linarith) htE
        have h2 : 0 < (1 + wII) / tauI := div_pos h1wII_pos htI
        linarith
      · apply div_pos _ hden_pos
        have h1 : 0 < (1 - wEE) * (1 + wII) := mul_pos (by linarith) h1wII_pos
        have h2 : 0 ≤ wEI * wIE := mul_nonneg hwEI hwIE
        linarith
    · intro hle hprod
      unfold eiJacTrace eiJacDet
      constructor
      · have h1 : (wEE - 1) / tauE ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htE)
        have h2 : 0 < (1 + wII) / tauI := div_pos h1wII_pos htI
        linarith
      · apply div_pos _ hden_pos
        have h1 : 0 ≤ (1 - wEE) * (1 + wII) := mul_nonneg (by linarith) (le_of_lt h1wII_pos)
        linarith
    · unfold eiJacDet
      rw [div_eq_zero_iff]
      simp only [ne_of_gt hden_pos, or_false]
      constructor
      · intro h
        have h1 : (wEE - 1) * (1 + wII) = wEI * wIE := by linarith
        have h2 : wEE - 1 = wEI * wIE / (1 + wII) := (eq_div_iff h1wII_ne).mpr h1
        linarith
      · intro h
        rw [h]
        field_simp [h1wII_ne]
        ring
    · unfold eiJacTrace
      constructor
      · intro h
        have h1 : (wEE - 1) / tauE = (1 + wII) / tauI := by linarith
        have h2 : wEE - 1 = tauE / tauI * (1 + wII) := by
          have := (div_eq_div_iff htE_ne htI_ne).mp h1
          field_simp [htI_ne]
          linarith
        linarith
      · intro h
        rw [h]
        field_simp [htE_ne, htI_ne]
        ring
    · rw [hHopfDet, div_pos_iff_of_pos_right hden_pos]
      constructor <;> intro h <;> linarith
    · constructor
      · intro h
        have h1 : tauE / tauI * (1 + wII) < wEI * wIE / (1 + wII) := by linarith
        have h2 := (lt_div_iff₀ h1wII_pos).mp h1
        nlinarith
      · intro h
        have h1 : tauE / tauI * (1 + wII) * (1 + wII) < wEI * wIE := by nlinarith
        have h2 := (lt_div_iff₀ h1wII_pos).mpr h1
        linarith
  · intro tauE tauA wE gA htE htA
    have hden_pos : 0 < tauE * tauA := by positivity
    have hdet : eaJacDet tauE tauA wE gA = (1 + gA - wE) / (tauE * tauA) := by
      unfold eaJacDet; ring
    refine ⟨hdet, ?_, ?_⟩
    · rw [hdet, div_neg_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
      · intro h; right; exact ⟨by linarith, hden_pos⟩
    · intro htr
      unfold eaJacTrace at htr
      have h1 : 1 / tauA ≤ (wE - 1) / tauE := by linarith
      have h2 : 0 < (wE - 1) / tauE := lt_of_lt_of_le (div_pos one_pos htA) h1
      have hwE : 1 < wE := by
        have := (div_pos_iff_of_pos_right htE).mp h2
        linarith
      unfold eaJacDet
      have hnum : (1 - wE) * (1 + 0) + wE * 0 = 1 - wE := by ring
      rw [hnum]
      exact div_neg_of_neg_of_pos (by linarith) hden_pos
  · intro tauE tauA gA htE hlt hgA
    have htA : 0 < tauA := lt_trans htE hlt
    have htE_ne : tauE ≠ 0 := ne_of_gt htE
    have htA_ne : tauA ≠ 0 := ne_of_gt htA
    have hdiff : 0 < tauA - tauE := by linarith
    have hgA_mul : tauE < gA * (tauA - tauE) := (div_lt_iff₀ hdiff).mp hgA
    have hgA_pos : 0 < gA := by nlinarith
    have hden_pos : 0 < tauE * tauA := by positivity
    dsimp only
    have h1_lt : 1 < 1 + tauE / tauA * (1 + gA) := by
      have : 0 < tauE / tauA * (1 + gA) := by positivity
      linarith
    have h_lt_sn : 1 + tauE / tauA * (1 + gA) < 1 + gA := by
      have h1 : tauE * (1 + gA) < gA * tauA := by linarith
      have h2 : tauE / tauA * (1 + gA) < gA := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ htA]
        linarith
      linarith
    refine ⟨h1_lt, h_lt_sn, ?_, ?_, ?_⟩
    · unfold eaJacTrace
      field_simp [htE_ne, htA_ne]
      ring
    · unfold eaJacDet
      have hnum : (1 - (1 + tauE / tauA * (1 + gA))) * (1 + gA) +
          (1 + tauE / tauA * (1 + gA)) * gA = gA - tauE / tauA * (1 + gA) := by ring
      rw [hnum]
      exact div_pos (by linarith) hden_pos
    · intro wE hlo hhi
      constructor
      · unfold eaJacTrace
        have h1 : (1 + gA) / tauA < (wE - 1) / tauE := by
          rw [div_lt_div_iff₀ htA htE]
          have h2 : tauE / tauA * (1 + gA) < wE - 1 := by linarith
          have h2' : tauE * (1 + gA) / tauA < wE - 1 := by
            rw [mul_div_right_comm]; exact h2
          have h4 : tauE * (1 + gA) < (wE - 1) * tauA := (div_lt_iff₀ htA).mp h2'
          linarith
        linarith
      · unfold eaJacDet
        have hnum : (1 - wE) * (1 + gA) + wE * gA = 1 + gA - wE := by ring
        rw [hnum]
        exact div_pos (by linarith) hden_pos

/-! ### Theorem 6: Kuramoto Order Parameter & Eq. (23) Instantaneous Phase Audit (Eqs. 22–23) -/

/-- **Theorem 6 (Two-oscillator Kuramoto identity, constant-lag invariance, and Erratum 6 in
    Eq. 23 instantaneous phase)**:
    1. For `N_osc = 2`, Eq. (22) simplifies identically to `R = |cos((Φ_1 - Φ_2)/2)| ∈ [0, 1]`,
       attaining `R = 1` iff `Φ_1 - Φ_2 ∈ 2π ℤ` (zero-lag sync) and `R = 0` iff
       `Φ_1 - Φ_2 ∈ π + 2π ℤ` (anti-phase); any constant phase lag gives constant `R(t)`.
    2. **Erratum 6 (Eq. 23)**: published backward-period phase `2π (t - t_n)/(t_n - t_{n-1})`
       strictly exceeds `2π` whenever the current inter-peak interval exceeds the previous one
       (`t_{n+1} - t_n > t_n - t_{n-1}`), violating the stated codomain `Φ_j ∈ [0, 2π)`.
       The repaired enclosing-interval formula `2π (t - t_n)/(t_{n+1} - t_n)` maps `[t_n, t_{n+1})`
       onto `[0, 2π)` for every strictly increasing peak sequence. -/
theorem solution_kuramoto_phase_locking_and_eq23_erratum :
    (∀ phi1 phi2 : ℝ,
      kuramotoTwo phi1 phi2 = |Real.cos ((phi1 - phi2) / 2)| ∧
      0 ≤ kuramotoTwo phi1 phi2 ∧ kuramotoTwo phi1 phi2 ≤ 1 ∧
      (kuramotoTwo phi1 phi2 = 1 ↔ ∃ k : ℤ, phi1 - phi2 = 2 * k * Real.pi) ∧
      (kuramotoTwo phi1 phi2 = 0 ↔ ∃ k : ℤ, phi1 - phi2 = Real.pi + 2 * k * Real.pi)) ∧
    (∀ phi1 phi2 phi1' phi2' : ℝ,
      phi1' - phi2' = phi1 - phi2 → kuramotoTwo phi1' phi2' = kuramotoTwo phi1 phi2) ∧
    (∀ tPrev tLast tNext t : ℝ,
      0 < tLast - tPrev → tLast - tPrev < tNext - tLast →
      tLast + (tLast - tPrev) < t → t < tNext →
      2 * Real.pi < phasePublished tPrev tLast t) ∧
    (∀ tLast tNext t : ℝ, tLast < tNext →
      ((tLast ≤ t ∧ t < tNext) ↔
        (0 ≤ phaseCorrected tLast tNext t ∧ phaseCorrected tLast tNext t < 2 * Real.pi))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro phi1 phi2
    have hcos : kuramotoTwo phi1 phi2 = |Real.cos ((phi1 - phi2) / 2)| := by
      unfold kuramotoTwo
      exact cos_half_norm_exp_add phi1 phi2
    refine ⟨hcos, ?_, ?_, ?_, ?_⟩
    · rw [hcos]; exact abs_nonneg _
    · rw [hcos]; exact Real.abs_cos_le_one _
    · rw [hcos, abs_cos_eq_one_iff]
      constructor
      · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; linarith
      · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; linarith
    · rw [hcos, abs_cos_eq_zero_iff]
      constructor
      · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; linarith
      · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; linarith
  · intro phi1 phi2 phi1' phi2' heq
    unfold kuramotoTwo
    rw [cos_half_norm_exp_add, cos_half_norm_exp_add, heq]
  · intro tPrev tLast tNext t hTprev _ ht_lo _
    unfold phasePublished
    have hgt1 : 1 < (t - tLast) / (tLast - tPrev) := by
      rw [one_lt_div hTprev]; linarith
    nlinarith
  · intro tLast tNext t hlt
    unfold phaseCorrected
    have hT : 0 < tNext - tLast := by linarith
    have h2pi : 0 < 2 * Real.pi := by linarith
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have : 0 ≤ (t - tLast) / (tNext - tLast) := div_nonneg (by linarith) (le_of_lt hT)
        nlinarith
      · have hlt1 : (t - tLast) / (tNext - tLast) < 1 := by
          rw [div_lt_one hT]; linarith
        nlinarith
    · rintro ⟨h1, h2⟩
      constructor
      · have hnn : 0 ≤ (t - tLast) / (tNext - tLast) := by nlinarith
        rcases div_nonneg_iff.mp hnn with ⟨ha, _⟩ | ⟨_, hb⟩
        · linarith
        · linarith
      · have hlt1 : (t - tLast) / (tNext - tLast) < 1 := by nlinarith
        have := (div_lt_one hT).mp hlt1
        linarith

/-! ### Theorem 7: Ball-and-Stick Electric Field Cable Transfer & EIF Impedance (Eqs. 24–30) -/

/-- **Theorem 7 (Ball-and-stick cable dispersion, hyperbolic BVP equivalence, DC Rall bound,
    EIF low-pass impedance & Eq. 26 `V_r` vs. `E_L` audit — Eqs. 24–30)**:
    1. **Exact complex cable dispersion (Eqs. 29–30)**: `z^2 = (α + i β)^2 = (g_m + i w c_m) / g_a`
       with `α ≥ √(g_m / g_a) > 0` and `β ≥ 0` (`β = 0` at DC `w = 0`).
    2. **Exact hyperbolic equivalence & cable BVP solution (Eqs. 25, 30)**: `U_BS` equals
       `-g_a (cosh(z l_d) - 1) / ((g_s + i w c_s) cosh(z l_d) + z g_a sinh(z l_d))`, and equals
       the exact somatic polarization `v(0) = A + B` of the ball-and-stick cable boundary-value
       problem `v'(l_d) = 1`, `g_a (v'(0) - 1) = (g_s + i w c_s) v(0)`.
    3. **Exact DC Rall electrotonic bound (`f = 0`)**: with space constant `λ = √(g_a / g_m)`,
       `0 < |U_BS(0)| < λ tanh(l_d / (2 λ)) < λ`.
    4. **EIF linearized impedance (Eq. 26)**: for `V_0 < V_T`, `0 < g_eff(V_0) < g_L`,
       `‖z_EIF(f)‖^2 = 1 / (g_eff(V_0)^2 + (2π C f)^2)` is strictly decreasing in `f ≥ 0`,
       `g_eff(V_T) = 0` (DC impedance divergence at rheobase), and Table 1's reset voltage
       `V_r = -70 mV < -65 mV = E_L` gives `g_eff(E_L) < g_eff(V_r)` (Eq. 26 notation audit). -/
theorem solution_electric_field_cable_transfer_and_eif_impedance :
    (∀ gm ga cm w : ℝ, 0 < gm → 0 < ga → 0 < cm → 0 ≤ w →
      (cableAlpha gm ga cm w) ^ 2 - (cableBeta gm ga cm w) ^ 2 = gm / ga ∧
      2 * cableAlpha gm ga cm w * cableBeta gm ga cm w = w * cm / ga ∧
      (cableZ gm ga cm w) ^ 2 = ((gm : ℂ) + Complex.I * (w : ℂ) * (cm : ℂ)) / (ga : ℂ) ∧
      Real.sqrt (gm / ga) ≤ cableAlpha gm ga cm w ∧
      0 ≤ cableBeta gm ga cm w ∧
      cableBeta gm ga cm 0 = 0 ∧
      cableAlpha gm ga cm 0 = Real.sqrt (gm / ga)) ∧
    (∀ (ga gs cs ld w : ℝ) (z : ℂ),
      ((gs : ℂ) + Complex.I * (w : ℂ) * (cs : ℂ)) * Complex.cosh (z * (ld : ℂ)) +
        z * (ga : ℂ) * Complex.sinh (z * (ld : ℂ)) ≠ 0 →
      cableDelta ga gs cs ld w z ≠ 0 ∧
      transferBS ga gs cs ld w z = transferBSHyperbolic ga gs cs ld w z) ∧
    (∀ (ga gs cs ld w : ℝ) (z A B : ℂ),
      z ≠ 0 →
      ((gs : ℂ) + Complex.I * (w : ℂ) * (cs : ℂ)) * Complex.cosh (z * (ld : ℂ)) +
        z * (ga : ℂ) * Complex.sinh (z * (ld : ℂ)) ≠ 0 →
      z * (A * Complex.exp (z * (ld : ℂ)) - B * Complex.exp (-z * (ld : ℂ))) = 1 →
      (ga : ℂ) * (z * (A - B) - 1) = ((gs : ℂ) + Complex.I * (w : ℂ) * (cs : ℂ)) * (A + B) →
      A + B = transferBSHyperbolic ga gs cs ld w z) ∧
    (∀ ga gs ld lam : ℝ, 0 < ga → 0 < gs → 0 < ld → 0 < lam →
      0 < transferBSDCMag ga gs ld lam ∧
      transferBSDCMag ga gs ld lam < lam * Real.tanh (ld / (2 * lam)) ∧
      lam * Real.tanh (ld / (2 * lam)) < lam) ∧
    (∀ gL dT VT V0 C : ℝ, 0 < gL → 0 < dT → 0 < C → V0 < VT →
      0 < eifEffCond gL dT VT V0 ∧
      eifEffCond gL dT VT V0 < gL ∧
      (∀ f : ℝ,
        ‖eifImpedance gL dT VT V0 C f‖ ^ 2 =
          1 / ((eifEffCond gL dT VT V0) ^ 2 + (2 * Real.pi * C * f) ^ 2)) ∧
      (∀ f1 f2 : ℝ, 0 ≤ f1 → f1 < f2 →
        ‖eifImpedance gL dT VT V0 C f2‖ < ‖eifImpedance gL dT VT V0 C f1‖)) ∧
    ((∀ gL dT VT : ℝ, eifEffCond gL dT VT VT = 0) ∧
      eifEffCond 10 (3 / 2) (-50) (-65) < eifEffCond 10 (3 / 2) (-50) (-70)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Complex cable dispersion z^2 = (g_m + i w c_m) / g_a
    intro gm ga cm w hgm hga hcm hw
    have hga_ne : ga ≠ 0 := ne_of_gt hga
    have hrad_nn : 0 ≤ gm ^ 2 + w ^ 2 * cm ^ 2 := by positivity
    have hgm_le_rad : gm ≤ Real.sqrt (gm ^ 2 + w ^ 2 * cm ^ 2) := by
      have h1 : gm = Real.sqrt (gm ^ 2) := (Real.sqrt_sq (le_of_lt hgm)).symm
      rw [h1]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have ha_nn : 0 ≤ (gm + Real.sqrt (gm ^ 2 + w ^ 2 * cm ^ 2)) / (2 * ga) := by
      apply div_nonneg <;> linarith
    have hb_nn : 0 ≤ (-gm + Real.sqrt (gm ^ 2 + w ^ 2 * cm ^ 2)) / (2 * ga) := by
      apply div_nonneg <;> linarith
    have hsqA : (cableAlpha gm ga cm w) ^ 2 =
        (gm + Real.sqrt (gm ^ 2 + w ^ 2 * cm ^ 2)) / (2 * ga) := by
      unfold cableAlpha; exact Real.sq_sqrt ha_nn
    have hsqB : (cableBeta gm ga cm w) ^ 2 =
        (-gm + Real.sqrt (gm ^ 2 + w ^ 2 * cm ^ 2)) / (2 * ga) := by
      unfold cableBeta; exact Real.sq_sqrt hb_nn
    have hdiff : (cableAlpha gm ga cm w) ^ 2 - (cableBeta gm ga cm w) ^ 2 = gm / ga := by
      rw [hsqA, hsqB]
      field_simp [hga_ne]
      ring
    have hprod : 2 * cableAlpha gm ga cm w * cableBeta gm ga cm w = w * cm / ga := by
      unfold cableAlpha cableBeta
      rw [mul_assoc, ← Real.sqrt_mul ha_nn]
      have hmul :
          (gm + Real.sqrt (gm ^ 2 + w ^ 2 * cm ^ 2)) / (2 * ga) *
            ((-gm + Real.sqrt (gm ^ 2 + w ^ 2 * cm ^ 2)) / (2 * ga)) =
            (w * cm / (2 * ga)) ^ 2 := by
        have hsq : Real.sqrt (gm ^ 2 + w ^ 2 * cm ^ 2) ^ 2 = gm ^ 2 + w ^ 2 * cm ^ 2 :=
          Real.sq_sqrt hrad_nn
        field_simp [hga_ne]
        nlinarith
      rw [hmul, Real.sqrt_sq (by positivity : 0 ≤ w * cm / (2 * ga))]
      field_simp [hga_ne]
    have hz2 : (cableZ gm ga cm w) ^ 2 =
        ((gm : ℂ) + Complex.I * (w : ℂ) * (cm : ℂ)) / (ga : ℂ) := by
      unfold cableZ
      apply Complex.ext
      · simp only [sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.div_ofReal_re, zero_mul, mul_zero, one_mul, add_zero, zero_add, sub_zero]
        have hre : cableAlpha gm ga cm w * cableAlpha gm ga cm w -
            cableBeta gm ga cm w * cableBeta gm ga cm w = gm / ga := by
          simpa [sq] using hdiff
        linarith
      · simp only [sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.div_ofReal_im, zero_mul, mul_zero, one_mul, add_zero, zero_add, sub_zero]
        linarith
    refine ⟨hdiff, hprod, hz2, ?_, ?_, ?_, ?_⟩
    · unfold cableAlpha
      apply Real.sqrt_le_sqrt
      have : gm / ga = (gm + gm) / (2 * ga) := by field_simp [hga_ne]; ring
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · unfold cableBeta; exact Real.sqrt_nonneg _
    · unfold cableBeta
      have h0 : Real.sqrt (gm ^ 2 + 0 ^ 2 * cm ^ 2) = gm := by
        simp [Real.sqrt_sq (le_of_lt hgm)]
      rw [h0]
      simp
    · unfold cableAlpha
      have h0 : Real.sqrt (gm ^ 2 + 0 ^ 2 * cm ^ 2) = gm := by
        simp [Real.sqrt_sq (le_of_lt hgm)]
      rw [h0]
      congr 1
      field_simp [hga_ne]
      ring
  · -- Part 2: Exact hyperbolic equivalence of U_BS (Eqs. 25 & 30)
    intro ga gs cs ld w z hden_hyp
    have hexp_ne : Complex.exp (z * (ld : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hexp_prod : Complex.exp (z * (ld : ℂ)) * Complex.exp (-2 * (ld : ℂ) * z) =
        Complex.exp (-(z * (ld : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1; ring
    have hmul_gam : (1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ)) * cableGamma ld z =
        Complex.cosh (z * (ld : ℂ)) := by
      unfold cableGamma
      rw [Complex.cosh]
      calc (1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ)) * (1 + Complex.exp (-2 * (ld : ℂ) * z))
          = (Complex.exp (z * (ld : ℂ)) +
              Complex.exp (z * (ld : ℂ)) * Complex.exp (-2 * (ld : ℂ) * z)) / 2 := by ring
        _ = (Complex.exp (z * (ld : ℂ)) + Complex.exp (-(z * (ld : ℂ)))) / 2 := by rw [hexp_prod]
    have hmul_2mgam : (1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ)) * (2 - cableGamma ld z) =
        Complex.sinh (z * (ld : ℂ)) := by
      unfold cableGamma
      rw [Complex.sinh]
      calc (1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ)) * (2 - (1 + Complex.exp (-2 * (ld : ℂ) * z)))
          = (Complex.exp (z * (ld : ℂ)) -
              Complex.exp (z * (ld : ℂ)) * Complex.exp (-2 * (ld : ℂ) * z)) / 2 := by ring
        _ = (Complex.exp (z * (ld : ℂ)) - Complex.exp (-(z * (ld : ℂ)))) / 2 := by rw [hexp_prod]
    have hmul_num : (1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ)) *
        ((ga : ℂ) * (2 * Complex.exp (-z * (ld : ℂ)) - cableGamma ld z)) =
        -((ga : ℂ) * (Complex.cosh (z * (ld : ℂ)) - 1)) := by
      have h1 : Complex.exp (z * (ld : ℂ)) * Complex.exp (-z * (ld : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have : z * (ld : ℂ) + -z * (ld : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero]
      calc (1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ)) *
            ((ga : ℂ) * (2 * Complex.exp (-z * (ld : ℂ)) - cableGamma ld z))
          = (ga : ℂ) * (Complex.exp (z * (ld : ℂ)) * Complex.exp (-z * (ld : ℂ)) -
              (1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ)) * cableGamma ld z) := by ring
        _ = (ga : ℂ) * (1 - Complex.cosh (z * (ld : ℂ))) := by rw [h1, hmul_gam]
        _ = -((ga : ℂ) * (Complex.cosh (z * (ld : ℂ)) - 1)) := by ring
    have hmul_den : (1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ)) * cableDelta ga gs cs ld w z =
        ((gs : ℂ) + Complex.I * (w : ℂ) * (cs : ℂ)) * Complex.cosh (z * (ld : ℂ)) +
          z * (ga : ℂ) * Complex.sinh (z * (ld : ℂ)) := by
      unfold cableDelta
      dsimp only
      calc (1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ)) *
            (cableGamma ld z * ((cs : ℂ) * (w : ℂ) * Complex.I + (gs : ℂ)) +
              z * (ga : ℂ) * (2 - cableGamma ld z))
          = ((gs : ℂ) + Complex.I * (w : ℂ) * (cs : ℂ)) *
              ((1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ)) * cableGamma ld z) +
            z * (ga : ℂ) *
              ((1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ)) * (2 - cableGamma ld z)) := by ring
        _ = ((gs : ℂ) + Complex.I * (w : ℂ) * (cs : ℂ)) * Complex.cosh (z * (ld : ℂ)) +
              z * (ga : ℂ) * Complex.sinh (z * (ld : ℂ)) := by rw [hmul_gam, hmul_2mgam]
    have hdelta_ne : cableDelta ga gs cs ld w z ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul_den
      exact hden_hyp hmul_den.symm
    refine ⟨hdelta_ne, ?_⟩
    unfold transferBS transferBSHyperbolic
    have hscale_ne : (1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) hexp_ne
    rw [div_eq_div_iff hdelta_ne hden_hyp]
    have hmul_eq :
        ((1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ))) *
          ((ga : ℂ) * (2 * Complex.exp (-z * (ld : ℂ)) - cableGamma ld z) *
            (((gs : ℂ) + Complex.I * (w : ℂ) * (cs : ℂ)) * Complex.cosh (z * (ld : ℂ)) +
              z * (ga : ℂ) * Complex.sinh (z * (ld : ℂ)))) =
        ((1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ))) *
          (-((ga : ℂ) * (Complex.cosh (z * (ld : ℂ)) - 1)) * cableDelta ga gs cs ld w z) := by
      calc ((1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ))) *
            ((ga : ℂ) * (2 * Complex.exp (-z * (ld : ℂ)) - cableGamma ld z) *
              (((gs : ℂ) + Complex.I * (w : ℂ) * (cs : ℂ)) * Complex.cosh (z * (ld : ℂ)) +
                z * (ga : ℂ) * Complex.sinh (z * (ld : ℂ))))
          = ((1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ)) *
              ((ga : ℂ) * (2 * Complex.exp (-z * (ld : ℂ)) - cableGamma ld z))) *
              (((gs : ℂ) + Complex.I * (w : ℂ) * (cs : ℂ)) * Complex.cosh (z * (ld : ℂ)) +
                z * (ga : ℂ) * Complex.sinh (z * (ld : ℂ))) := by ring
        _ = (-((ga : ℂ) * (Complex.cosh (z * (ld : ℂ)) - 1))) *
              ((1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ)) * cableDelta ga gs cs ld w z) := by
              rw [hmul_num, ← hmul_den]
        _ = ((1 / 2 : ℂ) * Complex.exp (z * (ld : ℂ))) *
              (-((ga : ℂ) * (Complex.cosh (z * (ld : ℂ)) - 1)) * cableDelta ga gs cs ld w z) := by
              ring
    exact mul_left_cancel₀ hscale_ne hmul_eq
  · -- Part 3: Ball-and-stick cable boundary-value problem verification
    intro ga gs cs ld w z A B hz hden_hyp hbc_end hbc_soma
    unfold transferBSHyperbolic
    rw [eq_div_iff hden_hyp]
    have hch : Complex.cosh (z * (ld : ℂ)) =
        (Complex.exp (z * (ld : ℂ)) + Complex.exp (-z * (ld : ℂ))) / 2 := by
      rw [Complex.cosh]; ring
    have hsh : Complex.sinh (z * (ld : ℂ)) =
        (Complex.exp (z * (ld : ℂ)) - Complex.exp (-z * (ld : ℂ))) / 2 := by
      rw [Complex.sinh]; ring
    have hrel : (A + B) * Complex.sinh (z * (ld : ℂ)) +
        (A - B) * Complex.cosh (z * (ld : ℂ)) =
        A * Complex.exp (z * (ld : ℂ)) - B * Complex.exp (-z * (ld : ℂ)) := by
      rw [hch, hsh]; ring
    have hAB_diff : z * (A - B) * Complex.cosh (z * (ld : ℂ)) =
        1 - z * (A + B) * Complex.sinh (z * (ld : ℂ)) := by
      have h1 := congrArg (fun u => z * u) hrel
      linear_combination h1 + hbc_end
    have h2 : (ga : ℂ) * (z * (A - B) * Complex.cosh (z * (ld : ℂ)) - Complex.cosh (z * (ld : ℂ))) =
        ((gs : ℂ) + Complex.I * (w : ℂ) * (cs : ℂ)) * (A + B) * Complex.cosh (z * (ld : ℂ)) := by
      linear_combination hbc_soma * Complex.cosh (z * (ld : ℂ))
    rw [hAB_diff] at h2
    have _ := hz
    linear_combination -h2
  · -- Part 4: Exact DC Rall electrotonic sensitivity bound
    intro ga gs ld lam hga hgs hld hlam
    have hx : 0 < ld / lam := div_pos hld hlam
    have hsh_pos : 0 < Real.sinh (ld / lam) := sinh_pos_of_pos hx
    have hch_pos : 0 < Real.cosh (ld / lam) := Real.cosh_pos (ld / lam)
    have hch_gt1 : 1 < Real.cosh (ld / lam) := by
      have hsq := Real.cosh_sq_sub_sinh_sq (ld / lam)
      nlinarith
    have hden_pos : 0 < gs * Real.cosh (ld / lam) + (ga / lam) * Real.sinh (ld / lam) := by
      positivity
    refine ⟨?_, ?_, ?_⟩
    · unfold transferBSDCMag
      exact div_pos (mul_pos hga (by linarith)) hden_pos
    · unfold transferBSDCMag
      have hhalf : ld / (2 * lam) = (ld / lam) / 2 := by ring
      rw [hhalf, ← tanh_half_eq_cosh_sub_one_div_sinh hx]
      have hrhs : lam * ((Real.cosh (ld / lam) - 1) / Real.sinh (ld / lam)) =
          (ga * (Real.cosh (ld / lam) - 1)) / ((ga / lam) * Real.sinh (ld / lam)) := by
        have hga_ne : ga ≠ 0 := ne_of_gt hga
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam
        have hsh_ne : Real.sinh (ld / lam) ≠ 0 := ne_of_gt hsh_pos
        field_simp [hga_ne, hlam_ne, hsh_ne]
      rw [hrhs]
      have hnum_pos : 0 < ga * (Real.cosh (ld / lam) - 1) := mul_pos hga (by linarith)
      have hd_lt : (ga / lam) * Real.sinh (ld / lam) <
          gs * Real.cosh (ld / lam) + (ga / lam) * Real.sinh (ld / lam) := by
        have : 0 < gs * Real.cosh (ld / lam) := mul_pos hgs hch_pos
        linarith
      exact div_lt_div_of_pos_left hnum_pos (by positivity) hd_lt
    · have ht := tanh_lt_one (ld / (2 * lam))
      nlinarith
  · -- Part 5: EIF impedance modulus & strict low-pass monotonicity
    intro gL dT VT V0 C hgL hdT hC hV0
    have hgeff_pos : 0 < eifEffCond gL dT VT V0 := by
      unfold eifEffCond
      have hu : (V0 - VT) / dT < 0 := div_neg_of_neg_of_pos (by linarith) hdT
      have hexp : Real.exp ((V0 - VT) / dT) < 1 := Real.exp_lt_one_iff.mpr hu
      nlinarith
    have hgeff_lt : eifEffCond gL dT VT V0 < gL := by
      unfold eifEffCond
      have hexp : 0 < Real.exp ((V0 - VT) / dT) := Real.exp_pos _
      nlinarith
    have hnorm_sq : ∀ f : ℝ,
        ‖eifImpedance gL dT VT V0 C f‖ ^ 2 =
          1 / ((eifEffCond gL dT VT V0) ^ 2 + (2 * Real.pi * C * f) ^ 2) := by
      intro f
      unfold eifImpedance
      rw [norm_div, norm_one, div_pow, one_pow]
      congr 1
      have hsq := Complex.sq_norm ((eifEffCond gL dT VT V0 : ℂ) + (2 * Real.pi * C * f : ℝ) * Complex.I)
      rw [hsq]
      simp [Complex.normSq_apply, sq]
    refine ⟨hgeff_pos, hgeff_lt, hnorm_sq, ?_⟩
    intro f1 f2 hf1 hlt
    have hsq_lt : ‖eifImpedance gL dT VT V0 C f2‖ ^ 2 < ‖eifImpedance gL dT VT V0 C f1‖ ^ 2 := by
      rw [hnorm_sq f2, hnorm_sq f1]
      have hpiC : 0 < 2 * Real.pi * C := by positivity
      have hd1 : 0 < (eifEffCond gL dT VT V0) ^ 2 + (2 * Real.pi * C * f1) ^ 2 := by positivity
      have hmul1 : 0 ≤ 2 * Real.pi * C * f1 := mul_nonneg (le_of_lt hpiC) hf1
      have hmul_lt : 2 * Real.pi * C * f1 < 2 * Real.pi * C * f2 :=
        mul_lt_mul_of_pos_left hlt hpiC
      have hd_lt : (eifEffCond gL dT VT V0) ^ 2 + (2 * Real.pi * C * f1) ^ 2 <
          (eifEffCond gL dT VT V0) ^ 2 + (2 * Real.pi * C * f2) ^ 2 := by
        nlinarith
      exact div_lt_div_of_pos_left one_pos hd1 hd_lt
    nlinarith [norm_nonneg (eifImpedance gL dT VT V0 C f1),
      norm_nonneg (eifImpedance gL dT VT V0 C f2)]
  · -- Part 6: Rheobase DC divergence & Eq. (26) V_r vs E_L notation audit
    constructor
    · intro gL dT VT
      unfold eifEffCond
      simp
    · unfold eifEffCond
      have hlt : ((-70 - -50) / (3 / 2 : ℝ)) < ((-65 - -50) / (3 / 2 : ℝ)) := by norm_num
      have hexp := Real.exp_lt_exp.mpr hlt
      linarith

end

end BioProblems.AdExElectricalStimMeanField
