import BioProblems.Statements.PotassiumNeuronElectrodeBifurcation

/-!
# Formal Proofs for Bifurcation of Neural Firing Patterns Driven by Potassium Dynamics
# and Neuron-Electrode Geometry During High-Frequency Stimulation

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites
covering Eqs. (1)-(2), Tables 1-3, Section 2.3 firing-pattern indices, slow-fast excitability
bifurcations, Rattay activating-function geometry, and verbatim published errata audited directly
against `PMC13124058.xml` for:

Yue Yuan, Junyang Zhang, Chen Wang, Hao Yan, Ning Zhang, Kun Zhang, Zheshan Guo, & Zhaoxiang Wang
(2026), *Bifurcation of neural firing patterns driven by potassium dynamics and neuron-electrode
geometry during high-frequency stimulation*, *PLOS Computational Biology* 22(4): e1014228,
DOI:10.1371/journal.pcbi.1014228, PMID:42048389, PMCID:PMC13124058.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, ZERO `native_decide`, and depend strictly on
standard Lean axioms `{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.PotassiumNeuronElectrodeBifurcation

noncomputable section

/-! ### Auxiliary Analytical Lemmas -/

private lemma hasDerivAt_pumpKFactor {KmK Ko : ℝ} (hden : Ko + KmK ≠ 0) :
    HasDerivAt (pumpKFactor KmK) (pumpKFactorDeriv KmK Ko) Ko := by
  unfold pumpKFactor pumpKFactorDeriv
  have h1 : HasDerivAt (fun x : ℝ => x) 1 Ko := hasDerivAt_id' Ko
  have h2 : HasDerivAt (fun x : ℝ => x + KmK) 1 Ko := (hasDerivAt_id' Ko).add_const KmK
  exact (HasDerivAt.div h1 h2 hden).congr_deriv (by ring)

private lemma hasDerivAt_pumpKFactorDeriv {KmK Ko : ℝ} (hden : Ko + KmK ≠ 0) :
    HasDerivAt (pumpKFactorDeriv KmK) (pumpKFactorSecondDeriv KmK Ko) Ko := by
  unfold pumpKFactorDeriv pumpKFactorSecondDeriv
  have hsq : HasDerivAt (fun x : ℝ => (x + KmK) ^ 2) (2 * (Ko + KmK)) Ko := by
    have h := HasDerivAt.pow ((hasDerivAt_id' Ko).add_const KmK) 2
    exact h.congr_deriv (by ring)
  have hpow : (Ko + KmK) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  exact (HasDerivAt.div (hasDerivAt_const Ko KmK) hsq hpow).congr_deriv (by field_simp [hden]; ring)

private lemma hasDerivAt_pumpVFactor {V : ℝ} (hden : V + 200 ≠ 0) :
    HasDerivAt pumpVFactor (pumpVFactorDeriv V) V := by
  unfold pumpVFactor pumpVFactorDeriv
  have h1 : HasDerivAt (fun x : ℝ => x + 150) 1 V := (hasDerivAt_id' V).add_const 150
  have h2 : HasDerivAt (fun x : ℝ => x + 200) 1 V := (hasDerivAt_id' V).add_const 200
  exact (HasDerivAt.div h1 h2 hden).congr_deriv (by ring)

private lemma hasDerivAt_naInactivation {Vh kh V : ℝ} (hkh : kh ≠ 0) :
    HasDerivAt (naInactivationInf Vh kh) (naInactivationDeriv Vh kh V) V := by
  unfold naInactivationInf naInactivationDeriv
  have hlin : HasDerivAt (fun x : ℝ => (x - Vh) / kh) (1 / kh) V :=
    ((hasDerivAt_id' V).sub_const Vh).div_const kh
  have hexp : HasDerivAt (fun x : ℝ => Real.exp ((x - Vh) / kh))
      (Real.exp ((V - Vh) / kh) * (1 / kh)) V :=
    HasDerivAt.exp hlin
  have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp ((x - Vh) / kh))
      (Real.exp ((V - Vh) / kh) * (1 / kh)) V :=
    (hexp.const_add 1)
  have hpos : 1 + Real.exp ((V - Vh) / kh) ≠ 0 := by linarith [Real.exp_pos ((V - Vh) / kh)]
  exact (HasDerivAt.div (hasDerivAt_const V (1 : ℝ)) hden hpos).congr_deriv
    (by unfold naInactivationInf; field_simp [hpos, hkh]; ring)

private lemma hasDerivAt_pointSourcePotential {Istim sigma dPerp y0 y : ℝ} (hd : 0 < dPerp) :
    HasDerivAt (pointSourcePotential Istim sigma dPerp y0)
      (pointSourcePotentialDeriv Istim sigma dPerp y0 y) y := by
  have hs : 0 < dPerp ^ 2 + (y - y0) ^ 2 := by positivity
  have hs_ne : dPerp ^ 2 + (y - y0) ^ 2 ≠ 0 := ne_of_gt hs
  have hinner : HasDerivAt (fun u : ℝ => dPerp ^ 2 + (u - y0) ^ 2) (2 * (y - y0)) y := by
    have h1 := (HasDerivAt.pow ((hasDerivAt_id' y).sub_const y0) 2).const_add (dPerp ^ 2)
    exact h1.congr_deriv (by ring)
  have hrpow : HasDerivAt (fun u : ℝ => (dPerp ^ 2 + (u - y0) ^ 2) ^ (-(1 : ℝ) / 2))
      ((-(1 : ℝ) / 2) * (dPerp ^ 2 + (y - y0) ^ 2) ^ (-(1 : ℝ) / 2 - 1) * (2 * (y - y0))) y :=
    (hinner.rpow_const (p := -(1 : ℝ) / 2) (Or.inl hs_ne)).congr_deriv (by ring)
  have hscaled := hrpow.const_mul (Istim / (4 * Real.pi * sigma))
  have hfn : (fun u : ℝ => Istim / (4 * Real.pi * sigma) *
      (dPerp ^ 2 + (u - y0) ^ 2) ^ (-(1 : ℝ) / 2)) =
      pointSourcePotential Istim sigma dPerp y0 := by
    funext u
    have hu : 0 ≤ dPerp ^ 2 + (u - y0) ^ 2 := by positivity
    unfold pointSourcePotential
    rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hu]
    ring
  rw [hfn] at hscaled
  refine hscaled.congr_deriv ?_
  unfold pointSourcePotentialDeriv
  rw [show -(1 : ℝ) / 2 - 1 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hs)]
  ring

private lemma hasDerivAt_pointSourcePotentialDeriv {Istim sigma dPerp y0 y : ℝ} (hd : 0 < dPerp) :
    HasDerivAt (pointSourcePotentialDeriv Istim sigma dPerp y0)
      (activatingFunction Istim sigma dPerp y0 y) y := by
  have hs : 0 < dPerp ^ 2 + (y - y0) ^ 2 := by positivity
  have hs_ne : dPerp ^ 2 + (y - y0) ^ 2 ≠ 0 := ne_of_gt hs
  have hinner : HasDerivAt (fun u : ℝ => dPerp ^ 2 + (u - y0) ^ 2) (2 * (y - y0)) y := by
    have h1 := (HasDerivAt.pow ((hasDerivAt_id' y).sub_const y0) 2).const_add (dPerp ^ 2)
    exact h1.congr_deriv (by ring)
  have hnum : HasDerivAt (fun u : ℝ => u - y0) 1 y := (hasDerivAt_id' y).sub_const y0
  have hden : HasDerivAt (fun u : ℝ => (dPerp ^ 2 + (u - y0) ^ 2) ^ (-(3 : ℝ) / 2))
      ((-(3 : ℝ) / 2) * (dPerp ^ 2 + (y - y0) ^ 2) ^ (-(3 : ℝ) / 2 - 1) * (2 * (y - y0))) y :=
    (hinner.rpow_const (p := -(3 : ℝ) / 2) (Or.inl hs_ne)).congr_deriv (by ring)
  have hprod : HasDerivAt (fun u : ℝ => -(Istim / (4 * Real.pi * sigma)) *
      ((u - y0) * (dPerp ^ 2 + (u - y0) ^ 2) ^ (-(3 : ℝ) / 2)))
      (-(Istim / (4 * Real.pi * sigma)) *
        (1 * (dPerp ^ 2 + (y - y0) ^ 2) ^ (-(3 : ℝ) / 2) +
          (y - y0) * (-(3 : ℝ) / 2 * (dPerp ^ 2 + (y - y0) ^ 2) ^ (-(3 : ℝ) / 2 - 1) * (2 * (y - y0))))) y :=
    (HasDerivAt.fun_mul hnum hden).const_mul (-(Istim / (4 * Real.pi * sigma)))
  have hfn : (fun u : ℝ => -(Istim / (4 * Real.pi * sigma)) *
      ((u - y0) * (dPerp ^ 2 + (u - y0) ^ 2) ^ (-(3 : ℝ) / 2))) =
      pointSourcePotentialDeriv Istim sigma dPerp y0 := by
    funext u
    have hu : 0 ≤ dPerp ^ 2 + (u - y0) ^ 2 := by positivity
    unfold pointSourcePotentialDeriv
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hu]
    ring
  rw [hfn] at hprod
  refine hprod.congr_deriv ?_
  unfold activatingFunction
  have hpow_split : (dPerp ^ 2 + (y - y0) ^ 2) ^ ((5 : ℝ) / 2) =
      (dPerp ^ 2 + (y - y0) ^ 2) ^ ((3 : ℝ) / 2) * (dPerp ^ 2 + (y - y0) ^ 2) := by
    rw [show (5 : ℝ) / 2 = (3 : ℝ) / 2 + 1 by norm_num, Real.rpow_add hs, Real.rpow_one]
  rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
      show -((3 : ℝ) / 2) - 1 = -((5 : ℝ) / 2) by ring,
      Real.rpow_neg (le_of_lt hs), Real.rpow_neg (le_of_lt hs), hpow_split]
  have hp3 : (dPerp ^ 2 + (y - y0) ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hs _)
  field_simp [hp3, hs_ne]
  ring

private lemma exp_pow_eq (n : ℕ) (x : ℝ) : (Real.exp x) ^ n = Real.exp ((n : ℝ) * x) := by
  rw [← Real.exp_nat_mul]

private def twoScaleSeq (p : ℕ) (s L : ℝ) : Fin (p + 1) → ℝ :=
  fun i => if i.val < p then s else L

private lemma twoScaleSeq_mean (p : ℕ) (s L : ℝ) :
    isiMean (twoScaleSeq p s L) = twoScaleMean p s L := by
  unfold isiMean twoScaleMean twoScaleSeq
  rw [Fin.sum_univ_castSucc]
  have hsum : ∑ i : Fin p, (if (Fin.castSucc i).val < p then s else L) = (p : ℝ) * s := by
    simp
  rw [hsum]
  simp [Nat.cast_add, Nat.cast_one]

private lemma twoScaleSeq_var (p : ℕ) (s L : ℝ) :
    isiVar (twoScaleSeq p s L) = twoScaleVar p s L := by
  unfold isiVar twoScaleVar
  rw [twoScaleSeq_mean]
  unfold twoScaleSeq twoScaleMean
  rw [Fin.sum_univ_castSucc]
  have hsum : ∑ i : Fin p, ((if (Fin.castSucc i).val < p then s else L) -
      ((p : ℝ) * s + L) / ((p : ℝ) + 1)) ^ 2 =
      (p : ℝ) * (s - ((p : ℝ) * s + L) / ((p : ℝ) + 1)) ^ 2 := by
    simp
  rw [hsum]
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  field_simp [hp1]
  ring

/-! ### Suite 1: Peri-Axonal Fick Diffusion, Annular Geometry & Verbatim Erratum 1 (`Eq. 1`) -/

/-- **Theorem 1 (Peri-Axonal Fick Diffusion, Lyapunov Dissipation, Annular Geometry & Verbatim Erratum 1)**:
    Proves:
    (a) Exact sign opposition `J_verbatim = -Phi_Fick`: for outward negative concentration gradient
        `gradK < 0`, physical Fickian flux is strictly outward (`> 0`) whereas verbatim Eq. (1)
        (`J = D A d[K+]_o/dx`) is strictly anti-diffusive (`< 0`);
    (b) Physically signed clearance `K_true(t) = K_bath + (K_0 - K_bath) exp(-k_d t)` solves
        `dK/dt = -k_d (K - K_bath)`, strictly dissipates quadratic Lyapunov energy
        `dE/dt = -k_d (K - K_bath)^2 < 0`, stays strictly above `K_bath`, and converges to `K_bath`;
    (c) **Verbatim Erratum 1 Counterexample**: substituting literal Eq. (1) without minus sign solves
        `dK_verb/dt = +k_d (K_verb - K_bath)`, strictly increases Lyapunov energy (`dE/dt > 0`),
        and blows up to `+infty` (`Filter.atTop`) for every `K_0 > K_bath`;
    (d) Exact annular cross-section factorization `A_ann(d, w) = pi w (d + w) > 0` with strict
        monotonicity in both diameter `d` and peri-axonal width `w`. -/
theorem solution_1_fick_diffusion_lyapunov_and_erratum1
    {D A Vshell dx gradK Kbath K0 : ℝ}
    (hD : 0 < D) (hA : 0 < A) (hV : 0 < Vshell) (hdx : 0 < dx)
    (hgrad : gradK < 0) (hK0 : Kbath < K0) :
    let kd := diffusionClearanceRate D A Vshell dx
    (fickRateVerbatim D A gradK = -fickRateTrue D A gradK ∧
     0 < fickRateTrue D A gradK ∧
     fickRateVerbatim D A gradK < 0) ∧
    (0 < kd ∧
     (∀ t : ℝ, HasDerivAt (potassiumClearanceTraj Kbath K0 kd)
       (-(kd * (potassiumClearanceTraj Kbath K0 kd t - Kbath))) t) ∧
     (∀ t : ℝ, HasDerivAt (fun u => diffusionLyapunov Kbath (potassiumClearanceTraj Kbath K0 kd u))
       (-(kd * (potassiumClearanceTraj Kbath K0 kd t - Kbath) ^ 2)) t) ∧
     (∀ t : ℝ, Kbath < potassiumClearanceTraj Kbath K0 kd t) ∧
     Filter.Tendsto (potassiumClearanceTraj Kbath K0 kd) Filter.atTop (nhds Kbath)) ∧
    ((∀ t : ℝ, HasDerivAt (potassiumVerbatimTraj Kbath K0 kd)
       (kd * (potassiumVerbatimTraj Kbath K0 kd t - Kbath)) t) ∧
     (∀ t : ℝ, HasDerivAt (fun u => diffusionLyapunov Kbath (potassiumVerbatimTraj Kbath K0 kd u))
       (kd * (potassiumVerbatimTraj Kbath K0 kd t - Kbath) ^ 2) t) ∧
     (∀ t : ℝ, 0 < kd * (potassiumVerbatimTraj Kbath K0 kd t - Kbath) ^ 2) ∧
     Filter.Tendsto (potassiumVerbatimTraj Kbath K0 kd) Filter.atTop Filter.atTop) ∧
    (∀ d w : ℝ, annularArea d w = Real.pi * w * (d + w)) ∧
    (∀ d1 d2 w1 w2 : ℝ, 0 < d1 → d1 < d2 → 0 < w1 → w1 < w2 →
      annularArea d1 w1 < annularArea d2 w1 ∧ annularArea d1 w1 < annularArea d1 w2) := by
  intro kd
  have hkd : 0 < kd := div_pos (mul_pos hD hA) (mul_pos hV hdx)
  have hdiff : 0 < K0 - Kbath := sub_pos.mpr hK0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold fickRateTrue fickRateVerbatim
    refine ⟨by ring, ?_, ?_⟩
    · nlinarith [mul_pos hD hA]
    · nlinarith [mul_pos hD hA]
  · refine ⟨hkd, ?_, ?_, ?_, ?_⟩
    · intro t
      unfold potassiumClearanceTraj
      have h1 : HasDerivAt (fun u : ℝ => -(kd * u)) (-kd) t := by
        simpa [neg_mul] using ((hasDerivAt_id' t).const_mul (-kd))
      have h2 := (HasDerivAt.exp h1).const_mul (K0 - Kbath)
      exact (h2.const_add Kbath).congr_deriv (by ring)
    · intro t
      have htraj : HasDerivAt (potassiumClearanceTraj Kbath K0 kd)
          (-(kd * (potassiumClearanceTraj Kbath K0 kd t - Kbath))) t := by
        unfold potassiumClearanceTraj
        have h1 : HasDerivAt (fun u : ℝ => -(kd * u)) (-kd) t := by
          simpa [neg_mul] using ((hasDerivAt_id' t).const_mul (-kd))
        have h2 := (HasDerivAt.exp h1).const_mul (K0 - Kbath)
        exact (h2.const_add Kbath).congr_deriv (by ring)
      unfold diffusionLyapunov
      exact ((HasDerivAt.pow (htraj.sub_const Kbath) 2).const_mul ((1 : ℝ) / 2)).congr_deriv (by ring)
    · intro t
      unfold potassiumClearanceTraj
      have hexp : 0 < Real.exp (-(kd * t)) := Real.exp_pos _
      nlinarith
    · unfold potassiumClearanceTraj
      have hneg : Filter.Tendsto (fun t : ℝ => -(kd * t)) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop hkd)
      have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-(kd * t))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hneg
      have hmul := hexp.const_mul (K0 - Kbath)
      simpa using (tendsto_const_nhds (x := Kbath)).add hmul
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      unfold potassiumVerbatimTraj
      have h1 : HasDerivAt (fun u : ℝ => kd * u) kd t := by
        simpa using (hasDerivAt_id' t).const_mul kd
      have h2 := (HasDerivAt.exp h1).const_mul (K0 - Kbath)
      exact (h2.const_add Kbath).congr_deriv (by ring)
    · intro t
      have htraj : HasDerivAt (potassiumVerbatimTraj Kbath K0 kd)
          (kd * (potassiumVerbatimTraj Kbath K0 kd t - Kbath)) t := by
        unfold potassiumVerbatimTraj
        have h1 : HasDerivAt (fun u : ℝ => kd * u) kd t := by
          simpa using (hasDerivAt_id' t).const_mul kd
        have h2 := (HasDerivAt.exp h1).const_mul (K0 - Kbath)
        exact (h2.const_add Kbath).congr_deriv (by ring)
      unfold diffusionLyapunov
      exact ((HasDerivAt.pow (htraj.sub_const Kbath) 2).const_mul ((1 : ℝ) / 2)).congr_deriv (by ring)
    · intro t
      unfold potassiumVerbatimTraj
      have hpos : 0 < (K0 - Kbath) * Real.exp (kd * t) := mul_pos hdiff (Real.exp_pos _)
      have hsub : Kbath + (K0 - Kbath) * Real.exp (kd * t) - Kbath =
          (K0 - Kbath) * Real.exp (kd * t) := by ring
      rw [hsub]
      positivity
    · unfold potassiumVerbatimTraj
      have hmul : Filter.Tendsto (fun t : ℝ => kd * t) Filter.atTop Filter.atTop :=
        Filter.tendsto_id.const_mul_atTop hkd
      have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (kd * t)) Filter.atTop Filter.atTop :=
        Real.tendsto_exp_atTop.comp hmul
      have hscale : Filter.Tendsto (fun t : ℝ => (K0 - Kbath) * Real.exp (kd * t))
          Filter.atTop Filter.atTop :=
        hexp.const_mul_atTop hdiff
      exact Filter.tendsto_atTop_add_const_left Filter.atTop Kbath hscale
  · intro d w
    unfold annularArea
    ring
  · intro d1 d2 w1 w2 hd1 hd12 hw1 hw12
    have hpi : 0 < Real.pi := Real.pi_pos
    have hf : ∀ d w : ℝ, annularArea d w = Real.pi * w * (d + w) := fun d w => by
      unfold annularArea; ring
    rw [hf, hf, hf]
    constructor
    · nlinarith [mul_pos hpi hw1]
    · have hlt : w1 * (d1 + w1) < w2 * (d1 + w2) := by nlinarith
      have hmul := mul_lt_mul_of_pos_left hlt hpi
      linarith

/-! ### Suite 2: Na+/K+ ATPase Pump Kinetics & Verbatim Erratum 2 (`Eq. 2`, `Table 3`) -/

/-- **Theorem 2 (Na+/K+ ATPase Pump Kinetics, Concavity & Verbatim Erratum 2 Voltage Singularity)**:
    Proves:
    (a) Strict physiological bounds `0 < f_K, f_Na, f_V < 1` and `0 < I_NaK < I_NaKmax` for all
        `K_o > 0, Na_i > 0, V > -150 mV`, with exact half-saturation `f_K(KmK) = f_Na(KmNa) = 1/2`;
    (b) Exact `HasDerivAt` first and second derivatives of `f_K` (`f_K' > 0`, `f_K'' < 0`
        diminishing-returns concavity), exact `HasDerivAt` and partial fraction
        `f_V(V) = 1 - 50 / (V + 200)` (`f_V' > 0`), and strict monotonicity of `f_K`, `f_Na`, `f_V`;
    (c) 2:3 electrogenic stoichiometry (`pumpNaExportCurrent - pumpKImportCurrent = I_NaK`);
    (d) **Verbatim Erratum 2 Counterexamples**: `f_V(-150) = 0`, strict pump sign inversion
        (`I_NaK < 0`, anti-clearance `K+` export) on `(-200, -150) mV` with `f_V(-175) = -1`,
        and unbounded pole blow-up at `V = -200 mV` (`f_V(V) > 1` for all `V < -200`, exceeding
        any positive bound `M` on both sides of `-200 mV`). -/
theorem solution_2_nak_pump_kinetics_and_erratum2
    {INaKmax KmK KmNa Ko Nai V : ℝ}
    (hmax : 0 < INaKmax) (hKmK : 0 < KmK) (hKmNa : 0 < KmNa)
    (hKo : 0 < Ko) (hNai : 0 < Nai) (hV : -150 < V) :
    (0 < pumpKFactor KmK Ko ∧ pumpKFactor KmK Ko < 1 ∧
     0 < pumpNaFactor KmNa Nai ∧ pumpNaFactor KmNa Nai < 1 ∧
     0 < pumpVFactor V ∧ pumpVFactor V < 1 ∧
     0 < pumpCurrentNaK INaKmax KmK KmNa Ko Nai V ∧
     pumpCurrentNaK INaKmax KmK KmNa Ko Nai V < INaKmax) ∧
    (pumpKFactor KmK KmK = (1 : ℝ) / 2 ∧ pumpNaFactor KmNa KmNa = (1 : ℝ) / 2) ∧
    (HasDerivAt (pumpKFactor KmK) (pumpKFactorDeriv KmK Ko) Ko ∧
     0 < pumpKFactorDeriv KmK Ko ∧
     HasDerivAt (pumpKFactorDeriv KmK) (pumpKFactorSecondDeriv KmK Ko) Ko ∧
     pumpKFactorSecondDeriv KmK Ko < 0 ∧
     HasDerivAt pumpVFactor (pumpVFactorDeriv V) V ∧
     0 < pumpVFactorDeriv V ∧
     pumpVFactor V = 1 - 50 / (V + 200)) ∧
    (StrictMonoOn (pumpKFactor KmK) (Set.Ioi 0) ∧
     StrictMonoOn (pumpNaFactor KmNa) (Set.Ioi 0) ∧
     StrictMonoOn pumpVFactor (Set.Ioi (-200))) ∧
    (pumpNaExportCurrent (pumpCurrentNaK INaKmax KmK KmNa Ko Nai V) -
      pumpKImportCurrent (pumpCurrentNaK INaKmax KmK KmNa Ko Nai V) =
      pumpCurrentNaK INaKmax KmK KmNa Ko Nai V) ∧
    (pumpVFactor (-150) = 0 ∧
     pumpVFactor (-175) = -1 ∧
     (∀ Vneg : ℝ, -200 < Vneg → Vneg < -150 →
       pumpVFactor Vneg < 0 ∧ pumpCurrentNaK INaKmax KmK KmNa Ko Nai Vneg < 0) ∧
     (∀ Vsup : ℝ, Vsup < -200 → 1 < pumpVFactor Vsup) ∧
     (∀ M : ℝ, 0 < M →
       (∃ Vp : ℝ, -200 < Vp ∧ pumpVFactor Vp < -M) ∧
       (∃ Vm : ℝ, Vm < -200 ∧ M < pumpVFactor Vm))) := by
  have hKden : 0 < Ko + KmK := by linarith
  have hKpos : 0 < pumpKFactor KmK Ko := div_pos hKo hKden
  have hKlt1 : pumpKFactor KmK Ko < 1 := (div_lt_one hKden).mpr (by linarith)
  have hNa1 : 0 < Nai ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hNai _
  have hNa2 : 0 < KmNa ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hKmNa _
  have hNaden : 0 < Nai ^ ((3 : ℝ) / 2) + KmNa ^ ((3 : ℝ) / 2) := by linarith
  have hNapos : 0 < pumpNaFactor KmNa Nai := div_pos hNa1 hNaden
  have hNalt1 : pumpNaFactor KmNa Nai < 1 := (div_lt_one hNaden).mpr (by linarith)
  have hVden : 0 < V + 200 := by linarith
  have hVpos : 0 < pumpVFactor V := div_pos (by linarith) hVden
  have hVlt1 : pumpVFactor V < 1 := (div_lt_one hVden).mpr (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hKpos, hKlt1, hNapos, hNalt1, hVpos, hVlt1, ?_, ?_⟩
    · unfold pumpCurrentNaK; positivity
    · unfold pumpCurrentNaK
      have h1 : pumpKFactor KmK Ko * pumpNaFactor KmNa Nai < 1 := by nlinarith
      have h2 : pumpKFactor KmK Ko * pumpNaFactor KmNa Nai * pumpVFactor V < 1 := by nlinarith
      nlinarith
  · constructor
    · unfold pumpKFactor; field_simp [ne_of_gt hKmK]; ring
    · unfold pumpNaFactor; field_simp [ne_of_gt hNa2]; ring
  · refine ⟨hasDerivAt_pumpKFactor (ne_of_gt hKden), ?_,
            hasDerivAt_pumpKFactorDeriv (ne_of_gt hKden), ?_,
            hasDerivAt_pumpVFactor (ne_of_gt hVden), ?_, ?_⟩
    · unfold pumpKFactorDeriv; positivity
    · unfold pumpKFactorSecondDeriv
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    · unfold pumpVFactorDeriv; positivity
    · unfold pumpVFactor; field_simp [ne_of_gt hVden]; ring
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy hxy
      unfold pumpKFactor
      have hx' : 0 < x := hx
      have hy' : 0 < y := hy
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · intro x hx y hy hxy
      unfold pumpNaFactor
      have hx' : 0 < x := hx
      have hpow : x ^ ((3 : ℝ) / 2) < y ^ ((3 : ℝ) / 2) :=
        Real.rpow_lt_rpow (le_of_lt hx') hxy (by norm_num)
      have hdx : 0 < x ^ ((3 : ℝ) / 2) + KmNa ^ ((3 : ℝ) / 2) := by
        linarith [Real.rpow_pos_of_pos hx' ((3 : ℝ) / 2)]
      have hdy : 0 < y ^ ((3 : ℝ) / 2) + KmNa ^ ((3 : ℝ) / 2) := by
        linarith [Real.rpow_pos_of_pos (lt_trans hx' hxy) ((3 : ℝ) / 2)]
      rw [div_lt_div_iff₀ hdx hdy]
      nlinarith
    · intro x hx y hy hxy
      unfold pumpVFactor
      have hx' : -200 < x := hx
      have hy' : -200 < y := hy
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  · unfold pumpNaExportCurrent pumpKImportCurrent; ring
  · refine ⟨by unfold pumpVFactor; norm_num, by unfold pumpVFactor; norm_num, ?_, ?_, ?_⟩
    · intro Vneg hlo hhi
      have hf : pumpVFactor Vneg < 0 := by
        unfold pumpVFactor
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      refine ⟨hf, ?_⟩
      unfold pumpCurrentNaK
      have hpre : 0 < INaKmax * pumpKFactor KmK Ko * pumpNaFactor KmNa Nai := by positivity
      nlinarith
    · intro Vsup hlt
      unfold pumpVFactor
      have hden : Vsup + 200 < 0 := by linarith
      rw [lt_div_iff_of_neg hden]
      linarith
    · intro M hM
      constructor
      · refine ⟨-200 + 50 / (M + 2), by linarith [div_pos (by norm_num : (0 : ℝ) < 50) (by linarith : (0 : ℝ) < M + 2)], ?_⟩
        unfold pumpVFactor
        have hM2 : (0 : ℝ) < M + 2 := by linarith
        have hstep : (-200 + 50 / (M + 2) + 150) / (-200 + 50 / (M + 2) + 200) = 1 - (M + 2) := by
          field_simp [ne_of_gt hM2]
          ring
        linarith
      · refine ⟨-200 - 50 / (M + 1), by linarith [div_pos (by norm_num : (0 : ℝ) < 50) (by linarith : (0 : ℝ) < M + 1)], ?_⟩
        unfold pumpVFactor
        have hM1 : (0 : ℝ) < M + 1 := by linarith
        have hstep : (-200 - 50 / (M + 1) + 150) / (-200 - 50 / (M + 1) + 200) = 1 + (M + 1) := by
          field_simp [ne_of_gt hM1]
          ring
        linarith

/-! ### Suite 3: Nernst Potassium Depolarization, Resting Shift & Na+ Inactivation -/

/-- **Theorem 3 (Nernst Potassium Depolarization, Resting Shift & Sodium-Channel Inactivation)**:
    Proves:
    (a) Exact `HasDerivAt` first derivative `dE_K/dK_o = V_T / K_o > 0`, second derivative
        `d^2E_K/dK_o^2 = -V_T / K_o^2 < 0` (diminishing depolarization per mM at higher `[K+]_o`),
        strict monotonicity of `E_K`, and exact exponential inversion `E_K = E_0 <-> K_o = K_i exp(E_0 / V_T)`;
    (b) Exact resting-potential sensitivities `dV_rest/dK_o = (g_K/(g_K + g_L))(V_T/K_o) > 0`
        (potassium-induced resting depolarization, Fig. 5C) and `dV_rest/dI_pump = -1/(g_K + g_L) < 0`
        (electrogenic pump hyperpolarization);
    (c) Exact crossover criterion `E_K > E_L <-> K_o > K_i exp(E_L / V_T)`;
    (d) Exact Boltzmann sodium availability bounds `0 < h_inf < 1`, derivative `h_inf' < 0`,
        and strict decrease of sodium availability `h_inf(V_rest(K_o))` as `[K+]_o` rises,
        mechanistically driving depolarization block. -/
theorem solution_3_nernst_potassium_depolarization
    {VT Ki Ko gK gL EL Ipump Vh kh : ℝ}
    (hVT : 0 < VT) (hKi : 0 < Ki) (hKo : 0 < Ko)
    (hgK : 0 < gK) (hgL : 0 < gL) (hkh : 0 < kh) :
    (HasDerivAt (nernstEK VT Ki) (VT / Ko) Ko ∧
     HasDerivAt (fun x : ℝ => VT / x) (-(VT / Ko ^ 2)) Ko ∧
     StrictMonoOn (nernstEK VT Ki) (Set.Ioi 0) ∧
     (∀ E0 : ℝ, nernstEK VT Ki Ko = E0 ↔ Ko = nernstKoForPotential VT Ki E0)) ∧
    (HasDerivAt (fun x : ℝ => restingPotential gK gL EL (nernstEK VT Ki x) Ipump)
       ((gK / (gK + gL)) * (VT / Ko)) Ko ∧
     0 < (gK / (gK + gL)) * (VT / Ko) ∧
     HasDerivAt (fun ip : ℝ => restingPotential gK gL EL (nernstEK VT Ki Ko) ip)
       (-(1 / (gK + gL))) Ipump ∧
     -(1 / (gK + gL)) < 0) ∧
    (EL < nernstEK VT Ki Ko ↔ nernstKoForPotential VT Ki EL < Ko) ∧
    (∀ V : ℝ, 0 < naInactivationInf Vh kh V ∧ naInactivationInf Vh kh V < 1 ∧
       HasDerivAt (naInactivationInf Vh kh) (naInactivationDeriv Vh kh V) V ∧
       naInactivationDeriv Vh kh V < 0) ∧
    (∀ K1 K2 : ℝ, 0 < K1 → K1 < K2 →
       naInactivationInf Vh kh (restingPotential gK gL EL (nernstEK VT Ki K2) Ipump) <
       naInactivationInf Vh kh (restingPotential gK gL EL (nernstEK VT Ki K1) Ipump)) := by
  have hKo_ne : Ko ≠ 0 := ne_of_gt hKo
  have hKi_ne : Ki ≠ 0 := ne_of_gt hKi
  have hgsum : 0 < gK + gL := by linarith
  have hEK_deriv : HasDerivAt (nernstEK VT Ki) (VT / Ko) Ko := by
    unfold nernstEK
    have hdiv : HasDerivAt (fun x : ℝ => x / Ki) (1 / Ki) Ko := (hasDerivAt_id' Ko).div_const Ki
    have hlog : HasDerivAt (fun x : ℝ => Real.log (x / Ki)) ((1 / Ki) / (Ko / Ki)) Ko :=
      HasDerivAt.log hdiv (ne_of_gt (div_pos hKo hKi))
    exact (hlog.const_mul VT).congr_deriv (by field_simp [hKo_ne, hKi_ne])
  have hEK_mono : StrictMonoOn (nernstEK VT Ki) (Set.Ioi 0) := by
    intro x hx y hy hxy
    unfold nernstEK
    have hx' : 0 < x := hx
    have hlog : Real.log (x / Ki) < Real.log (y / Ki) :=
      Real.log_lt_log (div_pos hx' hKi) (div_lt_div_of_pos_right hxy hKi)
    exact mul_lt_mul_of_pos_left hlog hVT
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hEK_deriv, ?_, hEK_mono, ?_⟩
    · have h := HasDerivAt.div (hasDerivAt_const Ko VT) (hasDerivAt_id' Ko) hKo_ne
      exact h.congr_deriv (by ring)
    · intro E0
      unfold nernstEK nernstKoForPotential
      constructor
      · intro h
        have hlog : Real.log (Ko / Ki) = E0 / VT := by
          rw [eq_div_iff (ne_of_gt hVT)]; linarith
        have hexp := congrArg Real.exp hlog
        rw [Real.exp_log (div_pos hKo hKi)] at hexp
        rw [div_eq_iff hKi_ne] at hexp
        linarith
      · intro h
        rw [h, mul_div_cancel_left₀ _ hKi_ne, Real.log_exp]
        field_simp [ne_of_gt hVT]
  · refine ⟨?_, by positivity, ?_, neg_lt_zero.mpr (div_pos one_pos hgsum)⟩
    · unfold restingPotential
      have h1 := ((hEK_deriv.const_mul gK).add_const (gL * EL)).sub_const Ipump
      exact (h1.div_const (gK + gL)).congr_deriv (by ring)
    · unfold restingPotential
      have h1 := (hasDerivAt_const Ipump (gK * nernstEK VT Ki Ko + gL * EL)).sub (hasDerivAt_id' Ipump)
      exact (h1.div_const (gK + gL)).congr_deriv (by ring)
  · unfold nernstEK nernstKoForPotential
    constructor
    · intro h
      have hlog : EL / VT < Real.log (Ko / Ki) := (div_lt_iff₀ hVT).mpr (by linarith)
      have hexp : Real.exp (EL / VT) < Ko / Ki := by
        simpa [Real.exp_log (div_pos hKo hKi)] using Real.exp_lt_exp.mpr hlog
      exact (lt_div_iff₀ hKi).mp hexp |> fun h' => by linarith
    · intro h
      have hdiv : Real.exp (EL / VT) < Ko / Ki := (lt_div_iff₀ hKi).mpr (by linarith)
      have hlog : EL / VT < Real.log (Ko / Ki) := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hdiv
      have := (div_lt_iff₀ hVT).mp hlog
      linarith
  · intro V
    have hexp : 0 < Real.exp ((V - Vh) / kh) := Real.exp_pos _
    have hden : 0 < 1 + Real.exp ((V - Vh) / kh) := by linarith
    have hpos : 0 < naInactivationInf Vh kh V := div_pos zero_lt_one hden
    have hlt1 : naInactivationInf Vh kh V < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨hpos, hlt1, hasDerivAt_naInactivation (ne_of_gt hkh), ?_⟩
    unfold naInactivationDeriv
    have hnum : 0 < naInactivationInf Vh kh V * (1 - naInactivationInf Vh kh V) / kh := by
      have : 0 < 1 - naInactivationInf Vh kh V := by linarith
      positivity
    linarith
  · intro K1 K2 hK1 hK12
    have hEK : nernstEK VT Ki K1 < nernstEK VT Ki K2 :=
      hEK_mono hK1 (lt_trans hK1 hK12) hK12
    have hV : restingPotential gK gL EL (nernstEK VT Ki K1) Ipump <
        restingPotential gK gL EL (nernstEK VT Ki K2) Ipump := by
      unfold restingPotential
      exact div_lt_div_of_pos_right (by nlinarith) hgsum
    unfold naInactivationInf
    have hexp : Real.exp ((restingPotential gK gL EL (nernstEK VT Ki K1) Ipump - Vh) / kh) <
        Real.exp ((restingPotential gK gL EL (nernstEK VT Ki K2) Ipump - Vh) / kh) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hkh)
    have hden1 : 0 < 1 + Real.exp ((restingPotential gK gL EL (nernstEK VT Ki K1) Ipump - Vh) / kh) :=
      by linarith [Real.exp_pos ((restingPotential gK gL EL (nernstEK VT Ki K1) Ipump - Vh) / kh)]
    exact one_div_lt_one_div_of_lt hden1 (by linarith)

/-! ### Suite 4: Peri-Axonal `[K+]_o` Balance ODE & Slow-Fast Fold Bistability (`Figs. 5-6`) -/

/-- **Theorem 4 (Peri-Axonal `[K+]_o` Trapping, Exact Equilibrium & Slow-Fast Fold Bistability)**:
    Proves:
    (a) Invariant trapping interval `(0, K_bath + J_in / k_d)`: `f_K(0) > 0` and
        `f_K(K_bath + J_in / k_d) < 0`;
    (b) Strict global stability derivative `f_K'(K) < -k_d < 0` on `K >= 0`, uniqueness of
        equilibrium, and exact closed-form quadratic steady state `K* = periAxonalKEq > 0`
        satisfying `f_K(K*) = 0` and `K* < K_bath + J_in / k_d`;
    (c) Exact comparative statics: `K*` strictly increases with `K_bath` and `J_in`, and strictly
        decreases with pump capacity `v_p`;
    (d) **Slow-Fast Excitability Fold Bistability (`Fig. 6C-D`)**: for `F(u; mu) = -u^3 + 3 a u + mu`
        (`a > 0`), exact saddle-node points `mu_pm = pm 2 a sqrt(a)` satisfy `F = F' = 0`; inside
        the bistable window `(-2 a sqrt(a), 2 a sqrt(a))` there coexist two stable equilibria
        (`u_1 < -sqrt(a)` excitable, `u_3 > sqrt(a)` depolarization-blocked) separated by an
        unstable threshold `u_2 in (-sqrt(a), sqrt(a))`; above `2 a sqrt(a)` the excitable branch
        is annihilated (`F(u) > 0` for all `u <= 2 sqrt(a)`) leaving a unique stable blocked state
        `u* > 2 sqrt(a)`. -/
theorem solution_4_peri_axonal_k_ode_bistability_and_bifurcation
    {Jin kd Kbath vp KmK a : ℝ}
    (hJin : 0 ≤ Jin) (hkd : 0 < kd) (hKbath : 0 < Kbath)
    (hvp : 0 < vp) (hKmK : 0 < KmK) (ha : 0 < a) :
    let Kstar := periAxonalKEq Jin kd Kbath vp KmK
    let Kmax := Kbath + Jin / kd
    (0 < periAxonalKRHS Jin kd Kbath vp KmK 0 ∧
     periAxonalKRHS Jin kd Kbath vp KmK Kmax < 0) ∧
    ((∀ K : ℝ, 0 ≤ K →
       HasDerivAt (periAxonalKRHS Jin kd Kbath vp KmK) (periAxonalKRHSDeriv kd vp KmK K) K ∧
       periAxonalKRHSDeriv kd vp KmK K < -kd) ∧
     0 < Kstar ∧ Kstar < Kmax ∧
     periAxonalKRHS Jin kd Kbath vp KmK Kstar = 0 ∧
     (∀ K : ℝ, 0 ≤ K → periAxonalKRHS Jin kd Kbath vp KmK K = 0 → K = Kstar)) ∧
    ((∀ Kb1 Kb2 : ℝ, 0 < Kb1 → Kb1 < Kb2 →
       periAxonalKEq Jin kd Kb1 vp KmK < periAxonalKEq Jin kd Kb2 vp KmK) ∧
     (∀ J1 J2 : ℝ, 0 ≤ J1 → J1 < J2 →
       periAxonalKEq J1 kd Kbath vp KmK < periAxonalKEq J2 kd Kbath vp KmK) ∧
     (∀ vp1 vp2 : ℝ, 0 < vp1 → vp1 < vp2 →
       periAxonalKEq Jin kd Kbath vp2 KmK < periAxonalKEq Jin kd Kbath vp1 KmK)) ∧
    (let mc := foldCriticalMu a
     excitabilityFoldRHS a mc (-Real.sqrt a) = 0 ∧
     excitabilityFoldDeriv a (-Real.sqrt a) = 0 ∧
     excitabilityFoldRHS a (-mc) (Real.sqrt a) = 0 ∧
     excitabilityFoldDeriv a (Real.sqrt a) = 0 ∧
     (∀ mu : ℝ, -mc < mu → mu < mc →
       (∃ u1 : ℝ, -2 * Real.sqrt a < u1 ∧ u1 < -Real.sqrt a ∧
         excitabilityFoldRHS a mu u1 = 0 ∧ excitabilityFoldDeriv a u1 < 0) ∧
       (∃ u2 : ℝ, -Real.sqrt a < u2 ∧ u2 < Real.sqrt a ∧
         excitabilityFoldRHS a mu u2 = 0 ∧ 0 < excitabilityFoldDeriv a u2) ∧
       (∃ u3 : ℝ, Real.sqrt a < u3 ∧ u3 < 2 * Real.sqrt a ∧
         excitabilityFoldRHS a mu u3 = 0 ∧ excitabilityFoldDeriv a u3 < 0)) ∧
     (∀ mu : ℝ, mc < mu →
       (∀ u : ℝ, u ≤ 2 * Real.sqrt a → 0 < excitabilityFoldRHS a mu u) ∧
       (∃! u : ℝ, excitabilityFoldRHS a mu u = 0) ∧
       (∀ u : ℝ, excitabilityFoldRHS a mu u = 0 →
         2 * Real.sqrt a < u ∧ excitabilityFoldDeriv a u < 0))) := by
  intro Kstar Kmax
  have hstrict_anti : ∀ Jin' Kb' vp' : ℝ, 0 < vp' →
      StrictAntiOn (periAxonalKRHS Jin' kd Kb' vp' KmK) (Set.Ici 0) := by
    intro Jin' Kb' vp' hvp' x hx y hy hxy
    unfold periAxonalKRHS pumpKFactor
    have hx' : 0 ≤ x := hx
    have hpump : x / (x + KmK) < y / (y + KmK) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    nlinarith
  have hKeq_spec : ∀ Jin' Kb' vp' : ℝ, 0 ≤ Jin' → 0 < Kb' → 0 < vp' →
      0 < periAxonalKEq Jin' kd Kb' vp' KmK ∧
      periAxonalKRHS Jin' kd Kb' vp' KmK (periAxonalKEq Jin' kd Kb' vp' KmK) = 0 := by
    intro Jin' Kb' vp' hJ' hKb' hvp'
    set b := periAxonalKQuadB Jin' kd Kb' vp' KmK
    set D := periAxonalKQuadDisc Jin' kd Kb' vp' KmK
    have h4 : 0 < 4 * kd * KmK * (Jin' + kd * Kb') := by positivity
    have hD_gt : b ^ 2 < D := by dsimp [D, periAxonalKQuadDisc]; linarith
    have hD_pos : 0 < D := by nlinarith [sq_nonneg b]
    have hsqrt_gt : |b| < Real.sqrt D := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg b) hD_gt
    have hnum_pos : 0 < -b + Real.sqrt D := by
      have := neg_abs_le b
      have := le_abs_self b
      linarith
    have hpos : 0 < periAxonalKEq Jin' kd Kb' vp' KmK := by
      unfold periAxonalKEq
      exact div_pos hnum_pos (by linarith)
    have hden : periAxonalKEq Jin' kd Kb' vp' KmK + KmK ≠ 0 := by linarith
    have hroot : periAxonalKRHS Jin' kd Kb' vp' KmK (periAxonalKEq Jin' kd Kb' vp' KmK) = 0 := by
      unfold periAxonalKRHS pumpKFactor periAxonalKEq
      change Jin' - kd * ((-b + Real.sqrt D) / (2 * kd) - Kb') -
          vp' * (((-b + Real.sqrt D) / (2 * kd)) / ((-b + Real.sqrt D) / (2 * kd) + KmK)) = 0
      have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hD_pos)
      have hden' : (-b + Real.sqrt D) / (2 * kd) + KmK ≠ 0 := by
        have : 0 < (-b + Real.sqrt D) / (2 * kd) := div_pos hnum_pos (by linarith)
        linarith
      have hden2 : -b + Real.sqrt D + 2 * kd * KmK ≠ 0 := by
        have : 0 < 2 * kd * KmK := by positivity
        linarith
      field_simp [hden', hden2, ne_of_gt hkd]
      have hDdef : D = b ^ 2 + 4 * kd * KmK * (Jin' + kd * Kb') := rfl
      have hbdef : b = kd * KmK + vp' - Jin' - kd * Kb' := rfl
      have halg : (Jin' * 2 - (-b + Real.sqrt D - kd * 2 * Kb')) * (-b + Real.sqrt D + kd * 2 * KmK) -
          (-b + Real.sqrt D) * 2 * vp' = -((Real.sqrt D) ^ 2 - D) := by
        rw [hDdef, hbdef]; ring
      rw [halg, hsq]; ring
    exact ⟨hpos, hroot⟩
  have hKstar_pos : 0 < Kstar := (hKeq_spec Jin Kbath vp hJin hKbath hvp).1
  have hKstar_root : periAxonalKRHS Jin kd Kbath vp KmK Kstar = 0 :=
    (hKeq_spec Jin Kbath vp hJin hKbath hvp).2
  have hKmax_neg : periAxonalKRHS Jin kd Kbath vp KmK Kmax < 0 := by
    unfold periAxonalKRHS pumpKFactor
    have hKmax_pos : 0 < Kmax := by dsimp [Kmax]; positivity
    have hcancel : Jin - kd * (Kmax - Kbath) = 0 := by
      dsimp [Kmax]; field_simp [ne_of_gt hkd]; ring
    have hpump : 0 < vp * (Kmax / (Kmax + KmK)) := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, hKmax_neg⟩
    unfold periAxonalKRHS pumpKFactor
    have : 0 < Jin + kd * Kbath := by positivity
    simp only [zero_div, mul_zero, sub_zero]
    linarith
  · refine ⟨?_, hKstar_pos, ?_, hKstar_root, ?_⟩
    · intro K hK
      have hden : 0 < K + KmK := by linarith
      refine ⟨?_, ?_⟩
      · unfold periAxonalKRHS periAxonalKRHSDeriv
        have hlin : HasDerivAt (fun x : ℝ => Jin - kd * (x - Kbath)) (-kd) K := by
          have h1 := ((hasDerivAt_id' K).sub_const Kbath).const_mul kd
          exact ((hasDerivAt_const K Jin).sub h1).congr_deriv (by ring)
        have hpump := (hasDerivAt_pumpKFactor (ne_of_gt hden)).const_mul vp
        exact (hlin.sub hpump).congr_deriv (by ring)
      · unfold periAxonalKRHSDeriv pumpKFactorDeriv
        have : 0 < vp * (KmK / (K + KmK) ^ 2) := by positivity
        linarith
    · by_contra hge
      push Not at hge
      have hKmax_nn : (0 : ℝ) ≤ Kmax := by dsimp [Kmax]; positivity
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq] at hKmax_neg; linarith
      · have := hstrict_anti Jin Kbath vp hvp hKmax_nn (le_of_lt hKstar_pos) hlt
        linarith
    · intro K hK hzero
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hstrict_anti Jin Kbath vp hvp hK (le_of_lt hKstar_pos) hlt
        linarith
      · have := hstrict_anti Jin Kbath vp hvp (le_of_lt hKstar_pos) hK hgt
        linarith
  · refine ⟨?_, ?_, ?_⟩
    · intro Kb1 Kb2 hKb1 h12
      have h1 := hKeq_spec Jin Kb1 vp hJin hKb1 hvp
      have h2 := hKeq_spec Jin Kb2 vp hJin (lt_trans hKb1 h12) hvp
      by_contra hle
      push Not at hle
      have hmon : periAxonalKRHS Jin kd Kb2 vp KmK (periAxonalKEq Jin kd Kb1 vp KmK) ≤
          periAxonalKRHS Jin kd Kb2 vp KmK (periAxonalKEq Jin kd Kb2 vp KmK) := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · exact le_of_lt (hstrict_anti Jin Kb2 vp hvp (le_of_lt h2.1) (le_of_lt h1.1) hlt)
      have hshift : periAxonalKRHS Jin kd Kb1 vp KmK (periAxonalKEq Jin kd Kb1 vp KmK) <
          periAxonalKRHS Jin kd Kb2 vp KmK (periAxonalKEq Jin kd Kb1 vp KmK) := by
        unfold periAxonalKRHS; nlinarith
      linarith
    · intro J1 J2 hJ1 h12
      have h1 := hKeq_spec J1 Kbath vp hJ1 hKbath hvp
      have h2 := hKeq_spec J2 Kbath vp (le_of_lt (lt_of_le_of_lt hJ1 h12)) hKbath hvp
      by_contra hle
      push Not at hle
      have hmon : periAxonalKRHS J2 kd Kbath vp KmK (periAxonalKEq J1 kd Kbath vp KmK) ≤
          periAxonalKRHS J2 kd Kbath vp KmK (periAxonalKEq J2 kd Kbath vp KmK) := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · exact le_of_lt (hstrict_anti J2 Kbath vp hvp (le_of_lt h2.1) (le_of_lt h1.1) hlt)
      have hshift : periAxonalKRHS J1 kd Kbath vp KmK (periAxonalKEq J1 kd Kbath vp KmK) <
          periAxonalKRHS J2 kd Kbath vp KmK (periAxonalKEq J1 kd Kbath vp KmK) := by
        unfold periAxonalKRHS; linarith
      linarith
    · intro vp1 vp2 hvp1 h12
      have h1 := hKeq_spec Jin Kbath vp1 hJin hKbath hvp1
      have h2 := hKeq_spec Jin Kbath vp2 hJin hKbath (lt_trans hvp1 h12)
      by_contra hle
      push Not at hle
      have hmon : periAxonalKRHS Jin kd Kbath vp1 KmK (periAxonalKEq Jin kd Kbath vp2 KmK) ≤
          periAxonalKRHS Jin kd Kbath vp1 KmK (periAxonalKEq Jin kd Kbath vp1 KmK) := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · exact le_of_lt (hstrict_anti Jin Kbath vp1 hvp1 (le_of_lt h1.1) (le_of_lt h2.1) hlt)
      have hshift : periAxonalKRHS Jin kd Kbath vp2 KmK (periAxonalKEq Jin kd Kbath vp2 KmK) <
          periAxonalKRHS Jin kd Kbath vp1 KmK (periAxonalKEq Jin kd Kbath vp2 KmK) := by
        unfold periAxonalKRHS pumpKFactor
        have hpf : 0 < periAxonalKEq Jin kd Kbath vp2 KmK /
            (periAxonalKEq Jin kd Kbath vp2 KmK + KmK) := div_pos h2.1 (by linarith [h2.1])
        nlinarith
      linarith
  · intro mc
    set s := Real.sqrt a
    have hs : 0 < s := Real.sqrt_pos.mpr ha
    have hs2 : s ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
    have hmc : mc = 2 * a * s := rfl
    have hcont : ∀ mu : ℝ, Continuous (excitabilityFoldRHS a mu) := by
      intro mu; unfold excitabilityFoldRHS; fun_prop
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold excitabilityFoldRHS; rw [hmc]; nlinarith [hs2]
    · unfold excitabilityFoldDeriv; nlinarith [hs2]
    · unfold excitabilityFoldRHS; rw [hmc]; nlinarith [hs2]
    · unfold excitabilityFoldDeriv; nlinarith [hs2]
    · intro mu hlo hhi
      have hF_m2 : 0 < excitabilityFoldRHS a mu (-2 * s) := by
        unfold excitabilityFoldRHS; rw [hmc] at hlo; nlinarith [hs2]
      have hF_m1 : excitabilityFoldRHS a mu (-s) < 0 := by
        unfold excitabilityFoldRHS; rw [hmc] at hhi; nlinarith [hs2]
      have hF_p1 : 0 < excitabilityFoldRHS a mu s := by
        unfold excitabilityFoldRHS; rw [hmc] at hlo; nlinarith [hs2]
      have hF_p2 : excitabilityFoldRHS a mu (2 * s) < 0 := by
        unfold excitabilityFoldRHS; rw [hmc] at hhi; nlinarith [hs2]
      refine ⟨?_, ?_, ?_⟩
      · have h0mem : (0 : ℝ) ∈ Set.Icc (excitabilityFoldRHS a mu (-s)) (excitabilityFoldRHS a mu (-2 * s)) :=
          ⟨le_of_lt hF_m1, le_of_lt hF_m2⟩
        rcases intermediate_value_Icc' (by linarith : -2 * s ≤ -s) (hcont mu).continuousOn h0mem with
          ⟨u1, ⟨hu1_lo, hu1_hi⟩, hu1_eq⟩
        have hu1_lt : u1 < -s := lt_of_le_of_ne hu1_hi (fun h => by rw [h] at hu1_eq; linarith)
        have hu1_gt : -2 * s < u1 := lt_of_le_of_ne hu1_lo (fun h => by rw [← h] at hu1_eq; linarith)
        refine ⟨u1, hu1_gt, hu1_lt, hu1_eq, ?_⟩
        unfold excitabilityFoldDeriv; nlinarith [hs2]
      · have h0mem : (0 : ℝ) ∈ Set.Icc (excitabilityFoldRHS a mu (-s)) (excitabilityFoldRHS a mu s) :=
          ⟨le_of_lt hF_m1, le_of_lt hF_p1⟩
        rcases intermediate_value_Icc (by linarith : -s ≤ s) (hcont mu).continuousOn h0mem with
          ⟨u2, ⟨hu2_lo, hu2_hi⟩, hu2_eq⟩
        have hu2_gt : -s < u2 := lt_of_le_of_ne hu2_lo (fun h => by rw [← h] at hu2_eq; linarith)
        have hu2_lt : u2 < s := lt_of_le_of_ne hu2_hi (fun h => by rw [h] at hu2_eq; linarith)
        refine ⟨u2, hu2_gt, hu2_lt, hu2_eq, ?_⟩
        unfold excitabilityFoldDeriv; nlinarith [hs2]
      · have h0mem : (0 : ℝ) ∈ Set.Icc (excitabilityFoldRHS a mu (2 * s)) (excitabilityFoldRHS a mu s) :=
          ⟨le_of_lt hF_p2, le_of_lt hF_p1⟩
        rcases intermediate_value_Icc' (by linarith : s ≤ 2 * s) (hcont mu).continuousOn h0mem with
          ⟨u3, ⟨hu3_lo, hu3_hi⟩, hu3_eq⟩
        have hu3_gt : s < u3 := lt_of_le_of_ne hu3_lo (fun h => by rw [← h] at hu3_eq; linarith)
        have hu3_lt : u3 < 2 * s := lt_of_le_of_ne hu3_hi (fun h => by rw [h] at hu3_eq; linarith)
        refine ⟨u3, hu3_gt, hu3_lt, hu3_eq, ?_⟩
        unfold excitabilityFoldDeriv; nlinarith [hs2]
    · intro mu hgt
      have hpos_le : ∀ u : ℝ, u ≤ 2 * s → 0 < excitabilityFoldRHS a mu u := by
        intro u hu
        have hfac : excitabilityFoldRHS a mu u = (mu - mc) + (u + s) ^ 2 * (2 * s - u) := by
          unfold excitabilityFoldRHS; rw [hmc]; nlinarith [hs2]
        rw [hfac]
        have hnn : 0 ≤ (u + s) ^ 2 * (2 * s - u) := mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      have hanti_hi : StrictAntiOn (excitabilityFoldRHS a mu) (Set.Ici (2 * s)) := by
        intro x hx y hy hxy
        unfold excitabilityFoldRHS
        have hx' : 2 * s ≤ x := hx
        have hfac : -(y ^ 3) + 3 * a * y + mu - (-(x ^ 3) + 3 * a * x + mu) =
            -(y - x) * (x ^ 2 + x * y + y ^ 2 - 3 * a) := by ring
        have hquad : 0 < x ^ 2 + x * y + y ^ 2 - 3 * a := by nlinarith [hs2]
        nlinarith
      have hmu_pos : 0 < mu := by rw [hmc] at hgt; nlinarith
      set U := 2 * s + mu / a
      have hU_gt : 2 * s < U := by dsimp [U]; linarith [div_pos hmu_pos ha]
      have hFU_neg : excitabilityFoldRHS a mu U < 0 := by
        unfold excitabilityFoldRHS
        have hU2 : 4 * a < U ^ 2 := by nlinarith [hs2]
        have hUa : U * a = 2 * a * s + mu := by dsimp [U]; field_simp [ne_of_gt ha]
        have : U * (U ^ 2 - 3 * a) > U * a := by nlinarith
        nlinarith
      have hF2_pos : 0 < excitabilityFoldRHS a mu (2 * s) := hpos_le (2 * s) le_rfl
      have h0mem : (0 : ℝ) ∈ Set.Icc (excitabilityFoldRHS a mu U) (excitabilityFoldRHS a mu (2 * s)) :=
        ⟨le_of_lt hFU_neg, le_of_lt hF2_pos⟩
      rcases intermediate_value_Icc' (le_of_lt hU_gt) (hcont mu).continuousOn h0mem with
        ⟨uStar, ⟨huStar_lo, _⟩, huStar_eq⟩
      have huStar_gt : 2 * s < uStar := lt_of_le_of_ne huStar_lo (fun h => by rw [← h] at huStar_eq; linarith)
      refine ⟨hpos_le, ⟨uStar, huStar_eq, ?_⟩, ?_⟩
      · intro u hu_eq
        have hu_gt : 2 * s < u := by
          by_contra hle; push Not at hle; linarith [hpos_le u hle]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt'
        · linarith [hanti_hi (le_of_lt hu_gt) (le_of_lt huStar_gt) hlt]
        · linarith [hanti_hi (le_of_lt huStar_gt) (le_of_lt hu_gt) hgt']
      · intro u hu_eq
        have hu_gt : 2 * s < u := by
          by_contra hle; push Not at hle; linarith [hpos_le u hle]
        refine ⟨hu_gt, ?_⟩
        unfold excitabilityFoldDeriv
        nlinarith [hs2]

/-! ### Suite 5: Electrode-Axon Geometry, Rattay Activating Function & Conduction Hierarchy -/

/-- **Theorem 5 (Electrode-Axon Geometry, Rattay Activating Function & Conduction Hierarchy)**:
    Proves:
    (a) Exact `HasDerivAt` first and second spatial derivatives of the point-source potential
        `phi_e(y)`, deriving the Rattay activating function `f_act(y) = d^2 phi_e / dy^2`;
    (b) Inverse-cube peak cathodic drive law `f_act(y_0) = I_amp / (4 pi sigma d_perp^3)`, strict
        decrease with `d_perp`, and exact `1000x` collapse across `10 -> 100 um` (`Fig. 3`);
    (c) Exact zero-crossing virtual-anode boundary `|y - y_0| = d_perp / sqrt(2)`, cathodic
        depolarization strictly inside and hyperpolarization strictly outside;
    (d) Exact flanking virtual-anode peak ratio `f_act(y_0 + sqrt(3/2) d_perp) = -(8 sqrt(10)/125) * f_act(y_0)`;
    (e) Exact somatic firing-rate factorization `R_soma = f_HFS * R_init * R_cond`,
        conduction-before-initiation three-regime hierarchy (`d_cond < d_init`), and distal
        electrode shift attenuation `q^{k_2} < q^{k_1}` (`Fig. 4`). -/
theorem solution_5_electrode_geometry_activating_function
    {Iamp sigma dPerp y0 : ℝ}
    (hI : 0 < Iamp) (hsigma : 0 < sigma) (hd : 0 < dPerp) :
    (∀ y : ℝ,
       HasDerivAt (pointSourcePotential (-Iamp) sigma dPerp y0)
         (pointSourcePotentialDeriv (-Iamp) sigma dPerp y0 y) y ∧
       HasDerivAt (pointSourcePotentialDeriv (-Iamp) sigma dPerp y0)
         (activatingFunction (-Iamp) sigma dPerp y0 y) y) ∧
    (activatingFunction (-Iamp) sigma dPerp y0 y0 = peakCathodicDrive Iamp sigma dPerp ∧
     0 < peakCathodicDrive Iamp sigma dPerp ∧
     StrictAntiOn (peakCathodicDrive Iamp sigma) (Set.Ioi 0) ∧
     peakCathodicDrive Iamp sigma (10 * dPerp) = peakCathodicDrive Iamp sigma dPerp / 1000) ∧
    (∀ y : ℝ,
       (activatingFunction (-Iamp) sigma dPerp y0 y = 0 ↔ 2 * (y - y0) ^ 2 = dPerp ^ 2) ∧
       (0 < activatingFunction (-Iamp) sigma dPerp y0 y ↔ 2 * (y - y0) ^ 2 < dPerp ^ 2) ∧
       (activatingFunction (-Iamp) sigma dPerp y0 y < 0 ↔ dPerp ^ 2 < 2 * (y - y0) ^ 2)) ∧
    (activatingFunction (-Iamp) sigma dPerp y0 (y0 + Real.sqrt ((3 : ℝ) / 2) * dPerp) =
       -((8 * Real.sqrt 10) / 125) * peakCathodicDrive Iamp sigma dPerp) ∧
    ((∀ (_fHFS : ℝ) (Nstim Ninit Nsoma T : ℝ), 0 < Nstim → 0 < Ninit → 0 < T →
       Nsoma / T = somaticFiringRate (Nstim / T) (Ninit / Nstim) (Nsoma / Ninit)) ∧
     (∀ q : ℝ, ∀ k1 k2 : ℕ, 0 < q → q < 1 → k1 < k2 →
       multiNodeConduction q k2 < multiNodeConduction q k1) ∧
     (∀ fHFS Rinit Rcond : ℝ, 0 < fHFS → 0 ≤ Rinit → Rinit < 1 → 0 ≤ Rcond → Rcond ≤ 1 →
       somaticFiringRate fHFS 1 1 = fHFS ∧
       (Rcond < 1 → somaticFiringRate fHFS 1 Rcond < fHFS) ∧
       somaticFiringRate fHFS Rinit Rcond ≤ fHFS * Rinit)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hC : 0 < Iamp / (4 * Real.pi * sigma) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y
    exact ⟨hasDerivAt_pointSourcePotential hd, hasDerivAt_pointSourcePotentialDeriv hd⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold activatingFunction peakCathodicDrive
      simp only [sub_self, sq, mul_zero, add_zero, zero_sub]
      have hd2 : 0 < dPerp * dPerp := mul_pos hd hd
      have hr : (dPerp * dPerp) ^ ((5 : ℝ) / 2) = dPerp ^ 5 := by
        rw [show dPerp * dPerp = dPerp ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
            ← Real.rpow_mul (le_of_lt hd)]
        norm_num
      rw [hr]
      field_simp [ne_of_gt hd, ne_of_gt hpi, ne_of_gt hsigma]
    · unfold peakCathodicDrive; positivity
    · intro d1 hd1 d2 hd2 h12
      unfold peakCathodicDrive
      have hd1' : 0 < d1 := hd1
      have hpow : d1 ^ 3 < d2 ^ 3 := pow_lt_pow_left₀ h12 (le_of_lt hd1') (by norm_num)
      exact div_lt_div_of_pos_left hI (by positivity) (by nlinarith [mul_pos hpi hsigma])
    · unfold peakCathodicDrive
      field_simp [ne_of_gt hd, ne_of_gt hpi, ne_of_gt hsigma]
      ring
  · intro y
    have hden : 0 < (dPerp ^ 2 + (y - y0) ^ 2) ^ ((5 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hrew : activatingFunction (-Iamp) sigma dPerp y0 y =
        (Iamp / (4 * Real.pi * sigma)) *
          ((dPerp ^ 2 - 2 * (y - y0) ^ 2) / (dPerp ^ 2 + (y - y0) ^ 2) ^ ((5 : ℝ) / 2)) := by
      unfold activatingFunction; ring
    rw [hrew]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h
        have h1 : (dPerp ^ 2 - 2 * (y - y0) ^ 2) / (dPerp ^ 2 + (y - y0) ^ 2) ^ ((5 : ℝ) / 2) = 0 :=
          (mul_eq_zero.mp h).resolve_left (ne_of_gt hC)
        have h2 : dPerp ^ 2 - 2 * (y - y0) ^ 2 = 0 := (div_eq_zero_iff.mp h1).resolve_right (ne_of_gt hden)
        linarith
      · intro h
        have : dPerp ^ 2 - 2 * (y - y0) ^ 2 = 0 := by linarith
        simp [this]
    · constructor
      · intro h
        have h1 : 0 < (dPerp ^ 2 - 2 * (y - y0) ^ 2) / (dPerp ^ 2 + (y - y0) ^ 2) ^ ((5 : ℝ) / 2) :=
          pos_of_mul_pos_right h (le_of_lt hC)
        have h2 : 0 < dPerp ^ 2 - 2 * (y - y0) ^ 2 := (div_pos_iff_of_pos_right hden).mp h1
        linarith
      · intro h
        exact mul_pos hC (div_pos (by linarith) hden)
    · constructor
      · intro h
        have h1 : (dPerp ^ 2 - 2 * (y - y0) ^ 2) / (dPerp ^ 2 + (y - y0) ^ 2) ^ ((5 : ℝ) / 2) < 0 :=
          neg_of_mul_neg_right h (le_of_lt hC)
        have h2 : dPerp ^ 2 - 2 * (y - y0) ^ 2 < 0 := (div_neg_iff.mp h1).elim
          (fun ⟨_, hb⟩ => absurd hb (not_lt.mpr (le_of_lt hden))) (fun ⟨ha', _⟩ => ha')
        linarith
      · intro h
        exact mul_neg_of_pos_of_neg hC (div_neg_of_neg_of_pos (by linarith) hden)
  · unfold activatingFunction peakCathodicDrive
    have hsub : y0 + Real.sqrt ((3 : ℝ) / 2) * dPerp - y0 = Real.sqrt ((3 : ℝ) / 2) * dPerp := by ring
    rw [hsub, mul_pow, Real.sq_sqrt (by norm_num)]
    have hs : dPerp ^ 2 + (3 : ℝ) / 2 * dPerp ^ 2 = ((5 : ℝ) / 2) * dPerp ^ 2 := by ring
    have hnum : 2 * ((3 : ℝ) / 2 * dPerp ^ 2) - dPerp ^ 2 = 2 * dPerp ^ 2 := by ring
    rw [hs, hnum, Real.mul_rpow (by norm_num) (sq_nonneg dPerp)]
    have hd5 : (dPerp ^ 2) ^ ((5 : ℝ) / 2) = dPerp ^ 5 := by
      rw [show dPerp ^ 2 = dPerp ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_mul (le_of_lt hd)]
      norm_num
    have h52 : ((5 : ℝ) / 2) ^ ((5 : ℝ) / 2) = 25 * Real.sqrt 10 / 8 := by
      have hsplit : ((5 : ℝ) / 2) ^ ((5 : ℝ) / 2) = ((5 : ℝ) / 2) ^ (2 : ℝ) * ((5 : ℝ) / 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      rw [hsplit, Real.rpow_two, ← Real.sqrt_eq_rpow]
      have hsq10 : Real.sqrt ((5 : ℝ) / 2) = Real.sqrt 10 / 2 := by
        rw [show (5 : ℝ) / 2 = 10 / 4 by norm_num, Real.sqrt_div (by norm_num),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq10]
      ring
    rw [hd5, h52]
    have h10 : Real.sqrt 10 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have h10sq : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
    field_simp [ne_of_gt hd, ne_of_gt hpi, ne_of_gt hsigma, h10]
    nlinarith [h10sq]
  · refine ⟨?_, ?_, ?_⟩
    · intro fHFS Nstim Ninit Nsoma T hNs hNi hT
      unfold somaticFiringRate
      field_simp [ne_of_gt hNs, ne_of_gt hNi, ne_of_gt hT]
    · intro q k1 k2 hq0 hq1 hk12
      unfold multiNodeConduction
      exact pow_lt_pow_right_of_lt_one₀ hq0 hq1 hk12
    · intro fHFS Rinit Rcond hf hRi0 hRi1 hRc0 hRc1
      unfold somaticFiringRate
      have hfr : 0 ≤ fHFS * Rinit := mul_nonneg (le_of_lt hf) hRi0
      refine ⟨by ring, fun hlt => by nlinarith, by nlinarith⟩

/-! ### Suite 6: ISI Firing-Pattern Metrics (`BI`, `CV`) & Section 2.3 Classification Partition -/

/-- **Theorem 6 (ISI Firing Metrics, Two-Scale Cluster Formula & Classification Partition)**:
    Proves:
    (a) Strict positive scale invariance of `CV` and `BI`;
    (b) Exact zero-`CV` periodicity characterization (`isiCV x = 0 <-> forall i, x i = isiMean x`);
    (c) Exact closed-form mean, variance, `CV`, and `BI` for an alternating two-scale cluster
        train (`p >= 1` short ISIs `s` + `1` long silence `L > s`), with explicit sufficient
        condition `CV > 1.5` (`p >= 3` and `(sqrt p - 3/2) L > (3/2 p + sqrt p) s`);
    (d) Exact MECE partition completeness & mutual exclusivity of the Section 2.3.1 experimental
        3-class partition (`LongCluster`, `ShortCluster`, `Regular`), strict experimental-vs-
        simulation discrepancy strip `CV in (0.8, 1.5], BI <= 5`, and Section 3.1 sample-count
        conservation (`26 + 12 = 38 > 25`, recruiting `13` silent neurons). -/
theorem solution_6_isi_firing_metrics_and_classification :
    (∀ (n : ℕ) (x : Fin n → ℝ) (c : ℝ), 0 < n → (∀ i, 0 < x i) → 0 < c →
       isiCV (fun i => c * x i) = isiCV x) ∧
    (∀ m mo c : ℝ, 0 < mo → 0 < c → burstIndex (c * m) (c * mo) = burstIndex m mo) ∧
    (∀ (n : ℕ) (x : Fin n → ℝ), 0 < n → (∀ i, 0 < x i) →
       (isiCV x = 0 ↔ ∀ i : Fin n, x i = isiMean x)) ∧
    (∀ (p : ℕ) (s L : ℝ), 1 ≤ p → 0 < s → s < L →
       isiMean (twoScaleSeq p s L) = twoScaleMean p s L ∧
       isiVar (twoScaleSeq p s L) = twoScaleVar p s L ∧
       isiCV (twoScaleSeq p s L) = twoScaleCV p s L ∧
       burstIndex (twoScaleMean p s L) s = 1 + (L - s) / (((p : ℝ) + 1) * s) ∧
       1 < burstIndex (twoScaleMean p s L) s ∧
       (3 ≤ p → ((3 : ℝ) / 2 * (p : ℝ) + Real.sqrt (p : ℝ)) * s <
         (Real.sqrt (p : ℝ) - (3 : ℝ) / 2) * L →
         isLongClusterExp (twoScaleCV p s L))) ∧
    (∀ cv bi : ℝ,
       (isLongClusterExp cv ∨ isShortClusterExp cv bi ∨ isRegularExp cv bi) ∧
       ¬(isLongClusterExp cv ∧ isShortClusterExp cv bi) ∧
       ¬(isLongClusterExp cv ∧ isRegularExp cv bi) ∧
       ¬(isShortClusterExp cv bi ∧ isRegularExp cv bi)) ∧
    (∀ cv bi : ℝ, (4 : ℝ) / 5 < cv → cv ≤ (3 : ℝ) / 2 → bi ≤ 5 →
       isRegularExp cv bi ∧ isClusterSim cv) ∧
    ((26 : ℕ) + 12 = 38 ∧ 25 < (38 : ℕ) ∧ (38 : ℕ) - 25 = 13) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · intro n x c hn hx hc
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmean_c : isiMean (fun i => c * x i) = c * isiMean x := by
      unfold isiMean
      rw [← Finset.mul_sum]
      ring
    have hvar_c : isiVar (fun i => c * x i) = c ^ 2 * isiVar x := by
      unfold isiVar
      rw [hmean_c]
      have hterm : ∀ i : Fin n, (c * x i - c * isiMean x) ^ 2 = c ^ 2 * (x i - isiMean x) ^ 2 := by
        intro i; ring
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    have hvar_nn : 0 ≤ isiVar x := by
      unfold isiVar
      exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (le_of_lt hnR)
    unfold isiCV
    rw [hvar_c, hmean_c, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc)]
    field_simp [ne_of_gt hc]
  · intro m mo c hmo hc
    unfold burstIndex
    field_simp [ne_of_gt hmo, ne_of_gt hc]
  · intro n x hn hx
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum_pos : 0 < ∑ i : Fin n, x i := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
    have hmean_pos : 0 < isiMean x := div_pos hsum_pos hnR
    have hvar_nn : 0 ≤ isiVar x := by
      unfold isiVar
      exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (le_of_lt hnR)
    unfold isiCV
    constructor
    · intro hcv
      have hsq : Real.sqrt (isiVar x) = 0 := (div_eq_zero_iff.mp hcv).resolve_right (ne_of_gt hmean_pos)
      have hv0 : isiVar x = 0 := (Real.sqrt_eq_zero hvar_nn).mp hsq
      unfold isiVar at hv0
      have hs0 : ∑ i : Fin n, (x i - isiMean x) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hv0).resolve_right (ne_of_gt hnR)
      intro i
      have hterm : (x i - isiMean x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hs0 i (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp hterm]
    · intro hconst
      have hv0 : isiVar x = 0 := by
        unfold isiVar
        simp [hconst]
      rw [hv0, Real.sqrt_zero, zero_div]
  · intro p s L hp hs hsL
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by linarith
    have hden : 0 < (p : ℝ) * s + L := by nlinarith
    refine ⟨twoScaleSeq_mean p s L, twoScaleSeq_var p s L, ?_, ?_, ?_, ?_⟩
    · unfold isiCV twoScaleCV
      rw [twoScaleSeq_var, twoScaleSeq_mean]
      unfold twoScaleVar twoScaleMean
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (le_of_lt hpR),
          Real.sqrt_sq (by linarith : 0 ≤ L - s), Real.sqrt_sq (le_of_lt hp1)]
      field_simp [ne_of_gt hp1, ne_of_gt hden]
    · unfold burstIndex twoScaleMean
      field_simp [ne_of_gt hp1, ne_of_gt hs]
      ring
    · unfold burstIndex twoScaleMean
      have hpos : 0 < (L - s) / (((p : ℝ) + 1) * s) := div_pos (by linarith) (mul_pos hp1 hs)
      have heq : ((p : ℝ) * s + L) / ((p : ℝ) + 1) / s = 1 + (L - s) / (((p : ℝ) + 1) * s) := by
        field_simp [ne_of_gt hp1, ne_of_gt hs]; ring
      linarith
    · intro hp3 hcond
      unfold isLongClusterExp twoScaleCV
      rw [lt_div_iff₀ hden]
      linarith
  · intro cv bi
    unfold isLongClusterExp isShortClusterExp isRegularExp
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases h1 : (3 : ℝ) / 2 < cv
      · exact Or.inl h1
      · push Not at h1
        by_cases h2 : 5 < bi
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · push Not at h2
          exact Or.inr (Or.inr ⟨h1, h2⟩)
    · rintro ⟨h1, h2, _⟩; linarith
    · rintro ⟨h1, h2, _⟩; linarith
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; linarith
  · intro cv bi hlo hhi hbi
    exact ⟨⟨hhi, hbi⟩, hlo⟩

/-! ### Suite 7: Published Yuan et al. (2026) Witnesses & Verbatim Errata 3, 4 & 5 -/

/-- **Theorem 7 (Published Yuan et al. 2026 Witnesses & Verbatim Errata 3 & 5)**:
    Verifies quantitative parameter bounds and verbatim Table 1-3 inconsistencies on `witnessYuan2026`:
    (a) **Verbatim Erratum 3a**: Table 1 internodal sub-compartment sum `2*3 + 2*5 + 83 = 99 um`
        is strictly less than Table 1's stated `Internode segment length = 100 um`, whereas adding
        `L_node = 1 um` equals `100 um`;
    (b) **Verbatim Erratum 3b**: Table 1 annular cross-sections `A_ann(PNJ) in (0.0088, 0.0089)`
        and `A_ann(JXP) in (0.0306, 0.0307)` match Table 3 (`0.009` and `0.03 um^2`) within `2.1%`,
        whereas Table 3's node radial diffusion area `8.16 um^2` exceeds Table 1's nodal lateral
        surface `pi * 0.7 * 1` by `> 3.7x` and outer axon lateral surface `pi * 1 * 1` by `> 2.59x`;
    (c) **Verbatim Erratum 5**: at physiological `37 C` with `[K+]_i = 106 mM`, Nernst `E_K([K+]_o)`
        strictly disagrees with Table 2's fixed `E_K = -90 mV` across published thresholds
        (`[K+]_o = 3.2 mM -> E_K < -93 mV`; `5.3 mM -> E_K > -81 mV` with exact pump half-saturation
        `f_K(5.3) = 1/2`; `14.5 mM -> E_K > -54 mV > E_L = -65 mV`), while `E_Na = 45 mV` with
        `[Na+]_i = 10 mM` implies `[Na+]_o < 55 mM`;
    (d) Nodal-to-somatic `g_Na` amplification `0.86 / 0.008 = 107.5 > 100` and exact voltage-factor
        evaluations `f_V(-65) = 17/27`, `f_V(-90) = 6/11`. -/
theorem solution_7_published_witnesses_and_errata3_to_5 :
    let p := witnessYuan2026
    (internodeSubcompartmentSum p.LPNJ p.LJXP p.LIND = 99 ∧
     internodeSubcompartmentSum p.LPNJ p.LJXP p.LIND < p.LInternodeStated ∧
     p.LNode + internodeSubcompartmentSum p.LPNJ p.LJXP p.LIND = p.LInternodeStated) ∧
    ((88 : ℝ) / 10000 < annularArea p.dPNJ p.wPNJ ∧
     annularArea p.dPNJ p.wPNJ < (89 : ℝ) / 10000 ∧
     (306 : ℝ) / 10000 < annularArea p.dJXP p.wJXP ∧
     annularArea p.dJXP p.wJXP < (307 : ℝ) / 10000 ∧
     cylinderLateralArea p.dNode p.LNode < (220 : ℝ) / 100 ∧
     (37 : ℝ) / 10 * cylinderLateralArea p.dNode p.LNode < p.ARadialTable ∧
     (259 : ℝ) / 100 * cylinderLateralArea p.dAxon p.LNode < p.ARadialTable) ∧
    (nernstEK p.VT p.Ki ((32 : ℝ) / 10) < -93 ∧
     -81 < nernstEK p.VT p.Ki ((53 : ℝ) / 10) ∧
     pumpKFactor p.KmK ((53 : ℝ) / 10) = (1 : ℝ) / 2 ∧
     p.EL < nernstEK p.VT p.Ki ((145 : ℝ) / 10) ∧
     -54 < nernstEK p.VT p.Ki ((145 : ℝ) / 10) ∧
     nernstNaoForPotential p.VT p.Nai p.ENa < 55) ∧
    (p.gNaNode / p.gNaSoma = (215 : ℝ) / 2 ∧
     100 < p.gNaNode / p.gNaSoma ∧
     pumpVFactor p.EL = (17 : ℝ) / 27 ∧
     pumpVFactor p.EKTable = (6 : ℝ) / 11) := by
  intro p
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hVT_lo : (2672 : ℝ) / 100 < p.VT := by unfold p witnessYuan2026 thermalVoltage37; norm_num
  have hVT_hi : p.VT < (2673 : ℝ) / 100 := by unfold p witnessYuan2026 thermalVoltage37; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold p internodeSubcompartmentSum witnessYuan2026; norm_num
  · unfold p annularArea cylinderLateralArea witnessYuan2026
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
            by nlinarith, by nlinarith, by nlinarith⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- [K+]_o = 3.2 mM -> ln(106/3.2) > 7/2 since (106/3.2)^2 = 33.125^2 = 1097.265625 > e^7
      have he7 : Real.exp 7 < ((106 : ℝ) / ((32 : ℝ) / 10)) ^ 2 := by
        have hpow : (Real.exp 1) ^ 7 < (2.7182818286 : ℝ) ^ 7 :=
          pow_lt_pow_left₀ he_hi (le_of_lt (Real.exp_pos 1)) (by norm_num)
        rw [exp_pow_eq] at hpow
        have hnum : (2.7182818286 : ℝ) ^ 7 < ((106 : ℝ) / ((32 : ℝ) / 10)) ^ 2 := by norm_num
        simpa using lt_trans hpow hnum
      have hlog7 : (7 : ℝ) < Real.log (((106 : ℝ) / ((32 : ℝ) / 10)) ^ 2) := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 7) he7
      rw [Real.log_pow] at hlog7
      have hlog_neg : Real.log (((32 : ℝ) / 10) / 106) < -((7 : ℝ) / 2) := by
        rw [show ((32 : ℝ) / 10) / 106 = ((106 : ℝ) / ((32 : ℝ) / 10))⁻¹ by norm_num, Real.log_inv]
        norm_num at hlog7
        linarith
      unfold nernstEK
      have hKi : p.Ki = 106 := rfl
      rw [hKi]
      nlinarith
    · -- [K+]_o = 5.3 mM -> 106/5.3 = 20 < e^3
      have he3 : (20 : ℝ) < Real.exp 3 := by
        have hpow : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
          pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
        rw [exp_pow_eq] at hpow
        have hnum : (20 : ℝ) < (2.7182818283 : ℝ) ^ 3 := by norm_num
        simpa using lt_trans hnum hpow
      have hlog3 : Real.log (20 : ℝ) < 3 := by
        simpa [Real.log_exp] using Real.log_lt_log (by norm_num) he3
      have hlog_gt : -(3 : ℝ) < Real.log (((53 : ℝ) / 10) / 106) := by
        rw [show ((53 : ℝ) / 10) / 106 = (20 : ℝ)⁻¹ by norm_num, Real.log_inv]
        linarith
      unfold nernstEK
      have hKi : p.Ki = 106 := rfl
      rw [hKi]
      nlinarith
    · unfold p pumpKFactor witnessYuan2026; norm_num
    · -- [K+]_o = 14.5 mM -> 106/14.5 = 212/29 < e^2 -> E_K > -53.46 > -54 > -65 = E_L
      have he2 : (212 : ℝ) / 29 < Real.exp 2 := by
        have hpow : (2.7182818283 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
          pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
        rw [exp_pow_eq] at hpow
        have hnum : (212 : ℝ) / 29 < (2.7182818283 : ℝ) ^ 2 := by norm_num
        simpa using lt_trans hnum hpow
      have hlog2 : Real.log ((212 : ℝ) / 29) < 2 := by
        simpa [Real.log_exp] using Real.log_lt_log (by norm_num) he2
      have hlog_gt : -(2 : ℝ) < Real.log (((145 : ℝ) / 10) / 106) := by
        rw [show ((145 : ℝ) / 10) / 106 = ((212 : ℝ) / 29)⁻¹ by norm_num, Real.log_inv]
        linarith
      unfold nernstEK
      have hKi : p.Ki = 106 := rfl
      have hEL : p.EL = -65 := rfl
      rw [hKi, hEL]
      nlinarith
    · have he2 : (212 : ℝ) / 29 < Real.exp 2 := by
        have hpow : (2.7182818283 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
          pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
        rw [exp_pow_eq] at hpow
        have hnum : (212 : ℝ) / 29 < (2.7182818283 : ℝ) ^ 2 := by norm_num
        simpa using lt_trans hnum hpow
      have hlog2 : Real.log ((212 : ℝ) / 29) < 2 := by
        simpa [Real.log_exp] using Real.log_lt_log (by norm_num) he2
      have hlog_gt : -(2 : ℝ) < Real.log (((145 : ℝ) / 10) / 106) := by
        rw [show ((145 : ℝ) / 10) / 106 = ((212 : ℝ) / 29)⁻¹ by norm_num, Real.log_inv]
        linarith
      unfold nernstEK
      have hKi : p.Ki = 106 := rfl
      rw [hKi]
      nlinarith
    · -- E_Na = 45 mV with [Na+]_i = 10 mM -> 45 / VT < 17/10 and e^17 < (11/2)^10 -> [Na+]_o < 55 mM
      unfold nernstNaoForPotential
      have hNai : p.Nai = 10 := rfl
      have hENa : p.ENa = 45 := rfl
      rw [hNai, hENa]
      have hratio : (45 : ℝ) / p.VT < (17 : ℝ) / 10 := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      have hexp_lt : Real.exp (45 / p.VT) < Real.exp ((17 : ℝ) / 10) := Real.exp_lt_exp.mpr hratio
      have he17 : Real.exp 17 < ((11 : ℝ) / 2) ^ 10 := by
        have hpow : (Real.exp 1) ^ 17 < (2.7182818286 : ℝ) ^ 17 :=
          pow_lt_pow_left₀ he_hi (le_of_lt (Real.exp_pos 1)) (by norm_num)
        rw [exp_pow_eq] at hpow
        have hnum : (2.7182818286 : ℝ) ^ 17 < ((11 : ℝ) / 2) ^ 10 := by norm_num
        simpa using lt_trans hpow hnum
      have h10pow : (Real.exp ((17 : ℝ) / 10)) ^ 10 < ((11 : ℝ) / 2) ^ 10 := by
        rw [exp_pow_eq]
        simpa [show (10 : ℝ) * ((17 : ℝ) / 10) = 17 by norm_num] using he17
      have hexp17_lt : Real.exp ((17 : ℝ) / 10) < (11 : ℝ) / 2 := by
        by_contra hge
        push Not at hge
        have hle := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11 / 2) hge 10
        linarith
      linarith
  · unfold p pumpVFactor witnessYuan2026; norm_num

end

end BioProblems.PotassiumNeuronElectrodeBifurcation
