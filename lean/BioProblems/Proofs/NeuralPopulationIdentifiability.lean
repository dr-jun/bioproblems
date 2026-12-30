import BioProblems.Statements.NeuralPopulationIdentifiability

/-!
# Proofs for Parameter Estimation and Identifiability in a Neural Population Model for Electro-Cortical Activity

Complete machine-checked Lean 4 proofs for Agus Hartoyo, Peter J. Cadusch, David T. J. Liley,
and Damien G. Hicks (2019), *PLoS Computational Biology* 15(5):e1006694
(DOI:10.1371/journal.pcbi.1006694, PMC6542506, PMID:31145724).
-/

namespace BioProblems.NeuralPopulationIdentifiability

/-! ## Elementary Calculus, Gamma Integral, and Matrix Helpers -/

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * x)) x :=
  ((Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id' x).const_mul c)).congr_deriv (by ring)

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-a * t)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp
    (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))

private lemma tendsto_mul_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => (a * t) * Real.exp (-a * t)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun u : ℝ => u ^ 1 * Real.exp (-u)) Filter.atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Filter.Tendsto (fun t : ℝ => a * t) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop ha
  refine (h1.comp h2).congr (fun t => ?_)
  simp [Function.comp_apply, neg_mul]

private lemma integrableOn_rpow_exp_neg_div {a Theta : ℝ} (ha : 0 < a) (hTh : 0 < Theta) :
    MeasureTheory.IntegrableOn
      (fun s : ℝ => s ^ (a - 1) * Real.exp (-s / Theta)) (Set.Ioi (0 : ℝ)) := by
  have hbase : MeasureTheory.IntegrableOn
      (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (Set.Ioi (0 : ℝ)) :=
    Real.GammaIntegral_convergent ha
  have hscale : MeasureTheory.IntegrableOn
      (fun s : ℝ => Real.exp (-(Theta⁻¹ * s)) * (Theta⁻¹ * s) ^ (a - 1)) (Set.Ioi (0 : ℝ)) := by
    have hcomp :=
      (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (f := fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (c := (0 : ℝ))
        (inv_pos.mpr hTh)).mpr (by simpa [mul_zero] using hbase)
    exact hcomp
  have hmul := hscale.const_mul (Theta ^ (a - 1))
  refine MeasureTheory.IntegrableOn.congr_fun hmul (fun s hs => ?_) measurableSet_Ioi
  have hs0 : 0 < s := hs
  have hTh0 : Theta ≠ 0 := ne_of_gt hTh
  rw [Real.mul_rpow (le_of_lt (inv_pos.mpr hTh)) (le_of_lt hs0)]
  have hpow : Theta ^ (a - 1) * (Theta⁻¹) ^ (a - 1) = 1 := by
    rw [← Real.mul_rpow (le_of_lt hTh) (le_of_lt (inv_pos.mpr hTh)), mul_inv_cancel₀ hTh0,
      Real.one_rpow]
  have hdiv : -(Theta⁻¹ * s) = -s / Theta := by ring
  rw [hdiv]
  calc
    Theta ^ (a - 1) * (Real.exp (-s / Theta) * ((Theta⁻¹) ^ (a - 1) * s ^ (a - 1)))
      = (Theta ^ (a - 1) * (Theta⁻¹) ^ (a - 1)) * (s ^ (a - 1) * Real.exp (-s / Theta)) := by ring
    _ = s ^ (a - 1) * Real.exp (-s / Theta) := by rw [hpow, one_mul]

private lemma integral_rpow_exp_neg_div {a Theta : ℝ} (ha : 0 < a) (hTh : 0 < Theta) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-s / Theta) =
      Theta ^ a * Real.Gamma a := by
  have hgam : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (a - 1) = Real.Gamma a :=
    (Real.Gamma_eq_integral ha).symm
  have hsubst :=
    MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ => s ^ (a - 1) * Real.exp (-s / Theta)) (0 : ℝ) hTh
  simp only [mul_zero, smul_eq_mul] at hsubst
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ), (Theta * x) ^ (a - 1) * Real.exp (-(Theta * x) / Theta) =
        ∫ x in Set.Ioi (0 : ℝ), Theta ^ (a - 1) * (Real.exp (-x) * x ^ (a - 1)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.mul_rpow (le_of_lt hTh) hx0]
    have hdiv : -(Theta * x) / Theta = -x := by field_simp [ne_of_gt hTh]
    rw [hdiv]
    ring
  have hlhs :
      Theta * ∫ x in Set.Ioi (0 : ℝ), (Theta * x) ^ (a - 1) * Real.exp (-(Theta * x) / Theta) =
        ∫ s in Set.Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-s / Theta) := by
    have h1 := congrArg (Theta * ·) hsubst
    have hTh0 : Theta ≠ 0 := ne_of_gt hTh
    calc
      Theta * ∫ x in Set.Ioi (0 : ℝ), (Theta * x) ^ (a - 1) * Real.exp (-(Theta * x) / Theta)
        = Theta * (Theta⁻¹ * ∫ s in Set.Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-s / Theta)) := h1
      _ = (Theta * Theta⁻¹) * ∫ s in Set.Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-s / Theta) := by ring
      _ = ∫ s in Set.Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-s / Theta) := by
        rw [mul_inv_cancel₀ hTh0, one_mul]
  rw [← hlhs, hcongr, MeasureTheory.integral_const_mul, hgam]
  have hpow : Theta * Theta ^ (a - 1) = Theta ^ a := by
    calc
      Theta * Theta ^ (a - 1) = Theta ^ (1 : ℝ) * Theta ^ (a - 1) := by rw [Real.rpow_one]
      _ = Theta ^ (1 + (a - 1)) := (Real.rpow_add hTh 1 (a - 1)).symm
      _ = Theta ^ a := by ring_nf
  calc
    Theta * (Theta ^ (a - 1) * Real.Gamma a)
      = (Theta * Theta ^ (a - 1)) * Real.Gamma a := by ring
    _ = Theta ^ a * Real.Gamma a := by rw [hpow]

private lemma gamma_pdf_moments {K Theta : ℝ} (hK : 0 < K) (hTh : 0 < Theta) :
    (∫ s in Set.Ioi (0 : ℝ), gammaPDF K Theta s = 1) ∧
    (∫ s in Set.Ioi (0 : ℝ), s * gammaPDF K Theta s = K * Theta) ∧
    (∫ s in Set.Ioi (0 : ℝ), (s - K * Theta) ^ 2 * gammaPDF K Theta s = K * Theta ^ 2) := by
  have hGpos : 0 < Real.Gamma K := Real.Gamma_pos_of_pos hK
  have hThK : 0 < Theta ^ K := Real.rpow_pos_of_pos hTh K
  have hden0 : Theta ^ K * Real.Gamma K ≠ 0 := ne_of_gt (mul_pos hThK hGpos)
  have hI0 : ∫ s in Set.Ioi (0 : ℝ), gammaPDF K Theta s = 1 := by
    have hfn :
        (fun s : ℝ => gammaPDF K Theta s) =
          fun s : ℝ => (Theta ^ K * Real.Gamma K)⁻¹ * (s ^ (K - 1) * Real.exp (-s / Theta)) := by
      funext s; unfold gammaPDF; ring
    rw [hfn, MeasureTheory.integral_const_mul, integral_rpow_exp_neg_div hK hTh]
    field_simp [hden0]
  have hI1_eq :
      Set.EqOn (fun s : ℝ => s * gammaPDF K Theta s)
        (fun s : ℝ => (Theta ^ K * Real.Gamma K)⁻¹ * (s ^ ((K + 1) - 1) * Real.exp (-s / Theta)))
        (Set.Ioi 0) := by
    intro s hs
    have hs0 : 0 < s := hs
    unfold gammaPDF
    have hrpow : s * s ^ (K - 1) = s ^ ((K + 1) - 1) := by
      calc
        s * s ^ (K - 1) = s ^ (1 : ℝ) * s ^ (K - 1) := by rw [Real.rpow_one]
        _ = s ^ (1 + (K - 1)) := (Real.rpow_add hs0 1 (K - 1)).symm
        _ = s ^ ((K + 1) - 1) := by ring_nf
    calc
      s * (s ^ (K - 1) * Real.exp (-s / Theta) / (Theta ^ K * Real.Gamma K))
        = (Theta ^ K * Real.Gamma K)⁻¹ * ((s * s ^ (K - 1)) * Real.exp (-s / Theta)) := by ring
      _ = (Theta ^ K * Real.Gamma K)⁻¹ * (s ^ ((K + 1) - 1) * Real.exp (-s / Theta)) := by
        rw [hrpow]
  have hI1 : ∫ s in Set.Ioi (0 : ℝ), s * gammaPDF K Theta s = K * Theta := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hI1_eq,
      MeasureTheory.integral_const_mul, integral_rpow_exp_neg_div (by linarith : 0 < K + 1) hTh,
      Real.Gamma_add_one (ne_of_gt hK), Real.rpow_add hTh, Real.rpow_one]
    field_simp [hden0]
  have hI2_eq :
      Set.EqOn (fun s : ℝ => s ^ 2 * gammaPDF K Theta s)
        (fun s : ℝ => (Theta ^ K * Real.Gamma K)⁻¹ * (s ^ ((K + 2) - 1) * Real.exp (-s / Theta)))
        (Set.Ioi 0) := by
    intro s hs
    have hs0 : 0 < s := hs
    unfold gammaPDF
    have hrpow : s ^ 2 * s ^ (K - 1) = s ^ ((K + 2) - 1) := by
      have hsq : s ^ (2 : ℕ) = s ^ (2 : ℝ) := (Real.rpow_natCast s 2).symm
      rw [hsq, ← Real.rpow_add hs0]
      ring_nf
    calc
      s ^ 2 * (s ^ (K - 1) * Real.exp (-s / Theta) / (Theta ^ K * Real.Gamma K))
        = (Theta ^ K * Real.Gamma K)⁻¹ * ((s ^ 2 * s ^ (K - 1)) * Real.exp (-s / Theta)) := by ring
      _ = (Theta ^ K * Real.Gamma K)⁻¹ * (s ^ ((K + 2) - 1) * Real.exp (-s / Theta)) := by
        rw [hrpow]
  have hI2 : ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * gammaPDF K Theta s = K * (K + 1) * Theta ^ 2 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hI2_eq,
      MeasureTheory.integral_const_mul, integral_rpow_exp_neg_div (by linarith : 0 < K + 2) hTh]
    have hG2 : Real.Gamma (K + 2) = (K + 1) * (K * Real.Gamma K) := by
      have : K + 2 = (K + 1) + 1 := by ring
      rw [this, Real.Gamma_add_one (by linarith), Real.Gamma_add_one (ne_of_gt hK)]
    have hTh2 : Theta ^ (K + 2) = Theta ^ K * Theta ^ 2 := by
      rw [Real.rpow_add hTh, show Theta ^ (2 : ℝ) = Theta ^ (2 : ℕ) from Real.rpow_natCast Theta 2]
    rw [hG2, hTh2]
    field_simp [hden0]
  have hint0 : MeasureTheory.IntegrableOn (gammaPDF K Theta) (Set.Ioi 0) := by
    have h := (integrableOn_rpow_exp_neg_div hK hTh).const_mul (Theta ^ K * Real.Gamma K)⁻¹
    refine MeasureTheory.IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Ioi
    unfold gammaPDF; ring
  have hint1 : MeasureTheory.IntegrableOn (fun s => s * gammaPDF K Theta s) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_rpow_exp_neg_div (by linarith : 0 < K + 1) hTh).const_mul
        (Theta ^ K * Real.Gamma K)⁻¹)
      (fun s hs => (hI1_eq hs).symm) measurableSet_Ioi
  have hint2 : MeasureTheory.IntegrableOn (fun s => s ^ 2 * gammaPDF K Theta s) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_rpow_exp_neg_div (by linarith : 0 < K + 2) hTh).const_mul
        (Theta ^ K * Real.Gamma K)⁻¹)
      (fun s hs => (hI2_eq hs).symm) measurableSet_Ioi
  have hVar : ∫ s in Set.Ioi (0 : ℝ), (s - K * Theta) ^ 2 * gammaPDF K Theta s = K * Theta ^ 2 := by
    have hexp :
        (fun s : ℝ => (s - K * Theta) ^ 2 * gammaPDF K Theta s) =
          fun s : ℝ =>
            (s ^ 2 * gammaPDF K Theta s - (2 * K * Theta) * (s * gammaPDF K Theta s)) +
              (K * Theta) ^ 2 * gammaPDF K Theta s := by
      funext s; ring
    have hadd1 := MeasureTheory.integral_add
      (hint2.sub (hint1.const_mul (2 * K * Theta))) (hint0.const_mul ((K * Theta) ^ 2))
    have hsub1 := MeasureTheory.integral_sub hint2 (hint1.const_mul (2 * K * Theta))
    simp only [Pi.sub_apply] at hadd1 hsub1
    rw [hexp, hadd1, hsub1,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hI2, hI1, hI0]
    ring
  exact ⟨hI0, hI1, hVar⟩

/-! ## Theorem 1 Proof: Liley Model Synaptic Kernel, Sigmoid & Table 1 Errata -/

theorem solution_liley_synaptic_kernel_sigmoid_table1_errata :
    StatementLileyModelSynapticKernelSigmoidAndTable1Errata := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Synaptic alpha-function kernel ODE, peak, and steady-state integral
    intro Gamma gamma hGam hgam
    have hderiv1 : ∀ t : ℝ,
        HasDerivAt (synapticKernel Gamma gamma) (synapticKernelDeriv Gamma gamma t) t := by
      intro t
      have hfn :
          synapticKernel Gamma gamma =
            fun u : ℝ => (Gamma * gamma * Real.exp 1 * u) * Real.exp (-gamma * u) := by
        funext u; unfold synapticKernel; ring
      rw [hfn]
      have h1 : HasDerivAt (fun u : ℝ => Gamma * gamma * Real.exp 1 * u)
          (Gamma * gamma * Real.exp 1 * 1) t :=
        (hasDerivAt_id' t).const_mul (Gamma * gamma * Real.exp 1)
      have h2 := hasDerivAt_exp_mul (-gamma) t
      exact (h1.mul h2).congr_deriv (by unfold synapticKernelDeriv; ring)
    have hderiv2 : ∀ t : ℝ,
        HasDerivAt (synapticKernelDeriv Gamma gamma) (synapticKernelDeriv2 Gamma gamma t) t := by
      intro t
      have hfn :
          synapticKernelDeriv Gamma gamma =
            fun u : ℝ => (Gamma * gamma * Real.exp 1 * (1 - gamma * u)) * Real.exp (-gamma * u) := by
        funext u; unfold synapticKernelDeriv; ring
      rw [hfn]
      have h1 : HasDerivAt (fun u : ℝ => Gamma * gamma * Real.exp 1 * (1 - gamma * u))
          (Gamma * gamma * Real.exp 1 * (0 - gamma * 1)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul gamma)).const_mul _
      have h2 := hasDerivAt_exp_mul (-gamma) t
      exact (h1.mul h2).congr_deriv (by unfold synapticKernelDeriv2; ring)
    have hpeak : synapticKernel Gamma gamma (1 / gamma) = Gamma := by
      unfold synapticKernel
      have hgam0 : gamma ≠ 0 := ne_of_gt hgam
      have hexp : Real.exp 1 * Real.exp (-gamma * (1 / gamma)) = 1 := by
        rw [← Real.exp_add]
        have : (1 : ℝ) + -gamma * (1 / gamma) = 0 := by field_simp [hgam0]; ring
        rw [this, Real.exp_zero]
      calc
        Gamma * gamma * Real.exp 1 * (1 / gamma) * Real.exp (-gamma * (1 / gamma))
          = Gamma * (gamma * (1 / gamma)) * (Real.exp 1 * Real.exp (-gamma * (1 / gamma))) := by ring
        _ = Gamma * 1 * 1 := by rw [mul_one_div_cancel hgam0, hexp]
        _ = Gamma := by ring
    have hle : ∀ t : ℝ, 0 ≤ t → synapticKernel Gamma gamma t ≤ Gamma := by
      intro t _
      unfold synapticKernel
      have hexp_le : gamma * t ≤ Real.exp (gamma * t - 1) := by
        linarith [Real.add_one_le_exp (gamma * t - 1)]
      have hcomb : Real.exp 1 * Real.exp (-gamma * t) = Real.exp (1 - gamma * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hprod : (gamma * t) * Real.exp (1 - gamma * t) ≤ 1 := by
        calc
          (gamma * t) * Real.exp (1 - gamma * t)
            ≤ Real.exp (gamma * t - 1) * Real.exp (1 - gamma * t) :=
              mul_le_mul_of_nonneg_right hexp_le (le_of_lt (Real.exp_pos _))
          _ = Real.exp ((gamma * t - 1) + (1 - gamma * t)) := (Real.exp_add _ _).symm
          _ = 1 := by ring_nf; exact Real.exp_zero
      calc
        Gamma * gamma * Real.exp 1 * t * Real.exp (-gamma * t)
          = Gamma * ((gamma * t) * (Real.exp 1 * Real.exp (-gamma * t))) := by ring
        _ = Gamma * ((gamma * t) * Real.exp (1 - gamma * t)) := by rw [hcomb]
        _ ≤ Gamma * 1 := mul_le_mul_of_nonneg_left hprod (le_of_lt hGam)
        _ = Gamma := mul_one Gamma
    have hlt : ∀ t : ℝ, 0 ≤ t → t ≠ 1 / gamma → synapticKernel Gamma gamma t < Gamma := by
      intro t _ hne
      unfold synapticKernel
      have hne1 : gamma * t - 1 ≠ 0 := by
        intro h0
        apply hne
        have hgt1 : gamma * t = 1 := by linarith
        field_simp [ne_of_gt hgam]
        linarith
      have hexp_lt : gamma * t < Real.exp (gamma * t - 1) := by
        linarith [Real.add_one_lt_exp hne1]
      have hcomb : Real.exp 1 * Real.exp (-gamma * t) = Real.exp (1 - gamma * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hprod : (gamma * t) * Real.exp (1 - gamma * t) < 1 := by
        calc
          (gamma * t) * Real.exp (1 - gamma * t)
            < Real.exp (gamma * t - 1) * Real.exp (1 - gamma * t) :=
              mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos _)
          _ = Real.exp ((gamma * t - 1) + (1 - gamma * t)) := (Real.exp_add _ _).symm
          _ = 1 := by ring_nf; exact Real.exp_zero
      calc
        Gamma * gamma * Real.exp 1 * t * Real.exp (-gamma * t)
          = Gamma * ((gamma * t) * (Real.exp 1 * Real.exp (-gamma * t))) := by ring
        _ = Gamma * ((gamma * t) * Real.exp (1 - gamma * t)) := by rw [hcomb]
        _ < Gamma * 1 := mul_lt_mul_of_pos_left hprod hGam
        _ = Gamma := mul_one Gamma
    have hint : ∫ t in Set.Ioi (0 : ℝ), synapticKernel Gamma gamma t = Gamma * Real.exp 1 / gamma := by
      let F : ℝ → ℝ :=
        fun t => -(Gamma * Real.exp 1 / gamma) * (gamma * t + 1) * Real.exp (-gamma * t)
      have hFderiv : ∀ t : ℝ, HasDerivAt F (synapticKernel Gamma gamma t) t := by
        intro t
        have h1 : HasDerivAt (fun u : ℝ => -(Gamma * Real.exp 1 / gamma) * (gamma * u + 1))
            (-(Gamma * Real.exp 1 / gamma) * (gamma * 1 + 0)) t :=
          (((hasDerivAt_id' t).const_mul gamma).add (hasDerivAt_const t (1 : ℝ))).const_mul _
        have h2 := hasDerivAt_exp_mul (-gamma) t
        refine (h1.mul h2).congr_deriv ?_
        unfold synapticKernel
        field_simp [ne_of_gt hgam]
        ring
      have hFtend : Filter.Tendsto F Filter.atTop (nhds 0) := by
        have hFeq :
            F = fun t : ℝ =>
              -(Gamma * Real.exp 1 / gamma) *
                ((gamma * t) * Real.exp (-gamma * t) + Real.exp (-gamma * t)) := by
          funext t; dsimp [F]; ring
        rw [hFeq]
        have hsum : Filter.Tendsto
            (fun t : ℝ => (gamma * t) * Real.exp (-gamma * t) + Real.exp (-gamma * t))
            Filter.atTop (nhds (0 + 0)) :=
          (tendsto_mul_exp_neg_mul_atTop hgam).add (tendsto_exp_neg_mul_atTop hgam)
        simpa using hsum.const_mul (-(Gamma * Real.exp 1 / gamma))
      have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ synapticKernel Gamma gamma t := by
        intro t ht
        unfold synapticKernel
        have ht0 : 0 ≤ t := le_of_lt ht
        positivity
      have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
        (hFderiv 0).continuousAt.continuousWithinAt
        (fun t _ => hFderiv t) hnonneg hFtend
      have hF0 : F 0 = -(Gamma * Real.exp 1 / gamma) := by
        dsimp [F]; simp
      rw [hftc, hF0]; ring
    refine ⟨?_, ?_, ?_, hpeak, hle, hlt, hint⟩
    · unfold synapticKernel; ring
    · unfold synapticKernelDeriv; simp
    · intro t
      refine ⟨hderiv1 t, hderiv2 t, ?_⟩
      unfold synapticKernelDeriv2 synapticKernelDeriv synapticKernel; ring
  · -- Part 2: Sigmoid firing-rate saturation, logistic derivative, max slope, strict monotonicity
    intro Smax mu sig hSmax hsig
    have hmid : firingRate Smax mu sig mu = Smax / 2 := by
      unfold firingRate; simp; ring
    have hbnd : ∀ h : ℝ, 0 < firingRate Smax mu sig h ∧ firingRate Smax mu sig h < Smax := by
      intro h
      unfold firingRate
      have he : 0 < Real.exp (-Real.sqrt 2 * (h - mu) / sig) := Real.exp_pos _
      have hd : 1 < 1 + Real.exp (-Real.sqrt 2 * (h - mu) / sig) := by linarith
      exact ⟨div_pos hSmax (by linarith), div_lt_self hSmax hd⟩
    have hderiv : ∀ h : ℝ,
        HasDerivAt (firingRate Smax mu sig) (firingRateDeriv Smax mu sig h) h ∧
        0 < firingRateDeriv Smax mu sig h ∧
        firingRateDeriv Smax mu sig h ≤ Real.sqrt 2 * Smax / (4 * sig) := by
      intro h
      let e := Real.exp (-Real.sqrt 2 * (h - mu) / sig)
      have he : 0 < e := Real.exp_pos _
      have hd0 : 1 + e ≠ 0 := by positivity
      have harg : HasDerivAt (fun x : ℝ => -Real.sqrt 2 * (x - mu) / sig)
          (-Real.sqrt 2 / sig) h := by
        have h1 : HasDerivAt (fun x : ℝ => x - mu) (1 - 0) h :=
          (hasDerivAt_id' h).sub (hasDerivAt_const h mu)
        exact ((h1.const_mul (-Real.sqrt 2)).div_const sig).congr_deriv (by ring)
      have hexp : HasDerivAt (fun x : ℝ => 1 + Real.exp (-Real.sqrt 2 * (x - mu) / sig))
          (0 + e * (-Real.sqrt 2 / sig)) h :=
        (hasDerivAt_const h (1 : ℝ)).add ((Real.hasDerivAt_exp _).comp h harg)
      have hdiv := (hasDerivAt_const h Smax).div hexp hd0
      have hd_eq : HasDerivAt (firingRate Smax mu sig) (firingRateDeriv Smax mu sig h) h := by
        refine hdiv.congr_deriv ?_
        unfold firingRateDeriv firingRate
        dsimp [e] at hd0 ⊢
        field_simp [ne_of_gt hSmax, ne_of_gt hsig, hd0]
        ring
      have hS := hbnd h
      have h1m : 0 < 1 - firingRate Smax mu sig h / Smax := by
        have hlt1 : firingRate Smax mu sig h / Smax < 1 := (div_lt_one hSmax).mpr hS.2
        linarith
      have hpos : 0 < firingRateDeriv Smax mu sig h := by
        unfold firingRateDeriv
        have hrt : 0 < Real.sqrt 2 / sig := div_pos (Real.sqrt_pos.mpr (by norm_num)) hsig
        exact mul_pos (mul_pos hrt hS.1) h1m
      have hmax : firingRateDeriv Smax mu sig h ≤ Real.sqrt 2 * Smax / (4 * sig) := by
        unfold firingRateDeriv
        set u := firingRate Smax mu sig h / Smax
        have hu : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
        have hcoeff : 0 ≤ Real.sqrt 2 * Smax / sig := by positivity
        have hrew :
            (Real.sqrt 2 / sig) * firingRate Smax mu sig h * (1 - firingRate Smax mu sig h / Smax) =
              (Real.sqrt 2 * Smax / sig) * (u * (1 - u)) := by
          dsimp [u]; field_simp [ne_of_gt hSmax, ne_of_gt hsig]
        rw [hrew]
        calc
          (Real.sqrt 2 * Smax / sig) * (u * (1 - u))
            ≤ (Real.sqrt 2 * Smax / sig) * (1 / 4) := mul_le_mul_of_nonneg_left hu hcoeff
          _ = Real.sqrt 2 * Smax / (4 * sig) := by ring
      exact ⟨hd_eq, hpos, hmax⟩
    have hmax_at : firingRateDeriv Smax mu sig mu = Real.sqrt 2 * Smax / (4 * sig) := by
      unfold firingRateDeriv
      rw [hmid]
      field_simp [ne_of_gt hSmax, ne_of_gt hsig]
      ring
    have hmono : StrictMono (firingRate Smax mu sig) :=
      strictMono_of_deriv_pos (fun h => by rw [(hderiv h).1.deriv]; exact (hderiv h).2.1)
    exact ⟨hmid, hbnd, hderiv, hmax_at, hmono⟩
  · -- Part 3: Physiological equilibrium convex-hull enclosure
    intro hRest hEeq hIeq hStar Ie Ii hIR hRE hIe hIi
    have hposE : 0 < hEeq - hRest := by linarith
    have hnegI : hIeq - hRest < 0 := by linarith
    have hrevE : revFactor hEeq hRest hRest = 1 := by
      unfold revFactor
      rw [abs_of_pos hposE, div_self (ne_of_gt hposE)]
    have hrevI : revFactor hIeq hRest hRest = -1 := by
      unfold revFactor
      rw [abs_of_neg hnegI]
      field_simp [ne_of_lt hnegI]
    refine ⟨hrevE, hrevI, ?_⟩
    intro heq
    unfold revFactor at heq
    rw [abs_of_pos hposE, abs_of_neg hnegI] at heq
    constructor
    · by_contra hle
      push Not at hle
      have h1 : 0 < hRest - hStar := by linarith
      have h2 : 0 ≤ (hEeq - hStar) / (hEeq - hRest) * Ie :=
        mul_nonneg (div_nonneg (by linarith) (le_of_lt hposE)) hIe
      have h3 : 0 ≤ (hIeq - hStar) / -(hIeq - hRest) * Ii :=
        mul_nonneg (div_nonneg (by linarith) (by linarith)) hIi
      linarith
    · by_contra hge
      push Not at hge
      have h1 : hRest - hStar < 0 := by linarith
      have h2 : (hEeq - hStar) / (hEeq - hRest) * Ie ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hposE)) hIe
      have h3 : (hIeq - hStar) / -(hIeq - hRest) * Ii ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hIi
      linarith
  · -- Part 4: Table 1 Row 4 erratum sign reversal across resting & threshold potentials
    intro hRest hIeq hR1 hR2 hI1 hI2
    have hdiff : 40 ≤ hIeq - hRest := by linarith
    have hpos : 0 < hIeq - hRest := by linarith
    refine ⟨hdiff, ?_, ?_⟩
    · unfold revFactor; rw [abs_of_pos hpos, div_self (ne_of_gt hpos)]
    · intro h _ hh2
      unfold revFactor
      rw [abs_of_pos hpos]
      exact div_pos (by linarith) hpos
  · -- Part 5: Table 1 Row 4 equilibrium depolarization & positive-feedback sign reversal
    intro hErest hIrest hEq hE hI Iee Iie Iei Iii cei cie cii tauE tauI
      hER1 hER2 hIR1 hIR2 hEq1 hEq2 hIee hIie hIei hIii hcei hcie hcii htauE htauI heqE heqI
    have hposE : 0 < hEq - hErest := by linarith
    have hposI : 0 < hEq - hIrest := by linarith
    unfold revFactor at heqE heqI
    rw [abs_of_pos hposE] at heqE
    rw [abs_of_pos hposI] at heqI
    have hhE1 : hErest < hE := by
      by_contra hle; push Not at hle
      have h1 : 0 ≤ hErest - hE := by linarith
      have h2 : 0 < (hEq - hE) / (hEq - hErest) * Iee :=
        mul_pos (div_pos (by linarith) hposE) hIee
      have h3 : 0 < (hEq - hE) / (hEq - hErest) * Iie :=
        mul_pos (div_pos (by linarith) hposE) hIie
      linarith
    have hhE2 : hE < hEq := by
      by_contra hge; push Not at hge
      have h1 : hErest - hE < 0 := by linarith
      have h2 : (hEq - hE) / (hEq - hErest) * Iee ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hposE)) (le_of_lt hIee)
      have h3 : (hEq - hE) / (hEq - hErest) * Iie ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hposE)) (le_of_lt hIie)
      linarith
    have hhI1 : hIrest < hI := by
      by_contra hle; push Not at hle
      have h1 : 0 ≤ hIrest - hI := by linarith
      have h2 : 0 < (hEq - hI) / (hEq - hIrest) * Iei :=
        mul_pos (div_pos (by linarith) hposI) hIei
      have h3 : 0 < (hEq - hI) / (hEq - hIrest) * Iii :=
        mul_pos (div_pos (by linarith) hposI) hIii
      linarith
    have hhI2 : hI < hEq := by
      by_contra hge; push Not at hge
      have h1 : hIrest - hI < 0 := by linarith
      have h2 : (hEq - hI) / (hEq - hIrest) * Iei ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hposI)) (le_of_lt hIei)
      have h3 : (hEq - hI) / (hEq - hIrest) * Iii ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hposI)) (le_of_lt hIii)
      linarith
    have hrE : 0 < revFactor hEq hErest hE := by
      unfold revFactor; rw [abs_of_pos hposE]; exact div_pos (by linarith) hposE
    have hrI : 0 < revFactor hEq hIrest hI := by
      unfold revFactor; rw [abs_of_pos hposI]; exact div_pos (by linarith) hposI
    refine ⟨hhE1, hhE2, hhI1, hhI2, hrE, ?_, ?_⟩
    · exact div_pos (mul_pos hrI hcii) htauI
    · exact div_pos (mul_pos (mul_pos (mul_pos hrE hrI) hcei) hcie) (mul_pos htauE htauI)

/-! ## Theorem 2 Proof: 6x6 Linearization, Cancellation to Eqs. (8)-(10), & 6D Lie Symmetries -/

private lemma det_linearizedMatrix6_nz
    (k11 k22 k33 k44 k55 k66 k13 k15 k24 k26 k31 k41 k52 k62 : ℂ)
    (h33 : k33 ≠ 0) (h44 : k44 ≠ 0) (h55 : k55 ≠ 0) (h66 : k66 ≠ 0) :
    Matrix.det (linearizedMatrix6 k11 k22 k33 k44 k55 k66 k13 k15 k24 k26 k31 k41 k52 k62) =
      (k11 * k33 - k13 * k31) * (k22 * k66 - k26 * k62) * k44 * k55 -
        k15 * k24 * k41 * k52 * k33 * k66 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![k11, 0; 0, k22]
  let B : Matrix (Fin 2) (Fin 4) ℂ := !![k13, 0, k15, 0; 0, k24, 0, k26]
  let C : Matrix (Fin 4) (Fin 2) ℂ := !![k31, 0; k41, 0; 0, k52; 0, k62]
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![k33, k44, k55, k66]
  let Dinv : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![k33⁻¹, k44⁻¹, k55⁻¹, k66⁻¹]
  have hM : linearizedMatrix6 k11 k22 k33 k44 k55 k66 k13 k15 k24 k26 k31 k41 k52 k62 =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [linearizedMatrix6, A, B, C, D, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv, Fin.addCases]
  have hDmul : Dinv * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, h33, h44, h55, h66]
  let L : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℂ := Matrix.fromBlocks 1 (-(B * Dinv)) 0 1
  have hdetL : Matrix.det L = 1 := by
    dsimp [L]; rw [Matrix.det_fromBlocks_zero₂₁]; simp
  have hLM : L * Matrix.fromBlocks A B C D = Matrix.fromBlocks (A - B * Dinv * C) 0 C D := by
    dsimp [L]
    rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [Matrix.mul_assoc, hDmul, sub_eq_add_neg]
  have hdetBlk : Matrix.det (Matrix.fromBlocks A B C D) =
      Matrix.det (A - B * Dinv * C) * Matrix.det D := by
    have h1 := congrArg Matrix.det hLM
    rw [Matrix.det_mul, hdetL, one_mul, Matrix.det_fromBlocks_zero₁₂] at h1
    exact h1
  rw [hM, Matrix.det_reindex_self, hdetBlk]
  have hdetD : Matrix.det D = k33 * k44 * k55 * k66 := by
    dsimp [D]; rw [Matrix.det_diagonal, Fin.prod_univ_four]; simp [mul_assoc]
  have hdetS : Matrix.det (A - B * Dinv * C) =
      (k11 - k13 * k33⁻¹ * k31) * (k22 - k26 * k66⁻¹ * k62) -
        (k15 * k55⁻¹ * k52) * (k24 * k44⁻¹ * k41) := by
    rw [Matrix.det_fin_two]
    simp [A, B, C, Dinv, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.mul_apply]
    ring
  rw [hdetS, hdetD]
  field_simp [h33, h44, h55, h66]

private lemma eq_at_zero_of_eventually_eq {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hev : ∀ᶠ n : ℕ in Filter.atTop, f (((n : ℂ) + 1)⁻¹) = g (((n : ℂ) + 1)⁻¹)) :
    f 0 = g 0 := by
  have hzero : Filter.Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) Filter.atTop (nhds (0 : ℂ)) := by
    have hR : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hC := (Complex.continuous_ofReal.tendsto 0).comp hR
    have hC' : Filter.Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) Filter.atTop (nhds ((0 : ℝ) : ℂ)) := by
      refine hC.congr (fun n => ?_)
      simp [Function.comp_apply]
    simpa using hC'
  have htf : Filter.Tendsto (fun n : ℕ => f (((n : ℂ) + 1)⁻¹)) Filter.atTop (nhds (f 0)) :=
    (hf.tendsto 0).comp hzero
  have htg : Filter.Tendsto (fun n : ℕ => g (((n : ℂ) + 1)⁻¹)) Filter.atTop (nhds (g 0)) :=
    (hg.tendsto 0).comp hzero
  exact tendsto_nhds_unique (htf.congr' hev) htg

private lemma eventually_add_inv_ne_zero (c : ℂ) :
    ∀ᶠ n : ℕ in Filter.atTop, c + ((n : ℂ) + 1)⁻¹ ≠ 0 := by
  have hzero : Filter.Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) Filter.atTop (nhds (0 : ℂ)) := by
    have hR : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hC := (Complex.continuous_ofReal.tendsto 0).comp hR
    have hC' : Filter.Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) Filter.atTop (nhds ((0 : ℝ) : ℂ)) := by
      refine hC.congr (fun n => ?_)
      simp [Function.comp_apply]
    simpa using hC'
  by_cases hc : c = 0
  · subst hc
    refine Filter.Eventually.of_forall (fun n => ?_)
    rw [zero_add]
    exact inv_ne_zero (by exact_mod_cast (Nat.succ_ne_zero n))
  · have hlim : Filter.Tendsto (fun n : ℕ => c + ((n : ℂ) + 1)⁻¹) Filter.atTop (nhds c) := by
      simpa using tendsto_const_nhds.add hzero
    exact hlim.eventually_ne hc

private lemma det_linearizedMatrix6
    (k11 k22 k33 k44 k55 k66 k13 k15 k24 k26 k31 k41 k52 k62 : ℂ) :
    Matrix.det (linearizedMatrix6 k11 k22 k33 k44 k55 k66 k13 k15 k24 k26 k31 k41 k52 k62) =
      (k11 * k33 - k13 * k31) * (k22 * k66 - k26 * k62) * k44 * k55 -
        k15 * k24 * k41 * k52 * k33 * k66 := by
  have h0 := eq_at_zero_of_eventually_eq
    (f := fun t : ℂ =>
      Matrix.det (linearizedMatrix6 k11 k22 (k33 + t) (k44 + t) (k55 + t) (k66 + t)
        k13 k15 k24 k26 k31 k41 k52 k62))
    (g := fun t : ℂ =>
      (k11 * (k33 + t) - k13 * k31) * (k22 * (k66 + t) - k26 * k62) * (k44 + t) * (k55 + t) -
        k15 * k24 * k41 * k52 * (k33 + t) * (k66 + t))
    (by
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      fin_cases i <;> fin_cases j <;> simp [linearizedMatrix6] <;> fun_prop)
    (by fun_prop)
    (by
      filter_upwards [eventually_add_inv_ne_zero k33, eventually_add_inv_ne_zero k44,
        eventually_add_inv_ne_zero k55, eventually_add_inv_ne_zero k66] with n h3 h4 h5 h6
      exact det_linearizedMatrix6_nz k11 k22 (k33 + ((n : ℂ) + 1)⁻¹) (k44 + ((n : ℂ) + 1)⁻¹)
        (k55 + ((n : ℂ) + 1)⁻¹) (k66 + ((n : ℂ) + 1)⁻¹) k13 k15 k24 k26 k31 k41 k52 k62 h3 h4 h5 h6)
  simp only [add_zero] at h0
  exact h0

private lemma det_linearizedCramerNum6_nz
    (k22 k33 k44 k55 k66 k13 k15 k24 k26 k52 k62 : ℂ)
    (h33 : k33 ≠ 0) (h44 : k44 ≠ 0) (h55 : k55 ≠ 0) (h66 : k66 ≠ 0) :
    Matrix.det (linearizedCramerNum6 k22 k33 k44 k55 k66 k13 k15 k24 k26 k52 k62) =
      -(k13 * k44 * k55 * (k22 * k66 - k26 * k62)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, k22]
  let B : Matrix (Fin 2) (Fin 4) ℂ := !![k13, 0, k15, 0; 0, k24, 0, k26]
  let C : Matrix (Fin 4) (Fin 2) ℂ := !![1, 0; 0, 0; 0, k52; 0, k62]
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![k33, k44, k55, k66]
  let Dinv : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![k33⁻¹, k44⁻¹, k55⁻¹, k66⁻¹]
  have hM : linearizedCramerNum6 k22 k33 k44 k55 k66 k13 k15 k24 k26 k52 k62 =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [linearizedCramerNum6, A, B, C, D, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv, Fin.addCases]
  have hDmul : Dinv * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, h33, h44, h55, h66]
  let L : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℂ := Matrix.fromBlocks 1 (-(B * Dinv)) 0 1
  have hdetL : Matrix.det L = 1 := by
    dsimp [L]; rw [Matrix.det_fromBlocks_zero₂₁]; simp
  have hLM : L * Matrix.fromBlocks A B C D = Matrix.fromBlocks (A - B * Dinv * C) 0 C D := by
    dsimp [L]
    rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [Matrix.mul_assoc, hDmul, sub_eq_add_neg]
  have hdetBlk : Matrix.det (Matrix.fromBlocks A B C D) =
      Matrix.det (A - B * Dinv * C) * Matrix.det D := by
    have h1 := congrArg Matrix.det hLM
    rw [Matrix.det_mul, hdetL, one_mul, Matrix.det_fromBlocks_zero₁₂] at h1
    exact h1
  rw [hM, Matrix.det_reindex_self, hdetBlk]
  have hdetD : Matrix.det D = k33 * k44 * k55 * k66 := by
    dsimp [D]; rw [Matrix.det_diagonal, Fin.prod_univ_four]; simp [mul_assoc]
  have hdetS : Matrix.det (A - B * Dinv * C) =
      -(k13 * k33⁻¹) * (k22 - k26 * k66⁻¹ * k62) := by
    rw [Matrix.det_fin_two]
    have h00 : (A - B * Dinv * C) 0 0 = -(k13 * k33⁻¹) := by
      simp [A, B, C, Dinv, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.mul_apply]
    have h01 : (A - B * Dinv * C) 0 1 = -(k15 * k55⁻¹ * k52) := by
      simp [A, B, C, Dinv, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.mul_apply]
      ring
    have h10 : (A - B * Dinv * C) 1 0 = 0 := by
      simp [A, B, C, Dinv, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.mul_apply]
    have h11 : (A - B * Dinv * C) 1 1 = k22 - k26 * k66⁻¹ * k62 := by
      simp [A, B, C, Dinv, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.mul_apply]
      ring
    rw [h00, h01, h10, h11]; ring
  rw [hdetS, hdetD]
  field_simp [h33, h44, h55, h66]

private lemma det_linearizedCramerNum6
    (k22 k33 k44 k55 k66 k13 k15 k24 k26 k52 k62 : ℂ) :
    Matrix.det (linearizedCramerNum6 k22 k33 k44 k55 k66 k13 k15 k24 k26 k52 k62) =
      -(k13 * k44 * k55 * (k22 * k66 - k26 * k62)) := by
  have h0 := eq_at_zero_of_eventually_eq
    (f := fun t : ℂ =>
      Matrix.det (linearizedCramerNum6 k22 (k33 + t) (k44 + t) (k55 + t) (k66 + t)
        k13 k15 k24 k26 k52 k62))
    (g := fun t : ℂ =>
      -(k13 * (k44 + t) * (k55 + t) * (k22 * (k66 + t) - k26 * k62)))
    (by
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      fin_cases i <;> fin_cases j <;> simp [linearizedCramerNum6] <;> fun_prop)
    (by fun_prop)
    (by
      filter_upwards [eventually_add_inv_ne_zero k33, eventually_add_inv_ne_zero k44,
        eventually_add_inv_ne_zero k55, eventually_add_inv_ne_zero k66] with n h3 h4 h5 h6
      exact det_linearizedCramerNum6_nz k22 (k33 + ((n : ℂ) + 1)⁻¹) (k44 + ((n : ℂ) + 1)⁻¹)
        (k55 + ((n : ℂ) + 1)⁻¹) (k66 + ((n : ℂ) + 1)⁻¹) k13 k15 k24 k26 k52 k62 h3 h4 h5 h6)
  simp only [add_zero] at h0
  exact h0

private lemma revFactor_shift (hEq hRest h d : ℝ) :
    revFactor (hEq + d) (hRest + d) (h + d) = revFactor hEq hRest h := by
  unfold revFactor
  have h1 : (hEq + d) - (h + d) = hEq - h := by ring
  have h2 : (hEq + d) - (hRest + d) = hEq - hRest := by ring
  rw [h1, h2]

private lemma revFactor_scale {k : ℝ} (hk : 0 < k) (hEq hRest h : ℝ) :
    revFactor (k * hEq) (k * hRest) (k * h) = revFactor hEq hRest h := by
  unfold revFactor
  have h1 : k * hEq - k * h = k * (hEq - h) := by ring
  have h2 : |k * hEq - k * hRest| = k * |hEq - hRest| := by
    rw [show k * hEq - k * hRest = k * (hEq - hRest) by ring, abs_mul, abs_of_pos hk]
  rw [h1, h2, mul_div_mul_left _ _ (ne_of_gt hk)]

private lemma firingRate_shift (Smax mu sig h d : ℝ) :
    firingRate Smax (mu + d) sig (h + d) = firingRate Smax mu sig h := by
  unfold firingRate
  have : (h + d) - (mu + d) = h - mu := by ring
  rw [this]

private lemma firingRateDeriv_shift (Smax mu sig h d : ℝ) :
    firingRateDeriv Smax (mu + d) sig (h + d) = firingRateDeriv Smax mu sig h := by
  unfold firingRateDeriv
  rw [firingRate_shift]

private lemma firingRate_scale_Smax (c Smax mu sig h : ℝ) :
    firingRate (c * Smax) mu sig h = c * firingRate Smax mu sig h := by
  unfold firingRate; ring

private lemma firingRateDeriv_scale_Smax {c : ℝ} (hc : c ≠ 0) (Smax mu sig h : ℝ) :
    firingRateDeriv (c * Smax) mu sig h = c * firingRateDeriv Smax mu sig h := by
  unfold firingRateDeriv
  rw [firingRate_scale_Smax]
  have hdiv : c * firingRate Smax mu sig h / (c * Smax) = firingRate Smax mu sig h / Smax :=
    mul_div_mul_left _ _ hc
  rw [hdiv]; ring

private lemma firingRate_scale_voltage {k : ℝ} (hk : 0 < k) (Smax mu sig h : ℝ) :
    firingRate Smax (k * mu) (k * sig) (k * h) = firingRate Smax mu sig h := by
  unfold firingRate
  have harg : -Real.sqrt 2 * (k * h - k * mu) / (k * sig) = -Real.sqrt 2 * (h - mu) / sig := by
    have hk0 : k ≠ 0 := ne_of_gt hk
    have : -Real.sqrt 2 * (k * h - k * mu) = k * (-Real.sqrt 2 * (h - mu)) := by ring
    rw [this, mul_div_mul_left _ _ hk0]
  rw [harg]

private lemma firingRateDeriv_scale_voltage {k : ℝ} (hk : 0 < k) (Smax mu sig h : ℝ) :
    firingRateDeriv Smax (k * mu) (k * sig) (k * h) = (1 / k) * firingRateDeriv Smax mu sig h := by
  unfold firingRateDeriv
  rw [firingRate_scale_voltage hk]
  field_simp [ne_of_gt hk]

theorem solution_linearized_transfer_cancellation_and_7param_reduction :
    StatementLinearizedTransferCancellationAndCanonical7ParamReduction := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact 6x6 determinant and Cramer numerator
    intro k11 k22 k33 k44 k55 k66 k13 k15 k24 k26 k31 k41 k52 k62
    exact ⟨det_linearizedMatrix6 k11 k22 k33 k44 k55 k66 k13 k15 k24 k26 k31 k41 k52 k62,
      det_linearizedCramerNum6 k22 k33 k44 k55 k66 k13 k15 k24 k26 k52 k62⟩
  · -- Part 2: Degree-4 cancellation k33 * k55 deriving Eqs. (8)-(10)
    intro k11 k22 k33 k55 k13 k15 k24 k26 k31 k41 k52 k62 hk33 hk55 hk13 hd1 hd2 hd3
    rw [det_linearizedCramerNum6, det_linearizedMatrix6]
    unfold transferEq8 transferH1 transferH2
    dsimp only
    have hsum :
        1 + k13 / (k13 * k31 - k11 * k33) *
          (k15 * k24 * k41 * k52 / (k13 * (k22 * k55 - k26 * k62))) =
        -(((k11 * k33 - k13 * k31) * (k22 * k55 - k26 * k62) - k15 * k24 * k41 * k52) /
          ((k13 * k31 - k11 * k33) * (k22 * k55 - k26 * k62))) := by
      field_simp [hk13, hd1, hd2]
      ring
    have hfac :
        (k11 * k33 - k13 * k31) * (k22 * k55 - k26 * k62) * k33 * k55 -
          k15 * k24 * k41 * k52 * k33 * k55 =
        k33 * k55 * ((k11 * k33 - k13 * k31) * (k22 * k55 - k26 * k62) -
          k15 * k24 * k41 * k52) := by ring
    rw [hsum, hfac]
    have hL :
        -(k13 * k33 * k55 * (k22 * k55 - k26 * k62)) /
          (k33 * k55 * ((k11 * k33 - k13 * k31) * (k22 * k55 - k26 * k62) -
            k15 * k24 * k41 * k52)) =
        -(k13 * (k22 * k55 - k26 * k62)) /
          ((k11 * k33 - k13 * k31) * (k22 * k55 - k26 * k62) - k15 * k24 * k41 * k52) := by
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hk33 hk55) hd3) hd3]; ring
    have hR :
        k13 / (k13 * k31 - k11 * k33) /
          -(((k11 * k33 - k13 * k31) * (k22 * k55 - k26 * k62) - k15 * k24 * k41 * k52) /
            ((k13 * k31 - k11 * k33) * (k22 * k55 - k26 * k62))) =
        -(k13 * (k22 * k55 - k26 * k62)) /
          ((k11 * k33 - k13 * k31) * (k22 * k55 - k26 * k62) - k15 * k24 * k41 * k52) := by
      rw [div_neg, div_div_div_eq, ← neg_div]
      rw [div_eq_div_iff (mul_ne_zero hd1 hd3) hd3]; ring
    rw [hL, hR]
  · -- Part 3: Canonical 8-parameter reduced transfer function
    intro te ti ae ai ge gi bee bii Cei k13 k15 k24 k26 k31 k41 k52 k62 s
      hte hti hk13 hbee hbii hCei hPe hPi hD
    unfold reducedPe at hPe hD
    unfold reducedPi at hPi hD
    unfold transferEq8 transferH1 transferH2 reducedTransfer reducedPe reducedPi
    dsimp only
    have h1 : k13 * k31 - te * (s + ae) * (s + ge) ^ 2 = -(te * ((s + ae) * (s + ge) ^ 2 - bee)) := by
      rw [hbee]; ring
    have h2 : ti * (s + ai) * (s + gi) ^ 2 - k26 * k62 = ti * ((s + ai) * (s + gi) ^ 2 - bii) := by
      rw [hbii]; ring
    have hd1 : k13 * k31 - te * (s + ae) * (s + ge) ^ 2 ≠ 0 := by rw [h1]; exact neg_ne_zero.mpr hPe
    have hd2 : ti * (s + ai) * (s + gi) ^ 2 - k26 * k62 ≠ 0 := by rw [h2]; exact hPi
    have hloop :
        1 + k13 / (k13 * k31 - te * (s + ae) * (s + ge) ^ 2) *
          (k15 * k24 * k41 * k52 / (k13 * (ti * (s + ai) * (s + gi) ^ 2 - k26 * k62))) =
        (((s + ae) * (s + ge) ^ 2 - bee) * ((s + ai) * (s + gi) ^ 2 - bii) - Cei) /
          (((s + ae) * (s + ge) ^ 2 - bee) * ((s + ai) * (s + gi) ^ 2 - bii)) := by
      rw [h1, h2, hCei]
      have hPe0 : (s + ae) * (s + ge) ^ 2 - bee ≠ 0 := right_ne_zero_of_mul hPe
      have hPi0 : (s + ai) * (s + gi) ^ 2 - bii ≠ 0 := right_ne_zero_of_mul hPi
      field_simp [hte, hti, hk13, hPe0, hPi0]
      ring
    rw [hloop, h1]
    have hPe0 : (s + ae) * (s + ge) ^ 2 - bee ≠ 0 := right_ne_zero_of_mul hPe
    have hPi0 : (s + ai) * (s + gi) ^ 2 - bii ≠ 0 := right_ne_zero_of_mul hPi
    field_simp [hte, hPe0, hPi0, hD]
  · -- Part 4: Real closed-form even power spectrum Eq. (11)
    intro G ae ge bee ai gi bii Cei w
    refine ⟨?_, ?_, ?_⟩
    · unfold reducedTransfer reducedSpectrum reducedPe reducedPi
      simp only [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal]
      have hpi : Complex.normSq (((Complex.I * (w : ℂ) + (ai : ℂ)) * (Complex.I * (w : ℂ) + (gi : ℂ)) ^ 2 - (bii : ℂ))) =
          (ai * gi ^ 2 - bii - w ^ 2 * (ai + 2 * gi)) ^ 2 + (w * (gi ^ 2 + 2 * ai * gi - w ^ 2)) ^ 2 := by
        rw [Complex.normSq_apply]
        simp [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im]
        ring
      have hden : Complex.normSq
          (((Complex.I * (w : ℂ) + (ae : ℂ)) * (Complex.I * (w : ℂ) + (ge : ℂ)) ^ 2 - (bee : ℂ)) *
           ((Complex.I * (w : ℂ) + (ai : ℂ)) * (Complex.I * (w : ℂ) + (gi : ℂ)) ^ 2 - (bii : ℂ)) - (Cei : ℂ)) =
          ((ae * ge ^ 2 - bee - w ^ 2 * (ae + 2 * ge)) * (ai * gi ^ 2 - bii - w ^ 2 * (ai + 2 * gi)) -
            (w * (ge ^ 2 + 2 * ae * ge - w ^ 2)) * (w * (gi ^ 2 + 2 * ai * gi - w ^ 2)) - Cei) ^ 2 +
          ((ae * ge ^ 2 - bee - w ^ 2 * (ae + 2 * ge)) * (w * (gi ^ 2 + 2 * ai * gi - w ^ 2)) +
            (w * (ge ^ 2 + 2 * ae * ge - w ^ 2)) * (ai * gi ^ 2 - bii - w ^ 2 * (ai + 2 * gi))) ^ 2 := by
        rw [Complex.normSq_apply]
        simp [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im]
        ring
      rw [hpi, hden]
      ring
    · unfold reducedSpectrum; ring
    · unfold reducedSpectrum
      positivity
  · -- Part 5: Exact 6-dimensional nonlinear Lie symmetry group of Eqs. (1)-(7)
    intro p he hi Delta lamI muI muE kappa lamE hlamI hmuI hmuE hkap hlamE
    have hlamI0 : lamI ≠ 0 := ne_of_gt hlamI
    have hmuI0 : muI ≠ 0 := ne_of_gt hmuI
    have hmuE0 : muE ≠ 0 := ne_of_gt hmuE
    have hkap0 : kappa ≠ 0 := ne_of_gt hkap
    have hlamE0 : lamE ≠ 0 := ne_of_gt hlamE
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Sym 1: Voltage shift
      have hIee : eqIee (symVoltageShift Delta p) (he + Delta) = eqIee p he := by
        unfold eqIee symVoltageShift; dsimp only; rw [firingRate_shift]
      have hIei : eqIei (symVoltageShift Delta p) (he + Delta) = eqIei p he := by
        unfold eqIei symVoltageShift; dsimp only; rw [firingRate_shift]
      have hIie : eqIie (symVoltageShift Delta p) (hi + Delta) = eqIie p hi := by
        unfold eqIie symVoltageShift; dsimp only; rw [firingRate_shift]
      have hIii : eqIii (symVoltageShift Delta p) (hi + Delta) = eqIii p hi := by
        unfold eqIii symVoltageShift; dsimp only; rw [firingRate_shift]
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold eqResE symVoltageShift; dsimp only
        rw [revFactor_shift, revFactor_shift]
        unfold eqIee eqIie; rw [firingRate_shift, firingRate_shift]; ring
      · unfold eqResI symVoltageShift; dsimp only
        rw [revFactor_shift, revFactor_shift]
        unfold eqIei eqIii; rw [firingRate_shift, firingRate_shift]; ring
      · unfold reducedShape7
        rw [hIee, hIei, hIie, hIii]
        unfold symVoltageShift; dsimp only
        rw [firingRateDeriv_shift, firingRateDeriv_shift,
          revFactor_shift, revFactor_shift, revFactor_shift, revFactor_shift]
        have hd1 : p.h_eeq + Delta - (p.h_er + Delta) = p.h_eeq - p.h_er := by ring
        have hd2 : p.h_ieq + Delta - (p.h_er + Delta) = p.h_ieq - p.h_er := by ring
        have hd3 : p.h_eeq + Delta - (p.h_ir + Delta) = p.h_eeq - p.h_ir := by ring
        have hd4 : p.h_ieq + Delta - (p.h_ir + Delta) = p.h_ieq - p.h_ir := by ring
        rw [hd1, hd2, hd3, hd4]
      · unfold reducedGainG symVoltageShift; dsimp only; rw [revFactor_shift]
    · -- Sym 2: Inhibitory (Gam_i, N_ie, N_ii) scaling
      have hIee : eqIee (symInhGammaN lamI p) he = eqIee p he := rfl
      have hIei : eqIei (symInhGammaN lamI p) he = eqIei p he := rfl
      have hIie : eqIie (symInhGammaN lamI p) hi = eqIie p hi := by
        unfold eqIie symInhGammaN; dsimp only; field_simp [hlamI0]
      have hIii : eqIii (symInhGammaN lamI p) hi = eqIii p hi := by
        unfold eqIii symInhGammaN; dsimp only; field_simp [hlamI0]
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold eqResE; rw [hIee, hIie]; rfl
      · unfold eqResI; rw [hIei, hIii]; rfl
      · unfold reducedShape7; rw [hIee, hIei, hIie, hIii]
        unfold symInhGammaN; dsimp only
        have hc1 : lamI * p.Gam_i * p.gam_i * Real.exp 1 * (p.N_ie / lamI) *
            firingRateDeriv p.S_imax p.mu_i p.sig_i hi =
            p.Gam_i * p.gam_i * Real.exp 1 * p.N_ie * firingRateDeriv p.S_imax p.mu_i p.sig_i hi := by
          field_simp [hlamI0]
        have hc2 : lamI * p.Gam_i * p.gam_i * Real.exp 1 * (p.N_ii / lamI) *
            firingRateDeriv p.S_imax p.mu_i p.sig_i hi =
            p.Gam_i * p.gam_i * Real.exp 1 * p.N_ii * firingRateDeriv p.S_imax p.mu_i p.sig_i hi := by
          field_simp [hlamI0]
        rw [hc1, hc2]
      · rfl
    · -- Sym 3: Inhibitory (S_imax, N_ie, N_ii) scaling
      have hIee : eqIee (symInhSmaxN muI p) he = eqIee p he := rfl
      have hIei : eqIei (symInhSmaxN muI p) he = eqIei p he := rfl
      have hIie : eqIie (symInhSmaxN muI p) hi = eqIie p hi := by
        unfold eqIie symInhSmaxN; dsimp only; rw [firingRate_scale_Smax]; field_simp [hmuI0]
      have hIii : eqIii (symInhSmaxN muI p) hi = eqIii p hi := by
        unfold eqIii symInhSmaxN; dsimp only; rw [firingRate_scale_Smax]; field_simp [hmuI0]
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold eqResE; rw [hIee, hIie]; rfl
      · unfold eqResI; rw [hIei, hIii]; rfl
      · unfold reducedShape7; rw [hIee, hIei, hIie, hIii]
        unfold symInhSmaxN; dsimp only
        rw [firingRateDeriv_scale_Smax hmuI0]
        have hc1 : p.Gam_i * p.gam_i * Real.exp 1 * (p.N_ie / muI) *
            (muI * firingRateDeriv p.S_imax p.mu_i p.sig_i hi) =
            p.Gam_i * p.gam_i * Real.exp 1 * p.N_ie * firingRateDeriv p.S_imax p.mu_i p.sig_i hi := by
          field_simp [hmuI0]
        have hc2 : p.Gam_i * p.gam_i * Real.exp 1 * (p.N_ii / muI) *
            (muI * firingRateDeriv p.S_imax p.mu_i p.sig_i hi) =
            p.Gam_i * p.gam_i * Real.exp 1 * p.N_ii * firingRateDeriv p.S_imax p.mu_i p.sig_i hi := by
          field_simp [hmuI0]
        rw [hc1, hc2]
      · rfl
    · -- Sym 4: Excitatory (S_emax, N_ee, N_ei) scaling
      have hIee : eqIee (symExcSmaxN muE p) he = eqIee p he := by
        unfold eqIee symExcSmaxN; dsimp only; rw [firingRate_scale_Smax]; field_simp [hmuE0]
      have hIei : eqIei (symExcSmaxN muE p) he = eqIei p he := by
        unfold eqIei symExcSmaxN; dsimp only; rw [firingRate_scale_Smax]; field_simp [hmuE0]
      have hIie : eqIie (symExcSmaxN muE p) hi = eqIie p hi := rfl
      have hIii : eqIii (symExcSmaxN muE p) hi = eqIii p hi := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold eqResE; rw [hIee, hIie]; rfl
      · unfold eqResI; rw [hIei, hIii]; rfl
      · unfold reducedShape7; rw [hIee, hIei, hIie, hIii]
        unfold symExcSmaxN; dsimp only
        rw [firingRateDeriv_scale_Smax hmuE0]
        have hc1 : p.Gam_e * p.gam_e * Real.exp 1 * (p.N_ee / muE) *
            (muE * firingRateDeriv p.S_emax p.mu_e p.sig_e he) =
            p.Gam_e * p.gam_e * Real.exp 1 * p.N_ee * firingRateDeriv p.S_emax p.mu_e p.sig_e he := by
          field_simp [hmuE0]
        have hc2 : p.Gam_e * p.gam_e * Real.exp 1 * (p.N_ei / muE) *
            (muE * firingRateDeriv p.S_emax p.mu_e p.sig_e he) =
            p.Gam_e * p.gam_e * Real.exp 1 * p.N_ei * firingRateDeriv p.S_emax p.mu_e p.sig_e he := by
          field_simp [hmuE0]
        rw [hc1, hc2]
      · rfl
    · -- Sym 5: Uniform voltage-scale dilation by kappa > 0
      have hIee : eqIee (symVoltageScale kappa p) (kappa * he) = kappa * eqIee p he := by
        unfold eqIee symVoltageScale; dsimp only; rw [firingRate_scale_voltage hkap]; ring
      have hIei : eqIei (symVoltageScale kappa p) (kappa * he) = kappa * eqIei p he := by
        unfold eqIei symVoltageScale; dsimp only; rw [firingRate_scale_voltage hkap]; ring
      have hIie : eqIie (symVoltageScale kappa p) (kappa * hi) = kappa * eqIie p hi := by
        unfold eqIie symVoltageScale; dsimp only; rw [firingRate_scale_voltage hkap]; ring
      have hIii : eqIii (symVoltageScale kappa p) (kappa * hi) = kappa * eqIii p hi := by
        unfold eqIii symVoltageScale; dsimp only; rw [firingRate_scale_voltage hkap]; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold eqResE; rw [hIee, hIie]
        unfold symVoltageScale; dsimp only
        rw [revFactor_scale hkap, revFactor_scale hkap]; ring
      · unfold eqResI; rw [hIei, hIii]
        unfold symVoltageScale; dsimp only
        rw [revFactor_scale hkap, revFactor_scale hkap]; ring
      · unfold reducedShape7; rw [hIee, hIei, hIie, hIii]
        unfold symVoltageScale; dsimp only
        rw [firingRateDeriv_scale_voltage hkap, firingRateDeriv_scale_voltage hkap,
          revFactor_scale hkap, revFactor_scale hkap, revFactor_scale hkap, revFactor_scale hkap]
        have ha1 : |kappa * p.h_eeq - kappa * p.h_er| = kappa * |p.h_eeq - p.h_er| := by
          rw [show kappa * p.h_eeq - kappa * p.h_er = kappa * (p.h_eeq - p.h_er) by ring,
            abs_mul, abs_of_pos hkap]
        have ha2 : |kappa * p.h_ieq - kappa * p.h_er| = kappa * |p.h_ieq - p.h_er| := by
          rw [show kappa * p.h_ieq - kappa * p.h_er = kappa * (p.h_ieq - p.h_er) by ring,
            abs_mul, abs_of_pos hkap]
        have ha3 : |kappa * p.h_eeq - kappa * p.h_ir| = kappa * |p.h_eeq - p.h_ir| := by
          rw [show kappa * p.h_eeq - kappa * p.h_ir = kappa * (p.h_eeq - p.h_ir) by ring,
            abs_mul, abs_of_pos hkap]
        have ha4 : |kappa * p.h_ieq - kappa * p.h_ir| = kappa * |p.h_ieq - p.h_ir| := by
          rw [show kappa * p.h_ieq - kappa * p.h_ir = kappa * (p.h_ieq - p.h_ir) by ring,
            abs_mul, abs_of_pos hkap]
        rw [ha1, ha2, ha3, ha4, mul_div_mul_left _ _ hkap0, mul_div_mul_left _ _ hkap0,
          mul_div_mul_left _ _ hkap0, mul_div_mul_left _ _ hkap0]
        have hc1 : kappa * p.Gam_e * p.gam_e * Real.exp 1 * p.N_ee *
            (1 / kappa * firingRateDeriv p.S_emax p.mu_e p.sig_e he) =
            p.Gam_e * p.gam_e * Real.exp 1 * p.N_ee * firingRateDeriv p.S_emax p.mu_e p.sig_e he := by
          field_simp [hkap0]
        have hc2 : kappa * p.Gam_e * p.gam_e * Real.exp 1 * p.N_ei *
            (1 / kappa * firingRateDeriv p.S_emax p.mu_e p.sig_e he) =
            p.Gam_e * p.gam_e * Real.exp 1 * p.N_ei * firingRateDeriv p.S_emax p.mu_e p.sig_e he := by
          field_simp [hkap0]
        have hc3 : kappa * p.Gam_i * p.gam_i * Real.exp 1 * p.N_ie *
            (1 / kappa * firingRateDeriv p.S_imax p.mu_i p.sig_i hi) =
            p.Gam_i * p.gam_i * Real.exp 1 * p.N_ie * firingRateDeriv p.S_imax p.mu_i p.sig_i hi := by
          field_simp [hkap0]
        have hc4 : kappa * p.Gam_i * p.gam_i * Real.exp 1 * p.N_ii *
            (1 / kappa * firingRateDeriv p.S_imax p.mu_i p.sig_i hi) =
            p.Gam_i * p.gam_i * Real.exp 1 * p.N_ii * firingRateDeriv p.S_imax p.mu_i p.sig_i hi := by
          field_simp [hkap0]
        rw [hc1, hc2, hc3, hc4]
      · unfold reducedGainG symVoltageScale; dsimp only
        rw [revFactor_scale hkap]; ring
    · -- Sym 6: Excitatory (Gam_e, N_ee, N_ei, p_ee, p_ei) scaling
      have hIee : eqIee (symExcGammaNp lamE p) he = eqIee p he := by
        unfold eqIee symExcGammaNp; dsimp only; field_simp [hlamE0]
      have hIei : eqIei (symExcGammaNp lamE p) he = eqIei p he := by
        unfold eqIei symExcGammaNp; dsimp only; field_simp [hlamE0]
      have hIie : eqIie (symExcGammaNp lamE p) hi = eqIie p hi := rfl
      have hIii : eqIii (symExcGammaNp lamE p) hi = eqIii p hi := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold eqResE; rw [hIee, hIie]; rfl
      · unfold eqResI; rw [hIei, hIii]; rfl
      · unfold reducedShape7; rw [hIee, hIei, hIie, hIii]
        unfold symExcGammaNp; dsimp only
        have hc1 : lamE * p.Gam_e * p.gam_e * Real.exp 1 * (p.N_ee / lamE) *
            firingRateDeriv p.S_emax p.mu_e p.sig_e he =
            p.Gam_e * p.gam_e * Real.exp 1 * p.N_ee * firingRateDeriv p.S_emax p.mu_e p.sig_e he := by
          field_simp [hlamE0]
        have hc2 : lamE * p.Gam_e * p.gam_e * Real.exp 1 * (p.N_ei / lamE) *
            firingRateDeriv p.S_emax p.mu_e p.sig_e he =
            p.Gam_e * p.gam_e * Real.exp 1 * p.N_ei * firingRateDeriv p.S_emax p.mu_e p.sig_e he := by
          field_simp [hlamE0]
        rw [hc1, hc2]
      · unfold reducedGainG symExcGammaNp; dsimp only; ring

/-! ## Theorem 3 Proof: LS/ML Scale Optima, Gamma Likelihood, Profile AM-GM & Improper Audit -/

theorem solution_ls_ml_scale_optima_and_profile_likelihood :
    StatementLSAndMLSpectralScaleOptimaAndProfileLikelihood := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: LS Pythagorean identity, optimality, scale invariance, and LS-vs-ML covariance
    intro N S Shat alpha c hN hShat hc
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    have hdenPos : 0 < ∑ n : Fin N, (Shat n) ^ 2 :=
      Finset.sum_pos (fun n _ => sq_pos_of_pos (hShat n)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hden0 : (∑ n : Fin N, (Shat n) ^ 2) ≠ 0 := ne_of_gt hdenPos
    have hpyth :
        lsCost S Shat alpha =
          lsCost S Shat (alphaLS S Shat) + (alpha - alphaLS S Shat) ^ 2 * ∑ n, (Shat n) ^ 2 := by
      unfold lsCost
      have horth :
          ∑ n : Fin N, (alphaLS S Shat * Shat n - S n) * Shat n = 0 := by
        calc
          ∑ n : Fin N, (alphaLS S Shat * Shat n - S n) * Shat n
            = alphaLS S Shat * (∑ n : Fin N, (Shat n) ^ 2) - ∑ n : Fin N, S n * Shat n := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl (fun n _ => by ring)
          _ = 0 := by unfold alphaLS; field_simp [hden0]; ring
      have hexp :
          ∑ n : Fin N, (alpha * Shat n - S n) ^ 2 =
            ∑ n : Fin N, (alphaLS S Shat * Shat n - S n) ^ 2 +
              2 * (alpha - alphaLS S Shat) * (∑ n : Fin N, (alphaLS S Shat * Shat n - S n) * Shat n) +
              (alpha - alphaLS S Shat) ^ 2 * (∑ n : Fin N, (Shat n) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun n _ => by ring)
      rw [hexp, horth]; ring
    have hmin : lsCost S Shat (alphaLS S Shat) ≤ lsCost S Shat alpha := by
      rw [hpyth]
      have : 0 ≤ (alpha - alphaLS S Shat) ^ 2 * ∑ n : Fin N, (Shat n) ^ 2 :=
        mul_nonneg (sq_nonneg _) (le_of_lt hdenPos)
      linarith
    have hscale :
        lsCost S (fun n => c * Shat n) (alphaLS S (fun n => c * Shat n)) =
          lsCost S Shat (alphaLS S Shat) := by
      have hc0 : c ≠ 0 := ne_of_gt hc
      have ha : alphaLS S (fun n => c * Shat n) = alphaLS S Shat / c := by
        unfold alphaLS
        have hnum : (∑ n : Fin N, S n * (c * Shat n)) = c * ∑ n : Fin N, S n * Shat n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun n _ => by ring)
        have hden : (∑ n : Fin N, (c * Shat n) ^ 2) = c ^ 2 * ∑ n : Fin N, (Shat n) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun n _ => by ring)
        rw [hnum, hden]; field_simp [hc0, hden0]
      unfold lsCost
      rw [ha]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      have : alphaLS S Shat / c * (c * Shat n) = alphaLS S Shat * Shat n := by field_simp [hc0]
      rw [this]
    refine ⟨hpyth, hmin, hscale, ?_⟩
    intro _
    unfold alphaLS alphaML
    have hsum1 :
        ∑ n : Fin N, ((Shat n) ^ 2 - (∑ m : Fin N, (Shat m) ^ 2) / (N : ℝ)) * (S n / Shat n) =
          (∑ n : Fin N, S n * Shat n) -
            ((∑ m : Fin N, (Shat m) ^ 2) / (N : ℝ)) * (∑ n : Fin N, S n / Shat n) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      have hn0 : Shat n ≠ 0 := ne_of_gt (hShat n)
      field_simp [hn0]
    rw [hsum1]
    field_simp [hden0, hN0]
  · -- Part 2: Exact Gamma PDF normalization, mean, and variance
    intro K Theta hK hTh
    exact gamma_pdf_moments hK hTh
  · -- Part 3: Joint likelihood Eq. (15), profile Eq. (17), and strict global MLE Eq. (16)
    intro N S Shat K alpha hN hS hShat hK halpha
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    have hK0 : K ≠ 0 := ne_of_gt hK
    have hal0 : alpha ≠ 0 := ne_of_gt halpha
    have hGpos : 0 < Real.Gamma K := Real.Gamma_pos_of_pos hK
    have hG0 : Real.Gamma K ≠ 0 := ne_of_gt hGpos
    have hMLpos : 0 < alphaML S Shat := by
      unfold alphaML
      exact div_pos
        (Finset.sum_pos (fun n _ => div_pos (hS n) (hShat n)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
        (Nat.cast_pos.mpr hN)
    have hprod :
        (∏ n : Fin N, gammaPDF K (alpha * Shat n / K) (S n)) =
          gammaLikelihoodEq15 S Shat K alpha := by
      have hterm : ∀ n : Fin N,
          gammaPDF K (alpha * Shat n / K) (S n) =
            (1 / Real.Gamma K) *
              (((S n / Shat n) ^ (K - 1) / Shat n) *
                ((K / alpha) ^ K * Real.exp (-(K / alpha) * (S n / Shat n)))) := by
        intro n
        unfold gammaPDF
        have hSn : 0 < S n := hS n
        have hShn : 0 < Shat n := hShat n
        have hThn : 0 < alpha * Shat n / K := div_pos (mul_pos halpha hShn) hK
        have hr1 : (alpha * Shat n / K) ^ K = (alpha / K) ^ K * (Shat n) ^ K := by
          rw [show alpha * Shat n / K = (alpha / K) * Shat n by ring,
            Real.mul_rpow (le_of_lt (div_pos halpha hK)) (le_of_lt hShn)]
        have hr2 : (S n / Shat n) ^ (K - 1) = (S n) ^ (K - 1) / (Shat n) ^ (K - 1) :=
          Real.div_rpow (le_of_lt hSn) (le_of_lt hShn) (K - 1)
        have hr3 : (Shat n) ^ (K - 1) * Shat n = (Shat n) ^ K := by
          conv_rhs => rw [show K = (K - 1) + 1 by ring]
          rw [Real.rpow_add hShn, Real.rpow_one]
        have hr4 : ((alpha / K) ^ K)⁻¹ = (K / alpha) ^ K := by
          rw [← Real.inv_rpow (le_of_lt (div_pos halpha hK)), inv_div]
        have hexp : -S n / (alpha * Shat n / K) = -(K / alpha) * (S n / Shat n) := by
          field_simp [hal0, ne_of_gt hShn, hK0]
        rw [hr1, hr2, hexp]
        have hShK0 : (Shat n) ^ K ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hShn K)
        have hShKm1 : (Shat n) ^ (K - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hShn (K - 1))
        have haK0 : (alpha / K) ^ K ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (div_pos halpha hK) K)
        calc
          (S n) ^ (K - 1) * Real.exp (-(K / alpha) * (S n / Shat n)) /
              ((alpha / K) ^ K * (Shat n) ^ K * Real.Gamma K)
            = (1 / Real.Gamma K) *
                (((S n) ^ (K - 1) / ((Shat n) ^ (K - 1) * Shat n)) *
                  (((alpha / K) ^ K)⁻¹ * Real.exp (-(K / alpha) * (S n / Shat n)))) := by
              rw [hr3]; field_simp [hG0, hShK0, haK0]
          _ = (1 / Real.Gamma K) *
                ((((S n) ^ (K - 1) / (Shat n) ^ (K - 1)) / Shat n) *
                  ((K / alpha) ^ K * Real.exp (-(K / alpha) * (S n / Shat n)))) := by
              rw [hr4, div_div]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Real.exp_sum]
      have hpow : ((K / alpha) ^ K) ^ N = (K / alpha) ^ ((N : ℝ) * K) := by
        rw [← Real.rpow_natCast ((K / alpha) ^ K) N, ← Real.rpow_mul (le_of_lt (div_pos hK halpha)),
          mul_comm]
      have hsum : ∑ x : Fin N, -(K / alpha) * (S x / Shat x) =
          -(K / alpha) * ∑ x : Fin N, S x / Shat x := (Finset.mul_sum _ _ _).symm
      rw [hpow, hsum]
      unfold gammaLikelihoodEq15; ring
    have hprof : gammaLikelihoodEq15 S Shat K (alphaML S Shat) = profileLikelihoodEq17 S Shat K := by
      unfold gammaLikelihoodEq15 profileLikelihoodEq17
      have hsum : ∑ n : Fin N, S n / Shat n = (N : ℝ) * alphaML S Shat := by
        unfold alphaML; field_simp [hN0]
      rw [hsum]
      have hexp1 : -(K / alphaML S Shat) * ((N : ℝ) * alphaML S Shat) = (N : ℝ) * (-K) := by
        field_simp [ne_of_gt hMLpos]
      rw [hexp1, Real.exp_nat_mul]
      have hrpow1 : (K / alphaML S Shat) ^ ((N : ℝ) * K) =
          (K ^ K) ^ N * (1 / alphaML S Shat) ^ ((N : ℝ) * K) := by
        rw [show K / alphaML S Shat = K * (1 / alphaML S Shat) by ring,
          Real.mul_rpow (le_of_lt hK) (le_of_lt (div_pos one_pos hMLpos)),
          mul_comm (N : ℝ) K, Real.rpow_mul (le_of_lt hK), Real.rpow_natCast]
      rw [hrpow1]
      simp only [div_pow, mul_pow, one_pow]
      ring
    have hLpos : ∀ a : ℝ, 0 < a → 0 < gammaLikelihoodEq15 S Shat K a := by
      intro a ha
      unfold gammaLikelihoodEq15
      have hp1 : 0 < (1 / Real.Gamma K) ^ N := pow_pos (div_pos one_pos hGpos) N
      have hp2 : 0 < ∏ n : Fin N, (S n / Shat n) ^ (K - 1) / Shat n :=
        Finset.prod_pos (fun n _ => div_pos (Real.rpow_pos_of_pos (div_pos (hS n) (hShat n)) _) (hShat n))
      have hp3 : 0 < (K / a) ^ ((N : ℝ) * K) := Real.rpow_pos_of_pos (div_pos hK ha) _
      exact mul_pos (mul_pos (mul_pos hp1 hp2) hp3) (Real.exp_pos _)
    have hlogdiff :
        Real.log (gammaLikelihoodEq15 S Shat K (alphaML S Shat)) -
            Real.log (gammaLikelihoodEq15 S Shat K alpha) =
          (N : ℝ) * K * (alphaML S Shat / alpha - 1 - Real.log (alphaML S Shat / alpha)) := by
      have hrat :
          gammaLikelihoodEq15 S Shat K (alphaML S Shat) / gammaLikelihoodEq15 S Shat K alpha =
            (alpha / alphaML S Shat) ^ ((N : ℝ) * K) *
              Real.exp ((N : ℝ) * K * (alphaML S Shat / alpha - 1)) := by
        unfold gammaLikelihoodEq15
        have hsum : ∑ n : Fin N, S n / Shat n = (N : ℝ) * alphaML S Shat := by
          unfold alphaML; field_simp [hN0]
        rw [hsum]
        have hp1 : (1 / Real.Gamma K) ^ N ≠ 0 := ne_of_gt (pow_pos (div_pos one_pos hGpos) N)
        have hp2 : (∏ n : Fin N, (S n / Shat n) ^ (K - 1) / Shat n) ≠ 0 :=
          ne_of_gt (Finset.prod_pos (fun n _ =>
            div_pos (Real.rpow_pos_of_pos (div_pos (hS n) (hShat n)) _) (hShat n)))
        have hrpow_div :
            (K / alphaML S Shat) ^ ((N : ℝ) * K) / (K / alpha) ^ ((N : ℝ) * K) =
              (alpha / alphaML S Shat) ^ ((N : ℝ) * K) := by
          rw [← Real.div_rpow (le_of_lt (div_pos hK hMLpos)) (le_of_lt (div_pos hK halpha))]
          congr 1; field_simp [hK0, hal0, ne_of_gt hMLpos]
        have hexp_div :
            Real.exp (-(K / alphaML S Shat) * ((N : ℝ) * alphaML S Shat)) /
              Real.exp (-(K / alpha) * ((N : ℝ) * alphaML S Shat)) =
            Real.exp ((N : ℝ) * K * (alphaML S Shat / alpha - 1)) := by
          rw [← Real.exp_sub]
          congr 1; field_simp [hal0, ne_of_gt hMLpos]; ring
        calc
          (1 / Real.Gamma K) ^ N * (∏ n : Fin N, (S n / Shat n) ^ (K - 1) / Shat n) *
              (K / alphaML S Shat) ^ ((N : ℝ) * K) *
              Real.exp (-(K / alphaML S Shat) * ((N : ℝ) * alphaML S Shat)) /
            ((1 / Real.Gamma K) ^ N * (∏ n : Fin N, (S n / Shat n) ^ (K - 1) / Shat n) *
              (K / alpha) ^ ((N : ℝ) * K) *
              Real.exp (-(K / alpha) * ((N : ℝ) * alphaML S Shat)))
            = ((K / alphaML S Shat) ^ ((N : ℝ) * K) / (K / alpha) ^ ((N : ℝ) * K)) *
                (Real.exp (-(K / alphaML S Shat) * ((N : ℝ) * alphaML S Shat)) /
                  Real.exp (-(K / alpha) * ((N : ℝ) * alphaML S Shat))) := by
              field_simp [hp1, hp2]
          _ = (alpha / alphaML S Shat) ^ ((N : ℝ) * K) *
                Real.exp ((N : ℝ) * K * (alphaML S Shat / alpha - 1)) := by
              rw [hrpow_div, hexp_div]
      rw [← Real.log_div (ne_of_gt (hLpos _ hMLpos)) (ne_of_gt (hLpos _ halpha)), hrat,
        Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (div_pos halpha hMLpos) _))
          (ne_of_gt (Real.exp_pos _)),
        Real.log_rpow (div_pos halpha hMLpos), Real.log_exp]
      have hlog_inv : Real.log (alpha / alphaML S Shat) = -Real.log (alphaML S Shat / alpha) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv]; ring
    have hle : gammaLikelihoodEq15 S Shat K alpha ≤ profileLikelihoodEq17 S Shat K := by
      rw [← hprof]
      have hgap : 0 ≤ Real.log (gammaLikelihoodEq15 S Shat K (alphaML S Shat)) -
          Real.log (gammaLikelihoodEq15 S Shat K alpha) := by
        rw [hlogdiff]
        have h1 : 0 ≤ alphaML S Shat / alpha - 1 - Real.log (alphaML S Shat / alpha) := by
          linarith [Real.log_le_sub_one_of_pos (div_pos hMLpos halpha)]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_of_lt hK)) h1
      exact (Real.log_le_log_iff (hLpos _ halpha) (hLpos _ hMLpos)).mp (by linarith)
    have hlt : alpha ≠ alphaML S Shat → gammaLikelihoodEq15 S Shat K alpha < profileLikelihoodEq17 S Shat K := by
      intro hne
      rw [← hprof]
      have hne1 : alphaML S Shat / alpha ≠ 1 := by
        intro h1; apply hne
        have : alphaML S Shat = alpha := by
          have := (div_eq_one_iff_eq hal0).mp h1; exact this
        exact this.symm
      have hgap : 0 < Real.log (gammaLikelihoodEq15 S Shat K (alphaML S Shat)) -
          Real.log (gammaLikelihoodEq15 S Shat K alpha) := by
        rw [hlogdiff]
        have h1 : 0 < alphaML S Shat / alpha - 1 - Real.log (alphaML S Shat / alpha) := by
          linarith [Real.log_lt_sub_one_of_pos (div_pos hMLpos halpha) hne1]
        exact mul_pos (mul_pos (Nat.cast_pos.mpr hN) hK) h1
      exact (Real.log_lt_log_iff (hLpos _ halpha) (hLpos _ hMLpos)).mp (by linarith)
    exact ⟨hprod, hprof, hlogdiff, hle, hlt⟩
  · -- Part 4: Scale invariance in Shat, AM-GM global upper bound + equality, (-N)-homogeneity in S
    intro N S Shat K c hN hS hShat hK hc
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    have hc0 : c ≠ 0 := ne_of_gt hc
    have hGpos : 0 < Real.Gamma K := Real.Gamma_pos_of_pos hK
    have hMLpos : 0 < alphaML S Shat := by
      unfold alphaML
      exact div_pos
        (Finset.sum_pos (fun n _ => div_pos (hS n) (hShat n)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
        (Nat.cast_pos.mpr hN)
    have hscale_Shat :
        profileLikelihoodEq17 S (fun n => c * Shat n) K = profileLikelihoodEq17 S Shat K := by
      unfold profileLikelihoodEq17
      have ha : alphaML S (fun n => c * Shat n) = alphaML S Shat / c := by
        unfold alphaML
        have : ∑ n : Fin N, S n / (c * Shat n) = (∑ n : Fin N, S n / Shat n) / c := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun n _ => by ring)
        rw [this]; ring
      rw [ha]
      have h1 : (1 / (alphaML S Shat / c)) ^ ((N : ℝ) * K) =
          c ^ ((N : ℝ) * K) * (1 / alphaML S Shat) ^ ((N : ℝ) * K) := by
        rw [show 1 / (alphaML S Shat / c) = c * (1 / alphaML S Shat) by field_simp [hc0],
          Real.mul_rpow (le_of_lt hc) (le_of_lt (div_pos one_pos hMLpos))]
      have h2 :
          (∏ n : Fin N, (S n / (c * Shat n)) ^ (K - 1) / (c * Shat n)) =
            (c ^ ((N : ℝ) * K))⁻¹ * (∏ n : Fin N, (S n / Shat n) ^ (K - 1) / Shat n) := by
        have ht : ∀ n : Fin N,
            (S n / (c * Shat n)) ^ (K - 1) / (c * Shat n) =
              (c ^ K)⁻¹ * ((S n / Shat n) ^ (K - 1) / Shat n) := by
          intro n
          rw [show S n / (c * Shat n) = (S n / Shat n) / c by ring,
            Real.div_rpow (le_of_lt (div_pos (hS n) (hShat n))) (le_of_lt hc),
            div_div]
          have hck : c ^ (K - 1) * c = c ^ K := by
            conv_rhs => rw [show K = (K - 1) + 1 by ring]
            rw [Real.rpow_add hc, Real.rpow_one]
          have hck0 : c ^ K ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc K)
          have hcm10 : c ^ (K - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc (K - 1))
          have hShn0 : Shat n ≠ 0 := ne_of_gt (hShat n)
          calc
            (S n / Shat n) ^ (K - 1) / (c ^ (K - 1) * (c * Shat n))
              = (S n / Shat n) ^ (K - 1) / ((c ^ (K - 1) * c) * Shat n) := by ring
            _ = (S n / Shat n) ^ (K - 1) / (c ^ K * Shat n) := by rw [hck]
            _ = (c ^ K)⁻¹ * ((S n / Shat n) ^ (K - 1) / Shat n) := by
              field_simp [hck0, hShn0]
        simp_rw [ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [inv_pow, ← Real.rpow_natCast (c ^ K) N, ← Real.rpow_mul (le_of_lt hc), mul_comm]
      rw [h1, h2]
      have hcNK : c ^ ((N : ℝ) * K) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
      field_simp [hcNK]
    -- AM-GM factorization: profileLikelihoodEq17 = C_const * (prod S_n^-1) * R_amgm
    let C0 : ℝ := (K ^ K * Real.exp (-K) / Real.Gamma K) ^ N * (∏ n : Fin N, (S n)⁻¹)
    have hC0pos : 0 < C0 :=
      mul_pos (pow_pos (div_pos (mul_pos (Real.rpow_pos_of_pos hK K) (Real.exp_pos _)) hGpos) N)
        (Finset.prod_pos (fun n _ => inv_pos.mpr (hS n)))
    let ratio : ℝ :=
      (∏ n : Fin N, (S n / Shat n / alphaML S Shat) ^ K)
    have hrat_pos : 0 < ratio :=
      Finset.prod_pos (fun n _ => Real.rpow_pos_of_pos (div_pos (div_pos (hS n) (hShat n)) hMLpos) K)
    have hfact : profileLikelihoodEq17 S Shat K = C0 * ratio := by
      unfold profileLikelihoodEq17
      dsimp only [C0, ratio]
      have hterm : ∀ n : Fin N,
          (S n / Shat n) ^ (K - 1) / Shat n =
            (S n)⁻¹ * (S n / Shat n) ^ K := by
        intro n
        have hr : 0 < S n / Shat n := div_pos (hS n) (hShat n)
        have hpow : (S n / Shat n) ^ (K - 1) * (S n / Shat n) = (S n / Shat n) ^ K := by
          conv_rhs => rw [show K = (K - 1) + 1 by ring]
          rw [Real.rpow_add hr, Real.rpow_one]
        rw [← hpow]
        field_simp [ne_of_gt (hS n), ne_of_gt (hShat n)]
      have hprod1 :
          (∏ n : Fin N, (S n / Shat n) ^ (K - 1) / Shat n) =
            (∏ n : Fin N, (S n)⁻¹) * (∏ n : Fin N, (S n / Shat n) ^ K) := by
        simp_rw [hterm, Finset.prod_mul_distrib]
      have hprod2 :
          (∏ n : Fin N, (S n / Shat n / alphaML S Shat) ^ K) =
            (1 / alphaML S Shat) ^ ((N : ℝ) * K) * (∏ n : Fin N, (S n / Shat n) ^ K) := by
        have ht2 : ∀ n : Fin N,
            (S n / Shat n / alphaML S Shat) ^ K =
              (1 / alphaML S Shat) ^ K * (S n / Shat n) ^ K := by
          intro n
          rw [show S n / Shat n / alphaML S Shat = (1 / alphaML S Shat) * (S n / Shat n) by ring,
            Real.mul_rpow (le_of_lt (div_pos one_pos hMLpos)) (le_of_lt (div_pos (hS n) (hShat n)))]
        simp_rw [ht2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [← Real.rpow_natCast ((1 / alphaML S Shat) ^ K) N,
          ← Real.rpow_mul (le_of_lt (div_pos one_pos hMLpos)), mul_comm]
      rw [hprod1, hprod2]; ring
    have hlog_ratio :
        Real.log ratio = K * ∑ n : Fin N, Real.log (S n / Shat n / alphaML S Shat) := by
      dsimp only [ratio]
      rw [Real.log_prod (fun n _ => ne_of_gt (Real.rpow_pos_of_pos (div_pos (div_pos (hS n) (hShat n)) hMLpos) K))]
      simp_rw [Real.log_rpow (div_pos (div_pos (hS _) (hShat _)) hMLpos)]
      rw [Finset.mul_sum]
    have hsum_le : ∑ n : Fin N, Real.log (S n / Shat n / alphaML S Shat) ≤ 0 := by
      have h1 :
          ∑ n : Fin N, Real.log (S n / Shat n / alphaML S Shat) ≤
            ∑ n : Fin N, (S n / Shat n / alphaML S Shat - 1) :=
        Finset.sum_le_sum (fun n _ =>
          Real.log_le_sub_one_of_pos (div_pos (div_pos (hS n) (hShat n)) hMLpos))
      have h2 : ∑ n : Fin N, (S n / Shat n / alphaML S Shat - 1) = 0 := by
        have hsum : ∑ n : Fin N, S n / Shat n = (N : ℝ) * alphaML S Shat := by
          unfold alphaML; field_simp [hN0]
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        field_simp [ne_of_gt hMLpos]; ring
      linarith
    have hrat_le : ratio ≤ 1 := by
      have hlog_le : Real.log ratio ≤ 0 := by
        rw [hlog_ratio]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hK) hsum_le
      have := (Real.log_le_iff_le_exp hrat_pos).mp hlog_le
      simpa using this
    have hub : profileLikelihoodEq17 S Shat K ≤ C0 := by
      rw [hfact]; nlinarith
    have heq_iff :
        profileLikelihoodEq17 S Shat K = C0 ↔ ∃ scale : ℝ, 0 < scale ∧ ∀ n : Fin N, S n = scale * Shat n := by
      constructor
      · intro heq
        rw [hfact] at heq
        have hr1 : ratio = 1 := by
          have : C0 * ratio = C0 * 1 := by simpa using heq
          exact mul_left_cancel₀ (ne_of_gt hC0pos) this
        have hsum0 : ∑ n : Fin N, Real.log (S n / Shat n / alphaML S Shat) = 0 := by
          have hl0 : Real.log ratio = 0 := by rw [hr1, Real.log_one]
          rw [hlog_ratio] at hl0
          exact (mul_eq_zero.mp hl0).resolve_left (ne_of_gt hK)
        refine ⟨alphaML S Shat, hMLpos, fun n => ?_⟩
        by_contra hne
        have hne1 : S n / Shat n / alphaML S Shat ≠ 1 := by
          intro h1; apply hne
          have h2 : S n / Shat n = alphaML S Shat := (div_eq_one_iff_eq (ne_of_gt hMLpos)).mp h1
          have h3 : S n = alphaML S Shat * Shat n := (div_eq_iff (ne_of_gt (hShat n))).mp h2
          exact h3
        have hlt_n : Real.log (S n / Shat n / alphaML S Shat) < S n / Shat n / alphaML S Shat - 1 :=
          Real.log_lt_sub_one_of_pos (div_pos (div_pos (hS n) (hShat n)) hMLpos) hne1
        have hlt_sum :
            ∑ m : Fin N, Real.log (S m / Shat m / alphaML S Shat) <
              ∑ m : Fin N, (S m / Shat m / alphaML S Shat - 1) :=
          Finset.sum_lt_sum (fun m _ =>
            Real.log_le_sub_one_of_pos (div_pos (div_pos (hS m) (hShat m)) hMLpos))
            ⟨n, Finset.mem_univ n, hlt_n⟩
        have hzero : ∑ m : Fin N, (S m / Shat m / alphaML S Shat - 1) = 0 := by
          have hsum : ∑ m : Fin N, S m / Shat m = (N : ℝ) * alphaML S Shat := by
            unfold alphaML; field_simp [hN0]
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
          field_simp [ne_of_gt hMLpos]; ring
        linarith
      · rintro ⟨scale, hsc, hrel⟩
        have hML_eq : alphaML S Shat = scale := by
          unfold alphaML
          have ht : ∀ n : Fin N, S n / Shat n = scale := fun n => by
            rw [hrel n, mul_div_cancel_right₀ _ (ne_of_gt (hShat n))]
          simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN0]
        rw [hfact]
        have hr1 : ratio = 1 := by
          dsimp only [ratio]
          refine Finset.prod_eq_one (fun n _ => ?_)
          rw [hrel n, hML_eq, mul_div_cancel_right₀ _ (ne_of_gt (hShat n)),
            div_self (ne_of_gt hsc), Real.one_rpow]
        rw [hr1, mul_one]
    have hhom :
        profileLikelihoodEq17 (fun n => c * S n) Shat K =
          (c ^ N)⁻¹ * profileLikelihoodEq17 S Shat K := by
      unfold profileLikelihoodEq17
      have ha : alphaML (fun n => c * S n) Shat = c * alphaML S Shat := by
        unfold alphaML
        have : ∑ n : Fin N, (c * S n) / Shat n = c * ∑ n : Fin N, S n / Shat n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun n _ => by ring)
        rw [this]; ring
      rw [ha]
      have h1 : (1 / (c * alphaML S Shat)) ^ ((N : ℝ) * K) =
          (c ^ ((N : ℝ) * K))⁻¹ * (1 / alphaML S Shat) ^ ((N : ℝ) * K) := by
        rw [show 1 / (c * alphaML S Shat) = c⁻¹ * (1 / alphaML S Shat) by ring,
          Real.mul_rpow (le_of_lt (inv_pos.mpr hc)) (le_of_lt (div_pos one_pos hMLpos)),
          Real.inv_rpow (le_of_lt hc)]
      have h2 :
          (∏ n : Fin N, ((c * S n) / Shat n) ^ (K - 1) / Shat n) =
            c ^ ((N : ℝ) * (K - 1)) * (∏ n : Fin N, (S n / Shat n) ^ (K - 1) / Shat n) := by
        have ht : ∀ n : Fin N,
            ((c * S n) / Shat n) ^ (K - 1) / Shat n =
              c ^ (K - 1) * ((S n / Shat n) ^ (K - 1) / Shat n) := by
          intro n
          rw [show (c * S n) / Shat n = c * (S n / Shat n) by ring,
            Real.mul_rpow (le_of_lt hc) (le_of_lt (div_pos (hS n) (hShat n)))]
          ring
        simp_rw [ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [← Real.rpow_natCast (c ^ (K - 1)) N, ← Real.rpow_mul (le_of_lt hc), mul_comm]
      rw [h1, h2]
      have hcomb : (c ^ ((N : ℝ) * K))⁻¹ * c ^ ((N : ℝ) * (K - 1)) = (c ^ N)⁻¹ := by
        have hNK : c ^ ((N : ℝ) * K) = c ^ ((N : ℝ) * (K - 1)) * c ^ N := by
          rw [← Real.rpow_natCast c N, ← Real.rpow_add hc]; congr 1; ring
        rw [hNK]
        have ha0 : c ^ ((N : ℝ) * (K - 1)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
        have hb0 : c ^ N ≠ 0 := ne_of_gt (pow_pos hc N)
        field_simp [ha0, hb0]
      calc
        (K ^ K * Real.exp (-K) / Real.Gamma K) ^ N *
            ((c ^ ((N : ℝ) * K))⁻¹ * (1 / alphaML S Shat) ^ ((N : ℝ) * K)) *
            (c ^ ((N : ℝ) * (K - 1)) * ∏ n : Fin N, (S n / Shat n) ^ (K - 1) / Shat n)
          = ((c ^ ((N : ℝ) * K))⁻¹ * c ^ ((N : ℝ) * (K - 1))) *
              ((K ^ K * Real.exp (-K) / Real.Gamma K) ^ N *
                (1 / alphaML S Shat) ^ ((N : ℝ) * K) *
                ∏ n : Fin N, (S n / Shat n) ^ (K - 1) / Shat n) := by ring
        _ = (c ^ N)⁻¹ * ((K ^ K * Real.exp (-K) / Real.Gamma K) ^ N *
              (1 / alphaML S Shat) ^ ((N : ℝ) * K) *
              ∏ n : Fin N, (S n / Shat n) ^ (K - 1) / Shat n) := by rw [hcomb]
    exact ⟨hscale_Shat, hub, heq_iff, hhom⟩
  · -- Part 5: Exact Metropolis-Hastings log-posterior ratio Eq. (21)
    intro N S Shat1 Shat2 K p01 p02 hN hS hS1 hS2 hK hp01 hp02
    have hGpos : 0 < Real.Gamma K := Real.Gamma_pos_of_pos hK
    have hML1 : 0 < alphaML S Shat1 := by
      unfold alphaML
      exact div_pos
        (Finset.sum_pos (fun n _ => div_pos (hS n) (hS1 n)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
        (Nat.cast_pos.mpr hN)
    have hML2 : 0 < alphaML S Shat2 := by
      unfold alphaML
      exact div_pos
        (Finset.sum_pos (fun n _ => div_pos (hS n) (hS2 n)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
        (Nat.cast_pos.mpr hN)
    have hlogP : ∀ (Sh : Fin N → ℝ), (∀ n, 0 < Sh n) → 0 < alphaML S Sh →
        Real.log (profileLikelihoodEq17 S Sh K) =
          Real.log ((K ^ K * Real.exp (-K) / Real.Gamma K) ^ N) -
            K * (N : ℝ) * Real.log (alphaML S Sh) +
            (K - 1) * (∑ m : Fin N, Real.log (S m)) -
            K * (∑ m : Fin N, Real.log (Sh m)) := by
      intro Sh hSh hML
      unfold profileLikelihoodEq17
      have h1 : 0 < (K ^ K * Real.exp (-K) / Real.Gamma K) ^ N :=
        pow_pos (div_pos (mul_pos (Real.rpow_pos_of_pos hK K) (Real.exp_pos _)) hGpos) N
      have h2 : 0 < (1 / alphaML S Sh) ^ ((N : ℝ) * K) :=
        Real.rpow_pos_of_pos (div_pos one_pos hML) _
      have h3 : 0 < ∏ n : Fin N, (S n / Sh n) ^ (K - 1) / Sh n :=
        Finset.prod_pos (fun n _ => div_pos (Real.rpow_pos_of_pos (div_pos (hS n) (hSh n)) _) (hSh n))
      rw [Real.log_mul (ne_of_gt (mul_pos h1 h2)) (ne_of_gt h3),
        Real.log_mul (ne_of_gt h1) (ne_of_gt h2),
        Real.log_rpow (div_pos one_pos hML), Real.log_div one_ne_zero (ne_of_gt hML), Real.log_one,
        Real.log_prod (fun n _ => ne_of_gt (div_pos (Real.rpow_pos_of_pos (div_pos (hS n) (hSh n)) _) (hSh n)))]
      have hsum :
          ∑ m : Fin N, Real.log ((S m / Sh m) ^ (K - 1) / Sh m) =
            (K - 1) * (∑ m : Fin N, Real.log (S m)) - K * (∑ m : Fin N, Real.log (Sh m)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos (div_pos (hS m) (hSh m)) _)) (ne_of_gt (hSh m)),
          Real.log_rpow (div_pos (hS m) (hSh m)),
          Real.log_div (ne_of_gt (hS m)) (ne_of_gt (hSh m))]
        ring
      rw [hsum]; ring
    have hP1pos : 0 < profileLikelihoodEq17 S Shat1 K := by
      unfold profileLikelihoodEq17
      exact mul_pos (mul_pos
        (pow_pos (div_pos (mul_pos (Real.rpow_pos_of_pos hK K) (Real.exp_pos _)) hGpos) N)
        (Real.rpow_pos_of_pos (div_pos one_pos hML1) _))
        (Finset.prod_pos (fun n _ => div_pos (Real.rpow_pos_of_pos (div_pos (hS n) (hS1 n)) _) (hS1 n)))
    have hP2pos : 0 < profileLikelihoodEq17 S Shat2 K := by
      unfold profileLikelihoodEq17
      exact mul_pos (mul_pos
        (pow_pos (div_pos (mul_pos (Real.rpow_pos_of_pos hK K) (Real.exp_pos _)) hGpos) N)
        (Real.rpow_pos_of_pos (div_pos one_pos hML2) _))
        (Finset.prod_pos (fun n _ => div_pos (Real.rpow_pos_of_pos (div_pos (hS n) (hS2 n)) _) (hS2 n)))
    rw [Real.log_mul (ne_of_gt (div_pos hP2pos hP1pos)) (ne_of_gt (div_pos hp02 hp01)),
      Real.log_div (ne_of_gt hP2pos) (ne_of_gt hP1pos),
      Real.log_div (ne_of_gt hp02) (ne_of_gt hp01),
      hlogP Shat2 hS2 hML2, hlogP Shat1 hS1 hML1]
    unfold mhLogRatioRHS
    rw [Finset.sum_sub_distrib]; ring
  · -- Part 6: Improper-density audit of Eq. (17) (divergent integral on Ioi 0 for N = 1)
    intro K sh hK hsh
    have hGpos : 0 < Real.Gamma K := Real.Gamma_pos_of_pos hK
    have hCpos : 0 < K ^ K * Real.exp (-K) / Real.Gamma K :=
      div_pos (mul_pos (Real.rpow_pos_of_pos hK K) (Real.exp_pos _)) hGpos
    have hformula : ∀ s : ℝ, 0 < s →
        profileLikelihoodEq17 (fun _ : Fin 1 => s) (fun _ : Fin 1 => sh) K =
          (K ^ K * Real.exp (-K) / Real.Gamma K) * s⁻¹ := by
      intro s hs
      unfold profileLikelihoodEq17 alphaML
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Finset.prod_singleton, Nat.cast_one, pow_one, one_mul, div_one]
      have hrs : 0 < s / sh := div_pos hs hsh
      have hinv : (1 / (s / sh)) ^ K = ((s / sh) ^ K)⁻¹ := by
        rw [one_div, Real.inv_rpow (le_of_lt hrs)]
      have hrp : (s / sh) ^ (K - 1) * (s / sh) = (s / sh) ^ K := by
        conv_rhs => rw [show K = (K - 1) + 1 by ring]
        rw [Real.rpow_add hrs, Real.rpow_one]
      have h0 : (s / sh) ^ K ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hrs K)
      rw [hinv]
      calc
        (K ^ K * Real.exp (-K) / Real.Gamma K) * ((s / sh) ^ K)⁻¹ * ((s / sh) ^ (K - 1) / sh)
          = (K ^ K * Real.exp (-K) / Real.Gamma K) *
              (((s / sh) ^ (K - 1) * (s / sh)) / ((s / sh) ^ K)) * s⁻¹ := by
            field_simp [ne_of_gt hs, ne_of_gt hsh, h0]
        _ = (K ^ K * Real.exp (-K) / Real.Gamma K) * s⁻¹ := by
            rw [hrp, div_self h0, mul_one]
    refine ⟨hformula, ?_⟩
    intro hint
    have hint1 : MeasureTheory.IntegrableOn
        (fun s : ℝ => profileLikelihoodEq17 (fun _ : Fin 1 => s) (fun _ : Fin 1 => sh) K)
        (Set.Ioi (1 : ℝ)) :=
      hint.mono_set (Set.Ioi_subset_Ioi (by norm_num))
    have hint_inv : MeasureTheory.IntegrableOn (fun s : ℝ => s ^ (-1 : ℝ)) (Set.Ioi (1 : ℝ)) := by
      have hscaled := hint1.const_mul (K ^ K * Real.exp (-K) / Real.Gamma K)⁻¹
      refine MeasureTheory.IntegrableOn.congr_fun hscaled (fun s hs => ?_) measurableSet_Ioi
      have hs0 : 0 < s := lt_trans zero_lt_one hs
      rw [hformula s hs0, Real.rpow_neg_one]
      field_simp [ne_of_gt hCpos]
    have hcontra := (integrableOn_Ioi_rpow_iff (show (0 : ℝ) < 1 by norm_num)).mp hint_inv
    linarith

/-! ## Theorem 4 Proof: Gamma FIM Eq. (24), Schur/Dirichlet Audit, & Exact Rank Ceilings -/

private lemma rank_fim_factor {N r p : ℕ} (K : ℝ)
    (A : Matrix (Fin N) (Fin r) ℝ) (B : Matrix (Fin r) (Fin p) ℝ) :
    Matrix.rank (fimEq24 K (A * B)) ≤ r ∧
    p - r ≤ Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (fimEq24 K (A * B)))) := by
  have hr1 : Matrix.rank (fimEq24 K (A * B)) ≤ Matrix.rank (Matrix.transpose (A * B) * (A * B)) := by
    unfold fimEq24 Matrix.rank
    refine Submodule.finrank_mono ?_
    rintro y ⟨x, rfl⟩
    exact ⟨K • x, by simp⟩
  have hr2 : Matrix.rank (Matrix.transpose (A * B) * (A * B)) ≤ Matrix.rank (A * B) :=
    Matrix.rank_mul_le_right _ _
  have hr3 : Matrix.rank (A * B) ≤ Matrix.rank A :=
    Matrix.rank_mul_le_left A B
  have hr4 : Matrix.rank A ≤ r := by
    simpa [Fintype.card_fin] using Matrix.rank_le_width A
  have hr : Matrix.rank (fimEq24 K (A * B)) ≤ r :=
    le_trans hr1 (le_trans hr2 (le_trans hr3 hr4))
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (fimEq24 K (A * B)))
  have hdom : Module.finrank ℝ (Fin p → ℝ) = p := by simp
  rw [hdom] at hrn
  have hr_eq : Module.finrank ℝ (LinearMap.range (Matrix.toLin' (fimEq24 K (A * B)))) =
      Matrix.rank (fimEq24 K (A * B)) := rfl
  rw [hr_eq] at hrn
  exact ⟨hr, by omega⟩

theorem solution_gamma_fim_profiled_audit_and_rank_bounds :
    StatementGammaFIMExactDerivationProfiledAuditAndRankBounds := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: 1-bin Gamma score derivative & score moments
    intro K Theta hK hTh
    have hTh0 : Theta ≠ 0 := ne_of_gt hTh
    have hGpos : 0 < Real.Gamma K := Real.Gamma_pos_of_pos hK
    have hderiv : ∀ s : ℝ, 0 < s →
        HasDerivAt (fun th : ℝ => Real.log (gammaPDF K th s)) ((s / Theta - K) / Theta) Theta := by
      intro s hs
      have hloc :
          (fun th : ℝ => Real.log (gammaPDF K th s)) =ᶠ[nhds Theta]
            (fun th : ℝ =>
              (K - 1) * Real.log s - s * th⁻¹ - K * Real.log th - Real.log (Real.Gamma K)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hTh] with th hth
        unfold gammaPDF
        have hth0 : th ≠ 0 := ne_of_gt hth
        rw [Real.log_div
          (ne_of_gt (mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _)))
          (ne_of_gt (mul_pos (Real.rpow_pos_of_pos hth _) hGpos)),
          Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hs _)) (ne_of_gt (Real.exp_pos _)),
          Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hth _)) (ne_of_gt hGpos),
          Real.log_rpow hs, Real.log_exp, Real.log_rpow hth]
        field_simp [hth0]; ring
      rw [hloc.hasDerivAt_iff]
      have hd1 := hasDerivAt_const Theta ((K - 1) * Real.log s)
      have hd2 : HasDerivAt (fun th : ℝ => s * th⁻¹) (s * (-(Theta ^ 2)⁻¹)) Theta :=
        (hasDerivAt_inv hTh0).const_mul s
      have hd3 : HasDerivAt (fun th : ℝ => K * Real.log th) (K * Theta⁻¹) Theta :=
        (Real.hasDerivAt_log hTh0).const_mul K
      have hd4 := hasDerivAt_const Theta (Real.log (Real.Gamma K))
      refine (((hd1.sub hd2).sub hd3).sub hd4).congr_deriv ?_
      field_simp [hTh0]; ring
    have hm := gamma_pdf_moments hK hTh
    have hint0 : MeasureTheory.IntegrableOn (gammaPDF K Theta) (Set.Ioi 0) := by
      have h := (integrableOn_rpow_exp_neg_div hK hTh).const_mul (Theta ^ K * Real.Gamma K)⁻¹
      refine MeasureTheory.IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Ioi
      unfold gammaPDF; ring
    have hint1 : MeasureTheory.IntegrableOn (fun s => s * gammaPDF K Theta s) (Set.Ioi 0) := by
      have h := (integrableOn_rpow_exp_neg_div (by linarith : 0 < K + 1) hTh).const_mul
        (Theta ^ K * Real.Gamma K)⁻¹
      refine MeasureTheory.IntegrableOn.congr_fun h (fun s hs => ?_) measurableSet_Ioi
      have hs0 : 0 < s := hs
      unfold gammaPDF
      have hrpow : s * s ^ (K - 1) = s ^ ((K + 1) - 1) := by
        calc
          s * s ^ (K - 1) = s ^ (1 : ℝ) * s ^ (K - 1) := by rw [Real.rpow_one]
          _ = s ^ (1 + (K - 1)) := (Real.rpow_add hs0 1 (K - 1)).symm
          _ = s ^ ((K + 1) - 1) := by ring_nf
      calc
        (Theta ^ K * Real.Gamma K)⁻¹ * (s ^ ((K + 1) - 1) * Real.exp (-s / Theta))
          = (Theta ^ K * Real.Gamma K)⁻¹ * ((s * s ^ (K - 1)) * Real.exp (-s / Theta)) := by rw [hrpow]
        _ = s * (s ^ (K - 1) * Real.exp (-s / Theta) / (Theta ^ K * Real.Gamma K)) := by ring
    have hscore1 : ∫ s in Set.Ioi (0 : ℝ), gammaPDF K Theta s * (s / Theta - K) = 0 := by
      have heq :
          (fun s : ℝ => gammaPDF K Theta s * (s / Theta - K)) =
            fun s : ℝ => Theta⁻¹ * (s * gammaPDF K Theta s) - K * gammaPDF K Theta s := by
        funext s; ring
      rw [heq, MeasureTheory.integral_sub (hint1.const_mul _) (hint0.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hm.2.1, hm.1]
      field_simp [hTh0]; ring
    have hscore2 : ∫ s in Set.Ioi (0 : ℝ), gammaPDF K Theta s * (s / Theta - K) ^ 2 = K := by
      have heq :
          (fun s : ℝ => gammaPDF K Theta s * (s / Theta - K) ^ 2) =
            fun s : ℝ => (Theta ^ 2)⁻¹ * ((s - K * Theta) ^ 2 * gammaPDF K Theta s) := by
        funext s; field_simp [hTh0]
      rw [heq, MeasureTheory.integral_const_mul, hm.2.2]
      field_simp [hTh0]
    exact ⟨hderiv, hscore1, hscore2⟩
  · -- Part 2: PSD quadratic forms, Schur-complement identity, and Dirichlet Bartlett identity
    intro N p K alpha G hN hK halpha
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    have hK0 : K ≠ 0 := ne_of_gt hK
    have hal0 : alpha ≠ 0 := ne_of_gt halpha
    have hNK1 : (N : ℝ) * K + 1 ≠ 0 := by positivity
    -- Entrywise relation between fimEq24 and fimSchur
    have hentry : ∀ mu nu : Fin p,
        fimEq24 K G mu nu - fimSchur K G mu nu = (N : ℝ) * K * colMean G mu * colMean G nu := by
      intro mu nu
      unfold fimEq24 fimSchur centeredSens
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        smul_eq_mul]
      have hsum_cent :
          ∑ n : Fin N, (G n mu - colMean G mu) * (G n nu - colMean G nu) =
            (∑ n : Fin N, G n mu * G n nu) - (N : ℝ) * colMean G mu * colMean G nu := by
        have h1 :
            ∑ n : Fin N, (G n mu - colMean G mu) * (G n nu - colMean G nu) =
              (∑ n : Fin N, G n mu * G n nu) -
                colMean G nu * (∑ n : Fin N, G n mu) -
                colMean G mu * (∑ n : Fin N, G n nu) +
                (N : ℝ) * (colMean G mu * colMean G nu) := by
          have hconst : ∑ _n : Fin N, colMean G mu * colMean G nu =
              (N : ℝ) * (colMean G mu * colMean G nu) := by
            simp [nsmul_eq_mul]
          rw [← hconst, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun n _ => by ring)
        have hsmu : ∑ n : Fin N, G n mu = (N : ℝ) * colMean G mu := by
          unfold colMean; field_simp [hN0]
        have hsnu : ∑ n : Fin N, G n nu = (N : ℝ) * colMean G nu := by
          unfold colMean; field_simp [hN0]
        rw [h1, hsmu, hsnu]; ring
      rw [hsum_cent]; ring
    have hquad_gen : ∀ (M : Matrix (Fin N) (Fin p) ℝ) (v : Fin p → ℝ),
        dotProduct v (Matrix.mulVec (K • (Matrix.transpose M * M)) v) =
          K * ∑ n : Fin N, (∑ mu : Fin p, M n mu * v mu) ^ 2 := by
      intro M v
      unfold dotProduct Matrix.mulVec
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
        dotProduct]
      calc
        ∑ mu : Fin p, v mu * ∑ nu : Fin p, (K * ∑ n : Fin N, M n mu * M n nu) * v nu
          = K * ∑ mu : Fin p, ∑ nu : Fin p, ∑ n : Fin N, (M n mu * v mu) * (M n nu * v nu) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun mu _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun nu _ => ?_)
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun n _ => by ring)
        _ = K * ∑ n : Fin N, ∑ mu : Fin p, ∑ nu : Fin p, (M n mu * v mu) * (M n nu * v nu) := by
            congr 1
            calc
              ∑ mu : Fin p, ∑ nu : Fin p, ∑ n : Fin N, (M n mu * v mu) * (M n nu * v nu)
                = ∑ mu : Fin p, ∑ n : Fin N, ∑ nu : Fin p, (M n mu * v mu) * (M n nu * v nu) :=
                  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
              _ = ∑ n : Fin N, ∑ mu : Fin p, ∑ nu : Fin p, (M n mu * v mu) * (M n nu * v nu) :=
                  Finset.sum_comm
        _ = K * ∑ n : Fin N, (∑ mu : Fin p, M n mu * v mu) ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl (fun n _ => ?_)
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun mu _ => (Finset.mul_sum _ _ _).symm)
    refine ⟨?_, ?_, ?_⟩
    · intro v
      refine ⟨?_, ?_, ?_⟩
      · unfold fimEq24; rw [hquad_gen G v]
        exact mul_nonneg (le_of_lt hK) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      · unfold fimSchur; rw [hquad_gen (centeredSens G) v]
        exact mul_nonneg (le_of_lt hK) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      · unfold dotProduct Matrix.mulVec
        simp only [Matrix.sub_apply, dotProduct]
        have hrew :
            ∑ mu : Fin p, v mu * ∑ nu : Fin p, (fimEq24 K G mu nu - fimSchur K G mu nu) * v nu =
              ∑ mu : Fin p, v mu *
                ∑ nu : Fin p, ((N : ℝ) * K * colMean G mu * colMean G nu) * v nu := by
          refine Finset.sum_congr rfl (fun mu _ => ?_)
          congr 1
          refine Finset.sum_congr rfl (fun nu _ => by rw [hentry mu nu])
        rw [hrew, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun mu _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun nu _ => by ring)
    · intro mu nu
      have hsch := hentry mu nu
      unfold colMean at hsch
      have h2 :
          ((K / alpha) * ∑ n : Fin N, G n mu) * ((N : ℝ) * K / alpha ^ 2)⁻¹ *
            ((K / alpha) * ∑ n : Fin N, G n nu) =
          (N : ℝ) * K * ((∑ n : Fin N, G n mu) / (N : ℝ)) * ((∑ n : Fin N, G n nu) / (N : ℝ)) := by
        field_simp [hN0, hK0, hal0]
      rw [h2]; linarith
    · intro mu nu
      dsimp only
      have hsch : fimSchur K G mu nu =
          K * (∑ n : Fin N, G n mu * G n nu) -
            (K / (N : ℝ)) * (∑ n : Fin N, G n mu) * (∑ m : Fin N, G m nu) := by
        have h1 := hentry mu nu
        unfold fimEq24 colMean at h1
        simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul] at h1
        have h2 :
            (N : ℝ) * K * ((∑ n : Fin N, G n mu) / (N : ℝ)) * ((∑ m : Fin N, G m nu) / (N : ℝ)) =
              (K / (N : ℝ)) * (∑ n : Fin N, G n mu) * (∑ m : Fin N, G m nu) := by
          field_simp [hN0]
        linarith
      unfold fimDirichlet
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [hsch]
      constructor <;> (field_simp [hN0, hNK1]; ring)
  · -- Part 3: Scale-invariance audit of Eq. (24) vs Schur/Dirichlet
    intro N p K G kappa hN hK
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    dsimp only
    have hcent_eq : centeredSens (Matrix.of fun n mu => G n mu + kappa mu) = centeredSens G := by
      ext n mu
      unfold centeredSens colMean
      simp only [Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN0]; ring
    have hSchEq : fimSchur K (Matrix.of fun n mu => G n mu + kappa mu) = fimSchur K G := by
      unfold fimSchur; rw [hcent_eq]
    have hDirEq : fimDirichlet K (Matrix.of fun n mu => G n mu + kappa mu) = fimDirichlet K G := by
      unfold fimDirichlet; rw [hSchEq]
    refine ⟨hSchEq, hDirEq, ?_⟩
    intro mu c hc hc0
    have hcm : colMean G mu = c := by
      unfold colMean
      simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN0]
    have hSch0 : fimSchur K G mu mu = 0 := by
      unfold fimSchur centeredSens
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        smul_eq_mul, hc, hcm, sub_self, mul_zero, Finset.sum_const_zero]
    have hDir0 : fimDirichlet K G mu mu = 0 := by
      unfold fimDirichlet; simp [hSch0]
    have h24 : fimEq24 K G mu mu = (N : ℝ) * K * c ^ 2 := by
      unfold fimEq24
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, hc,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    refine ⟨hSch0, hDir0, h24, ?_⟩
    rw [h24]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr hN) hK) (sq_pos_of_ne_zero hc0)
  · -- Part 4: General chain-rule factorization rank & nullity bound
    intro N r p K A B
    exact rank_fim_factor K A B
  · -- Part 5: 22-parameter Liley model rank ceilings (<= 8 unprofiled / <= 7 profiled)
    intro N K c0 A B hN hcol0
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    have h8 := rank_fim_factor K A B
    -- Show centeredSens (A * B) = A_drop * B_drop through Fin 7
    let Adrop : Matrix (Fin N) (Fin 7) ℝ := Matrix.of fun n j => centeredSens A n j.succ
    let Bdrop : Matrix (Fin 7) (Fin 22) ℝ := Matrix.of fun j mu => B j.succ mu
    have hcol0_cent : ∀ n : Fin N, centeredSens A n 0 = 0 := by
      intro n
      unfold centeredSens colMean
      simp only [Matrix.of_apply, hcol0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hN0]; ring
    have hcent_mul : centeredSens (A * B) = Adrop * Bdrop := by
      ext n mu
      unfold centeredSens colMean
      simp only [Matrix.of_apply, Matrix.mul_apply]
      have hcm_AB :
          (∑ m : Fin N, ∑ j : Fin 8, A m j * B j mu) / (N : ℝ) =
            ∑ j : Fin 8, ((∑ m : Fin N, A m j) / (N : ℝ)) * B j mu := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.sum_mul]; ring
      rw [hcm_AB, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
      have hzero0 : A n 0 * B 0 mu - (∑ m : Fin N, A m 0) / (N : ℝ) * B 0 mu = 0 := by
        have h0 := hcol0_cent n
        unfold centeredSens colMean at h0
        simp only [Matrix.of_apply] at h0
        linear_combination h0 * B 0 mu
      rw [hzero0, zero_add]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [Adrop, Bdrop, centeredSens, colMean]
      simp only [Matrix.of_apply]
      ring
    have hSch_eq : fimSchur K (A * B) = fimEq24 K (Adrop * Bdrop) := by
      unfold fimSchur fimEq24
      rw [hcent_mul]
    have h7 := rank_fim_factor K Adrop Bdrop
    rw [← hSch_eq] at h7
    exact ⟨h8.1, h8.2, h7.1, h7.2⟩

/-! ## Theorem 5 Proof: KLD Gibbs/Data-Processing/Gaussian-Entropy Bounds & Sloppy Geometry -/

private lemma exp_one_lt_2719 : Real.exp 1 < 2719 / 1000 := by
  linarith [Real.exp_one_lt_d9]

private lemma integral_gaussian_shift_scale {mu sig : ℝ} (hsig : 0 < sig) :
    ∫ x : ℝ, (1 / (Real.sqrt (2 * Real.pi) * sig)) *
        Real.exp (-((x - mu) ^ 2) / (2 * sig ^ 2)) = 1 := by
  have h1 :
      ∫ x : ℝ, Real.exp (-((x - mu) ^ 2) / (2 * sig ^ 2)) =
        ∫ u : ℝ, Real.exp (-(1 / (2 * sig ^ 2)) * u ^ 2) := by
    rw [← MeasureTheory.integral_sub_right_eq_self
      (fun u : ℝ => Real.exp (-(1 / (2 * sig ^ 2)) * u ^ 2)) mu]
    congr 1; funext x; congr 1; ring
  rw [MeasureTheory.integral_const_mul, h1, integral_gaussian]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrt : Real.sqrt (Real.pi / (1 / (2 * sig ^ 2))) = Real.sqrt (2 * Real.pi) * sig := by
    rw [div_div_eq_mul_div, div_one, show Real.pi * (2 * sig ^ 2) = (2 * Real.pi) * sig ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hsig)]
  rw [hrt]
  have hden0 : Real.sqrt (2 * Real.pi) * sig ≠ 0 :=
    ne_of_gt (mul_pos (Real.sqrt_pos.mpr (by positivity)) hsig)
  field_simp [hden0]

theorem solution_kld_information_gain_and_sloppy_geometry :
    StatementKLDInformationGainAndSloppyParameterBounds := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Discrete Gibbs KLD nonnegativity and equality characterization
    intro m p q _ hp hq hsp hsq
    have hpt : ∀ k : Fin m, p k - q k ≤ p k * Real.log (p k / q k) := by
      intro k
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq k) (hp k))
      have hneg : Real.log (q k / p k) = -Real.log (p k / q k) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hp k))
      have hsimp : p k * (q k / p k - 1) = q k - p k := by field_simp [ne_of_gt (hp k)]
      rw [hsimp] at hmul
      linarith
    have hnn : 0 ≤ discreteKLD p q := by
      unfold discreteKLD
      have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpt k)
      rw [Finset.sum_sub_distrib, hsp, hsq, sub_self] at hsum
      exact hsum
    refine ⟨hnn, ?_⟩
    constructor
    · intro h0 k
      by_contra hne
      have hne1 : q k / p k ≠ 1 := by
        intro h1; apply hne
        exact ((div_eq_one_iff_eq (ne_of_gt (hp k))).mp h1).symm
      have hlog := Real.log_lt_sub_one_of_pos (div_pos (hq k) (hp k)) hne1
      have hneg : Real.log (q k / p k) = -Real.log (p k / q k) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg] at hlog
      have hmul := mul_lt_mul_of_pos_left hlog (hp k)
      have hsimp : p k * (q k / p k - 1) = q k - p k := by field_simp [ne_of_gt (hp k)]
      rw [hsimp] at hmul
      have hlt_k : p k - q k < p k * Real.log (p k / q k) := by linarith
      have hlt_sum : ∑ j : Fin m, (p j - q j) < ∑ j : Fin m, p j * Real.log (p j / q j) :=
        Finset.sum_lt_sum (fun j _ => hpt j) ⟨k, Finset.mem_univ k, hlt_k⟩
      rw [Finset.sum_sub_distrib, hsp, hsq, sub_self] at hlt_sum
      unfold discreteKLD at h0
      linarith
    · intro heq
      unfold discreteKLD
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [heq k, div_self (ne_of_gt (hq k)), Real.log_one, mul_zero]
  · -- Part 2: Uniform-prior discrete bounds 0 <= D_KL <= log m
    intro m p hm hp hsp
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
    have hq_pos : ∀ _ : Fin m, (0 : ℝ) < 1 / (m : ℝ) := fun _ =>
      div_pos one_pos (Nat.cast_pos.mpr hm)
    have hq_sum : ∑ _ : Fin m, (1 / (m : ℝ)) = 1 := by
      simp [nsmul_eq_mul, mul_inv_cancel₀ hm0]
    have hnn : 0 ≤ discreteKLD p (fun _ => 1 / (m : ℝ)) := by
      unfold discreteKLD
      have hpt : ∀ k : Fin m, p k - 1 / (m : ℝ) ≤ p k * Real.log (p k / (1 / (m : ℝ))) := by
        intro k
        have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos k) (hp k))
        have hneg : Real.log ((1 / (m : ℝ)) / p k) = -Real.log (p k / (1 / (m : ℝ))) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hp k))
        have hsimp : p k * ((1 / (m : ℝ)) / p k - 1) = 1 / (m : ℝ) - p k := by
          field_simp [ne_of_gt (hp k)]
        rw [hsimp] at hmul; linarith
      have hs := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpt k)
      rw [Finset.sum_sub_distrib, hsp, hq_sum, sub_self] at hs
      exact hs
    have hub : discreteKLD p (fun _ => 1 / (m : ℝ)) ≤ Real.log (m : ℝ) := by
      unfold discreteKLD
      have hterm : ∀ k : Fin m, p k * Real.log (p k / (1 / (m : ℝ))) ≤ p k * Real.log (m : ℝ) := by
        intro k
        have hpk_le : p k ≤ 1 := by
          rw [← hsp]
          exact Finset.single_le_sum (fun j _ => le_of_lt (hp j)) (Finset.mem_univ k)
        have hlog_le : Real.log (p k) ≤ 0 := Real.log_nonpos (le_of_lt (hp k)) hpk_le
        rw [one_div, div_inv_eq_mul, Real.log_mul (ne_of_gt (hp k)) hm0]
        nlinarith [hp k]
      calc
        ∑ k : Fin m, p k * Real.log (p k / (1 / (m : ℝ)))
          ≤ ∑ k : Fin m, p k * Real.log (m : ℝ) := Finset.sum_le_sum (fun k _ => hterm k)
        _ = (∑ k : Fin m, p k) * Real.log (m : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = Real.log (m : ℝ) := by rw [hsp, one_mul]
    exact ⟨hnn, hub⟩
  · -- Part 3: Histogram-coarsening data-processing inequality
    intro m B f p q hp hq P Q hP hQ
    unfold discreteKLD
    have hfiber :
        ∑ k : Fin m, p k * Real.log (p k / q k) =
          ∑ b : Fin B, ∑ k ∈ Finset.univ.filter (fun k => f k = b),
            p k * Real.log (p k / q k) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    rw [hfiber]
    refine Finset.sum_le_sum (fun b _ => ?_)
    have hpt : ∀ k ∈ Finset.univ.filter (fun k => f k = b),
        p k - (P b / Q b) * q k ≤ p k * Real.log (p k / q k) - p k * Real.log (P b / Q b) := by
      intro k _
      have hr : 0 < (P b / Q b) / (p k / q k) :=
        div_pos (div_pos (hP b) (hQ b)) (div_pos (hp k) (hq k))
      have hlog := Real.log_le_sub_one_of_pos hr
      rw [Real.log_div (ne_of_gt (div_pos (hP b) (hQ b))) (ne_of_gt (div_pos (hp k) (hq k)))] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hp k))
      have hsimp : p k * ((P b / Q b) / (p k / q k) - 1) = (P b / Q b) * q k - p k := by
        field_simp [ne_of_gt (hp k), ne_of_gt (hq k), ne_of_gt (hQ b)]
      rw [hsimp] at hmul; linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    have hPb : ∑ k ∈ Finset.univ.filter (fun k => f k = b), p k = P b := rfl
    have hQb : ∑ k ∈ Finset.univ.filter (fun k => f k = b), q k = Q b := rfl
    rw [hPb, hQb, div_mul_cancel₀ _ (ne_of_gt (hQ b)), sub_self] at hsum
    linarith
  · -- Part 4: Continuous KLD Eq. (22) nonnegativity and subinterval-width formula
    intro a b c w p hab hw hwb
    have hL : 0 < b - a := by linarith
    refine ⟨?_, ?_⟩
    · rintro ⟨hintp, hintkl, hppos, hp1⟩
      unfold contKLDUniform
      have hpt : ∀ x ∈ Set.Ioc a b, p x - 1 / (b - a) ≤ p x * Real.log (p x * (b - a)) := by
        intro x hx
        have hpx := hppos x hx
        have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hpx hL))
        have hneg : Real.log (1 / (p x * (b - a))) = -Real.log (p x * (b - a)) := by
          rw [one_div, Real.log_inv]
        rw [hneg] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpx)
        have hsimp : p x * (1 / (p x * (b - a)) - 1) = 1 / (b - a) - p x := by
          field_simp [ne_of_gt hpx, ne_of_gt hL]
        rw [hsimp] at hmul; linarith
      have hintc : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 / (b - a) : ℝ)) (Set.Ioc a b) :=
        MeasureTheory.integrableOn_const (by simp [Real.volume_Ioc])
      have hmono := MeasureTheory.setIntegral_mono_on (hintp.sub hintc) hintkl measurableSet_Ioc hpt
      have hsub :
          ∫ x in Set.Ioc a b, (p x - 1 / (b - a)) = 0 := by
        have hsub1 := MeasureTheory.integral_sub hintp hintc
        rw [hsub1, hp1, MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def,
          Real.volume_Ioc, ENNReal.toReal_ofReal (le_of_lt hL), smul_eq_mul,
          mul_one_div_cancel (ne_of_gt hL), sub_self]
      have hmono' : ∫ x in Set.Ioc a b, (p x - 1 / (b - a)) ≤
          ∫ x in Set.Ioc a b, p x * Real.log (p x * (b - a)) := by
        simpa [Pi.sub_apply] using hmono
      linarith
    · rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def, Real.volume_Ioc,
        show c + w - c = w by ring, ENNReal.toReal_ofReal (le_of_lt hw), smul_eq_mul]
      have h1 : w * ((1 / w) * Real.log ((1 / w) * (b - a))) = Real.log ((b - a) / w) := by
        have hw0 : w ≠ 0 := ne_of_gt hw
        have harg : (1 / w) * (b - a) = (b - a) / w := by ring
        rw [harg]; field_simp [hw0]
      exact h1
  · -- Part 5: Continuous Gaussian-entropy variance lower bound against U[-1, 1]
    intro mu sig p hsig hintp hintkl hintvar hppos hp1 hpvar
    let g : ℝ → ℝ := fun x =>
      (1 / (Real.sqrt (2 * Real.pi) * sig)) * Real.exp (-((x - mu) ^ 2) / (2 * sig ^ 2))
    have hgpos : ∀ x : ℝ, 0 < g x := fun x => by
      dsimp only [g]
      exact mul_pos (div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hsig))
        (Real.exp_pos _)
    have hg_int_all : MeasureTheory.Integrable g := by
      have hbase : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-(1 / (2 * sig ^ 2)) * u ^ 2)) :=
        integrable_exp_neg_mul_sq (by positivity)
      have hshift := hbase.comp_sub_right mu
      have hmul := hshift.const_mul (1 / (Real.sqrt (2 * Real.pi) * sig))
      refine hmul.congr (Filter.Eventually.of_forall (fun x => ?_))
      dsimp only [g, Function.comp_apply]; congr 2; ring
    have hg_int_I : MeasureTheory.IntegrableOn g (Set.Ioc (-1 : ℝ) 1) := hg_int_all.integrableOn
    have hg_le1 : ∫ x in Set.Ioc (-1 : ℝ) 1, g x ≤ 1 := by
      calc
        ∫ x in Set.Ioc (-1 : ℝ) 1, g x
          ≤ ∫ x : ℝ, g x := MeasureTheory.setIntegral_le_integral hg_int_all
              (Filter.Eventually.of_forall (fun x => le_of_lt (hgpos x)))
        _ = 1 := integral_gaussian_shift_scale hsig
    have hpt : ∀ x ∈ Set.Ioc (-1 : ℝ) 1,
        p x - g x ≤
          p x * Real.log (p x * 2) +
            ((1 / 2 : ℝ) * Real.log (Real.pi * sig ^ 2 / 2)) * p x +
            (1 / (2 * sig ^ 2)) * ((x - mu) ^ 2 * p x) := by
      intro x hx
      have hpx := hppos x hx
      have hgx := hgpos x
      have hlog := Real.log_le_sub_one_of_pos (div_pos hgx hpx)
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpx)
      have hsimp : p x * (g x / p x - 1) = g x - p x := by field_simp [ne_of_gt hpx]
      rw [hsimp] at hmul
      have hlog_gx :
          Real.log (g x / p x) =
            -Real.log (p x * 2) - (1 / 2 : ℝ) * Real.log (Real.pi * sig ^ 2 / 2) -
              (x - mu) ^ 2 / (2 * sig ^ 2) := by
        dsimp only [g]
        have hrtpos : 0 < Real.sqrt (2 * Real.pi) * sig :=
          mul_pos (Real.sqrt_pos.mpr (by positivity)) hsig
        rw [Real.log_div (ne_of_gt (mul_pos (div_pos one_pos hrtpos) (Real.exp_pos _))) (ne_of_gt hpx),
          Real.log_mul (ne_of_gt (div_pos one_pos hrtpos)) (ne_of_gt (Real.exp_pos _)),
          Real.log_div one_ne_zero (ne_of_gt hrtpos), Real.log_one, Real.log_exp,
          Real.log_mul (ne_of_gt hpx) (by norm_num : (2 : ℝ) ≠ 0)]
        have hsq_log :
            2 * Real.log (Real.sqrt (2 * Real.pi) * sig) =
              Real.log (Real.pi * sig ^ 2 / 2) + 2 * Real.log 2 := by
          have h1 : (Real.sqrt (2 * Real.pi) * sig) ^ 2 = 2 * Real.pi * sig ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
          have h2 : (2 : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * sig) =
              Real.log ((Real.sqrt (2 * Real.pi) * sig) ^ 2) := by
            rw [Real.log_pow]; ring
          have h3 : (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) := by
            rw [Real.log_pow]; ring
          rw [h2, h1, h3, ← Real.log_mul (by positivity) (by norm_num)]
          congr 1; ring
        rw [neg_div]
        linarith
      rw [hlog_gx] at hmul
      have hrew :
          p x * (-Real.log (p x * 2) - 1 / 2 * Real.log (Real.pi * sig ^ 2 / 2) -
              (x - mu) ^ 2 / (2 * sig ^ 2)) =
            -(p x * Real.log (p x * 2) +
              (1 / 2 : ℝ) * Real.log (Real.pi * sig ^ 2 / 2) * p x +
              1 / (2 * sig ^ 2) * ((x - mu) ^ 2 * p x)) := by ring
      linarith
    have hrhs_int :
        MeasureTheory.IntegrableOn
          (fun x : ℝ =>
            p x * Real.log (p x * 2) +
              ((1 / 2 : ℝ) * Real.log (Real.pi * sig ^ 2 / 2)) * p x +
              (1 / (2 * sig ^ 2)) * ((x - mu) ^ 2 * p x))
          (Set.Ioc (-1 : ℝ) 1) :=
      (hintkl.add (hintp.const_mul _)).add (hintvar.const_mul _)
    have hmono := MeasureTheory.setIntegral_mono_on (hintp.sub hg_int_I) hrhs_int measurableSet_Ioc hpt
    simp only [Pi.sub_apply] at hmono
    have hL : ∫ x in Set.Ioc (-1 : ℝ) 1, (p x - g x) = 1 - ∫ x in Set.Ioc (-1 : ℝ) 1, g x := by
      rw [MeasureTheory.integral_sub hintp hg_int_I, hp1]
    have hR :
        ∫ x in Set.Ioc (-1 : ℝ) 1,
            (p x * Real.log (p x * 2) +
              ((1 / 2 : ℝ) * Real.log (Real.pi * sig ^ 2 / 2)) * p x +
              (1 / (2 * sig ^ 2)) * ((x - mu) ^ 2 * p x)) =
          contKLDUniform (-1) 1 p +
            (1 / 2 : ℝ) * Real.log (Real.pi * sig ^ 2 / 2) + 1 / 2 := by
      have ha1 := MeasureTheory.integral_add
        (hintkl.add (hintp.const_mul ((1 / 2 : ℝ) * Real.log (Real.pi * sig ^ 2 / 2))))
        (hintvar.const_mul (1 / (2 * sig ^ 2)))
      have ha2 := MeasureTheory.integral_add hintkl
        (hintp.const_mul ((1 / 2 : ℝ) * Real.log (Real.pi * sig ^ 2 / 2)))
      simp only [Pi.add_apply] at ha1 ha2
      rw [ha1, ha2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hp1, hpvar]
      unfold contKLDUniform
      have h2 : (1 : ℝ) - (-1) = 2 := by norm_num
      rw [h2]
      field_simp [ne_of_gt hsig]; ring
    rw [hL, hR] at hmono
    have hlog_eq :
        (1 / 2 : ℝ) * Real.log (2 / (Real.pi * Real.exp 1 * sig ^ 2)) =
          -(1 / 2 : ℝ) * Real.log (Real.pi * sig ^ 2 / 2) - 1 / 2 := by
      have h1 : 2 / (Real.pi * Real.exp 1 * sig ^ 2) =
          (Real.pi * sig ^ 2 / 2)⁻¹ * (Real.exp 1)⁻¹ := by
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt (Real.exp_pos 1), ne_of_gt hsig]
      rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_inv, Real.log_exp]
      ring
    linarith
  · -- Part 6: Numerical certification: ln 10 < 2.31 and Table 2 gamma_i KLD lower bound > 2.5
    constructor
    · rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 231 / 100) 10
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    · have harg : 0 < 2 / (Real.pi * Real.exp 1 * (215 / 10000 : ℝ) ^ 2) := by positivity
      have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
      have he : Real.exp 1 < 2719 / 1000 := exp_one_lt_2719
      have he6 : Real.exp 6 < (2719 / 1000 : ℝ) ^ 6 := by
        have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h6]
        exact pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
      have hprod : Real.pi * Real.exp 6 * (215 / 10000 : ℝ) ^ 2 < 2 := by
        have h1 : Real.pi * Real.exp 6 < (315 / 100 : ℝ) * (2719 / 1000) ^ 6 :=
          mul_lt_mul'' hpi he6 (le_of_lt Real.pi_pos) (le_of_lt (Real.exp_pos 6))
        have h2 : (315 / 100 : ℝ) * (2719 / 1000) ^ 6 * (215 / 10000) ^ 2 < 2 := by norm_num
        nlinarith
      have hlt_exp : Real.exp 5 < 2 / (Real.pi * Real.exp 1 * (215 / 10000 : ℝ) ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        have hmul : Real.exp 5 * (Real.pi * Real.exp 1 * (215 / 10000 : ℝ) ^ 2) =
            Real.pi * Real.exp 6 * (215 / 10000 : ℝ) ^ 2 := by
          have : Real.exp 5 * Real.exp 1 = Real.exp 6 := by rw [← Real.exp_add]; norm_num
          linear_combination Real.pi * (215 / 10000 : ℝ) ^ 2 * this
        rw [hmul]; exact hprod
      have hlog := (Real.lt_log_iff_exp_lt harg).mpr hlt_exp
      linarith
  · -- Part 7: Unit-vector direction-cosine sum rule in R^22 (Figs. 9-10)
    intro v hv
    have hcos : ∑ i : Fin 22, (Real.cos (Real.arccos (v i))) ^ 2 = 1 := by
      have hterm : ∀ i : Fin 22, Real.cos (Real.arccos (v i)) = v i := by
        intro i
        have hsq : (v i) ^ 2 ≤ 1 := by
          rw [← hv]
          exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
        have habs : |v i| ≤ 1 := by
          rw [← sq_le_one_iff_abs_le_one]; exact hsq
        exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2
      simp_rw [hterm]; exact hv
    have hmax : ∃ i : Fin 22, 1 / Real.sqrt 22 ≤ |v i| := by
      by_contra hall
      push Not at hall
      have hsq : ∀ i : Fin 22, (v i) ^ 2 < 1 / 22 := by
        intro i
        have h1 := hall i
        have h2 : |v i| ^ 2 < (1 / Real.sqrt 22) ^ 2 :=
          pow_lt_pow_left₀ h1 (abs_nonneg _) (by norm_num)
        rw [sq_abs, one_div, inv_pow, Real.sq_sqrt (by norm_num)] at h2
        simpa [one_div] using h2
      have hsum : ∑ i : Fin 22, (v i) ^ 2 < ∑ _i : Fin 22, (1 / 22 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hsq i)
      simp at hsum
      linarith
    have hmin : ∃ j : Fin 22, |v j| ≤ 1 / Real.sqrt 22 := by
      by_contra hall
      push Not at hall
      have hsq : ∀ j : Fin 22, 1 / 22 < (v j) ^ 2 := by
        intro j
        have h1 := hall j
        have h2 : (1 / Real.sqrt 22) ^ 2 < |v j| ^ 2 :=
          pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
        rw [sq_abs, one_div, inv_pow, Real.sq_sqrt (by norm_num)] at h2
        simpa [one_div] using h2
      have hsum : ∑ _j : Fin 22, (1 / 22 : ℝ) < ∑ j : Fin 22, (v j) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hsq j)
      simp at hsum
      linarith
    exact ⟨hcos, hmax, hmin⟩

end BioProblems.NeuralPopulationIdentifiability
