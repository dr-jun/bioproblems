import BioProblems.Statements.NeuralFieldAdaptationPhaseReduction
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for Scalar Reduction of a Neural Field Model with Spike Frequency Adaptation

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites auditing and
completing Youngmin Park & G. Bard Ermentrout (2018), *Scalar Reduction of a Neural Field
Model with Spike Frequency Adaptation*, arXiv:1801.06168 (q-bio.NC, nlin.PS):

1. `solution_firing_rate_erratum_and_sigmoid_repair`
2. `solution_phase_reduction_symmetries_and_cosine_exactness`
3. `solution_ring_traveling_wave_pitchfork_and_global_lyapunov`
4. `solution_ring_hopf_normal_form_and_errata`
5. `solution_torus_fourier_truncation_and_errata`
6. `solution_torus_axial_existence_and_global_routh_hurwitz_stability`
7. `solution_torus_diagonal_evans_instability_and_hopf_threshold`
-/

namespace BioProblems.NeuralFieldAdaptationPhaseReduction

noncomputable section

/-! ### Reusable algebraic, spectral, and calculus helper lemmas -/

/-- Quadratic Hurwitz criterion over `ℂ`: if `b > 0` and `c > 0`, every complex root of
    `z^2 + b z + c = 0` has strictly negative real part. -/
private lemma quad_hurwitz {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {z : ℂ}
    (hz : z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) : z.re < 0 := by
  have hre : z.re ^ 2 - z.im ^ 2 + b * z.re + c = 0 := by
    have := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, sq] at this
    linarith
  have him : (2 * z.re + b) * z.im = 0 := by
    have := congrArg Complex.im hz
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, sq] at this
    linarith
  rcases mul_eq_zero.mp him with h1 | h2
  · linarith
  · rw [h2] at hre
    by_contra hge
    push Not at hge
    nlinarith [sq_nonneg z.re]

/-- Instability of a real quadratic `z^2 + b z + c = 0` when `b < 0`:
    always admits a complex root with strictly positive real part. -/
private lemma quad_unstable_root {b c : ℝ} (hb : b < 0) :
    ∃ z : ℂ, z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 ∧ 0 < z.re := by
  by_cases hdisc : 0 ≤ b ^ 2 - 4 * c
  · refine ⟨((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2 : ℝ), ?_, ?_⟩
    · have hsq : Real.sqrt (b ^ 2 - 4 * c) * Real.sqrt (b ^ 2 - 4 * c) = b ^ 2 - 4 * c :=
        Real.mul_self_sqrt hdisc
      have hreal : ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2) ^ 2 +
          b * ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2) + c = 0 := by
        nlinarith [hsq]
      exact_mod_cast hreal
    · simp only [Complex.ofReal_re]
      have hsq : 0 ≤ Real.sqrt (b ^ 2 - 4 * c) := Real.sqrt_nonneg _
      linarith
  · push Not at hdisc
    refine ⟨((-b / 2 : ℝ) : ℂ) + ((Real.sqrt (4 * c - b ^ 2) / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · set s : ℝ := Real.sqrt (4 * c - b ^ 2)
      have hs2 : s ^ 2 = 4 * c - b ^ 2 := Real.sq_sqrt (by linarith)
      have hs2c : (s : ℂ) ^ 2 = 4 * (c : ℂ) - (b : ℂ) ^ 2 := by
        have : ((s : ℂ) ^ 2) = ((4 * c - b ^ 2 : ℝ) : ℂ) := by exact_mod_cast hs2
        rw [this]; push_cast; ring
      change (((-b / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I) ^ 2 +
          (b : ℂ) * (((-b / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I) + (c : ℂ) = 0
      push_cast
      linear_combination ((s : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4 : ℂ) * hs2c
    · simp
      linarith

/-- Monic cubic Routh–Hurwitz criterion over `ℂ`: if `c2, c1, c0 > 0` and `c1 * c2 > c0`,
    then every complex root of `z^3 + c2 z^2 + c1 z + c0 = 0` satisfies `z.re < 0`. -/
private lemma cubic_routh_hurwitz {c2 c1 c0 : ℝ}
    (hc2 : 0 < c2) (hc1 : 0 < c1) (hc0 : 0 < c0) (hrh : c0 < c1 * c2)
    {z : ℂ} (hz : z ^ 3 + (c2 : ℂ) * z ^ 2 + (c1 : ℂ) * z + (c0 : ℂ) = 0) :
    z.re < 0 := by
  have hre :
      z.re ^ 3 - 3 * z.re * z.im ^ 2 + c2 * (z.re ^ 2 - z.im ^ 2) + c1 * z.re + c0 = 0 := by
    have := congrArg Complex.re hz
    simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at this
    linarith
  have him :
      z.im * (3 * z.re ^ 2 - z.im ^ 2 + 2 * c2 * z.re + c1) = 0 := by
    have := congrArg Complex.im hz
    simp only [pow_succ, pow_zero, one_mul, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at this
    linarith
  by_contra hge
  push Not at hge
  rcases mul_eq_zero.mp him with hy | hy2
  · rw [hy] at hre
    have h1 : 0 ≤ z.re ^ 3 := pow_nonneg hge 3
    have h2 : 0 ≤ c2 * z.re ^ 2 := mul_nonneg hc2.le (sq_nonneg z.re)
    have h3 : 0 ≤ c1 * z.re := mul_nonneg hc1.le hge
    nlinarith
  · have hy_sq : z.im ^ 2 = 3 * z.re ^ 2 + 2 * c2 * z.re + c1 := by linarith
    have helim :
        8 * z.re ^ 3 + 8 * c2 * z.re ^ 2 + 2 * (c2 ^ 2 + c1) * z.re + (c1 * c2 - c0) = 0 := by
      nlinarith [hy_sq, hre]
    have h1 : 0 ≤ 8 * z.re ^ 3 := by positivity
    have h2 : 0 ≤ 8 * c2 * z.re ^ 2 := by positivity
    have h3 : 0 ≤ 2 * (c2 ^ 2 + c1) * z.re := by positivity
    linarith

/-- Any real cubic `a3 x^3 + a2 x^2 + a1 x + a0` with `a3 > 0` and `a0 < 0` has a strictly
    positive real root (Intermediate Value Theorem). -/
private lemma cubic_pos_real_root {a3 a2 a1 a0 : ℝ} (ha3 : 0 < a3) (ha0 : a0 < 0) :
    ∃ x : ℝ, 0 < x ∧ a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 = 0 := by
  let P : ℝ → ℝ := fun x => a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0
  let R : ℝ := max 1 ((|a2| + |a1| + |a0| + 1) / a3)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_ge : (|a2| + |a1| + |a0| + 1) / a3 ≤ R := le_max_right _ _
  have hR_mul : |a2| + |a1| + |a0| + 1 ≤ a3 * R := by
    have := (div_le_iff₀ ha3).mp hR_ge
    linarith
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith
  have hPR : 0 < P R := by
    dsimp only [P]
    have ha2_lb : -(|a2| * R ^ 2) ≤ a2 * R ^ 2 := by
      have := neg_abs_le a2
      nlinarith [sq_nonneg R]
    have ha1_lb : -(|a1| * R ^ 2) ≤ a1 * R := by
      have h1 : -|a1| ≤ a1 := neg_abs_le a1
      have h2 : -(|a1| * R) ≤ a1 * R := by nlinarith
      have h3 : |a1| * R ≤ |a1| * R ^ 2 := by nlinarith [abs_nonneg a1]
      linarith
    have ha0_lb : -(|a0| * R ^ 2) ≤ a0 := by
      have h1 : -|a0| ≤ a0 := neg_abs_le a0
      have h2 : |a0| ≤ |a0| * R ^ 2 := by nlinarith [abs_nonneg a0]
      linarith
    have hlead : (|a2| + |a1| + |a0| + 1) * R ^ 2 ≤ a3 * R ^ 3 := by
      have := mul_le_mul_of_nonneg_right hR_mul (sq_nonneg R)
      nlinarith
    nlinarith [sq_nonneg R]
  have hP0 : P 0 < 0 := by
    dsimp only [P]
    linarith
  have hcont : ContinuousOn P (Set.Icc 0 R) := by
    dsimp only [P]
    fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (P 0) (P R) := ⟨hP0.le, hPR.le⟩
  obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc hR_pos.le hcont h0_mem
  have hx_pos : 0 < x := by
    rcases lt_or_eq_of_le hxIcc.1 with hlt | rfl
    · exact hlt
    · exfalso; linarith
  exact ⟨x, hx_pos, hx0⟩

/-- Odd functions integrate to zero over any symmetric interval `[-a, a]`. -/
private lemma integral_symm_odd {f : ℝ → ℝ} {a : ℝ} (hodd : ∀ x, f (-x) = -f x) :
    ∫ x in (-a)..a, f x = 0 := by
  have h1 : ∫ x in (-a)..a, f (-x) = ∫ x in (-a)..a, f x := by
    simp [intervalIntegral.integral_comp_neg]
  have h2 : ∫ x in (-a)..a, f (-x) = -(∫ x in (-a)..a, f x) := by
    simp_rw [hodd]
    exact intervalIntegral.integral_neg
  linarith

/-- Standard elementary integral `∫_{-π}^{π} sin^2 x dx = π`. -/
private lemma integral_sin_sq_neg_pi_pi :
    ∫ x in (-Real.pi)..Real.pi, (Real.sin x) ^ 2 = Real.pi := by
  have hrew : ∀ x : ℝ, (Real.sin x) ^ 2 = (1 - Real.cos (2 * x)) / 2 := by
    intro x
    have h := Real.cos_two_mul x
    have hs := Real.sin_sq_add_cos_sq x
    linarith
  simp_rw [hrew]
  have hprim : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t => t / 2 - Real.sin (2 * t) / 4) ((1 - Real.cos (2 * x)) / 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t => t / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const 2
    have h2 : HasDerivAt (fun t => Real.sin (2 * t) / 4) (Real.cos (2 * x) * 2 / 4) x := by
      have ha : HasDerivAt (fun t => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      exact (ha.sin).div_const 4
    have h3 : HasDerivAt (fun t => t / 2 - Real.sin (2 * t) / 4)
        (1 / 2 - Real.cos (2 * x) * 2 / 4) x := h1.fun_sub h2
    convert h3 using 1
    ring
  have hint : IntervalIntegrable (fun x => (1 - Real.cos (2 * x)) / 2) MeasureTheory.volume
      (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
  have hs1 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
  have hs2 : Real.sin (2 * (-Real.pi)) = 0 := by
    rw [mul_neg, Real.sin_neg, Real.sin_two_pi, neg_zero]
  rw [hs1, hs2]
  ring

/-- Standard elementary integral `∫_{-π}^{π} cos^2 x dx = π`. -/
private lemma integral_cos_sq_neg_pi_pi :
    ∫ x in (-Real.pi)..Real.pi, (Real.cos x) ^ 2 = Real.pi := by
  have hsum : ∫ x in (-Real.pi)..Real.pi, ((Real.sin x) ^ 2 + (Real.cos x) ^ 2) =
      (∫ x in (-Real.pi)..Real.pi, (Real.sin x) ^ 2) +
      (∫ x in (-Real.pi)..Real.pi, (Real.cos x) ^ 2) :=
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h1 : ∫ x in (-Real.pi)..Real.pi, ((Real.sin x) ^ 2 + (Real.cos x) ^ 2) = 2 * Real.pi := by
    simp_rw [Real.sin_sq_add_cos_sq]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  rw [integral_sin_sq_neg_pi_pi] at hsum
  linarith

/-- Standard elementary integral `∫_{-π}^{π} cos x dx = 0`. -/
private lemma integral_cos_neg_pi_pi :
    ∫ x in (-Real.pi)..Real.pi, Real.cos x = 0 := by
  rw [integral_cos, Real.sin_pi, Real.sin_neg, Real.sin_pi]
  ring

/-! ### Theorem 1: Firing-rate sigmoid erratum (Erratum 1), repair & Mexican-hat tail audit -/

/-- **Theorem 1 (Firing-Rate Sigmoid Erratum & Repair, Sec. 1)**:
    Refutes the published firing-rate formula `f_pub(x) = 1 / exp(-r(x - u_th))` (missing `1 +`),
    proving it reduces to the unbounded convex exponential `exp(r(x - u_th))` exceeding `10^4` at
    `x = 1` for the paper's `r = 15, u_th = 1/4`; proves full boundedness, strict monotonicity,
    derivative identity, and unique inflection point at `x = u_th` for the repaired logistic
    sigmoid `f_rep`; and audits the 2D Mexican-hat Gaussian tail bound omitting `sigma_e, sigma_i`. -/
theorem solution_firing_rate_erratum_and_sigmoid_repair :
    (∀ (p : SigmoidParams) (x : ℝ), fPub p x = Real.exp (p.r * (x - p.uth))) ∧
    (∀ (p : SigmoidParams), fPub p p.uth = 1 ∧ fPub p p.uth ≠ 1 / 2) ∧
    (∀ (p : SigmoidParams) (M : ℝ), ∃ x : ℝ, M < fPub p x) ∧
    (10000 < fPub witnessSigmoid 1) ∧
    (∀ (p : SigmoidParams) (x : ℝ),
      HasDerivAt (fPub p) (p.r * fPub p x) x ∧
      HasDerivAt (fun t => p.r * fPub p t) (p.r ^ 2 * fPub p x) x ∧
      0 < p.r ^ 2 * fPub p x) ∧
    (∀ (p : SigmoidParams) (x : ℝ), 0 < fRep p x ∧ fRep p x < 1) ∧
    (∀ (p : SigmoidParams), fRep p p.uth = 1 / 2 ∧ fRepDeriv p p.uth = p.r / 4) ∧
    (∀ (p : SigmoidParams) (x : ℝ),
      HasDerivAt (fRep p) (fRepDeriv p x) x ∧ 0 < fRepDeriv p x) ∧
    (∀ (p : SigmoidParams) (x : ℝ),
      HasDerivAt (fRepDeriv p) (fRepDeriv2 p x) x ∧
      (0 < fRepDeriv2 p x ↔ x < p.uth) ∧
      (fRepDeriv2 p x = 0 ↔ x = p.uth) ∧
      (fRepDeriv2 p x < 0 ↔ p.uth < x)) ∧
    (∀ {sigma r : ℝ}, 1 < sigma → r ≠ 0 →
      gaussianTailRep sigma r / gaussianTailPub r = Real.exp ((1 - 1 / sigma ^ 2) * r ^ 2) ∧
      gaussianTailPub r < gaussianTailRep sigma r) ∧
    (gaussianTailRep witnessTorusKernel.sigmaI (10 * Real.pi) /
      gaussianTailPub (10 * Real.pi) = Real.exp (800 / 9 * Real.pi ^ 2)) := by
  have hfPub_eq : ∀ (p : SigmoidParams) (x : ℝ), fPub p x = Real.exp (p.r * (x - p.uth)) := by
    intro p x
    unfold fPub
    rw [one_div, ← Real.exp_neg]
    congr 1; ring
  have hfRep_bounds : ∀ (p : SigmoidParams) (x : ℝ), 0 < fRep p x ∧ fRep p x < 1 := by
    intro p x
    unfold fRep
    have hexp : 0 < Real.exp (-p.r * (x - p.uth)) := Real.exp_pos _
    constructor
    · positivity
    · rw [div_lt_one (by linarith)]
      linarith
  have hfRep_deriv : ∀ (p : SigmoidParams) (x : ℝ), HasDerivAt (fRep p) (fRepDeriv p x) x := by
    intro p x
    have hlin : HasDerivAt (fun t => -p.r * (t - p.uth)) (-p.r) x := by
      have h1 : HasDerivAt (fun t => t - p.uth) 1 x := (hasDerivAt_id x).sub_const p.uth
      simpa using h1.const_mul (-p.r)
    have hexp : HasDerivAt (fun t => Real.exp (-p.r * (t - p.uth)))
        (Real.exp (-p.r * (x - p.uth)) * (-p.r)) x := hlin.exp
    have hden : HasDerivAt (fun t => 1 + Real.exp (-p.r * (t - p.uth)))
        (Real.exp (-p.r * (x - p.uth)) * (-p.r)) x := by
      simpa using hexp.const_add (1 : ℝ)
    have hne : 1 + Real.exp (-p.r * (x - p.uth)) ≠ 0 := by
      have := Real.exp_pos (-p.r * (x - p.uth))
      linarith
    have hinv : HasDerivAt (fun t => (1 + Real.exp (-p.r * (t - p.uth)))⁻¹)
        (-(Real.exp (-p.r * (x - p.uth)) * (-p.r)) / (1 + Real.exp (-p.r * (x - p.uth))) ^ 2) x :=
      hden.inv hne
    have hfun : fRep p = fun t => (1 + Real.exp (-p.r * (t - p.uth)))⁻¹ := by
      funext t; unfold fRep; rw [one_div]
    rw [hfun]
    convert hinv using 1
    unfold fRepDeriv fRep
    field_simp [hne]
    ring
  refine ⟨hfPub_eq, ?_, ?_, ?_, ?_, hfRep_bounds, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [hfPub_eq]
    constructor <;> norm_num
  · intro p M
    refine ⟨p.uth + (max M 0 + 1) / p.r, ?_⟩
    rw [hfPub_eq]
    have hne : p.r ≠ 0 := p.hr.ne'
    have harg : p.r * (p.uth + (max M 0 + 1) / p.r - p.uth) = max M 0 + 1 := by
      field_simp [hne]; ring
    rw [harg]
    have hle := Real.add_one_le_exp (max M 0 + 1)
    have hM : M ≤ max M 0 := le_max_left _ _
    linarith
  · rw [hfPub_eq]
    unfold witnessSigmoid
    have harg : (15 : ℝ) * (1 - 1 / 4) = (30 : ℕ) * (3 / 8 : ℝ) := by norm_num
    rw [harg, Real.exp_nat_mul]
    have hstep : (11 / 8 : ℝ) ≤ Real.exp (3 / 8 : ℝ) := by
      have := Real.add_one_le_exp (3 / 8 : ℝ)
      linarith
    have hpow : (11 / 8 : ℝ) ^ 30 ≤ Real.exp (3 / 8 : ℝ) ^ 30 :=
      pow_le_pow_left₀ (by norm_num) hstep 30
    have hnum : (10000 : ℝ) < (11 / 8 : ℝ) ^ 30 := by norm_num
    linarith
  · intro p x
    have hd1 : HasDerivAt (fPub p) (p.r * fPub p x) x := by
      have hfun : fPub p = fun t => Real.exp (p.r * (t - p.uth)) := funext (hfPub_eq p)
      rw [hfun]
      have hlin : HasDerivAt (fun t => p.r * (t - p.uth)) p.r x := by
        simpa using ((hasDerivAt_id x).sub_const p.uth).const_mul p.r
      simpa [mul_comm] using hlin.exp
    have hd2 : HasDerivAt (fun t => p.r * fPub p t) (p.r ^ 2 * fPub p x) x := by
      have h' : HasDerivAt (fun t => p.r * fPub p t) (p.r * (p.r * fPub p x)) x :=
        hd1.const_mul p.r
      convert h' using 1
      ring
    refine ⟨hd1, hd2, ?_⟩
    rw [hfPub_eq]
    have hr := p.hr
    positivity
  · intro p
    have h1 : fRep p p.uth = 1 / 2 := by
      unfold fRep; norm_num
    refine ⟨h1, ?_⟩
    unfold fRepDeriv
    rw [h1]; ring
  · intro p x
    refine ⟨hfRep_deriv p x, ?_⟩
    obtain ⟨hpos, hlt1⟩ := hfRep_bounds p x
    unfold fRepDeriv
    have hr := p.hr
    have h1m : 0 < 1 - fRep p x := by linarith
    positivity
  · intro p x
    have hd2 : HasDerivAt (fRepDeriv p) (fRepDeriv2 p x) x := by
      have hd := hfRep_deriv p x
      have h1m : HasDerivAt (fun t => 1 - fRep p t) (0 - fRepDeriv p x) x :=
        (hasDerivAt_const x (1 : ℝ)).fun_sub hd
      have hprod : HasDerivAt (fun t => (p.r * fRep p t) * (1 - fRep p t))
          ((p.r * fRepDeriv p x) * (1 - fRep p x) +
            (p.r * fRep p x) * (0 - fRepDeriv p x)) x :=
        (hd.const_mul p.r).fun_mul h1m
      have hfun : fRepDeriv p = fun t => (p.r * fRep p t) * (1 - fRep p t) := by
        funext t; unfold fRepDeriv; rfl
      rw [hfun]
      convert hprod using 1
      unfold fRepDeriv2 fRepDeriv
      ring
    obtain ⟨hpos, hlt1⟩ := hfRep_bounds p x
    have hr := p.hr
    have hfac_pos : 0 < p.r ^ 2 * fRep p x * (1 - fRep p x) := by
      have h1m : 0 < 1 - fRep p x := by linarith
      positivity
    have hden_pos : 0 < 1 + Real.exp (-p.r * (x - p.uth)) := by
      have := Real.exp_pos (-p.r * (x - p.uth)); linarith
    have h1m2 : 1 - 2 * fRep p x =
        (Real.exp (-p.r * (x - p.uth)) - 1) / (1 + Real.exp (-p.r * (x - p.uth))) := by
      unfold fRep
      field_simp [hden_pos.ne']
      ring
    refine ⟨hd2, ?_, ?_, ?_⟩
    · unfold fRepDeriv2
      rw [mul_pos_iff_of_pos_left hfac_pos, h1m2, div_pos_iff_of_pos_right hden_pos,
        sub_pos, Real.one_lt_exp_iff]
      constructor <;> intro h <;> nlinarith
    · unfold fRepDeriv2
      rw [mul_eq_zero, or_iff_right hfac_pos.ne', h1m2, div_eq_zero_iff,
        or_iff_left hden_pos.ne', sub_eq_zero, Real.exp_eq_one_iff]
      constructor <;> intro h <;> nlinarith
    · unfold fRepDeriv2
      rw [mul_neg_iff, or_iff_left (by intro hc; linarith), and_iff_right hfac_pos,
        h1m2, div_neg_iff, or_iff_right (by intro hc; linarith), and_iff_left hden_pos,
        sub_neg, Real.exp_lt_one_iff]
      constructor <;> intro h <;> nlinarith
  · intro sigma r hsig hr
    have hsig_ne : sigma ≠ 0 := by linarith
    have hrat : gaussianTailRep sigma r / gaussianTailPub r =
        Real.exp ((1 - 1 / sigma ^ 2) * r ^ 2) := by
      unfold gaussianTailRep gaussianTailPub
      rw [← Real.exp_sub]
      congr 1
      field_simp [hsig_ne]
      ring
    refine ⟨hrat, ?_⟩
    have hexp_pos : 0 < gaussianTailPub r := Real.exp_pos _
    have h1_lt : 1 < gaussianTailRep sigma r / gaussianTailPub r := by
      rw [hrat, Real.one_lt_exp_iff]
      have hsq : 1 < sigma ^ 2 := by nlinarith
      have hcoeff : 0 < 1 - 1 / sigma ^ 2 := by
        rw [sub_pos, div_lt_one (by positivity)]
        exact hsq
      have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
      positivity
    exact (one_lt_div hexp_pos).mp h1_lt
  · unfold gaussianTailRep gaussianTailPub witnessTorusKernel
    rw [← Real.exp_sub]
    congr 1
    ring

/-! ### Theorem 2: Fredholm phase-reduction symmetries, cosine exactness & higher-mode decay -/

/-- **Theorem 2 (Phase-Reduction Symmetries, Cosine Exactness & Higher-Mode Stability, Sec. 2 & 3.1–3.2)**:
    Proves:
    (A) For the cosine ring kernel `u_0(x) = C + D cos(x)` (`D != 0`) and any continuous even
        positive `2pi`-periodic weight `w(y) = f'(u_0(y))`, `mu > 0`, `H(theta) = mu sin(theta)`
        (exact normalization cancellation `H(theta) / mu = sin(theta)`), `H(0) = 0`, `H'(0) = mu`,
        and `J(theta) = -H(theta)` when `I = u_0`;
    (B) Exact 2D torus odd/even parity, diagonal reflection `H_1(th1, th2) = H_2(th2, th1)`,
        and joint `(x1, x2) -> (-x1, -x2)` oddness of `H_1 + J_1` (repairing Sec. 2's proof step
        claiming `u_0(x + theta) + u_0(x - theta)` is separately even in each coordinate, which
        is explicitly refuted for `u_0(x1, x2) = cos(x1) cos(x2)` at `(pi/4, pi/4, pi/4, pi/4)`);
    (C) Every higher ring Fourier mode `n >= 2` is strictly exponentially damped (`Re(z) < 0`
        for all `eps, beta > 0, g >= 0`). -/
theorem solution_phase_reduction_symmetries_and_cosine_exactness :
    (∀ (w : ℝ → ℝ) (C D : ℝ),
      Continuous w → (∀ y, w (-y) = w y) → (∀ y, 0 < w y) →
      Function.Periodic w (2 * Real.pi) → D ≠ 0 →
      0 < ringMu w D ∧
      (∀ theta, ringH w C D theta = ringMu w D * Real.sin theta) ∧
      (∀ theta, ringH w C D theta / ringMu w D = Real.sin theta) ∧
      ringH w C D 0 = 0 ∧
      (∀ theta, ringH w C D (-theta) = -ringH w C D theta) ∧
      HasDerivAt (ringH w C D) (ringMu w D) 0 ∧
      (∀ theta, ringJ w C D theta = -ringH w C D theta) ∧
      HasDerivAt (ringJ w C D) (-ringMu w D) 0) ∧
    (∀ (u0 w d1u0 d2u0 : ℝ → ℝ → ℝ),
      (∀ x1 x2, u0 (-x1) x2 = u0 x1 x2) →
      (∀ x1 x2, u0 x1 (-x2) = u0 x1 x2) →
      (∀ x1 x2, u0 x1 x2 = u0 x2 x1) →
      (∀ x1 x2, w (-x1) x2 = w x1 x2) →
      (∀ x1 x2, w x1 (-x2) = w x1 x2) →
      (∀ x1 x2, w x1 x2 = w x2 x1) →
      (∀ x1 x2, d1u0 (-x1) x2 = -d1u0 x1 x2) →
      (∀ x1 x2, d1u0 x1 (-x2) = d1u0 x1 x2) →
      (∀ x1 x2, d1u0 x1 x2 = d2u0 x2 x1) →
      (∀ th1 th2 x1 x2,
        torusH1Integrand u0 w d1u0 (-th1) th2 (-x1) x2 +
          torusH1Integrand u0 w d1u0 th1 th2 (-x1) x2 =
        -(torusH1Integrand u0 w d1u0 (-th1) th2 x1 x2 +
          torusH1Integrand u0 w d1u0 th1 th2 x1 x2)) ∧
      (∀ th1 th2 x1 x2,
        torusH1Integrand u0 w d1u0 th1 (-th2) x1 (-x2) -
          torusH1Integrand u0 w d1u0 th1 th2 x1 (-x2) =
        -(torusH1Integrand u0 w d1u0 th1 (-th2) x1 x2 -
          torusH1Integrand u0 w d1u0 th1 th2 x1 x2)) ∧
      (∀ th1 th2 x1 x2,
        torusH1Integrand u0 w d1u0 th1 th2 x1 x2 =
        torusH2Integrand u0 w d2u0 th2 th1 x2 x1) ∧
      (∀ th1 th2 x1 x2,
        torusH1Integrand u0 w d1u0 th1 th2 (-x1) (-x2) +
          torusH1Integrand u0 w d1u0 (-th1) (-th2) (-x1) (-x2) =
        -(torusH1Integrand u0 w d1u0 th1 th2 x1 x2 +
          torusH1Integrand u0 w d1u0 (-th1) (-th2) x1 x2))) ∧
    ((Real.cos (-(Real.pi / 4) + Real.pi / 4) * Real.cos (Real.pi / 4 + Real.pi / 4) +
      Real.cos (-(Real.pi / 4) - Real.pi / 4) * Real.cos (Real.pi / 4 - Real.pi / 4)) ≠
     (Real.cos (Real.pi / 4 + Real.pi / 4) * Real.cos (Real.pi / 4 + Real.pi / 4) +
      Real.cos (Real.pi / 4 - Real.pi / 4) * Real.cos (Real.pi / 4 - Real.pi / 4))) ∧
    (∀ {eps g beta : ℝ} (z : ℂ),
      0 < eps → 0 ≤ g → 0 < beta →
      Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (highModeJac eps g beta).map (algebraMap ℝ ℂ)) = highModeCharPoly eps g beta z ∧
      (highModeCharPoly eps g beta z = 0 → z.re < 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w C D hw_cont hw_even hw_pos hw_per hD
    have hmu_pos : 0 < ringMu w D := by
      unfold ringMu ringBumpDeriv
      have hcont : Continuous (fun y => w y * (-D * Real.sin y) ^ 2) := by fun_prop
      have hnonneg : ∀ y ∈ Set.Ioc (-Real.pi) Real.pi, 0 ≤ w y * (-D * Real.sin y) ^ 2 := by
        intro y _
        exact mul_nonneg (hw_pos y).le (sq_nonneg _)
      have hmem : Real.pi / 2 ∈ Set.Icc (-Real.pi) Real.pi := by
        constructor <;> linarith [Real.pi_pos]
      have hpos_pt : 0 < w (Real.pi / 2) * (-D * Real.sin (Real.pi / 2)) ^ 2 := by
        rw [Real.sin_pi_div_two]
        have hw1 := hw_pos (Real.pi / 2)
        have hD2 : 0 < (-D * 1) ^ 2 := by
          rw [mul_one, neg_sq]
          exact sq_pos_of_ne_zero hD
        exact mul_pos hw1 hD2
      exact intervalIntegral.integral_pos (by linarith [Real.pi_pos]) hcont.continuousOn
        hnonneg ⟨Real.pi / 2, hmem, hpos_pt⟩
    have hH_eq : ∀ theta, ringH w C D theta = ringMu w D * Real.sin theta := by
      intro theta
      unfold ringH ringMu ringBump ringBumpDeriv
      have hdecomp : ∀ y : ℝ,
          w y * (-D * Real.sin y) * (C + D * Real.cos (y + theta)) =
          ((-C * D * (w y * Real.sin y)) +
            (-D ^ 2 * Real.cos theta * (w y * Real.sin y * Real.cos y))) +
          Real.sin theta * (w y * (-D * Real.sin y) ^ 2) := by
        intro y
        rw [Real.cos_add]
        ring
      simp_rw [hdecomp]
      have hint1 : IntervalIntegrable
          (fun y => -C * D * (w y * Real.sin y) +
            -D ^ 2 * Real.cos theta * (w y * Real.sin y * Real.cos y))
          MeasureTheory.volume (-Real.pi) Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hint2 : IntervalIntegrable
          (fun y => Real.sin theta * (w y * (-D * Real.sin y) ^ 2))
          MeasureTheory.volume (-Real.pi) Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral.integral_add hint1 hint2]
      have hodd_zero :
          ∫ y in (-Real.pi)..Real.pi,
            (-C * D * (w y * Real.sin y) +
              -D ^ 2 * Real.cos theta * (w y * Real.sin y * Real.cos y)) = 0 := by
        apply integral_symm_odd
        intro y
        rw [hw_even y, Real.sin_neg, Real.cos_neg]
        ring
      rw [hodd_zero, zero_add, intervalIntegral.integral_const_mul, mul_comm]
    have hJ_eq : ∀ theta, ringJ w C D theta = -ringH w C D theta := by
      intro theta
      unfold ringJ
      have hper_int : Function.Periodic
          (fun y => w y * ringBumpDeriv D y * ringBump C D (y - theta)) (2 * Real.pi) := by
        intro y
        dsimp only
        unfold ringBumpDeriv ringBump
        have h1 : w (y + 2 * Real.pi) = w y := hw_per y
        have h2 : Real.sin (y + 2 * Real.pi) = Real.sin y := Real.sin_add_two_pi y
        have h3 : Real.cos (y + 2 * Real.pi - theta) = Real.cos (y - theta) := by
          have : y + 2 * Real.pi - theta = (y - theta) + 2 * Real.pi := by ring
          rw [this, Real.cos_add_two_pi]
        rw [h1, h2, h3]
      have hshift :
          ∫ y in (-Real.pi)..Real.pi,
            w (y + theta) * ringBumpDeriv D (y + theta) * ringBump C D y =
          ∫ u in (-Real.pi + theta)..(Real.pi + theta),
            w u * ringBumpDeriv D u * ringBump C D (u - theta) := by
        have := intervalIntegral.integral_comp_add_right
          (fun u => w u * ringBumpDeriv D u * ringBump C D (u - theta)) theta
          (a := -Real.pi) (b := Real.pi)
        simpa [add_sub_cancel_right] using this
      rw [hshift]
      have hper_eq :
          ∫ u in (-Real.pi + theta)..(Real.pi + theta),
            w u * ringBumpDeriv D u * ringBump C D (u - theta) =
          ∫ u in (-Real.pi)..Real.pi,
            w u * ringBumpDeriv D u * ringBump C D (u - theta) := by
        have hlen : Real.pi + theta = (-Real.pi + theta) + 2 * Real.pi := by ring
        have hlen0 : Real.pi = -Real.pi + 2 * Real.pi := by ring
        rw [hlen, hper_int.intervalIntegral_add_eq (-Real.pi + theta) (-Real.pi), ← hlen0]
      rw [hper_eq]
      have hsub : (∫ u in (-Real.pi)..Real.pi,
          w u * ringBumpDeriv D u * ringBump C D (u - theta)) = ringH w C D (-theta) := by
        unfold ringH
        apply intervalIntegral.integral_congr
        intro u _
        dsimp only
        rw [sub_eq_add_neg]
      rw [hsub, hH_eq (-theta), hH_eq theta, Real.sin_neg, mul_neg]
    refine ⟨hmu_pos, hH_eq, ?_, ?_, ?_, ?_, hJ_eq, ?_⟩
    · intro theta
      rw [hH_eq theta, mul_div_cancel_left₀ _ hmu_pos.ne']
    · rw [hH_eq 0, Real.sin_zero, mul_zero]
    · intro theta
      rw [hH_eq (-theta), hH_eq theta, Real.sin_neg, mul_neg]
    · have hfun : ringH w C D = fun t => ringMu w D * Real.sin t := funext hH_eq
      rw [hfun]
      simpa [Real.cos_zero] using (Real.hasDerivAt_sin 0).const_mul (ringMu w D)
    · have hfun : ringJ w C D = fun t => -(ringMu w D) * Real.sin t := by
        funext t; rw [hJ_eq t, hH_eq t]; ring
      rw [hfun]
      simpa [Real.cos_zero] using (Real.hasDerivAt_sin 0).const_mul (-ringMu w D)
  · intro u0 w d1u0 d2u0 hu1 hu2 husym hw1 hw2 hwsym hd1 hd2 hdsym
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro th1 th2 x1 x2
      unfold torusH1Integrand
      rw [hw1 x1 x2, hd1 x1 x2]
      have ha : u0 (-x1 + -th1) (x2 + th2) = u0 (x1 + th1) (x2 + th2) := by
        have : -x1 + -th1 = -(x1 + th1) := by ring
        rw [this, hu1]
      have hb : u0 (-x1 + th1) (x2 + th2) = u0 (x1 + -th1) (x2 + th2) := by
        have : -x1 + th1 = -(x1 + -th1) := by ring
        rw [this, hu1]
      rw [ha, hb]; ring
    · intro th1 th2 x1 x2
      unfold torusH1Integrand
      rw [hw2 x1 x2, hd2 x1 x2]
      have ha : u0 (x1 + th1) (-x2 + -th2) = u0 (x1 + th1) (x2 + th2) := by
        have : -x2 + -th2 = -(x2 + th2) := by ring
        rw [this, hu2]
      have hb : u0 (x1 + th1) (-x2 + th2) = u0 (x1 + th1) (x2 + -th2) := by
        have : -x2 + th2 = -(x2 + -th2) := by ring
        rw [this, hu2]
      rw [ha, hb]; ring
    · intro th1 th2 x1 x2
      unfold torusH1Integrand torusH2Integrand
      rw [hwsym x1 x2, hdsym x1 x2, husym (x1 + th1) (x2 + th2)]
    · intro th1 th2 x1 x2
      unfold torusH1Integrand
      rw [hw1 x1 (-x2), hw2 x1 x2, hd1 x1 (-x2), hd2 x1 x2]
      have ha : u0 (-x1 + th1) (-x2 + th2) = u0 (x1 + -th1) (x2 + -th2) := by
        have h1 : -x1 + th1 = -(x1 + -th1) := by ring
        have h2 : -x2 + th2 = -(x2 + -th2) := by ring
        rw [h1, h2, hu1, hu2]
      have hb : u0 (-x1 + -th1) (-x2 + -th2) = u0 (x1 + th1) (x2 + th2) := by
        have h1 : -x1 + -th1 = -(x1 + th1) := by ring
        have h2 : -x2 + -th2 = -(x2 + th2) := by ring
        rw [h1, h2, hu1, hu2]
      rw [ha, hb]; ring
  · have h1 : -(Real.pi / 4) + Real.pi / 4 = 0 := by ring
    have h2 : Real.pi / 4 + Real.pi / 4 = Real.pi / 2 := by ring
    have h3 : -(Real.pi / 4) - Real.pi / 4 = -(Real.pi / 2) := by ring
    have h4 : Real.pi / 4 - Real.pi / 4 = 0 := by ring
    rw [h1, h2, h3, h4, Real.cos_neg, Real.cos_pi_div_two, Real.cos_zero]
    norm_num
  · intro eps g beta z heps hg hbeta
    have hdet :
        Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (highModeJac eps g beta).map (algebraMap ℝ ℂ)) = highModeCharPoly eps g beta z := by
      unfold highModeJac highModeCharPoly
      simp [Matrix.det_fin_two]
      ring
    refine ⟨hdet, ?_⟩
    intro hz
    have hb : 0 < 1 + eps * beta := by positivity
    have hc : 0 < eps * beta * (1 + eps * g) := by positivity
    exact quad_hurwitz hb hc hz

/-! ### Theorem 3: Ring 3-ODE linearization, co-moving global Lyapunov & 2-mode fold -/

/-- **Theorem 3 (Ring Traveling-Wave Pitchfork, Global Co-Moving Lyapunov & 2-Mode Fold, Sec. 3.2)**:
    Proves:
    (A) Exact `3 x 3` Jacobian factorization `det(z I - J_(0,0,1)) = (z + 1)(z^2 + (1 + q - g) z + q)`
        of the ring 3-ODE phase model, establishing `g_c = 1` pitchfork at `q = 0` and exact Hopf
        threshold `g_0 = 1 + q` with pure imaginary pair `+- i sqrt(q)` for `q > 0`;
    (B) Exact co-moving 2D reduction `(X, Y) = (S cos theta - C sin theta, S sin theta + C cos theta)`
        at `q = 0`, exact traveling-wave equilibrium `(X*, 1/g)` with `nu^2 = g - 1` (Eq. eq:bump_speed),
        invariant circle `X^2 + Y^2 = 1/g`, and unconditional local stability `Re(z) < 0` for `g > 1`;
    (C) Exact **global Lyapunov functions** `V_0(X, Y)` for `0 < g < 1` and `V_g(X, Y)` for `g > 1`,
        with nonpositive Lie derivatives `-(1 - g) X^2 - (Y - 1)^2` and `-(Y - 1/g)^2` respectively;
    (D) Exact 2-mode ring `H(theta) = sin(theta) - (1/4) sin(2 theta)` (Fig. 4B) subcritical pitchfork
        at `g_c = 2` and exact saddle-node fold at `nu_LP^2 = (3 sqrt(2) - 2)/14`,
        `g_LP = (54 + 24 sqrt(2))/49 < 2`, with negative slope (`Gamma' < 0`, unstable branch) on `(0, nu_LP)`. -/
theorem solution_ring_traveling_wave_pitchfork_and_global_lyapunov :
    (∀ (q g : ℝ) (z : ℂ),
      Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        (ring3ODEJacAtZero q g).map (algebraMap ℝ ℂ)) = (z + 1) * ringCharPoly q g z) ∧
    (∀ (g : ℝ) (z : ℂ),
      ringCharPoly 0 g z = 0 ↔ z = 0 ∨ z = ((g - 1 : ℝ) : ℂ)) ∧
    (∀ {q g : ℝ}, 0 < q →
      (g < 1 + q → ∀ z : ℂ, (z + 1) * ringCharPoly q g z = 0 → z.re < 0) ∧
      ringCharPoly q (1 + q) ((Real.sqrt q : ℂ) * Complex.I) = 0 ∧
      ringCharPoly q (1 + q) (-((Real.sqrt q : ℂ) * Complex.I)) = 0 ∧
      (1 + q < g → ∃ z : ℂ, ringCharPoly q g z = 0 ∧ 0 < z.re)) ∧
    (∀ (g th S C : ℝ),
      ringODETheta 0 g th S C = -g * comovingX th S C ∧
      comovingX th S C ^ 2 + comovingY th S C ^ 2 = S ^ 2 + C ^ 2 ∧
      (-S * Real.sin th - C * Real.cos th) * ringODETheta 0 g th S C +
        Real.cos th * ringODES th S - Real.sin th * ringODEC th C =
        comovingFX g (comovingX th S C) (comovingY th S C) ∧
      (S * Real.cos th - C * Real.sin th) * ringODETheta 0 g th S C +
        Real.sin th * ringODES th S + Real.cos th * ringODEC th C =
        comovingFY g (comovingX th S C) (comovingY th S C)) ∧
    (∀ {g Xstar : ℝ}, 1 < g → Xstar ^ 2 = (g - 1) / g ^ 2 →
      comovingFX g Xstar (1 / g) = 0 ∧
      comovingFY g Xstar (1 / g) = 0 ∧
      (-g * Xstar) ^ 2 = g - 1 ∧
      Xstar ^ 2 + (1 / g) ^ 2 = 1 / g ∧
      ∀ z : ℂ,
        Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (comovingWaveJac g Xstar).map (algebraMap ℝ ℂ)) =
          z ^ 2 + z + ((2 * (g - 1) : ℝ) : ℂ) ∧
        (z ^ 2 + z + ((2 * (g - 1) : ℝ) : ℂ) = 0 → z.re < 0)) ∧
    (∀ {g : ℝ} (X Y : ℝ), 0 < g → g < 1 →
      0 ≤ lyapSubcrit X Y ∧
      (lyapSubcrit X Y = 0 ↔ X = 0 ∧ Y = 1) ∧
      lyapSubcritDot g X Y = -(1 - g) * X ^ 2 - (Y - 1) ^ 2 ∧
      lyapSubcritDot g X Y ≤ 0 ∧
      (lyapSubcritDot g X Y = 0 ↔ X = 0 ∧ Y = 1)) ∧
    (∀ {g X Y : ℝ}, 1 < g → X ≠ 0 →
      0 ≤ lyapSupercrit g X Y ∧
      (lyapSupercrit g X Y = 0 ↔ X ^ 2 = (g - 1) / g ^ 2 ∧ Y = 1 / g) ∧
      lyapSupercritDot g X Y = -(Y - 1 / g) ^ 2 ∧
      lyapSupercritDot g X Y ≤ 0 ∧
      (comovingFY g X (1 / g) = 0 ↔ X ^ 2 = (g - 1) / g ^ 2)) ∧
    (ringGamma2Mode (-1 / 4) 0 = 2 ∧
      (∀ nu : ℝ, HasDerivAt (ringGamma2Mode (-1 / 4)) (ringGamma2ModeDeriv (-1 / 4) nu) nu) ∧
      (∀ nu : ℝ, 0 < nu → nu ^ 2 < (3 * Real.sqrt 2 - 2) / 14 →
        ringGamma2ModeDeriv (-1 / 4) nu < 0) ∧
      (∀ nu : ℝ, nu ^ 2 = (3 * Real.sqrt 2 - 2) / 14 →
        ringGamma2ModeDeriv (-1 / 4) nu = 0 ∧
        ringGamma2Mode (-1 / 4) nu = (54 + 24 * Real.sqrt 2) / 49 ∧
        ringGamma2Mode (-1 / 4) nu < 2) ∧
      (∀ nu : ℝ, 0 < nu → (3 * Real.sqrt 2 - 2) / 14 < nu ^ 2 →
        0 < ringGamma2ModeDeriv (-1 / 4) nu)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q g z
    unfold ring3ODEJacAtZero ringCharPoly
    simp [Matrix.det_fin_three]
    ring
  · intro g z
    unfold ringCharPoly
    have hfac : z ^ 2 + ((1 + 0 - g : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ) =
        z * (z - ((g - 1 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hfac, mul_eq_zero, sub_eq_zero]
  · intro q g hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hlt z hz
      rcases mul_eq_zero.mp hz with h1 | h2
      · have hzeq : z = -1 := by linear_combination h1
        rw [hzeq]; norm_num
      · exact quad_hurwitz (by linarith) hq h2
    · unfold ringCharPoly
      have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
      apply Complex.ext
      · simp [sq]; nlinarith [hsq]
      · simp [sq]
    · unfold ringCharPoly
      have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
      apply Complex.ext
      · simp [sq]; nlinarith [hsq]
      · simp [sq]
    · intro hgt
      exact quad_unstable_root (b := 1 + q - g) (c := q) (by linarith)
  · intro g th S C
    have hsc := Real.sin_sq_add_cos_sq th
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold ringODETheta comovingX; ring
    · unfold comovingX comovingY; nlinarith
    · unfold ringODETheta ringODES ringODEC comovingX comovingY comovingFX; nlinarith
    · unfold ringODETheta ringODES ringODEC comovingX comovingY comovingFY; nlinarith
  · intro g Xstar hg hXsq
    have hg_ne : g ≠ 0 := by linarith
    have h1 : comovingFX g Xstar (1 / g) = 0 := by
      unfold comovingFX
      field_simp [hg_ne]
      ring
    have h2 : comovingFY g Xstar (1 / g) = 0 := by
      unfold comovingFY
      rw [hXsq]
      field_simp [hg_ne]
      ring
    have h3 : (-g * Xstar) ^ 2 = g - 1 := by
      calc
        (-g * Xstar) ^ 2 = g ^ 2 * Xstar ^ 2 := by ring
        _ = g ^ 2 * ((g - 1) / g ^ 2) := by rw [hXsq]
        _ = g - 1 := by field_simp [hg_ne]
    have h4 : Xstar ^ 2 + (1 / g) ^ 2 = 1 / g := by
      rw [hXsq]
      field_simp [hg_ne]
      ring
    refine ⟨h1, h2, h3, h4, ?_⟩
    intro z
    have hdet :
        Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (comovingWaveJac g Xstar).map (algebraMap ℝ ℂ)) =
          z ^ 2 + z + ((2 * (g - 1) : ℝ) : ℂ) := by
      unfold comovingWaveJac
      simp [Matrix.det_fin_two]
      have hgx : (g : ℂ) * (Xstar : ℂ) * (2 * (g : ℂ) * (Xstar : ℂ)) =
          2 * ((g : ℂ) - 1) := by
        have hreal : g * Xstar * (2 * g * Xstar) = 2 * (g - 1) := by
          have : g * Xstar * (2 * g * Xstar) = 2 * ((-g * Xstar) ^ 2) := by ring
          rw [this, h3]
        exact_mod_cast hreal
      linear_combination hgx
    refine ⟨hdet, ?_⟩
    intro hz
    have hz' : z ^ 2 + ((1 : ℝ) : ℂ) * z + ((2 * (g - 1) : ℝ) : ℂ) = 0 := by
      simpa using hz
    exact quad_hurwitz zero_lt_one (by linarith) hz'
  · intro g X Y hg hg1
    have hdot : lyapSubcritDot g X Y = -(1 - g) * X ^ 2 - (Y - 1) ^ 2 := by
      unfold lyapSubcritDot comovingFX comovingFY; ring
    refine ⟨?_, ?_, hdot, ?_, ?_⟩
    · unfold lyapSubcrit; positivity
    · unfold lyapSubcrit
      constructor
      · intro h
        have hsq : X ^ 2 + (Y - 1) ^ 2 = 0 := by linarith
        have hX0 : X ^ 2 = 0 := by nlinarith [sq_nonneg X, sq_nonneg (Y - 1)]
        have hY0 : (Y - 1) ^ 2 = 0 := by nlinarith [sq_nonneg X, sq_nonneg (Y - 1)]
        exact ⟨sq_eq_zero_iff.mp hX0, sub_eq_zero.mp (sq_eq_zero_iff.mp hY0)⟩
      · rintro ⟨rfl, rfl⟩; norm_num
    · rw [hdot]
      nlinarith [sq_nonneg X, sq_nonneg (Y - 1)]
    · rw [hdot]
      constructor
      · intro h
        have h1m : 0 < 1 - g := by linarith
        have hX0 : X ^ 2 = 0 := by nlinarith [sq_nonneg X, sq_nonneg (Y - 1)]
        have hY0 : (Y - 1) ^ 2 = 0 := by nlinarith [sq_nonneg X, sq_nonneg (Y - 1)]
        exact ⟨sq_eq_zero_iff.mp hX0, sub_eq_zero.mp (sq_eq_zero_iff.mp hY0)⟩
      · rintro ⟨rfl, rfl⟩; ring
  · intro g X Y hg hX
    set a : ℝ := (g - 1) / g ^ 2
    have hg_pos : 0 < g := by linarith
    have ha_pos : 0 < a := by positivity
    have hX2_pos : 0 < X ^ 2 := sq_pos_of_ne_zero hX
    set r : ℝ := X ^ 2 / a
    have hr_pos : 0 < r := div_pos hX2_pos ha_pos
    have hlog_le : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
    have hkl_nonneg : 0 ≤ X ^ 2 - a - a * Real.log r := by
      have hr_eq : X ^ 2 = a * r := by
        dsimp only [r]; field_simp [ha_pos.ne']
      rw [hr_eq]
      nlinarith
    have hdot : lyapSupercritDot g X Y = -(Y - 1 / g) ^ 2 := by
      unfold lyapSupercritDot comovingFX comovingFY
      field_simp [hX, hg_pos.ne']
      ring
    refine ⟨?_, ?_, hdot, ?_, ?_⟩
    · change 0 ≤ ((Y - 1 / g) ^ 2 + (X ^ 2 - a - a * Real.log r)) / 2
      have hsq : 0 ≤ (Y - 1 / g) ^ 2 := sq_nonneg _
      linarith
    · change ((Y - 1 / g) ^ 2 + (X ^ 2 - a - a * Real.log r)) / 2 = 0 ↔ X ^ 2 = a ∧ Y = 1 / g
      constructor
      · intro h0
        have hsq0 : (Y - 1 / g) ^ 2 = 0 := by nlinarith [sq_nonneg (Y - 1 / g), hkl_nonneg]
        have hYeq : Y = 1 / g := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        have hkl0 : X ^ 2 - a - a * Real.log r = 0 := by nlinarith [sq_nonneg (Y - 1 / g), hkl_nonneg]
        have hr_eq : X ^ 2 = a * r := by dsimp only [r]; field_simp [ha_pos.ne']
        have hlog_eq : Real.log r = r - 1 := by
          rw [hr_eq] at hkl0
          nlinarith
        have hr1 : r = 1 := by
          by_contra hne
          have hlt := Real.log_lt_sub_one_of_pos hr_pos hne
          linarith
        have hX2eq : X ^ 2 = a := by rw [hr_eq, hr1, mul_one]
        exact ⟨hX2eq, hYeq⟩
      · rintro ⟨hX2eq, hYeq⟩
        have hr1 : r = 1 := by dsimp only [r]; rw [hX2eq, div_self ha_pos.ne']
        rw [hYeq, hX2eq, hr1, Real.log_one]
        ring
    · rw [hdot]; nlinarith [sq_nonneg (Y - 1 / g)]
    · unfold comovingFY
      constructor
      · intro h
        have h1 : g * (1 - 1 / g - g * X ^ 2) = 0 := by rw [h, mul_zero]
        have h2 : g - 1 - g ^ 2 * X ^ 2 = 0 := by
          have : g * (1 - 1 / g - g * X ^ 2) = g - 1 - g ^ 2 * X ^ 2 := by
            field_simp [hg_pos.ne']
          linarith
        have h3 : g ^ 2 * X ^ 2 = g - 1 := by linarith
        exact (eq_div_iff (pow_ne_zero 2 hg_pos.ne')).mpr (by linarith)
      · intro h
        rw [h]
        dsimp only [a]
        field_simp [hg_pos.ne']
        ring
  · have hden_pos : ∀ nu : ℝ, 0 < 1 + 2 * (-1 / 4 : ℝ) + (4 + 2 * (-1 / 4 : ℝ)) * nu ^ 2 := by
      intro nu
      nlinarith [sq_nonneg nu]
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpoly_fac : ∀ nu : ℝ,
        (16 + 8 * (-1 / 4 : ℝ)) * nu ^ 4 + (8 + 16 * (-1 / 4 : ℝ)) * nu ^ 2 +
          (1 + 8 * (-1 / 4 : ℝ)) =
        14 * (nu ^ 2 - (3 * Real.sqrt 2 - 2) / 14) * (nu ^ 2 + (3 * Real.sqrt 2 + 2) / 14) := by
      intro nu
      nlinarith [hsqrt2_sq]
    have hpos_fac : ∀ nu : ℝ, 0 < nu ^ 2 + (3 * Real.sqrt 2 + 2) / 14 := by
      intro nu
      have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith [sq_nonneg nu]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold ringGamma2Mode; norm_num
    · intro nu
      have hnum : HasDerivAt (fun t : ℝ => (1 + t ^ 2) * (1 + 4 * t ^ 2))
          ((2 * nu) * (1 + 4 * nu ^ 2) + (1 + nu ^ 2) * (8 * nu)) nu := by
        have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * nu) nu := by
          simpa using (hasDerivAt_pow 2 nu).const_add (1 : ℝ)
        have h2p : HasDerivAt (fun t : ℝ => 1 + 4 * t ^ 2) (4 * ((2 : ℕ) * nu ^ (2 - 1))) nu :=
          ((hasDerivAt_pow 2 nu).const_mul (4 : ℝ)).const_add (1 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => 1 + 4 * t ^ 2) (8 * nu) nu := by
          convert h2p using 1; ring
        exact h1.fun_mul h2
      have hdenp : HasDerivAt
          (fun t : ℝ => 1 + 2 * (-1 / 4 : ℝ) + (4 + 2 * (-1 / 4 : ℝ)) * t ^ 2)
          ((4 + 2 * (-1 / 4 : ℝ)) * ((2 : ℕ) * nu ^ (2 - 1))) nu :=
        ((hasDerivAt_pow 2 nu).const_mul (4 + 2 * (-1 / 4 : ℝ))).const_add
          (1 + 2 * (-1 / 4 : ℝ))
      have hden : HasDerivAt
          (fun t : ℝ => 1 + 2 * (-1 / 4 : ℝ) + (4 + 2 * (-1 / 4 : ℝ)) * t ^ 2)
          (7 * nu) nu := by
        convert hdenp using 1; ring
      have hq := hnum.fun_div hden (hden_pos nu).ne'
      have hfun : ringGamma2Mode (-1 / 4) =
          fun t : ℝ => ((1 + t ^ 2) * (1 + 4 * t ^ 2)) /
            (1 + 2 * (-1 / 4 : ℝ) + (4 + 2 * (-1 / 4 : ℝ)) * t ^ 2) := rfl
      rw [hfun]
      exact hq.congr_deriv (by
        unfold ringGamma2ModeDeriv
        field_simp [(hden_pos nu).ne']
        ring)
    · intro nu hnu hlt
      unfold ringGamma2ModeDeriv
      rw [hpoly_fac nu]
      have hdp := hden_pos nu
      have hpf := hpos_fac nu
      have hnum_neg : 2 * nu * (14 * (nu ^ 2 - (3 * Real.sqrt 2 - 2) / 14) *
          (nu ^ 2 + (3 * Real.sqrt 2 + 2) / 14)) < 0 := by
        have hsub : nu ^ 2 - (3 * Real.sqrt 2 - 2) / 14 < 0 := by linarith
        nlinarith [mul_pos hnu hpf]
      exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hdp)
    · intro nu hnu2
      have hderiv0 : ringGamma2ModeDeriv (-1 / 4) nu = 0 := by
        unfold ringGamma2ModeDeriv
        rw [hpoly_fac nu, hnu2]
        ring
      have hval : ringGamma2Mode (-1 / 4) nu = (54 + 24 * Real.sqrt 2) / 49 := by
        unfold ringGamma2Mode
        rw [hnu2]
        have hd_eq :
            1 + 2 * (-1 / 4 : ℝ) + (4 + 2 * (-1 / 4 : ℝ)) * ((3 * Real.sqrt 2 - 2) / 14) =
              3 * Real.sqrt 2 / 4 := by ring
        rw [hd_eq]
        have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hsq2_ne]
        nlinarith [hsqrt2_sq]
      have hlt2 : ringGamma2Mode (-1 / 4) nu < 2 := by
        rw [hval]
        have hsq2_lt : Real.sqrt 2 < 3 / 2 := by
          rw [Real.sqrt_lt' (by norm_num)]
          norm_num
        linarith
      exact ⟨hderiv0, hval, hlt2⟩
    · intro nu hnu hgt
      unfold ringGamma2ModeDeriv
      rw [hpoly_fac nu]
      have hdp := hden_pos nu
      have hpf := hpos_fac nu
      have hsub : 0 < nu ^ 2 - (3 * Real.sqrt 2 - 2) / 14 := by linarith
      exact div_pos (by positivity) (sq_pos_of_pos hdp)

/-! ### Theorem 4: Ring Hopf bifurcation normal form & published Errata 2–3 -/

/-- **Theorem 4 (Ring Hopf Normal Form, Criticality & Published Errata 2–3, Sec. 3.3.1 & Appendix A)**:
    Derives the exact multiple-timescale Hopf normal form coefficients `alpha`, `gamma_0_hat`,
    `I_cubic(q)`, `gamma_3_hat`, and `gamma_3 = gamma_3_hat / alpha` over `ℂ` for all `q > 0`:
    - **Erratum 2 (Sec. 3.3.1 & Appendix A)**: published `gamma_3_hat` inflates `Im(gamma_3_hat)`
      by an exact factor of `3` (`18 h_3 sqrt(q)` vs. `6 h_3 sqrt(q)` inside the bracket), shifting
      `Re(gamma_3_hat_pub / alpha)` by `18 h_3 q / (4 q + 1)` and distorting the `q = 1, h_3 = j_3 = -1/6`
      real part from `-13/20` to `-5/4` (amplitude ratio `sqrt(13)/5`);
    - **Erratum 3 (Sec. 3.3.1)**: published general `gamma_3` flips the sign of `Im(gamma_3)`,
      contradicting both `gamma_3_hat / alpha` and the paper's own next line (`j_3 = h_3`);
    - **Exact Hopf Criticality & Bautin Classification**: proves exact Bautin boundary
      `6 h_3 (2 q + 1) = j_3 (4 q + 1)`, unconditional supercriticality for `j_3 = h_3 < 0`,
      and nonlinear frequency-shift sign reversal at `q = 1/2`. -/
theorem solution_ring_hopf_normal_form_and_errata :
    (∀ {q : ℝ} (g2 j3 h3 : ℝ), 0 < q →
      hopfAlphaFromIntegral q = hopfAlpha q ∧
      hopfAlpha q ≠ 0 ∧
      hopfGamma0Hat q g2 / hopfAlpha q = ((g2 / 2 : ℝ) : ℂ) ∧
      hopfCubicLaplace q =
        (((-12 * q ^ 2) / ((q + 1) * (4 * q + 1)) : ℝ) : ℂ) +
        (((-6 * q * Real.sqrt q) / ((q + 1) * (4 * q + 1)) : ℝ) : ℂ) * Complex.I ∧
      hopfGamma3HatExact q j3 h3 = hopfGamma3HatClosed q j3 h3 ∧
      hopfGamma3HatExact q j3 h3 / hopfAlpha q = hopfGamma3Exact q j3 h3 ∧
      hopfGamma3HatPub q j3 h3 - hopfGamma3HatExact q j3 h3 =
        (((36 * h3 * q * Real.sqrt q) / (4 * q + 1) : ℝ) : ℂ) * Complex.I ∧
      (h3 ≠ 0 → hopfGamma3HatPub q j3 h3 ≠ hopfGamma3HatExact q j3 h3) ∧
      (hopfGamma3HatPub q j3 h3 / hopfAlpha q).re - (hopfGamma3Exact q j3 h3).re =
        18 * h3 * q / (4 * q + 1) ∧
      (hopfGamma3Pub q j3 h3).re = (hopfGamma3Exact q j3 h3).re ∧
      (hopfGamma3Pub q j3 h3).im = -(hopfGamma3Exact q j3 h3).im ∧
      (6 * q * h3 ≠ (4 * q + 1) * j3 → hopfGamma3Pub q j3 h3 ≠ hopfGamma3Exact q j3 h3) ∧
      hopfGamma3Exact q h3 h3 = hopfGamma3EqualLine732 q h3 ∧
      (h3 ≠ 0 → q ≠ 1 / 2 → hopfGamma3Pub q h3 h3 ≠ hopfGamma3EqualLine732 q h3) ∧
      ((hopfGamma3Exact q j3 h3).re < 0 ↔ 6 * h3 * (2 * q + 1) < j3 * (4 * q + 1)) ∧
      (h3 < 0 → (hopfGamma3Exact q h3 h3).re < 0 ∧
        (0 < (hopfGamma3Exact q h3 h3).im ↔ 1 / 2 < q))) ∧
    ((hopfGamma3Exact 1 (-1 / 6) (-1 / 6)).re = -13 / 20 ∧
      (hopfGamma3HatPub 1 (-1 / 6) (-1 / 6) / hopfAlpha 1).re = -5 / 4) := by
  have hmain : ∀ {q : ℝ} (g2 j3 h3 : ℝ), 0 < q →
      hopfAlphaFromIntegral q = hopfAlpha q ∧
      hopfAlpha q ≠ 0 ∧
      hopfGamma0Hat q g2 / hopfAlpha q = ((g2 / 2 : ℝ) : ℂ) ∧
      hopfCubicLaplace q =
        (((-12 * q ^ 2) / ((q + 1) * (4 * q + 1)) : ℝ) : ℂ) +
        (((-6 * q * Real.sqrt q) / ((q + 1) * (4 * q + 1)) : ℝ) : ℂ) * Complex.I ∧
      hopfGamma3HatExact q j3 h3 = hopfGamma3HatClosed q j3 h3 ∧
      hopfGamma3HatExact q j3 h3 / hopfAlpha q = hopfGamma3Exact q j3 h3 ∧
      hopfGamma3HatPub q j3 h3 - hopfGamma3HatExact q j3 h3 =
        (((36 * h3 * q * Real.sqrt q) / (4 * q + 1) : ℝ) : ℂ) * Complex.I ∧
      (h3 ≠ 0 → hopfGamma3HatPub q j3 h3 ≠ hopfGamma3HatExact q j3 h3) ∧
      (hopfGamma3HatPub q j3 h3 / hopfAlpha q).re - (hopfGamma3Exact q j3 h3).re =
        18 * h3 * q / (4 * q + 1) ∧
      (hopfGamma3Pub q j3 h3).re = (hopfGamma3Exact q j3 h3).re ∧
      (hopfGamma3Pub q j3 h3).im = -(hopfGamma3Exact q j3 h3).im ∧
      (6 * q * h3 ≠ (4 * q + 1) * j3 → hopfGamma3Pub q j3 h3 ≠ hopfGamma3Exact q j3 h3) ∧
      hopfGamma3Exact q h3 h3 = hopfGamma3EqualLine732 q h3 ∧
      (h3 ≠ 0 → q ≠ 1 / 2 → hopfGamma3Pub q h3 h3 ≠ hopfGamma3EqualLine732 q h3) ∧
      ((hopfGamma3Exact q j3 h3).re < 0 ↔ 6 * h3 * (2 * q + 1) < j3 * (4 * q + 1)) ∧
      (h3 < 0 → (hopfGamma3Exact q h3 h3).re < 0 ∧
        (0 < (hopfGamma3Exact q h3 h3).im ↔ 1 / 2 < q)) := by
    intro q g2 j3 h3 hq
    set w : ℝ := Real.sqrt q
    have hw_pos : 0 < w := Real.sqrt_pos.mpr hq
    have hw2 : w ^ 2 = q := Real.sq_sqrt hq.le
    have hw2c : (w : ℂ) ^ 2 = (q : ℂ) := by exact_mod_cast hw2
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hq1 : (0 : ℝ) < 1 + q := by linarith
    have h4q1 : (0 : ℝ) < 4 * q + 1 := by linarith
    have h8q2 : (0 : ℝ) < 8 * q + 2 := by linarith
    have hq1c : (1 : ℂ) + (q : ℂ) ≠ 0 := by exact_mod_cast hq1.ne'
    have h4q1c : (4 : ℂ) * (q : ℂ) + 1 ≠ 0 := by exact_mod_cast h4q1.ne'
    have h8q2c : (8 : ℂ) * (q : ℂ) + 2 ≠ 0 := by exact_mod_cast h8q2.ne'
    have hqp1c : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < q + 1).ne'
    have hc1p : (1 : ℂ) + (w : ℂ) * Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have hc1m : (1 : ℂ) - (w : ℂ) * Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have hc12 : (1 : ℂ) + 2 * (w : ℂ) * Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have halpha_re_im :
        (hopfAlpha q).re = 2 * q / (1 + q) ∧ (hopfAlpha q).im = 2 * w / (1 + q) := by
      have hrewrite : hopfAlpha q =
          ((2 * q / (1 + q) : ℝ) : ℂ) + ((2 * w / (1 + q) : ℝ) : ℂ) * Complex.I := by
        unfold hopfAlpha
        push_cast
        ring
      rw [hrewrite]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      constructor <;> ring
    have halpha_ne : hopfAlpha q ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      rw [halpha_re_im.1, Complex.zero_re] at hre
      have : 0 < 2 * q / (1 + q) := by positivity
      linarith
    have halpha_eq : hopfAlphaFromIntegral q = hopfAlpha q := by
      unfold hopfAlphaFromIntegral hopfAlpha
      change 1 - ((1 + q : ℝ) : ℂ) / (1 + (w : ℂ) * Complex.I) ^ 2 =
        ((2 / (1 + q) : ℝ) : ℂ) * ((q : ℂ) + (w : ℂ) * Complex.I)
      have hpow_ne : (1 + (w : ℂ) * Complex.I) ^ 2 ≠ 0 := pow_ne_zero 2 hc1p
      push_cast
      have hden_ne : (1 + (w : ℂ) * Complex.I) ^ 2 * (1 + (q : ℂ)) ≠ 0 :=
        mul_ne_zero hpow_ne hq1c
      apply mul_right_cancel₀ hden_ne
      have h1 :
          (1 - (1 + (q : ℂ)) / (1 + (w : ℂ) * Complex.I) ^ 2) *
            ((1 + (w : ℂ) * Complex.I) ^ 2 * (1 + (q : ℂ))) =
          ((1 + (w : ℂ) * Complex.I) ^ 2 - (1 + (q : ℂ))) * (1 + (q : ℂ)) := by
        rw [sub_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hpow_ne]; ring
      have h2 :
          (2 / (1 + (q : ℂ))) * ((q : ℂ) + (w : ℂ) * Complex.I) *
            ((1 + (w : ℂ) * Complex.I) ^ 2 * (1 + (q : ℂ))) =
          2 * ((q : ℂ) + (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I) ^ 2 := by
        calc
          _ = (2 / (1 + (q : ℂ)) * (1 + (q : ℂ))) *
                (((q : ℂ) + (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I) ^ 2) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hq1c]; ring
      rw [h1, h2]
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
      have hw3 : (w : ℂ) ^ 3 = (q : ℂ) * (w : ℂ) := by rw [pow_succ, hw2c]
      ring_nf
      simp only [hI3, hI2, hw3, hw2c]
      ring
    have hgamma0_div : hopfGamma0Hat q g2 / hopfAlpha q = ((g2 / 2 : ℝ) : ℂ) := by
      rw [div_eq_iff halpha_ne]
      unfold hopfGamma0Hat hopfAlpha
      change (g2 : ℂ) * ((w : ℂ) * Complex.I / (1 + (w : ℂ) * Complex.I)) =
        ((g2 / 2 : ℝ) : ℂ) * (((2 / (1 + q) : ℝ) : ℂ) * ((q : ℂ) + (w : ℂ) * Complex.I))
      push_cast
      have hden_ne : (1 + (w : ℂ) * Complex.I) * (1 + (q : ℂ)) ≠ 0 :=
        mul_ne_zero hc1p hq1c
      apply mul_right_cancel₀ hden_ne
      have h1 :
          (g2 : ℂ) * ((w : ℂ) * Complex.I / (1 + (w : ℂ) * Complex.I)) *
            ((1 + (w : ℂ) * Complex.I) * (1 + (q : ℂ))) =
          (g2 : ℂ) * (w : ℂ) * Complex.I * (1 + (q : ℂ)) := by
        calc
          _ = ((g2 : ℂ) * (1 + (q : ℂ))) *
                ((w : ℂ) * Complex.I / (1 + (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I)) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hc1p]; ring
      have h2 :
          (g2 : ℂ) / 2 * (2 / (1 + (q : ℂ)) * ((q : ℂ) + (w : ℂ) * Complex.I)) *
            ((1 + (w : ℂ) * Complex.I) * (1 + (q : ℂ))) =
          (g2 : ℂ) * ((q : ℂ) + (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I) := by
        calc
          _ = (g2 : ℂ) * ((2 / (1 + (q : ℂ)) * (1 + (q : ℂ))) / 2) *
                (((q : ℂ) + (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I)) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hq1c]; ring
      rw [h1, h2]
      ring_nf
      simp only [hI2, hw2c]
      ring
    have hI_cubic :
        hopfCubicLaplace q =
          (((-12 * q ^ 2) / ((q + 1) * (4 * q + 1)) : ℝ) : ℂ) +
          (((-6 * q * w) / ((q + 1) * (4 * q + 1)) : ℝ) : ℂ) * Complex.I := by
      unfold hopfCubicLaplace
      change 1 / (1 - (w : ℂ) * Complex.I) - 3 + 3 / (1 + (w : ℂ) * Complex.I) -
          1 / (1 + 2 * (w : ℂ) * Complex.I) = _
      push_cast
      have hprod_ne :
          ((1 - (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I) *
            (1 + 2 * (w : ℂ) * Complex.I)) * ((q : ℂ) + 1) * (4 * (q : ℂ) + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc1m hc1p) hc12) hqp1c) h4q1c
      apply mul_right_cancel₀ hprod_ne
      have hD : (1 - (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I) *
          (1 + 2 * (w : ℂ) * Complex.I) =
          (1 + (q : ℂ)) * (1 + 2 * (w : ℂ) * Complex.I) := by
        have : (1 - (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I) = 1 + (q : ℂ) := by
          ring_nf; simp only [hI2, hw2c]; ring
        rw [this]
      have h1 :
          (1 / (1 - (w : ℂ) * Complex.I) - 3 + 3 / (1 + (w : ℂ) * Complex.I) -
            1 / (1 + 2 * (w : ℂ) * Complex.I)) *
            (((1 - (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I) *
              (1 + 2 * (w : ℂ) * Complex.I)) * ((q : ℂ) + 1) * (4 * (q : ℂ) + 1)) =
          ((1 + (w : ℂ) * Complex.I) * (1 + 2 * (w : ℂ) * Complex.I) -
            3 * ((1 - (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I) *
              (1 + 2 * (w : ℂ) * Complex.I)) +
            3 * ((1 - (w : ℂ) * Complex.I) * (1 + 2 * (w : ℂ) * Complex.I)) -
            (1 - (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I)) *
            (((q : ℂ) + 1) * (4 * (q : ℂ) + 1)) := by
        have ht1 : (1 / (1 - (w : ℂ) * Complex.I)) * (1 - (w : ℂ) * Complex.I) = 1 :=
          div_mul_cancel₀ _ hc1m
        have ht2 : (3 / (1 + (w : ℂ) * Complex.I)) * (1 + (w : ℂ) * Complex.I) = 3 :=
          div_mul_cancel₀ _ hc1p
        have ht3 : (1 / (1 + 2 * (w : ℂ) * Complex.I)) * (1 + 2 * (w : ℂ) * Complex.I) = 1 :=
          div_mul_cancel₀ _ hc12
        linear_combination
          ((1 + (w : ℂ) * Complex.I) * (1 + 2 * (w : ℂ) * Complex.I) *
            ((q : ℂ) + 1) * (4 * (q : ℂ) + 1)) * ht1 +
          ((1 - (w : ℂ) * Complex.I) * (1 + 2 * (w : ℂ) * Complex.I) *
            ((q : ℂ) + 1) * (4 * (q : ℂ) + 1)) * ht2 -
          ((1 - (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I) *
            ((q : ℂ) + 1) * (4 * (q : ℂ) + 1)) * ht3
      have h2 :
          (-12 * (q : ℂ) ^ 2 / (((q : ℂ) + 1) * (4 * (q : ℂ) + 1)) +
            -6 * (q : ℂ) * (w : ℂ) / (((q : ℂ) + 1) * (4 * (q : ℂ) + 1)) * Complex.I) *
            (((1 - (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I) *
              (1 + 2 * (w : ℂ) * Complex.I)) * ((q : ℂ) + 1) * (4 * (q : ℂ) + 1)) =
          (-12 * (q : ℂ) ^ 2 - 6 * (q : ℂ) * (w : ℂ) * Complex.I) *
            ((1 - (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I) *
              (1 + 2 * (w : ℂ) * Complex.I)) := by
        have hqp4 : ((q : ℂ) + 1) * (4 * (q : ℂ) + 1) ≠ 0 := mul_ne_zero hqp1c h4q1c
        have ht1 : (-12 * (q : ℂ) ^ 2 / (((q : ℂ) + 1) * (4 * (q : ℂ) + 1))) *
            (((q : ℂ) + 1) * (4 * (q : ℂ) + 1)) = -12 * (q : ℂ) ^ 2 := div_mul_cancel₀ _ hqp4
        have ht2 : (-6 * (q : ℂ) * (w : ℂ) / (((q : ℂ) + 1) * (4 * (q : ℂ) + 1))) *
            (((q : ℂ) + 1) * (4 * (q : ℂ) + 1)) = -6 * (q : ℂ) * (w : ℂ) := div_mul_cancel₀ _ hqp4
        linear_combination
          ((1 - (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I) *
            (1 + 2 * (w : ℂ) * Complex.I)) * ht1 +
          (Complex.I * ((1 - (w : ℂ) * Complex.I) * (1 + (w : ℂ) * Complex.I) *
            (1 + 2 * (w : ℂ) * Complex.I))) * ht2
      rw [h1, h2]
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
      have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; linear_combination -hI2
      have hw3 : (w : ℂ) ^ 3 = (q : ℂ) * (w : ℂ) := by rw [pow_succ, hw2c]
      have hw4 : (w : ℂ) ^ 4 = (q : ℂ) ^ 2 := by rw [pow_succ, hw3]; linear_combination (q : ℂ) * hw2c
      ring_nf
      simp only [hI4, hI3, hI2, hw4, hw3, hw2c]
      ring
    have hgamma3Hat_eq : hopfGamma3HatExact q j3 h3 = hopfGamma3HatClosed q j3 h3 := by
      unfold hopfGamma3HatExact hopfGamma3HatClosed
      rw [hI_cubic]
      change -((3 * q * j3 : ℝ) : ℂ) - ((3 * (1 + q) * h3 : ℝ) : ℂ) * _ =
        ((3 * q / (4 * q + 1) : ℝ) : ℂ) *
          (((q * (12 * h3 - 4 * j3) - j3 : ℝ) : ℂ) + ((6 * h3 * w : ℝ) : ℂ) * Complex.I)
      push_cast
      have hden_ne : ((q : ℂ) + 1) * (4 * (q : ℂ) + 1) ≠ 0 := mul_ne_zero hqp1c h4q1c
      apply mul_right_cancel₀ hden_ne
      have ht1 : (-12 * (q : ℂ) ^ 2 / (((q : ℂ) + 1) * (4 * (q : ℂ) + 1))) *
          (((q : ℂ) + 1) * (4 * (q : ℂ) + 1)) = -12 * (q : ℂ) ^ 2 := div_mul_cancel₀ _ hden_ne
      have ht2 : (-6 * (q : ℂ) * (w : ℂ) / (((q : ℂ) + 1) * (4 * (q : ℂ) + 1))) *
          (((q : ℂ) + 1) * (4 * (q : ℂ) + 1)) = -6 * (q : ℂ) * (w : ℂ) := div_mul_cancel₀ _ hden_ne
      have ht3 : (3 * (q : ℂ) / (4 * (q : ℂ) + 1)) * (4 * (q : ℂ) + 1) = 3 * (q : ℂ) :=
        div_mul_cancel₀ _ h4q1c
      linear_combination
        -(3 * (1 + (q : ℂ)) * (h3 : ℂ)) * ht1 -
        (3 * (1 + (q : ℂ)) * (h3 : ℂ) * Complex.I) * ht2 -
        (((q : ℂ) + 1) * ((q : ℂ) * (12 * (h3 : ℂ) - 4 * (j3 : ℂ)) - (j3 : ℂ) +
          6 * (h3 : ℂ) * (w : ℂ) * Complex.I)) * ht3
    have hgamma3_eq : hopfGamma3HatExact q j3 h3 / hopfAlpha q = hopfGamma3Exact q j3 h3 := by
      rw [div_eq_iff halpha_ne, hgamma3Hat_eq]
      unfold hopfGamma3HatClosed hopfGamma3Exact hopfAlpha
      change (((3 * q / (4 * q + 1) : ℝ) : ℂ) *
          (((q * (12 * h3 - 4 * j3) - j3 : ℝ) : ℂ) + ((6 * h3 * w : ℝ) : ℂ) * Complex.I)) =
        (((3 / (8 * q + 2) : ℝ) : ℂ) *
          (((q * (12 * q * h3 - 4 * q * j3 - j3 + 6 * h3) : ℝ) : ℂ) -
            ((w * (6 * q * h3 - 4 * q * j3 - j3) : ℝ) : ℂ) * Complex.I)) *
        (((2 / (1 + q) : ℝ) : ℂ) * ((q : ℂ) + (w : ℂ) * Complex.I))
      push_cast
      have hden_ne : (4 * (q : ℂ) + 1) * (8 * (q : ℂ) + 2) * (1 + (q : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero h4q1c h8q2c) hq1c
      apply mul_right_cancel₀ hden_ne
      have h1 :
          3 * (q : ℂ) / (4 * (q : ℂ) + 1) *
            ((q : ℂ) * (12 * (h3 : ℂ) - 4 * (j3 : ℂ)) - (j3 : ℂ) +
              6 * (h3 : ℂ) * (w : ℂ) * Complex.I) *
            ((4 * (q : ℂ) + 1) * (8 * (q : ℂ) + 2) * (1 + (q : ℂ))) =
          3 * (q : ℂ) * (8 * (q : ℂ) + 2) * (1 + (q : ℂ)) *
            ((q : ℂ) * (12 * (h3 : ℂ) - 4 * (j3 : ℂ)) - (j3 : ℂ) +
              6 * (h3 : ℂ) * (w : ℂ) * Complex.I) := by
        calc
          _ = (3 * (q : ℂ) / (4 * (q : ℂ) + 1) * (4 * (q : ℂ) + 1)) *
                (8 * (q : ℂ) + 2) * (1 + (q : ℂ)) *
                ((q : ℂ) * (12 * (h3 : ℂ) - 4 * (j3 : ℂ)) - (j3 : ℂ) +
                  6 * (h3 : ℂ) * (w : ℂ) * Complex.I) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ h4q1c]
      have h2 :
          3 / (8 * (q : ℂ) + 2) *
            ((q : ℂ) * (12 * (q : ℂ) * (h3 : ℂ) - 4 * (q : ℂ) * (j3 : ℂ) - (j3 : ℂ) +
                6 * (h3 : ℂ)) -
              (w : ℂ) * (6 * (q : ℂ) * (h3 : ℂ) - 4 * (q : ℂ) * (j3 : ℂ) - (j3 : ℂ)) * Complex.I) *
            (2 / (1 + (q : ℂ)) * ((q : ℂ) + (w : ℂ) * Complex.I)) *
            ((4 * (q : ℂ) + 1) * (8 * (q : ℂ) + 2) * (1 + (q : ℂ))) =
          6 * (4 * (q : ℂ) + 1) *
            ((q : ℂ) * (12 * (q : ℂ) * (h3 : ℂ) - 4 * (q : ℂ) * (j3 : ℂ) - (j3 : ℂ) +
                6 * (h3 : ℂ)) -
              (w : ℂ) * (6 * (q : ℂ) * (h3 : ℂ) - 4 * (q : ℂ) * (j3 : ℂ) - (j3 : ℂ)) * Complex.I) *
            ((q : ℂ) + (w : ℂ) * Complex.I) := by
        calc
          _ = (3 / (8 * (q : ℂ) + 2) * (8 * (q : ℂ) + 2)) *
                (2 / (1 + (q : ℂ)) * (1 + (q : ℂ))) * (4 * (q : ℂ) + 1) *
                ((q : ℂ) * (12 * (q : ℂ) * (h3 : ℂ) - 4 * (q : ℂ) * (j3 : ℂ) - (j3 : ℂ) +
                    6 * (h3 : ℂ)) -
                  (w : ℂ) * (6 * (q : ℂ) * (h3 : ℂ) - 4 * (q : ℂ) * (j3 : ℂ) - (j3 : ℂ)) * Complex.I) *
                ((q : ℂ) + (w : ℂ) * Complex.I) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ h8q2c, div_mul_cancel₀ _ hq1c]; ring
      rw [h1, h2]
      ring_nf
      simp only [hI2, hw2c]
      ring
    have herr2_diff :
        hopfGamma3HatPub q j3 h3 - hopfGamma3HatExact q j3 h3 =
          (((36 * h3 * q * w) / (4 * q + 1) : ℝ) : ℂ) * Complex.I := by
      rw [hgamma3Hat_eq]
      unfold hopfGamma3HatPub hopfGamma3HatClosed
      change (((3 * q / (4 * q + 1) : ℝ) : ℂ) *
          (((q * (12 * h3 - 4 * j3) - j3 : ℝ) : ℂ) + ((18 * h3 * w : ℝ) : ℂ) * Complex.I)) -
        (((3 * q / (4 * q + 1) : ℝ) : ℂ) *
          (((q * (12 * h3 - 4 * j3) - j3 : ℝ) : ℂ) + ((6 * h3 * w : ℝ) : ℂ) * Complex.I)) = _
      push_cast
      field_simp [h4q1c]
      ring
    have herr2_div_re :
        (hopfGamma3HatPub q j3 h3 / hopfAlpha q).re - (hopfGamma3Exact q j3 h3).re =
          18 * h3 * q / (4 * q + 1) := by
      have hdiv_diff :
          hopfGamma3HatPub q j3 h3 / hopfAlpha q - hopfGamma3Exact q j3 h3 =
            ((((36 * h3 * q * w) / (4 * q + 1) : ℝ) : ℂ) * Complex.I) / hopfAlpha q := by
        rw [← hgamma3_eq, ← sub_div, herr2_diff]
      have hquo :
          ((((36 * h3 * q * w) / (4 * q + 1) : ℝ) : ℂ) * Complex.I) / hopfAlpha q =
            (((18 * h3 * q / (4 * q + 1) : ℝ) : ℂ) +
              ((18 * h3 * q * w / (4 * q + 1) : ℝ) : ℂ) * Complex.I) := by
        rw [div_eq_iff halpha_ne]
        unfold hopfAlpha
        change ((((36 * h3 * q * w) / (4 * q + 1) : ℝ) : ℂ) * Complex.I) =
          ((((18 * h3 * q / (4 * q + 1) : ℝ) : ℂ) +
            ((18 * h3 * q * w / (4 * q + 1) : ℝ) : ℂ) * Complex.I)) *
          (((2 / (1 + q) : ℝ) : ℂ) * ((q : ℂ) + (w : ℂ) * Complex.I))
        push_cast
        field_simp [h4q1c, hq1c]
        ring_nf
        simp only [hI2, hw2c]
        ring
      have hre := congrArg Complex.re (hdiv_diff.trans hquo)
      rw [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre
      linarith
    have hgamma3_re :
        (hopfGamma3Exact q j3 h3).re =
          3 / (8 * q + 2) * (q * (12 * q * h3 - 4 * q * j3 - j3 + 6 * h3)) := by
      have hrew : hopfGamma3Exact q j3 h3 =
          ((3 / (8 * q + 2) * (q * (12 * q * h3 - 4 * q * j3 - j3 + 6 * h3)) : ℝ) : ℂ) +
          ((-(3 / (8 * q + 2) * (w * (6 * q * h3 - 4 * q * j3 - j3))) : ℝ) : ℂ) * Complex.I := by
        unfold hopfGamma3Exact
        push_cast; ring
      rw [hrew, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hgamma3_im :
        (hopfGamma3Exact q j3 h3).im =
          -(3 / (8 * q + 2) * (w * (6 * q * h3 - 4 * q * j3 - j3))) := by
      have hrew : hopfGamma3Exact q j3 h3 =
          ((3 / (8 * q + 2) * (q * (12 * q * h3 - 4 * q * j3 - j3 + 6 * h3)) : ℝ) : ℂ) +
          ((-(3 / (8 * q + 2) * (w * (6 * q * h3 - 4 * q * j3 - j3))) : ℝ) : ℂ) * Complex.I := by
        unfold hopfGamma3Exact
        push_cast; ring
      rw [hrew, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hpub_re : (hopfGamma3Pub q j3 h3).re = (hopfGamma3Exact q j3 h3).re := by
      have hrew : hopfGamma3Pub q j3 h3 =
          ((3 / (8 * q + 2) * (q * (12 * q * h3 - 4 * q * j3 - j3 + 6 * h3)) : ℝ) : ℂ) +
          ((3 / (8 * q + 2) * (w * (6 * q * h3 - 4 * q * j3 - j3)) : ℝ) : ℂ) * Complex.I := by
        unfold hopfGamma3Pub
        push_cast; ring
      rw [hrew, hgamma3_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hpub_im : (hopfGamma3Pub q j3 h3).im = -(hopfGamma3Exact q j3 h3).im := by
      have hrew : hopfGamma3Pub q j3 h3 =
          ((3 / (8 * q + 2) * (q * (12 * q * h3 - 4 * q * j3 - j3 + 6 * h3)) : ℝ) : ℂ) +
          ((3 / (8 * q + 2) * (w * (6 * q * h3 - 4 * q * j3 - j3)) : ℝ) : ℂ) * Complex.I := by
        unfold hopfGamma3Pub
        push_cast; ring
      rw [hrew, hgamma3_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have heq732 : hopfGamma3Exact q h3 h3 = hopfGamma3EqualLine732 q h3 := by
      unfold hopfGamma3Exact hopfGamma3EqualLine732
      push_cast
      field_simp [h8q2c]
      ring
    refine ⟨halpha_eq, halpha_ne, hgamma0_div, hI_cubic, hgamma3Hat_eq, hgamma3_eq,
      herr2_diff, ?_, herr2_div_re, hpub_re, hpub_im, ?_, heq732, ?_, ?_, ?_⟩
    · intro hh3 heq
      have hzero : (0 : ℂ) = (((36 * h3 * q * w) / (4 * q + 1) : ℝ) : ℂ) * Complex.I := by
        calc
          (0 : ℂ) = hopfGamma3HatPub q j3 h3 - hopfGamma3HatExact q j3 h3 := by rw [heq, sub_self]
          _ = (((36 * h3 * q * w) / (4 * q + 1) : ℝ) : ℂ) * Complex.I := herr2_diff
      have him := congrArg Complex.im hzero
      rw [Complex.zero_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] at him
      have hdiv0 : 36 * h3 * q * w / (4 * q + 1) = 0 := by linarith
      have hnum : 36 * h3 * q * w = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right h4q1.ne'
      have hqw : 36 * q * w ≠ 0 := by positivity
      apply hh3
      have : h3 * (36 * q * w) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hqw
    · intro hne heq
      have him_eq : (hopfGamma3Pub q j3 h3).im = (hopfGamma3Exact q j3 h3).im :=
        congrArg Complex.im heq
      have him0 : (hopfGamma3Exact q j3 h3).im = 0 := by linarith [hpub_im]
      rw [hgamma3_im] at him0
      have hfac_pos : 0 < (3 / (8 * q + 2)) * w := by positivity
      have hzero : 6 * q * h3 - 4 * q * j3 - j3 = 0 := by
        have : (3 / (8 * q + 2) * w) * (6 * q * h3 - 4 * q * j3 - j3) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hfac_pos.ne'
      apply hne
      linarith
    · intro hh3 hq_half heq
      rw [← heq732] at heq
      have him_eq : (hopfGamma3Pub q h3 h3).im = (hopfGamma3Exact q h3 h3).im :=
        congrArg Complex.im heq
      have him_neg : (hopfGamma3Pub q h3 h3).im = -(hopfGamma3Exact q h3 h3).im := by
        have hrewP : hopfGamma3Pub q h3 h3 =
            ((3 / (8 * q + 2) * (q * (12 * q * h3 - 4 * q * h3 - h3 + 6 * h3)) : ℝ) : ℂ) +
            ((3 / (8 * q + 2) * (w * (6 * q * h3 - 4 * q * h3 - h3)) : ℝ) : ℂ) * Complex.I := by
          unfold hopfGamma3Pub; push_cast; ring
        have hrewE : hopfGamma3Exact q h3 h3 =
            ((3 / (8 * q + 2) * (q * (12 * q * h3 - 4 * q * h3 - h3 + 6 * h3)) : ℝ) : ℂ) +
            ((-(3 / (8 * q + 2) * (w * (6 * q * h3 - 4 * q * h3 - h3))) : ℝ) : ℂ) * Complex.I := by
          unfold hopfGamma3Exact; push_cast; ring
        rw [hrewP, hrewE, Complex.add_im, Complex.add_im, Complex.mul_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      have him0 : (hopfGamma3Exact q h3 h3).im = 0 := by linarith
      rw [heq732] at him0
      unfold hopfGamma3EqualLine732 at him0
      rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] at him0
      have hfac_ne : (3 * w / (8 * q + 2)) ≠ 0 := by positivity
      have hprod0 : h3 * (2 * q - 1) = 0 := by
        have hrew : (3 * w / (8 * q + 2)) * (h3 * (2 * q - 1)) = 0 := by
          have : h3 * 3 * w * (2 * q - 1) / (8 * q + 2) = 0 := by linarith
          calc
            3 * w / (8 * q + 2) * (h3 * (2 * q - 1)) =
                h3 * 3 * w * (2 * q - 1) / (8 * q + 2) := by ring
            _ = 0 := this
        exact (mul_eq_zero.mp hrew).resolve_left hfac_ne
      rcases mul_eq_zero.mp hprod0 with h0 | hq0
      · exact hh3 h0
      · exact hq_half (by linarith)
    · rw [hgamma3_re]
      have hfac : 0 < (3 / (8 * q + 2)) * q := by positivity
      have hrew :
          3 / (8 * q + 2) * (q * (12 * q * h3 - 4 * q * j3 - j3 + 6 * h3)) =
          ((3 / (8 * q + 2)) * q) * (6 * h3 * (2 * q + 1) - j3 * (4 * q + 1)) := by ring
      rw [hrew, mul_neg_iff]
      constructor
      · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
        · linarith
        · linarith
      · intro hlt
        exact Or.inl ⟨hfac, by linarith⟩
    · intro hh3_neg
      rw [heq732]
      unfold hopfGamma3EqualLine732
      constructor
      · rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        have hpos : 0 < 3 * q * (8 * q + 5) / (8 * q + 2) := by positivity
        have hrew : h3 * 3 * q * (8 * q + 5) / (8 * q + 2) -
            (h3 * 3 * w * (2 * q - 1) / (8 * q + 2) * 0 - 0 * 1) =
            h3 * (3 * q * (8 * q + 5) / (8 * q + 2)) := by ring
        rw [hrew]
        exact mul_neg_of_neg_of_pos hh3_neg hpos
      · rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        have hneg_h3 : 0 < -h3 := by linarith
        have hpos : 0 < (-h3) * 3 * w / (8 * q + 2) := by positivity
        have hrew : 0 - (h3 * 3 * w * (2 * q - 1) / (8 * q + 2) * 1 + 0 * 0) =
            ((-h3) * 3 * w / (8 * q + 2)) * (2 * q - 1) := by ring
        rw [hrew, mul_pos_iff_of_pos_left hpos]
        constructor <;> intro h <;> linarith
  refine ⟨hmain, ?_, ?_⟩
  · have h1 := (hmain (q := 1) 0 (-1 / 6) (-1 / 6) zero_lt_one).2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [h1]
    unfold hopfGamma3EqualLine732
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    norm_num
  · have h1 := (hmain (q := 1) 0 (-1 / 6) (-1 / 6) zero_lt_one).2.2.2.2.2.2.2.2.1
    have h2 : (hopfGamma3Exact 1 (-1 / 6) (-1 / 6)).re = -13 / 20 := by
      have heq := (hmain (q := 1) 0 (-1 / 6) (-1 / 6) zero_lt_one).2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [heq]
      unfold hopfGamma3EqualLine732
      rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      norm_num
    linarith

/-! ### Theorem 5: Torus Fourier truncations, 10-ODE reduction & published Errata 4–6 -/

/-- **Theorem 5 (Torus Fourier Truncations, 10-ODE Equivalence & Published Errata 4–6, Sec. 4.1–4.2)**:
    Proves:
    (A) **Erratum 6 (Sec. 4.1)**: exact 9-mode trigonometric expansion of `K(x_1 - y_1, x_2 - y_2)`
        proving `sin(x_1) cos(x_2)` (`c_1`) pairs with `sin(y_1) cos(y_2)` (labeled `s_2`) and
        `cos(x_1) sin(x_2)` (`c_2`) pairs with `cos(y_1) sin(y_2)` (labeled `s_1`), refuting
        the published `s_1 <-> s_2` swap;
    (B) **Erratum 5 (Sec. 4.2)**: exact Fourier conversion over `Z^2` preserves coefficients
        (`ahat_{nm} = a_{nm}`), refuting the published `ahat_{nm} = 4 a_{nm}` factor-of-4 inflation;
    (C) **Erratum 4 (Sec. 4.2)**: published `h_{10}, h_{11}` omitting `f'(u_0)` collapse to
        `8 pi^2 u_{10}^2` and `16 pi^2 u_{11}^2` with `b_pub = 2 u_{11}^2 / u_{10}^2 < 1/2` at
        Table 2 values, pushing the model into the wrong bifurcation regime (`2 b - 1 < 0`);
    (D) Exact algebraic equivalence of the 10-ODE truncated torus phase system (`H_i^F = eta_{i1} + eta_{i2}`). -/
theorem solution_torus_fourier_truncation_and_errata :
    (∀ (k00 k10 k01 k11 x1 x2 y1 y2 : ℝ),
      torusKernelTrunc k00 k10 k01 k11 (x1 - y1) (x2 - y2) =
        k00 +
        k10 * Real.cos x1 * Real.cos y1 + k01 * Real.cos x2 * Real.cos y2 +
        k10 * Real.sin x1 * Real.sin y1 + k01 * Real.sin x2 * Real.sin y2 +
        k11 * (Real.cos x1 * Real.cos x2) * (Real.cos y1 * Real.cos y2) +
        k11 * (Real.sin x1 * Real.sin x2) * (Real.sin y1 * Real.sin y2) +
        k11 * (Real.sin x1 * Real.cos x2) * (Real.sin y1 * Real.cos y2) +
        k11 * (Real.cos x1 * Real.sin x2) * (Real.cos y1 * Real.sin y2)) ∧
    (Real.sin (Real.pi / 2) * Real.cos 0 ≠ Real.cos (Real.pi / 2) * Real.sin 0) ∧
    (∀ (a : ℝ) (n m : ℤ) (th1 th2 : ℝ),
      torusFourierSinCosBlock a n m th1 th2 = torusFourierSinSumBlock a n m th1 th2 ∧
      torusFourierSinSumBlock (4 * a) n m th1 th2 = 4 * torusFourierSinCosBlock a n m th1 th2) ∧
    (∀ {a : ℝ}, a ≠ 0 →
      torusFourierSinSumBlock (4 * a) 1 1 (Real.pi / 2) 0 ≠
        torusFourierSinCosBlock a 1 1 (Real.pi / 2) 0) ∧
    (∀ (u10 u11 : ℝ),
      torusH10Pub u10 u11 = 8 * Real.pi ^ 2 * u10 ^ 2 ∧
      torusH11Pub u10 u11 = 16 * Real.pi ^ 2 * u11 ^ 2) ∧
    (∀ {u10 : ℝ} (u11 : ℝ), u10 ≠ 0 →
      torusH11Pub u10 u11 / torusH10Pub u10 u11 = 2 * u11 ^ 2 / u10 ^ 2) ∧
    (torusH11Pub (-74563470929 / 10 ^ 11) (338867473649 / 10 ^ 12) /
      torusH10Pub (-74563470929 / 10 ^ 11) (338867473649 / 10 ^ 12) < 1 / 2) ∧
    (∀ (b th1 th2 t1 t2 : ℝ),
      torusH1F b (t1 - th1) (t2 - th2) =
        torusEta11 th1 (Real.sin t1) (Real.cos t1) +
        torusEta12 b th1 th2 (Real.sin t1 * Real.cos t2) (Real.cos t1 * Real.cos t2)
          (Real.sin t1 * Real.sin t2) (Real.cos t1 * Real.sin t2) ∧
      torusH2F b (t1 - th1) (t2 - th2) =
        torusEta21 b th1 th2 (Real.cos t1 * Real.sin t2) (Real.cos t1 * Real.cos t2)
          (Real.sin t1 * Real.sin t2) (Real.sin t1 * Real.cos t2) +
        torusEta22 th2 (Real.sin t2) (Real.cos t2)) := by
  have hPubInts : ∀ u10 u11 : ℝ,
      torusH10Pub u10 u11 = 8 * Real.pi ^ 2 * u10 ^ 2 ∧
      torusH11Pub u10 u11 = 16 * Real.pi ^ 2 * u11 ^ 2 := by
    intro u10 u11
    constructor
    · unfold torusH10Pub
      have hinner : ∀ y : ℝ,
          ∫ x in (-Real.pi)..Real.pi, (Real.sin x) ^ 2 * (u10 + 2 * Real.cos y * u11) =
            Real.pi * (u10 + 2 * Real.cos y * u11) := by
        intro y
        rw [intervalIntegral.integral_mul_const, integral_sin_sq_neg_pi_pi]
      simp_rw [hinner]
      have hsplit :
          ∫ y in (-Real.pi)..Real.pi, Real.pi * (u10 + 2 * Real.cos y * u11) =
            (∫ _y in (-Real.pi)..Real.pi, Real.pi * u10) +
            (∫ y in (-Real.pi)..Real.pi, (2 * Real.pi * u11) * Real.cos y) := by
        have hrew : ∀ y : ℝ, Real.pi * (u10 + 2 * Real.cos y * u11) =
            Real.pi * u10 + (2 * Real.pi * u11) * Real.cos y := by intro y; ring
        simp_rw [hrew]
        exact intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [hsplit, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_cos_neg_pi_pi]
      simp only [smul_eq_mul, mul_zero, add_zero]
      ring
    · unfold torusH11Pub
      have hinner : ∀ y : ℝ,
          ∫ x in (-Real.pi)..Real.pi,
              Real.cos y * (Real.sin x) ^ 2 * (u10 + 2 * Real.cos y * u11) =
            Real.pi * (Real.cos y * (u10 + 2 * Real.cos y * u11)) := by
        intro y
        have hrew : ∀ x : ℝ,
            Real.cos y * (Real.sin x) ^ 2 * (u10 + 2 * Real.cos y * u11) =
              (Real.sin x) ^ 2 * (Real.cos y * (u10 + 2 * Real.cos y * u11)) := by
          intro x; ring
        simp_rw [hrew]
        rw [intervalIntegral.integral_mul_const, integral_sin_sq_neg_pi_pi]
      simp_rw [hinner]
      have hsplit :
          ∫ y in (-Real.pi)..Real.pi, Real.pi * (Real.cos y * (u10 + 2 * Real.cos y * u11)) =
            (∫ y in (-Real.pi)..Real.pi, (Real.pi * u10) * Real.cos y) +
            (∫ y in (-Real.pi)..Real.pi, (2 * Real.pi * u11) * (Real.cos y) ^ 2) := by
        have hrew : ∀ y : ℝ, Real.pi * (Real.cos y * (u10 + 2 * Real.cos y * u11)) =
            (Real.pi * u10) * Real.cos y + (2 * Real.pi * u11) * (Real.cos y) ^ 2 := by
          intro y; ring
        simp_rw [hrew]
        exact intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_neg_pi_pi, integral_cos_sq_neg_pi_pi]
      ring
  have hPubRatio : ∀ {u10 : ℝ} (u11 : ℝ), u10 ≠ 0 →
      torusH11Pub u10 u11 / torusH10Pub u10 u11 = 2 * u11 ^ 2 / u10 ^ 2 := by
    intro u10 u11 hu10
    obtain ⟨h10, h11⟩ := hPubInts u10 u11
    rw [h10, h11]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi, hu10]
    ring
  refine ⟨?_, ?_, ?_, ?_, hPubInts, hPubRatio, ?_, ?_⟩
  · intro k00 k10 k01 k11 x1 x2 y1 y2
    unfold torusKernelTrunc
    rw [Real.cos_sub, Real.cos_sub]
    ring
  · rw [Real.sin_pi_div_two, Real.cos_zero, Real.cos_pi_div_two, Real.sin_zero]
    norm_num
  · intro a n m th1 th2
    unfold torusFourierSinCosBlock torusFourierSinSumBlock
    push_cast
    have h1 : Real.sin (-(n : ℝ) * th1) = -Real.sin ((n : ℝ) * th1) := by
      rw [neg_mul, Real.sin_neg]
    have h2 : Real.cos (-(m : ℝ) * th2) = Real.cos ((m : ℝ) * th2) := by
      rw [neg_mul, Real.cos_neg]
    have h3 : Real.sin ((n : ℝ) * th1 + -(m : ℝ) * th2) =
        Real.sin ((n : ℝ) * th1) * Real.cos ((m : ℝ) * th2) -
        Real.cos ((n : ℝ) * th1) * Real.sin ((m : ℝ) * th2) := by
      rw [neg_mul, ← sub_eq_add_neg, Real.sin_sub]
    have h4 : Real.sin (-(n : ℝ) * th1 + (m : ℝ) * th2) =
        -Real.sin ((n : ℝ) * th1) * Real.cos ((m : ℝ) * th2) +
        Real.cos ((n : ℝ) * th1) * Real.sin ((m : ℝ) * th2) := by
      rw [Real.sin_add, neg_mul, Real.sin_neg, Real.cos_neg]
    have h5 : Real.sin (-(n : ℝ) * th1 + -(m : ℝ) * th2) =
        -Real.sin ((n : ℝ) * th1) * Real.cos ((m : ℝ) * th2) -
        Real.cos ((n : ℝ) * th1) * Real.sin ((m : ℝ) * th2) := by
      rw [Real.sin_add, neg_mul, neg_mul, Real.sin_neg, Real.cos_neg, Real.cos_neg, Real.sin_neg]
      ring
    rw [h1, h2, Real.sin_add, h3, h4, h5]
    constructor <;> ring
  · intro a ha
    unfold torusFourierSinSumBlock torusFourierSinCosBlock
    push_cast
    simp only [one_mul, neg_mul, mul_zero, add_zero, Real.cos_zero, Real.sin_neg,
      Real.sin_pi_div_two]
    intro h
    apply ha
    linarith
  · rw [hPubRatio _ (by norm_num)]
    norm_num
  · intro b th1 th2 t1 t2
    unfold torusH1F torusH2F torusEta11 torusEta12 torusEta21 torusEta22
    constructor <;> (rw [Real.sin_sub, Real.cos_sub]; ring)

/-! ### Theorem 6: Torus axial existence, global Routh–Hurwitz stability & exact `g**` -/

/-- **Theorem 6 (Torus Axial Existence, Global Routh–Hurwitz Stability & Exact `g**`, Sec. 4.3)**:
    Proves for the truncated torus interaction `H_1^F(theta_1, theta_2) = sin(theta_1)(1 + b cos(theta_2))`:
    (A) Exact axial traveling-bump curve `Gamma(nu) = (1 + nu^2)/(1 + b)`, critical onset `g* = 1/(1 + b)`,
        and exact off-axial transverse branching condition vanishing iff `nu^2 = 2 b - 1` at
        `g** = 2 b / (1 + b)` (closed-form formula for the paper's numerically computed `g**`);
    (B) Exact rationalization of `Lambda_1` and `Lambda_2` (Eq. eq:Lambdai & eq:ci), proving
        unconditional longitudinal stability (`Re(lam) < 0` for all `nu != 0`);
    (C) **Global exact Routh–Hurwitz theorem** (strictly stronger than the paper's "sufficiently
        small `nu`" claim): for ALL `b > 1/2` and ALL `0 < nu^2 < 2 b - 1`, `c_0, c_1, c_2 > 0`
        and `c_1 c_2 > c_0` hold simultaneously via an exact positive-monomial identity, so
        EVERY complex root of `axialCubicPoly b nu lam = 0` satisfies `lam.re < 0`;
    (D) Exact instability for ALL `nu^2 > 2 b - 1` (and for ALL `nu != 0` when `0 <= b <= 1/2`):
        `c_0 < 0` and there exists a strictly positive real unstable eigenvalue `lam > 0`. -/
theorem solution_torus_axial_existence_and_global_routh_hurwitz_stability :
    (∀ {b : ℝ} (nu g : ℝ), -1 < b →
      torusG b nu 0 = nu / torusGammaAxial b nu ∧
      torusGammaAxial b 0 = torusGCritStar b ∧
      (torusGammaAxial b nu = g ↔ nu ^ 2 = (1 + b) * g - 1) ∧
      1 - torusGammaAxial b nu * torusGTransSlope b nu =
        -nu ^ 2 * (nu ^ 2 - (2 * b - 1)) / ((b + 1) * (1 + nu ^ 2)) ∧
      (nu ^ 2 = 2 * b - 1 → torusGammaAxial b nu = torusGCritDoubleStar b)) ∧
    (∀ (nu : ℝ) (lam : ℂ), (1 + lam) ^ 2 + (nu : ℂ) ^ 2 ≠ 0 →
      torusLambda1 nu lam =
        lam * (lam ^ 2 + lam + ((2 * nu ^ 2 : ℝ) : ℂ)) / ((1 + lam) ^ 2 + (nu : ℂ) ^ 2)) ∧
    (∀ {nu : ℝ} (lam : ℂ), nu ≠ 0 →
      lam ^ 2 + lam + ((2 * nu ^ 2 : ℝ) : ℂ) = 0 → lam.re < 0) ∧
    (∀ {b : ℝ} (nu : ℝ) (lam : ℂ), -1 < b → 1 + lam ≠ 0 → (1 + lam) ^ 2 + (nu : ℂ) ^ 2 ≠ 0 →
      torusLambda2 b nu lam =
        lam * axialCubicPoly b nu lam / ((1 + lam) * ((1 + lam) ^ 2 + (nu : ℂ) ^ 2))) ∧
    (∀ {b nu : ℝ}, 1 / 2 < b → 0 < nu ^ 2 → nu ^ 2 < 2 * b - 1 →
      0 < axialC0 b nu ∧ 0 < axialC1 b nu ∧ 0 < axialC2 b nu ∧
      axialC0 b nu < axialC1 b nu * axialC2 b nu ∧
      (∀ lam : ℂ, axialCubicPoly b nu lam = 0 → lam.re < 0)) ∧
    (∀ {b nu : ℝ}, -1 < b → nu ≠ 0 → 2 * b - 1 < nu ^ 2 →
      axialC0 b nu < 0 ∧
      ∃ lam : ℝ, 0 < lam ∧ axialCubicPolyReal b nu lam = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b nu g hb
    have hb1 : 0 < 1 + b := by linarith
    have hbp1 : 0 < b + 1 := by linarith
    have hnu1 : 0 < 1 + nu ^ 2 := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold torusG torusGammaAxial
      field_simp [hb1.ne', hnu1.ne']
      ring
    · unfold torusGammaAxial torusGCritStar; ring
    · unfold torusGammaAxial
      rw [div_eq_iff hb1.ne']
      constructor <;> intro h <;> linarith
    · unfold torusGammaAxial torusGTransSlope
      field_simp [hb1.ne', hbp1.ne', hnu1.ne']
      ring
    · intro hnu2
      unfold torusGammaAxial torusGCritDoubleStar
      rw [hnu2]
      field_simp [hb1.ne']
      ring
  · intro nu lam hden
    unfold torusLambda1
    push_cast
    have h1nu : (1 : ℂ) + (nu : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + nu ^ 2).ne'
    field_simp [hden, h1nu]
    ring
  · intro nu lam hnu hroot
    have hroot' : lam ^ 2 + ((1 : ℝ) : ℂ) * lam + ((2 * nu ^ 2 : ℝ) : ℂ) = 0 := by
      simpa using hroot
    have hc : 0 < 2 * nu ^ 2 := by have := sq_pos_of_ne_zero hnu; positivity
    exact quad_hurwitz zero_lt_one hc hroot'
  · intro b nu lam hb h1lam hden
    unfold torusLambda2 axialCubicPoly axialC0 axialC1 axialC2
    push_cast
    have hb1 : (1 : ℂ) + (b : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 + b).ne'
    have hbp1 : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < b + 1).ne'
    have h1nu : (1 : ℂ) + (nu : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + nu ^ 2).ne'
    field_simp [h1lam, hden, hb1, hbp1, h1nu]
    ring
  · intro b nu hb hnu_pos hnu_lt
    have hb1 : 0 < b + 1 := by linarith
    set u : ℝ := nu ^ 2
    set v : ℝ := 2 * b - 1 - nu ^ 2
    have hu : 0 < u := hnu_pos
    have hv : 0 < v := by dsimp only [v]; linarith
    have hb_eq : b = (1 + u + v) / 2 := by dsimp only [u, v]; ring
    have hc0 : 0 < axialC0 b nu := by
      unfold axialC0
      have hnum : ((2 * b - 1) * nu ^ 2 - nu ^ 4) = u * v := by dsimp only [u, v]; ring
      rw [hnum]
      exact div_pos (mul_pos hu hv) hb1
    have hc1 : 0 < axialC1 b nu := by
      unfold axialC1
      have hnum : 0 < 1 + b + (2 * b - 1) * nu ^ 2 := by nlinarith
      exact div_pos hnum hb1
    have hc2 : 0 < axialC2 b nu := by
      unfold axialC2
      have hnum : 0 < 2 * (b + 1) - nu ^ 2 := by linarith
      exact div_pos hnum hb1
    have hrh : axialC0 b nu < axialC1 b nu * axialC2 b nu := by
      rw [← sub_pos]
      have hdiff :
          axialC1 b nu * axialC2 b nu - axialC0 b nu =
            (u ^ 2 * v / 2 + 3 * u ^ 2 + u * v ^ 2 / 2 + 2 * u * v +
              3 * u / 2 + v ^ 2 / 2 + 3 * v + 9 / 2) / (b + 1) ^ 2 := by
        unfold axialC0 axialC1 axialC2
        field_simp [hb1.ne']
        have hnu2 : nu ^ 2 = u := rfl
        rw [hnu2, hb_eq]
        ring
      rw [hdiff]
      positivity
    refine ⟨hc0, hc1, hc2, hrh, ?_⟩
    intro lam hlam
    exact cubic_routh_hurwitz hc2 hc1 hc0 hrh hlam
  · intro b nu hb hnu hgt
    have hb1 : 0 < b + 1 := by linarith
    have hnu2 : 0 < nu ^ 2 := sq_pos_of_ne_zero hnu
    have hc0 : axialC0 b nu < 0 := by
      unfold axialC0
      have hnum : (2 * b - 1) * nu ^ 2 - nu ^ 4 < 0 := by nlinarith
      exact div_neg_of_neg_of_pos hnum hb1
    refine ⟨hc0, ?_⟩
    obtain ⟨lam, hlam_pos, hroot⟩ :=
      cubic_pos_real_root (a3 := 1) (a2 := axialC2 b nu) (a1 := axialC1 b nu) (a0 := axialC0 b nu)
        zero_lt_one hc0
    refine ⟨lam, hlam_pos, ?_⟩
    unfold axialCubicPolyReal
    linarith

/-! ### Theorem 7: Torus diagonal bumps, repaired Evans instability & torus Hopf threshold -/

/-- **Theorem 7 (Torus Diagonal Evans Instability, Erratum 7 Repair & Torus Hopf Threshold, Sec. 4.3–4.4)**:
    Proves:
    (A) Exact diagonal traveling-bump curve `Gamma_diag(nu) = (nu^2 + 1)(4 nu^2 + 1) / (b(nu^2 + 1) + 4 nu^2 + 1)`,
        simultaneous onset `Gamma_diag(0) = g* = 1/(1 + b)`, and strict monotonicity `Gamma_diag'(nu) > 0`;
    (B) **Erratum 7 repair & diagonal Evans factorization**: proves exact block diagonalization
        `det(evansMat g Q1 Q2 Q2 Q1 lam) = (lam + g(Q1 + Q2))(lam + g(Q1 - Q2))` and exact
        rationalization of the transverse factor to `lam * P_T(b, nu, lam)`;
    (C) **Unconditional Diagonal Transverse Instability Theorem**: via the exact SOS identity
        `2 b (2 b (nu^2 + 1)^2 - 4 nu^2 - 1) = (2 b nu^2 + 2 b - 2)^2 + 2(3 b - 2) > 0`, proves
        that for ALL `b > 2/3` (including the paper's `b = 0.8` and Table 1/2's `b ≈ 0.74`) and
        EVERY `nu != 0`, `P_T(b, nu, 0) < 0` and the repaired Evans function vanishes at a strictly
        positive real unstable eigenvalue `lam > 0`;
    (D) Exact torus Hopf bifurcation theorem (Sec. 4.4) for general `J_i^0 < 0, H_i^0 > 0` and
        the truncated model specialization `g_Hopf^F = (1 + q(1 + b))/(1 + b) = g* + q`. -/
theorem solution_torus_diagonal_evans_instability_and_hopf_threshold :
    (∀ {b : ℝ} (nu : ℝ), 0 ≤ b →
      torusG b nu nu = nu / torusGammaDiag b nu ∧
      torusGammaDiag b 0 = torusGCritStar b ∧
      HasDerivAt (torusGammaDiag b) (torusGammaDiagDeriv b nu) nu ∧
      (0 < nu → 0 < torusGammaDiagDeriv b nu)) ∧
    (∀ (g : ℝ) (Q1 Q2 lam : ℂ),
      Matrix.det (evansMat g Q1 Q2 Q2 Q1 lam) =
        (lam + (g : ℂ) * (Q1 + Q2)) * (lam + (g : ℂ) * (Q1 - Q2))) ∧
    (∀ {b : ℝ} (nu : ℝ) (lam : ℂ), 0 ≤ b → 1 + lam ≠ 0 → (1 + lam) ^ 2 + (nu : ℂ) ^ 2 ≠ 0 →
      lam + (torusGammaDiag b nu : ℂ) * diagQhatMinus b nu lam =
        lam * diagTransPoly b nu lam /
          (((b * nu ^ 2 + b + 4 * nu ^ 2 + 1 : ℝ) : ℂ) * (1 + lam) *
            ((1 + lam) ^ 2 + (nu : ℂ) ^ 2))) ∧
    (∀ {b nu : ℝ}, 2 / 3 < b → nu ≠ 0 →
      2 * b * (2 * b * (nu ^ 2 + 1) ^ 2 - 4 * nu ^ 2 - 1) =
        (2 * b * nu ^ 2 + 2 * b - 2) ^ 2 + 2 * (3 * b - 2) ∧
      diagTransPolyReal b nu 0 < 0 ∧
      ∃ lam : ℝ, 0 < lam ∧
        diagTransPolyReal b nu lam = 0 ∧
        (lam : ℂ) + (torusGammaDiag b nu : ℂ) * diagQhatMinus b nu (lam : ℂ) = 0) ∧
    (∀ {q J0 H0 : ℝ} (g : ℝ), 0 < q → J0 < 0 → 0 < H0 →
      (g < torusHopfGCrit q J0 H0 →
        ∀ lam : ℂ, torusHopfCharPoly q g J0 H0 lam = 0 → lam.re < 0) ∧
      torusHopfCharPoly q (torusHopfGCrit q J0 H0) J0 H0
        ((Real.sqrt (-q * J0) : ℂ) * Complex.I) = 0 ∧
      torusHopfCharPoly q (torusHopfGCrit q J0 H0) J0 H0
        (-((Real.sqrt (-q * J0) : ℂ) * Complex.I)) = 0 ∧
      (torusHopfGCrit q J0 H0 < g →
        ∃ lam : ℂ, torusHopfCharPoly q g J0 H0 lam = 0 ∧ 0 < lam.re)) ∧
    (∀ {b : ℝ} (q : ℝ), -1 < b →
      torusHopfGCrit q (-(1 + b)) (1 + b) = torusHopfGCritTrunc q b ∧
      torusHopfGCritTrunc q b = torusGCritStar b + q) := by
  have htrans_rat :
      ∀ {b : ℝ} (nu : ℝ) (lam : ℂ), 0 ≤ b → 1 + lam ≠ 0 → (1 + lam) ^ 2 + (nu : ℂ) ^ 2 ≠ 0 →
        lam + (torusGammaDiag b nu : ℂ) * diagQhatMinus b nu lam =
          lam * diagTransPoly b nu lam /
            (((b * nu ^ 2 + b + 4 * nu ^ 2 + 1 : ℝ) : ℂ) * (1 + lam) *
              ((1 + lam) ^ 2 + (nu : ℂ) ^ 2)) := by
    intro b nu lam hb h1lam hden
    unfold torusGammaDiag diagQhatMinus diagTransPoly
    push_cast
    have hD_pos : 0 < b * (nu ^ 2 + 1) + 4 * nu ^ 2 + 1 := by
      have : 0 ≤ b * (nu ^ 2 + 1) := mul_nonneg hb (by positivity)
      positivity
    have hD_ne : (b : ℂ) * ((nu : ℂ) ^ 2 + 1) + 4 * (nu : ℂ) ^ 2 + 1 ≠ 0 := by
      exact_mod_cast hD_pos.ne'
    have hD_eq : (b : ℂ) * (nu : ℂ) ^ 2 + (b : ℂ) + 4 * (nu : ℂ) ^ 2 + 1 =
        (b : ℂ) * ((nu : ℂ) ^ 2 + 1) + 4 * (nu : ℂ) ^ 2 + 1 := by ring
    have h1nu_ne : (1 : ℂ) + (nu : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + nu ^ 2).ne'
    rw [hD_eq]
    have hbig_ne :
        ((b : ℂ) * ((nu : ℂ) ^ 2 + 1) + 4 * (nu : ℂ) ^ 2 + 1) * (1 + lam) *
          ((1 + lam) ^ 2 + (nu : ℂ) ^ 2) * (1 + (nu : ℂ) ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hD_ne h1lam) hden) h1nu_ne
    have h3_ne :
        ((b : ℂ) * ((nu : ℂ) ^ 2 + 1) + 4 * (nu : ℂ) ^ 2 + 1) * (1 + lam) *
          ((1 + lam) ^ 2 + (nu : ℂ) ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hD_ne h1lam) hden
    apply mul_right_cancel₀ hbig_ne
    have hR :
        lam *
          (((b : ℂ) * ((nu : ℂ) ^ 2 + 1) + 4 * (nu : ℂ) ^ 2 + 1) * lam ^ 3 +
            (-4 * (b : ℂ) * (nu : ℂ) ^ 4 - 2 * (b : ℂ) * (nu : ℂ) ^ 2 + 2 * (b : ℂ) +
              8 * (nu : ℂ) ^ 2 + 2) * lam ^ 2 +
            (-7 * (b : ℂ) * (nu : ℂ) ^ 4 - 6 * (b : ℂ) * (nu : ℂ) ^ 2 + (b : ℂ) +
              8 * (nu : ℂ) ^ 4 + 6 * (nu : ℂ) ^ 2 + 1) * lam +
            -2 * (nu : ℂ) ^ 2 * (2 * (b : ℂ) * ((nu : ℂ) ^ 2 + 1) ^ 2 - 4 * (nu : ℂ) ^ 2 - 1)) /
          (((b : ℂ) * ((nu : ℂ) ^ 2 + 1) + 4 * (nu : ℂ) ^ 2 + 1) * (1 + lam) *
            ((1 + lam) ^ 2 + (nu : ℂ) ^ 2)) *
          (((b : ℂ) * ((nu : ℂ) ^ 2 + 1) + 4 * (nu : ℂ) ^ 2 + 1) * (1 + lam) *
            ((1 + lam) ^ 2 + (nu : ℂ) ^ 2) * (1 + (nu : ℂ) ^ 2)) =
        lam *
          (((b : ℂ) * ((nu : ℂ) ^ 2 + 1) + 4 * (nu : ℂ) ^ 2 + 1) * lam ^ 3 +
            (-4 * (b : ℂ) * (nu : ℂ) ^ 4 - 2 * (b : ℂ) * (nu : ℂ) ^ 2 + 2 * (b : ℂ) +
              8 * (nu : ℂ) ^ 2 + 2) * lam ^ 2 +
            (-7 * (b : ℂ) * (nu : ℂ) ^ 4 - 6 * (b : ℂ) * (nu : ℂ) ^ 2 + (b : ℂ) +
              8 * (nu : ℂ) ^ 4 + 6 * (nu : ℂ) ^ 2 + 1) * lam +
            -2 * (nu : ℂ) ^ 2 * (2 * (b : ℂ) * ((nu : ℂ) ^ 2 + 1) ^ 2 - 4 * (nu : ℂ) ^ 2 - 1)) *
          (1 + (nu : ℂ) ^ 2) := by
      rw [← mul_assoc, div_mul_cancel₀ _ h3_ne]
    rw [hR]
    have htD :
        (((nu : ℂ) ^ 2 + 1) * (4 * (nu : ℂ) ^ 2 + 1) /
            ((b : ℂ) * ((nu : ℂ) ^ 2 + 1) + 4 * (nu : ℂ) ^ 2 + 1)) *
          ((b : ℂ) * ((nu : ℂ) ^ 2 + 1) + 4 * (nu : ℂ) ^ 2 + 1) =
        ((nu : ℂ) ^ 2 + 1) * (4 * (nu : ℂ) ^ 2 + 1) := div_mul_cancel₀ _ hD_ne
    have ht1 : ((1 + lam) / ((1 + lam) ^ 2 + (nu : ℂ) ^ 2)) *
        ((1 + lam) ^ 2 + (nu : ℂ) ^ 2) = 1 + lam := div_mul_cancel₀ _ hden
    have ht2 : (1 / (1 + (nu : ℂ) ^ 2)) * (1 + (nu : ℂ) ^ 2) = 1 := div_mul_cancel₀ _ h1nu_ne
    have ht3 : (1 / (1 + lam)) * (1 + lam) = 1 := div_mul_cancel₀ _ h1lam
    linear_combination
      (((1 + lam) / ((1 + lam) ^ 2 + (nu : ℂ) ^ 2) - 1 / (1 + (nu : ℂ) ^ 2) +
          (b : ℂ) * (1 / (1 + lam) - 1)) * (1 + lam) * ((1 + lam) ^ 2 + (nu : ℂ) ^ 2) *
        (1 + (nu : ℂ) ^ 2)) * htD +
      (((nu : ℂ) ^ 2 + 1) * (4 * (nu : ℂ) ^ 2 + 1) * (1 + lam) * (1 + (nu : ℂ) ^ 2)) * ht1 -
      (((nu : ℂ) ^ 2 + 1) * (4 * (nu : ℂ) ^ 2 + 1) * (1 + lam) * ((1 + lam) ^ 2 + (nu : ℂ) ^ 2)) * ht2 +
      (((nu : ℂ) ^ 2 + 1) * (4 * (nu : ℂ) ^ 2 + 1) * (b : ℂ) * ((1 + lam) ^ 2 + (nu : ℂ) ^ 2) *
        (1 + (nu : ℂ) ^ 2)) * ht3
  refine ⟨?_, ?_, htrans_rat, ?_, ?_, ?_⟩
  · intro b nu hb
    have hD_pos : 0 < b * (nu ^ 2 + 1) + 4 * nu ^ 2 + 1 := by
      have : 0 ≤ b * (nu ^ 2 + 1) := mul_nonneg hb (by positivity)
      positivity
    have h1nu : 0 < 1 + nu ^ 2 := by positivity
    have h4nu : 0 < 1 + 4 * nu ^ 2 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold torusG torusGammaDiag
      have h2nu : (nu + nu) ^ 2 = 4 * nu ^ 2 := by ring
      rw [sub_self, zero_div, add_zero, h2nu]
      field_simp [hD_pos.ne', h1nu.ne', h4nu.ne']
      ring
    · unfold torusGammaDiag torusGCritStar
      have hb1 : 0 < 1 + b := by linarith
      field_simp [hb1.ne']
      ring
    · have hnum : HasDerivAt (fun t : ℝ => (t ^ 2 + 1) * (4 * t ^ 2 + 1))
          ((2 * nu) * (4 * nu ^ 2 + 1) + (nu ^ 2 + 1) * (8 * nu)) nu := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * nu) nu := by
          simpa using (hasDerivAt_pow 2 nu).add_const (1 : ℝ)
        have h2p : HasDerivAt (fun t : ℝ => 4 * t ^ 2 + 1) (4 * ((2 : ℕ) * nu ^ (2 - 1))) nu :=
          ((hasDerivAt_pow 2 nu).const_mul (4 : ℝ)).add_const (1 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => 4 * t ^ 2 + 1) (8 * nu) nu := by
          convert h2p using 1; ring
        exact h1.fun_mul h2
      have hden : HasDerivAt (fun t : ℝ => b * (t ^ 2 + 1) + 4 * t ^ 2 + 1)
          (2 * b * nu + 8 * nu) nu := by
        have h1p : HasDerivAt (fun t : ℝ => b * (t ^ 2 + 1)) (b * ((2 : ℕ) * nu ^ (2 - 1))) nu :=
          ((hasDerivAt_pow 2 nu).add_const (1 : ℝ)).const_mul b
        have h1 : HasDerivAt (fun t : ℝ => b * (t ^ 2 + 1)) (2 * b * nu) nu := by
          convert h1p using 1; ring
        have h2p : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (4 * ((2 : ℕ) * nu ^ (2 - 1))) nu :=
          (hasDerivAt_pow 2 nu).const_mul (4 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (8 * nu) nu := by
          convert h2p using 1; ring
        exact (h1.fun_add h2).add_const (1 : ℝ)
      have hq := hnum.fun_div hden hD_pos.ne'
      have hfun : torusGammaDiag b =
          fun t : ℝ => ((t ^ 2 + 1) * (4 * t ^ 2 + 1)) / (b * (t ^ 2 + 1) + 4 * t ^ 2 + 1) := rfl
      rw [hfun]
      exact hq.congr_deriv (by
        unfold torusGammaDiagDeriv
        field_simp [hD_pos.ne']
        ring)
    · intro hnu_pos
      unfold torusGammaDiagDeriv
      have hnum_pos : 0 < 2 * nu * (4 * b * (nu ^ 2 + 1) ^ 2 + (4 * nu ^ 2 + 1) ^ 2) := by
        have : 0 ≤ 4 * b * (nu ^ 2 + 1) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
        have : 0 < (4 * nu ^ 2 + 1) ^ 2 := by positivity
        nlinarith
      exact div_pos hnum_pos (sq_pos_of_pos hD_pos)
  · intro g Q1 Q2 lam
    unfold evansMat
    simp [Matrix.det_fin_two]
    ring
  · intro b nu hb hnu
    have hb_pos : 0 < b := by linarith
    have hsos :
        2 * b * (2 * b * (nu ^ 2 + 1) ^ 2 - 4 * nu ^ 2 - 1) =
          (2 * b * nu ^ 2 + 2 * b - 2) ^ 2 + 2 * (3 * b - 2) := by ring
    have hquad_pos : 0 < 2 * b * (nu ^ 2 + 1) ^ 2 - 4 * nu ^ 2 - 1 := by
      have hprod_pos : 0 < 2 * b * (2 * b * (nu ^ 2 + 1) ^ 2 - 4 * nu ^ 2 - 1) := by
        rw [hsos]
        nlinarith [sq_nonneg (2 * b * nu ^ 2 + 2 * b - 2)]
      nlinarith
    have ha3_pos : 0 < b * nu ^ 2 + b + 4 * nu ^ 2 + 1 := by positivity
    have hnu2_pos : 0 < nu ^ 2 := sq_pos_of_ne_zero hnu
    have ha0_neg : -2 * nu ^ 2 * (2 * b * (nu ^ 2 + 1) ^ 2 - 4 * nu ^ 2 - 1) < 0 := by
      nlinarith
    have hP0_neg : diagTransPolyReal b nu 0 < 0 := by
      unfold diagTransPolyReal
      linarith
    refine ⟨hsos, hP0_neg, ?_⟩
    obtain ⟨lam, hlam_pos, hroot_real⟩ :=
      cubic_pos_real_root ha3_pos ha0_neg
        (a2 := -4 * b * nu ^ 4 - 2 * b * nu ^ 2 + 2 * b + 8 * nu ^ 2 + 2)
        (a1 := -7 * b * nu ^ 4 - 6 * b * nu ^ 2 + b + 8 * nu ^ 4 + 6 * nu ^ 2 + 1)
    have hP_real : diagTransPolyReal b nu lam = 0 := by
      unfold diagTransPolyReal; exact hroot_real
    have hP_complex : diagTransPoly b nu (lam : ℂ) = 0 := by
      have hcast : ((diagTransPolyReal b nu lam : ℝ) : ℂ) = diagTransPoly b nu (lam : ℂ) := by
        unfold diagTransPolyReal diagTransPoly
        push_cast
        ring
      rw [← hcast, hP_real, Complex.ofReal_zero]
    have h1lam : (1 : ℂ) + (lam : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith : (0 : ℝ) < 1 + lam).ne'
    have hden_ne : ((1 : ℂ) + (lam : ℂ)) ^ 2 + (nu : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (1 + lam) ^ 2 + nu ^ 2).ne'
    have hevans0 : (lam : ℂ) + (torusGammaDiag b nu : ℂ) * diagQhatMinus b nu (lam : ℂ) = 0 := by
      rw [htrans_rat nu (lam : ℂ) hb_pos.le h1lam hden_ne, hP_complex, mul_zero, zero_div]
    exact ⟨lam, hlam_pos, hP_real, hevans0⟩
  · intro q J0 H0 g hq hJ0 hH0
    have hc_pos : 0 < -q * J0 := by nlinarith
    have hsq : Real.sqrt (-q * J0) ^ 2 = -q * J0 := Real.sq_sqrt hc_pos.le
    have hcrit_zero : 1 - q * J0 - torusHopfGCrit q J0 H0 * H0 = 0 := by
      unfold torusHopfGCrit
      field_simp [hH0.ne']
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hlt lam hlam
      have hb_pos : 0 < 1 - q * J0 - g * H0 := by
        unfold torusHopfGCrit at hlt
        have := (lt_div_iff₀ hH0).mp hlt
        linarith
      have hlam' : lam ^ 2 + ((1 - q * J0 - g * H0 : ℝ) : ℂ) * lam + ((-q * J0 : ℝ) : ℂ) = 0 := by
        unfold torusHopfCharPoly at hlam
        convert hlam using 1
        push_cast; ring
      exact quad_hurwitz hb_pos hc_pos hlam'
    · unfold torusHopfCharPoly
      rw [hcrit_zero]
      have hsqc : ((Real.sqrt (-q * J0) : ℂ) ^ 2) = -(q : ℂ) * (J0 : ℂ) := by
        have : ((Real.sqrt (-q * J0) : ℂ) ^ 2) = ((-q * J0 : ℝ) : ℂ) := by exact_mod_cast hsq
        rw [this]; push_cast; ring
      push_cast
      linear_combination (-(q : ℂ) * (J0 : ℂ)) * Complex.I_sq + Complex.I ^ 2 * hsqc
    · unfold torusHopfCharPoly
      rw [hcrit_zero]
      have hsqc : ((Real.sqrt (-q * J0) : ℂ) ^ 2) = -(q : ℂ) * (J0 : ℂ) := by
        have : ((Real.sqrt (-q * J0) : ℂ) ^ 2) = ((-q * J0 : ℝ) : ℂ) := by exact_mod_cast hsq
        rw [this]; push_cast; ring
      push_cast
      linear_combination (-(q : ℂ) * (J0 : ℂ)) * Complex.I_sq + Complex.I ^ 2 * hsqc
    · intro hgt
      have hb_neg : 1 - q * J0 - g * H0 < 0 := by
        unfold torusHopfGCrit at hgt
        have := (div_lt_iff₀ hH0).mp hgt
        linarith
      obtain ⟨lam, hroot, hre⟩ := quad_unstable_root (b := 1 - q * J0 - g * H0) (c := -q * J0) hb_neg
      refine ⟨lam, ?_, hre⟩
      unfold torusHopfCharPoly
      convert hroot using 1
      push_cast; ring
  · intro b q hb
    have hb1 : 0 < 1 + b := by linarith
    constructor
    · unfold torusHopfGCrit torusHopfGCritTrunc
      ring
    · unfold torusHopfGCritTrunc torusGCritStar
      field_simp [hb1.ne']

end

end BioProblems.NeuralFieldAdaptationPhaseReduction
