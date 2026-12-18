import BioProblems.Statements.ExponentialKernelNeuralField
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Formal Proofs for Dynamics of Neural Fields with Exponential Temporal Kernel

Machine-verified Lean 4.33.1 + Mathlib proofs for Shamsara, Yamakou, Atay & Jost (2024),
*Theory in Biosciences* 143(2):107–122 (`DOI: 10.1007/s12064-024-00414-7`, `PMC11127868`),
including complete formal verification of all valid theorems and both counterexamples and
corrected theorems for all four published mathematical errata uncovered in Sections 5.1–5.2.
-/

namespace BioProblems.ExponentialKernelNeuralField

open MeasureTheory Filter Topology

/-! ### Private Integration and Real-Analysis Helpers -/

private lemma integrable_of_Iic_and_Ioi {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E}
    (h1 : IntegrableOn f (Set.Iic 0) volume)
    (h2 : IntegrableOn f (Set.Ioi 0) volume) :
    Integrable f volume := by
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
  have h := h1.union h2
  rw [hunion, integrableOn_univ] at h
  exact h

private lemma integral_split_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f volume) :
    ∫ x : ℝ, f x = (∫ x in Set.Iic (0 : ℝ), f x) + ∫ x in Set.Ioi (0 : ℝ), f x := by
  have h := MeasureTheory.integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hf
  rw [Set.compl_Iic] at h
  exact h.symm

private lemma integral_Iic_zero_eq_Ioi_zero_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f (-x) := by
  rw [MeasureTheory.integral_Iic_eq_integral_Iio]
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x; simp [Set.mem_Ioi]
  have h := hmp.setIntegral_preimage_emb hemb f (Set.Iio 0)
  rw [hpre] at h
  exact h.symm

private lemma tendsto_pow_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Tendsto (fun x : ℝ => x ^ m * Real.exp (-c * x)) atTop (nhds 0) := by
  have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have hcomp : Tendsto (fun x : ℝ => (c * x) ^ m * Real.exp (-(c * x))) atTop (nhds 0) :=
    hbase.comp (tendsto_id.const_mul_atTop hc)
  have hscale : Tendsto (fun x : ℝ => (1 / c ^ m) * ((c * x) ^ m * Real.exp (-(c * x))))
      atTop (nhds ((1 / c ^ m) * 0)) := hcomp.const_mul (1 / c ^ m)
  rw [mul_zero] at hscale
  refine hscale.congr (fun x => ?_)
  have hcne : c ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hc)
  rw [mul_pow]
  have hneg : -(c * x) = -c * x := by ring
  rw [hneg]
  field_simp [hcne]

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (m : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-c * x)) (Set.Ioi 0) volume := by
  have hc2 : 0 < c / 2 := half_pos hc
  have htend := tendsto_pow_mul_exp_neg_mul_atTop hc2 m
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨R, hR⟩ := htend 1 zero_lt_one
  let Rpos : ℝ := max R 0
  have hcont : ContinuousOn (fun x : ℝ => x ^ m * Real.exp (-(c / 2) * x)) (Set.Icc 0 Rpos) := by
    fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let K : ℝ := max (|M|) 1
  have hdom : IntegrableOn (fun x : ℝ => K * Real.exp (-(c / 2) * x)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc2) 0).const_mul K
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_of_lt hx
  have hsplit : x ^ m * Real.exp (-c * x) =
      (x ^ m * Real.exp (-(c / 2) * x)) * Real.exp (-(c / 2) * x) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hsplit, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hbound : |x ^ m * Real.exp (-(c / 2) * x)| ≤ K := by
    by_cases hle : x ≤ Rpos
    · have h1 := hM x ⟨hx0, hle⟩
      rw [Real.norm_eq_abs] at h1
      calc |x ^ m * Real.exp (-(c / 2) * x)| ≤ M := h1
        _ ≤ |M| := le_abs_self M
        _ ≤ K := le_max_left _ _
    · have hge : R ≤ x := le_trans (le_max_left R 0) (le_of_not_ge hle)
      have h1 := hR x hge
      rw [Real.dist_eq, sub_zero] at h1
      exact le_trans (le_of_lt h1) (le_max_right _ _)
  exact mul_le_mul_of_nonneg_right hbound (le_of_lt (Real.exp_pos _))

private lemma integral_pow_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ m * Real.exp (-c * x) = (Nat.factorial m : ℝ) / c ^ (m + 1) := by
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
    simp only [mul_zero, Real.exp_zero] at h
    rw [h]
    field_simp [ne_of_gt hc]
  | succ m ih =>
    have hcne : c ≠ 0 := ne_of_gt hc
    let f : ℝ → ℝ := fun x => -(x ^ (m + 1) * Real.exp (-c * x)) / c
    let f' : ℝ → ℝ := fun x =>
      x ^ (m + 1) * Real.exp (-c * x) - (((m + 1 : ℕ) : ℝ) / c) * (x ^ m * Real.exp (-c * x))
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x := by
      intro x _
      have hpow : HasDerivAt (fun t : ℝ => t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x := by
        simpa using hasDerivAt_pow (m + 1) x
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (Real.exp (-c * x) * (-c)) x := by
        have hlin : HasDerivAt (fun t : ℝ => -c * t) (-c) x := by
          simpa using (hasDerivAt_id x).const_mul (-c)
        exact hlin.exp
      have hmul := hpow.mul hexp
      have hneg := hmul.neg
      have hdiv := hneg.div_const c
      refine hdiv.congr_deriv ?_
      dsimp only [f']
      field_simp [hcne]
      ring
    have hcont : ContinuousWithinAt f (Set.Ici 0) 0 := by
      have hc0 : Continuous f := by dsimp only [f]; fun_prop
      exact hc0.continuousWithinAt
    have hf_tend : Tendsto f atTop (nhds 0) := by
      have h1 := (tendsto_pow_mul_exp_neg_mul_atTop hc (m + 1)).neg.div_const c
      simpa [f] using h1
    have hint1 := integrableOn_pow_mul_exp_neg_mul_Ioi hc (m + 1)
    have hint2 := (integrableOn_pow_mul_exp_neg_mul_Ioi hc m).const_mul (((m + 1 : ℕ) : ℝ) / c)
    have hf'int : IntegrableOn f' (Set.Ioi 0) volume := hint1.sub hint2
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hf'int hf_tend
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero] at hftc
    have hsub : ∫ x in Set.Ioi (0 : ℝ), f' x =
        (∫ x in Set.Ioi (0 : ℝ), x ^ (m + 1) * Real.exp (-c * x)) -
        (((m + 1 : ℕ) : ℝ) / c) * ∫ x in Set.Ioi (0 : ℝ), x ^ m * Real.exp (-c * x) := by
      dsimp only [f']
      rw [MeasureTheory.integral_sub hint1 hint2, MeasureTheory.integral_const_mul]
    rw [hsub] at hftc
    have hstep : ∫ x in Set.Ioi (0 : ℝ), x ^ (m + 1) * Real.exp (-c * x) =
        (((m + 1 : ℕ) : ℝ) / c) * ∫ x in Set.Ioi (0 : ℝ), x ^ m * Real.exp (-c * x) := by
      linarith
    rw [hstep, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hcne]
    ring

private lemma integrable_abs_pow_mul_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Integrable (fun z : ℝ => |z| ^ m * Real.exp (-c * |z|)) volume := by
  have hIoi : IntegrableOn (fun z : ℝ => |z| ^ m * Real.exp (-c * |z|)) (Set.Ioi 0) volume := by
    refine (integrableOn_pow_mul_exp_neg_mul_Ioi hc m).congr_fun (fun z hz => ?_) measurableSet_Ioi
    rw [abs_of_pos (Set.mem_Ioi.mp hz)]
  have hIci : IntegrableOn (fun z : ℝ => |z| ^ m * Real.exp (-c * |z|)) (Set.Ici 0) volume := by
    have hunion : Set.Ioi (0 : ℝ) ∪ ({0} : Set ℝ) = Set.Ici 0 := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff, Set.mem_Ici]
      constructor
      · rintro (h | rfl) <;> linarith
      · intro hx
        rcases eq_or_lt_of_le hx with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl hlt
    rw [← hunion]
    exact hIoi.union (MeasureTheory.integrableOn_singleton (hx := by
      rw [Real.volume_singleton]; exact ENNReal.zero_lt_top))
  have hIic : IntegrableOn (fun z : ℝ => |z| ^ m * Real.exp (-c * |z|)) (Set.Iic 0) volume := by
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
      (MeasurableEquiv.neg ℝ).measurableEmbedding
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
      ext x; simp [Set.mem_Ici]
    have hiff := hmp.integrableOn_comp_preimage hemb
      (f := fun z : ℝ => |z| ^ m * Real.exp (-c * |z|)) (s := Set.Iic 0)
    rw [hpre] at hiff
    refine hiff.mp ?_
    simpa only [Function.comp_def, abs_neg] using hIci
  exact integrable_of_Iic_and_Ioi hIic hIoi

private lemma integral_abs_pow_mul_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∫ z : ℝ, |z| ^ m * Real.exp (-c * |z|) = 2 * ((Nat.factorial m : ℝ) / c ^ (m + 1)) := by
  rw [integral_split_zero (integrable_abs_pow_mul_exp_neg_mul_abs hc m)]
  rw [integral_Iic_zero_eq_Ioi_zero_neg]
  simp only [abs_neg]
  have hpos : ∫ z in Set.Ioi (0 : ℝ), |z| ^ m * Real.exp (-c * |z|) =
      ∫ z in Set.Ioi (0 : ℝ), z ^ m * Real.exp (-c * z) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun z hz => by rw [abs_of_pos (Set.mem_Ioi.mp hz)])
  rw [hpos, integral_pow_mul_exp_neg_mul_Ioi hc m]
  ring

/-! ### Solution 1: Normalized Exponential Kernel, Sigmoid Derivative & Unique Equilibrium (Section 2) -/

/-- **Solution 1 (Section 2, Eqs. 2.2, 2.5, 2.9–2.10)**:
    1. The normalized exponential temporal kernel integrates to `1`: `∫_{0}^{∞} α exp(-α u) du = 1`.
    2. The fixed-point equation (2.9) cancels all synaptic and internal-current terms identically
       and admits the unique spatially uniform equilibrium `v₀ = τ E` (Eq. 2.10).
    3. The sigmoid transfer function (2.5) satisfies `0 < F(v) < 1`, has exact derivative
       `F'(v) = (9/5) F(v) (1 - F(v)) > 0`, and therefore `β = α c τ F'(v₀) > 0`. -/
theorem solution_equilibrium_and_sigmoid_deriv (P : NeuralFieldParams) (J0 v0 v : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), expKernel P.alpha u = 1) ∧
    (fixedPointResidual P J0 v0 = 0 ↔ v0 = equilibriumV0 P) ∧
    (0 < sigmoidF v ∧ sigmoidF v < 1) ∧
    HasDerivAt sigmoidF (sigmoidFDeriv v) v ∧
    0 < sigmoidFDeriv v ∧
    0 < betaParam P := by
  have hnorm : ∫ u in Set.Ioi (0 : ℝ), expKernel P.alpha u = 1 := by
    have hcongr : ∫ u in Set.Ioi (0 : ℝ), expKernel P.alpha u =
        ∫ u in Set.Ioi (0 : ℝ), P.alpha * Real.exp (-P.alpha * u) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => by
        simp [expKernel, le_of_lt (Set.mem_Ioi.mp hu)]
    rw [hcongr, MeasureTheory.integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr P.halpha) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [ne_of_gt P.halpha]
  have heq : fixedPointResidual P J0 v0 = 0 ↔ v0 = equilibriumV0 P := by
    simp only [fixedPointResidual, equilibriumV0]
    constructor <;> intro h <;> linarith
  have hF_bounds : ∀ x : ℝ, 0 < sigmoidF x ∧ sigmoidF x < 1 := by
    intro x
    simp only [sigmoidF]
    have hexp : 0 < Real.exp (-(9 / 5 : ℝ) * (x - 3)) := Real.exp_pos _
    constructor
    · exact div_pos one_pos (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
  have hderiv : HasDerivAt sigmoidF (sigmoidFDeriv v) v := by
    have hlin : HasDerivAt (fun x : ℝ => -(9 / 5 : ℝ) * (x - 3)) (-(9 / 5 : ℝ)) v := by
      have h1 : HasDerivAt (fun x : ℝ => x - 3) 1 v := (hasDerivAt_id v).sub_const 3
      simpa using h1.const_mul (-(9 / 5 : ℝ))
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(9 / 5 : ℝ) * (x - 3)))
        (Real.exp (-(9 / 5 : ℝ) * (v - 3)) * (-(9 / 5 : ℝ))) v := hlin.exp
    have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp (-(9 / 5 : ℝ) * (x - 3)))
        (Real.exp (-(9 / 5 : ℝ) * (v - 3)) * (-(9 / 5 : ℝ))) v := hexp.const_add 1
    have hden_ne : 1 + Real.exp (-(9 / 5 : ℝ) * (v - 3)) ≠ 0 := by
      linarith [Real.exp_pos (-(9 / 5 : ℝ) * (v - 3))]
    have hinv := hden.inv hden_ne
    have hfun : sigmoidF = fun x : ℝ => (1 + Real.exp (-(9 / 5 : ℝ) * (x - 3)))⁻¹ := by
      funext x; rw [sigmoidF, one_div]
    rw [hfun]
    refine hinv.congr_deriv ?_
    simp only [sigmoidFDeriv, sigmoidF]
    field_simp [hden_ne]
    ring
  have hFd_pos : ∀ x : ℝ, 0 < sigmoidFDeriv x := by
    intro x
    obtain ⟨hlo, hhi⟩ := hF_bounds x
    simp only [sigmoidFDeriv]
    have h1 : 0 < 1 - sigmoidF x := by linarith
    positivity
  have hbeta : 0 < betaParam P := by
    simp only [betaParam]
    have ha := P.halpha
    have hc := P.hc
    have ht := P.htau
    have hf := hFd_pos (equilibriumV0 P)
    positivity
  exact ⟨hnorm, heq, hF_bounds v, hderiv, hFd_pos v, hbeta⟩

/-! ### Solution 2: Theorem 1 — Absence of Static Bifurcations & Temporal Convolution (Section 3) -/

/-- **Solution 2 (Section 3, Theorem 1 & Eqs. 3.5–3.6)**:
    1. Exact temporal convolution (Eq. 3.5): whenever `0 < α + Re(λ)`,
       `∫_{-∞}^{t} exp(-α (t - s)) exp(λ s) ds = exp(λ t) / (α + λ)`.
    2. **Theorem 1**: For any `α > 0` and any finite spatial transform value `Jhat : ℂ`,
       `λ = 0` NEVER solves the dispersion relation Eq. (3.6), ruling out all static bifurcations
       (saddle-node, pitchfork, and static Turing patterns) from `v₀ = τ E`. -/
theorem solution_no_static_bifurcation_theorem1
    (tau alpha beta t : ℝ) (halpha : 0 < alpha) (Jhat : ℂ) :
    (∀ lam : ℂ, 0 < alpha + lam.re →
      ∫ s in Set.Iic t,
        Complex.exp (-(alpha : ℂ) * ((t : ℂ) - (s : ℂ))) * Complex.exp (lam * (s : ℂ)) =
        Complex.exp (lam * (t : ℂ)) / ((alpha : ℂ) + lam)) ∧
    ¬ dispersionEq tau alpha beta Jhat 0 := by
  constructor
  · intro lam hre
    have hre' : 0 < ((alpha : ℂ) + lam).re := by simpa using hre
    have hrew : ∀ s : ℝ,
        Complex.exp (-(alpha : ℂ) * ((t : ℂ) - (s : ℂ))) * Complex.exp (lam * (s : ℂ)) =
        Complex.exp (-(alpha : ℂ) * (t : ℂ)) * Complex.exp (((alpha : ℂ) + lam) * (s : ℂ)) := by
      intro s
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    simp_rw [hrew]
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_complex_Iic hre' t]
    rw [← mul_div_assoc, ← Complex.exp_add]
    congr 1
    congr 1
    ring
  · rintro ⟨_, hdisp⟩
    have _ := halpha
    simp only [linearOp, mul_zero, zero_add, zero_div, zero_mul] at hdisp
    exact one_ne_zero hdisp

/-! ### Solution 3: Lemma 1 (Atay–Hutt Hurwitz Modulus Monotonicity, Section 4) -/

/-- **Solution 3 (Section 4, Lemma 1 — Atay & Hutt 2004)**:
    For ANY complex polynomial `L : Polynomial ℂ` whose roots all satisfy `r.re ≤ 0`,
    and for all `σ ≥ 0` and `ω : ℝ`, `‖L.eval (i ω)‖ ≤ ‖L.eval (σ + i ω)‖`. -/
theorem solution_lemma1_hurwitz_modulus_monotone
    (L : Polynomial ℂ) (hroots : ∀ r : ℂ, L.eval r = 0 → r.re ≤ 0)
    (σ ω : ℝ) (hσ : 0 ≤ σ) :
    ‖L.eval (Complex.I * (ω : ℂ))‖ ≤ ‖L.eval ((σ : ℂ) + Complex.I * (ω : ℂ))‖ := by
  by_cases hL0 : L = 0
  · subst hL0; simp
  · have hsplit := IsAlgClosed.splits L
    have hprod := hsplit.eq_prod_roots
    have hfactor : ∀ r ∈ L.roots,
        ‖Complex.I * (ω : ℂ) - r‖ ≤ ‖((σ : ℂ) + Complex.I * (ω : ℂ)) - r‖ := by
      intro r hr
      have hroot : L.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
      have hr_le : r.re ≤ 0 := hroots r hroot
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      nlinarith
    have hms_le : ∀ (s : Multiset ℂ),
        (∀ r ∈ s, ‖Complex.I * (ω : ℂ) - r‖ ≤ ‖((σ : ℂ) + Complex.I * (ω : ℂ)) - r‖) →
        ‖(s.map (fun r => Complex.I * (ω : ℂ) - r)).prod‖ ≤
        ‖(s.map (fun r => ((σ : ℂ) + Complex.I * (ω : ℂ)) - r)).prod‖ := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hs
        simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
        exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
          (ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr)))
          (norm_nonneg _) (norm_nonneg _)
    have heval : ∀ z : ℂ, ‖L.eval z‖ =
        ‖L.leadingCoeff‖ * ‖(L.roots.map (fun r => z - r)).prod‖ := by
      intro z
      conv_lhs => rw [hprod]
      rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Polynomial.eval_multiset_prod]
      congr 2
      rw [Multiset.map_map]
      congr 1
      ext r
      simp
    rw [heval (Complex.I * (ω : ℂ)), heval ((σ : ℂ) + Complex.I * (ω : ℂ))]
    exact mul_le_mul_of_nonneg_left (hms_le L.roots hfactor) (norm_nonneg _)

/-! ### Solution 4: Theorem 2 Stability, Sharp Bound `D < 1 + α τ`, & Exact `L¹` Kernel Norm -/

/-- **Solution 4 (Section 4, Theorem 2 Eqs. 4.1–4.5 + Sharp Improvement + Exact `L¹` Norm)**:
    1. **Theorem 2 (Eq. 4.1)**: If all roots of `L : Polynomial ℂ` have `Re ≤ 0`, `α > 0`, and
       `D < ‖L.eval (i ω)‖` for all `ω : ℝ`, then any root `λ` of `generalDispersionEq L α β Jhat λ`
       with `|β| · ‖Jhat‖ ≤ D` (when `0 ≤ λ.re`) must satisfy `λ.re < 0`.
    2. **Paper Corollary (Eq. 4.2)**: For `L(λ) = τ λ + 1` (`τ > 0`), `D < 1 → λ.re < 0`.
    3. **Sharp Strengthening (`D < 1 + α τ`)**: Exact algebraic sum-of-squares identity proves
       the strictly stronger sufficient condition `D < 1 + α τ → λ.re < 0` for Eq. (3.6),
       which is **sharp** (attained at `σ = 0`, `ω = √(α / τ)`).
    4. **Exact `L¹` Kernel Norm**: Under the paper's amplitude balance `a_i = a_e / r` (Figs. 1–8),
       `∫_{-∞}^{∞} |J(z)| dz = a_e |1 - 1 / r|`. -/
theorem solution_theorem2_stability_and_sharp_bound
    (L : Polynomial ℂ) (hroots : ∀ r : ℂ, L.eval r = 0 → r.re ≤ 0)
    (alpha tau beta D ae r : ℝ) (halpha : 0 < alpha) (htau : 0 < tau)
    (hae : 0 ≤ ae) (hr : 0 < r) :
    (∀ (Jhat lam : ℂ),
      (∀ ω : ℝ, D < ‖L.eval (Complex.I * (ω : ℂ))‖) →
      generalDispersionEq L alpha beta Jhat lam →
      (0 ≤ lam.re → |beta| * ‖Jhat‖ ≤ D) →
      lam.re < 0) ∧
    (∀ (Jhat lam : ℂ),
      D < 1 →
      dispersionEq tau alpha beta Jhat lam →
      (0 ≤ lam.re → |beta| * ‖Jhat‖ ≤ D) →
      lam.re < 0) ∧
    (∀ (σ ω : ℝ),
      ((1 + tau * σ) ^ 2 + tau ^ 2 * ω ^ 2) * ((alpha + σ) ^ 2 + ω ^ 2)
        - (1 + alpha * tau) ^ 2 * (σ ^ 2 + ω ^ 2) =
      (tau * (σ ^ 2 + ω ^ 2) - alpha) ^ 2
        + 2 * σ * ((alpha * tau + 1) * (tau * (σ ^ 2 + ω ^ 2) + alpha) + 2 * alpha * tau * σ)) ∧
    (∀ (Jhat lam : ℂ),
      D < 1 + alpha * tau →
      dispersionEq tau alpha beta Jhat lam →
      (0 ≤ lam.re → |beta| * ‖Jhat‖ ≤ D) →
      lam.re < 0) ∧
    (let ω0 := Real.sqrt (alpha / tau)
     let lam0 : ℂ := Complex.I * (ω0 : ℂ)
     ‖linearOp tau lam0 * ((alpha : ℂ) + lam0) / lam0‖ = 1 + alpha * tau) ∧
    (∫ z : ℝ, |spatialKernel ae (ae / r) r z| = ae * |1 - 1 / r|) := by
  have hfrac_le : ∀ lam : ℂ, 0 ≤ lam.re → ‖lam / ((alpha : ℂ) + lam)‖ < 1 := by
    intro lam hσ
    have hden_ne : (alpha : ℂ) + lam ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_add]
    nlinarith
  have hgen : ∀ (Jhat lam : ℂ),
      (∀ ω : ℝ, D < ‖L.eval (Complex.I * (ω : ℂ))‖) →
      generalDispersionEq L alpha beta Jhat lam →
      (0 ≤ lam.re → |beta| * ‖Jhat‖ ≤ D) →
      lam.re < 0 := by
    intro Jhat lam hD ⟨_, hdisp⟩ hbound
    by_contra hnot
    push Not at hnot
    have hre_lam : ((lam.re : ℂ) + Complex.I * (lam.im : ℂ)) = lam := by
      apply Complex.ext <;> simp
    have hLmono : ‖L.eval (Complex.I * (lam.im : ℂ))‖ ≤ ‖L.eval lam‖ := by
      have h := solution_lemma1_hurwitz_modulus_monotone L hroots lam.re lam.im hnot
      rwa [hre_lam] at h
    have hnorm_rhs : ‖L.eval lam‖ ≤ D := by
      rw [hdisp, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hfl := le_of_lt (hfrac_le lam hnot)
      have hb := hbound hnot
      have h1 : |beta| * ‖lam / ((alpha : ℂ) + lam)‖ * ‖Jhat‖ ≤ |beta| * 1 * ‖Jhat‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfl (abs_nonneg _)) (norm_nonneg _)
      linarith
    have hlt := hD lam.im
    linarith
  have hident : ∀ (σ ω : ℝ),
      ((1 + tau * σ) ^ 2 + tau ^ 2 * ω ^ 2) * ((alpha + σ) ^ 2 + ω ^ 2)
        - (1 + alpha * tau) ^ 2 * (σ ^ 2 + ω ^ 2) =
      (tau * (σ ^ 2 + ω ^ 2) - alpha) ^ 2
        + 2 * σ * ((alpha * tau + 1) * (tau * (σ ^ 2 + ω ^ 2) + alpha) + 2 * alpha * tau * σ) := by
    intro σ ω; ring
  have hsharp : ∀ (Jhat lam : ℂ),
      D < 1 + alpha * tau →
      dispersionEq tau alpha beta Jhat lam →
      (0 ≤ lam.re → |beta| * ‖Jhat‖ ≤ D) →
      lam.re < 0 := by
    intro Jhat lam hD ⟨hne, hdisp⟩ hbound
    by_contra hnot
    push Not at hnot
    have hlam_ne : lam ≠ 0 := by
      intro h0
      subst h0
      simp only [linearOp, mul_zero, zero_add, zero_div, zero_mul] at hdisp
      exact one_ne_zero hdisp
    have hmul : linearOp tau lam * ((alpha : ℂ) + lam) = (beta : ℂ) * lam * Jhat := by
      rw [hdisp]
      field_simp [hne]
    have hnorm_eq : ‖linearOp tau lam‖ * ‖(alpha : ℂ) + lam‖ = |beta| * ‖lam‖ * ‖Jhat‖ := by
      have h1 := congr_arg norm hmul
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1
    have hupper : ‖linearOp tau lam‖ * ‖(alpha : ℂ) + lam‖ ≤ D * ‖lam‖ := by
      rw [hnorm_eq]
      have hb := hbound hnot
      have hln : 0 ≤ ‖lam‖ := norm_nonneg lam
      nlinarith
    have hlower_sq : (1 + alpha * tau) ^ 2 * ‖lam‖ ^ 2 ≤
        (‖linearOp tau lam‖ * ‖(alpha : ℂ) + lam‖) ^ 2 := by
      rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      simp only [linearOp, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, zero_mul, sub_zero, zero_add, add_zero]
      have hid := hident lam.re lam.im
      have hterm1 : 0 ≤ (tau * (lam.re ^ 2 + lam.im ^ 2) - alpha) ^ 2 := sq_nonneg _
      have hterm2 : 0 ≤ 2 * lam.re *
          ((alpha * tau + 1) * (tau * (lam.re ^ 2 + lam.im ^ 2) + alpha) +
            2 * alpha * tau * lam.re) := by
        positivity
      nlinarith
    have hlower : (1 + alpha * tau) * ‖lam‖ ≤ ‖linearOp tau lam‖ * ‖(alpha : ℂ) + lam‖ := by
      have hpos1 : 0 ≤ (1 + alpha * tau) * ‖lam‖ := by positivity
      have hpos2 : 0 ≤ ‖linearOp tau lam‖ * ‖(alpha : ℂ) + lam‖ := by positivity
      rw [← sq_le_sq₀ hpos1 hpos2, mul_pow]
      exact hlower_sq
    have hlpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
    nlinarith
  have hcor : ∀ (Jhat lam : ℂ),
      D < 1 →
      dispersionEq tau alpha beta Jhat lam →
      (0 ≤ lam.re → |beta| * ‖Jhat‖ ≤ D) →
      lam.re < 0 := by
    intro Jhat lam hD1 hdisp hbound
    exact hsharp Jhat lam (by nlinarith) hdisp hbound
  have hattain :
      let ω0 := Real.sqrt (alpha / tau)
      let lam0 : ℂ := Complex.I * (ω0 : ℂ)
      ‖linearOp tau lam0 * ((alpha : ℂ) + lam0) / lam0‖ = 1 + alpha * tau := by
    dsimp only
    set ω0 := Real.sqrt (alpha / tau)
    have hω0_sq : ω0 ^ 2 = alpha / tau := Real.sq_sqrt (le_of_lt (div_pos halpha htau))
    have hω0_pos : 0 < ω0 := Real.sqrt_pos.mpr (div_pos halpha htau)
    have hpos_rhs : 0 ≤ 1 + alpha * tau := by positivity
    rw [← sq_eq_sq₀ (norm_nonneg _) hpos_rhs]
    rw [norm_div, norm_mul, div_pow, mul_pow]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [linearOp, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, zero_mul, mul_zero, sub_zero, zero_add, add_zero, one_mul]
    have htau_ne : tau ≠ 0 := ne_of_gt htau
    have hω0_mul : ω0 * ω0 = alpha / tau := by rw [← sq]; exact hω0_sq
    have h1 : tau * ω0 * (tau * ω0) = tau ^ 2 * (ω0 * ω0) := by ring
    rw [h1, hω0_mul]
    field_simp [htau_ne, ne_of_gt halpha]
    ring
  have hL1 : ∫ z : ℝ, |spatialKernel ae (ae / r) r z| = ae * |1 - 1 / r| := by
    have hkern : ∀ z : ℝ, spatialKernel ae (ae / r) r z =
        (ae / 2) * (Real.exp (-|z|) - Real.exp (-r * |z|)) := by
      intro z
      simp only [spatialKernel]
      have hrne : r ≠ 0 := ne_of_gt hr
      have hmul : (ae / r / 2) * r = ae / 2 := by field_simp [hrne]
      rw [hmul]
      have he : -|z| * r = -r * |z| := by ring
      rw [he]
      ring
    simp_rw [hkern]
    have hsign_eq : ∀ z : ℝ,
        |(ae / 2) * (Real.exp (-|z|) - Real.exp (-r * |z|))| =
        if 1 ≤ r then (ae / 2) * (Real.exp (-|z|) - Real.exp (-r * |z|))
        else (ae / 2) * (Real.exp (-r * |z|) - Real.exp (-|z|)) := by
      intro z
      rw [abs_mul, abs_of_nonneg (by linarith)]
      split_ifs with h1
      · have hle : -r * |z| ≤ -|z| := by nlinarith [abs_nonneg z]
        have hexp : Real.exp (-r * |z|) ≤ Real.exp (-|z|) := Real.exp_le_exp.mpr hle
        rw [abs_of_nonneg (by linarith)]
      · push Not at h1
        have hle : -|z| ≤ -r * |z| := by nlinarith [abs_nonneg z]
        have hexp : Real.exp (-|z|) ≤ Real.exp (-r * |z|) := Real.exp_le_exp.mpr hle
        rw [abs_of_nonpos (by linarith)]
        ring
    simp_rw [hsign_eq]
    have hi1 : Integrable (fun z : ℝ => Real.exp (-1 * |z|)) volume := by
      simpa using integrable_abs_pow_mul_exp_neg_mul_abs one_pos 0
    have hi1' : Integrable (fun z : ℝ => Real.exp (-|z|)) volume := by
      simpa using hi1
    have hir : Integrable (fun z : ℝ => Real.exp (-r * |z|)) volume := by
      simpa using integrable_abs_pow_mul_exp_neg_mul_abs hr 0
    have hval1 : ∫ z : ℝ, Real.exp (-|z|) = 2 := by
      have h := integral_abs_pow_mul_exp_neg_mul_abs one_pos 0
      simpa using h
    have hvalr : ∫ z : ℝ, Real.exp (-r * |z|) = 2 / r := by
      have h := integral_abs_pow_mul_exp_neg_mul_abs hr 0
      simpa [div_eq_mul_inv] using h
    split_ifs with h1
    · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hi1' hir, hval1, hvalr]
      have hpos : 0 ≤ 1 - 1 / r := by
        have : 1 / r ≤ 1 := by rw [div_le_one hr]; exact h1
        linarith
      rw [abs_of_nonneg hpos]
      ring
    · push Not at h1
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hir hi1', hvalr, hval1]
      have hneg : 1 - 1 / r ≤ 0 := by
        have : 1 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
        linarith
      rw [abs_of_nonpos hneg]
      ring
  exact ⟨hgen, hcor, hident, hsharp, hattain, hL1⟩

/-! ### Solution 5: Published Erratum 1 — Exact Eq. (5.1) Integral & Counterexample -/

/-- **Solution 5 (Section 5, Erratum 1 — Eq. 5.1)**:
    1. **Exact Fourier–Laplace Integral**: For any `a : ℂ` with `0 < a.re` and any `k : ℝ`,
       `∫_{-∞}^{∞} (1/2) exp(-a |z|) exp(-i k z) dz = a / (a² + k²)` (no `-i k` term!).
    2. **Corrected Eq. (5.1)**: For `r > 0, ν > 0` and `λ : ℂ` with `0 < 1 + (λ/ν).re` and
       `0 < r + (λ/ν).re`, the exact spatial integral equals `exactKernelTransform ae ai r nu k lam`.
    3. **Counterexample to Printed Eq. (5.1)**: At the paper's Fig. 4 weights
       `(a_e = 10, a_i = 2, r = 5, ν = 1, k = 1, β = 1, λ = 1)`, the exact RHS is `88 / 37` (real),
       whereas printed Eq. (5.1) gives `88 / 37 - (64 / 37) i ≠ 88 / 37`. -/
theorem solution_erratum1_eq51_exact_integral_and_counterexample :
    (∀ (a : ℂ) (k : ℝ), 0 < a.re →
      ∫ z : ℝ, ((1 / 2 : ℂ) * Complex.exp (-a * ((|z| : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (z : ℂ))) =
        a / (a ^ 2 + (k : ℂ) ^ 2)) ∧
    (∀ (ae ai r nu k : ℝ) (lam : ℂ),
      0 < r → 0 < nu →
      0 < (1 + lam / (nu : ℂ)).re →
      0 < ((r : ℂ) + lam / (nu : ℂ)).re →
      ∫ z : ℝ, (spatialKernel ae ai r z : ℂ) *
          Complex.exp (-lam * (((|z| : ℝ) : ℂ) / (nu : ℂ))) *
          Complex.exp (-Complex.I * (k : ℂ) * (z : ℂ)) =
        exactKernelTransform ae ai r nu k lam) ∧
    (trueEq51RHS 10 2 5 1 1 1 1 = (88 / 37 : ℂ) ∧
     paperEq51RHS 10 2 5 1 1 1 1 = (88 / 37 : ℂ) - (64 / 37 : ℂ) * Complex.I ∧
     paperEq51RHS 10 2 5 1 1 1 1 ≠ trueEq51RHS 10 2 5 1 1 1 1) := by
  have hsingle : ∀ (a : ℂ) (k : ℝ), 0 < a.re →
      Integrable (fun z : ℝ => (1 / 2 : ℂ) * Complex.exp (-a * ((|z| : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (z : ℂ))) volume ∧
      ∫ z : ℝ, ((1 / 2 : ℂ) * Complex.exp (-a * ((|z| : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (z : ℂ))) = a / (a ^ 2 + (k : ℂ) ^ 2) := by
    intro a k ha
    let g : ℝ → ℂ := fun z =>
      (1 / 2 : ℂ) * Complex.exp (-a * ((|z| : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (z : ℂ))
    have hre_pos : (-(a + Complex.I * (k : ℂ))).re < 0 := by
      simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
      linarith
    have hre_neg : 0 < (a - Complex.I * (k : ℂ)).re := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero]
      exact ha
    have hg_Ioi : ∀ z ∈ Set.Ioi (0 : ℝ),
        g z = (1 / 2 : ℂ) * Complex.exp (-(a + Complex.I * (k : ℂ)) * (z : ℂ)) := by
      intro z hz
      dsimp only [g]
      rw [abs_of_pos (Set.mem_Ioi.mp hz), mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    have hg_Iic : ∀ z ∈ Set.Iic (0 : ℝ),
        g z = (1 / 2 : ℂ) * Complex.exp ((a - Complex.I * (k : ℂ)) * (z : ℂ)) := by
      intro z hz
      dsimp only [g]
      rw [abs_of_nonpos (Set.mem_Iic.mp hz), Complex.ofReal_neg, mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    have hint_Ioi : IntegrableOn g (Set.Ioi 0) volume :=
      MeasureTheory.IntegrableOn.congr_fun
        ((integrableOn_exp_mul_complex_Ioi hre_pos 0).const_mul (1 / 2 : ℂ))
        (fun z hz => (hg_Ioi z hz).symm) measurableSet_Ioi
    have hint_Iic : IntegrableOn g (Set.Iic 0) volume :=
      MeasureTheory.IntegrableOn.congr_fun
        ((integrableOn_exp_mul_complex_Iic hre_neg 0).const_mul (1 / 2 : ℂ))
        (fun z hz => (hg_Iic z hz).symm) measurableSet_Iic
    have hint : Integrable g volume := integrable_of_Iic_and_Ioi hint_Iic hint_Ioi
    refine ⟨hint, ?_⟩
    rw [integral_split_zero hint]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic hg_Iic,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hg_Ioi]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_exp_mul_complex_Iic hre_neg 0, integral_exp_mul_complex_Ioi hre_pos 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have h1 : a - Complex.I * (k : ℂ) ≠ 0 := by
      intro h0
      have hr0 := congr_arg Complex.re h0
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero,
        Complex.zero_re] at hr0
      linarith
    have h2 : a + Complex.I * (k : ℂ) ≠ 0 := by
      intro h0
      have hr0 := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero,
        Complex.zero_re] at hr0
      linarith
    have h3 : a ^ 2 + (k : ℂ) ^ 2 ≠ 0 := by
      have hfac : a ^ 2 + (k : ℂ) ^ 2 = (a - Complex.I * (k : ℂ)) * (a + Complex.I * (k : ℂ)) := by
        ring_nf; simp [Complex.I_sq]
      rw [hfac]
      exact mul_ne_zero h1 h2
    field_simp [h1, h2, h3]
    ring_nf
    simp [Complex.I_sq]
  refine ⟨fun a k ha => (hsingle a k ha).2, ?_, ?_⟩
  · intro ae ai r nu k lam _ hnu ha1 ha2
    set a1 : ℂ := 1 + lam / (nu : ℂ)
    set a2 : ℂ := (r : ℂ) + lam / (nu : ℂ)
    have hrew : ∀ z : ℝ,
        (spatialKernel ae ai r z : ℂ) *
          Complex.exp (-lam * (((|z| : ℝ) : ℂ) / (nu : ℂ))) *
          Complex.exp (-Complex.I * (k : ℂ) * (z : ℂ)) =
        (ae : ℂ) * ((1 / 2 : ℂ) * Complex.exp (-a1 * ((|z| : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (z : ℂ))) -
        ((ai : ℂ) * (r : ℂ)) * ((1 / 2 : ℂ) * Complex.exp (-a2 * ((|z| : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (z : ℂ))) := by
      intro z
      have hnu_ne : (nu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnu)
      simp only [spatialKernel, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_exp, Complex.ofReal_neg]
      have he1 : Complex.exp (-((|z| : ℝ) : ℂ)) * Complex.exp (-lam * (((|z| : ℝ) : ℂ) / (nu : ℂ))) =
          Complex.exp (-a1 * ((|z| : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [a1]; field_simp [hnu_ne]; ring
      have he2 : Complex.exp (-((|z| : ℝ) : ℂ) * (r : ℂ)) *
          Complex.exp (-lam * (((|z| : ℝ) : ℂ) / (nu : ℂ))) =
          Complex.exp (-a2 * ((|z| : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [a2]; field_simp [hnu_ne]; ring
      calc ((ae : ℂ) / 2 * Complex.exp (-((|z| : ℝ) : ℂ)) -
              (ai : ℂ) / 2 * (r : ℂ) * Complex.exp (-((|z| : ℝ) : ℂ) * (r : ℂ))) *
            Complex.exp (-lam * (((|z| : ℝ) : ℂ) / (nu : ℂ))) *
            Complex.exp (-Complex.I * (k : ℂ) * (z : ℂ))
          = (ae : ℂ) * ((1 / 2 : ℂ) *
              (Complex.exp (-((|z| : ℝ) : ℂ)) *
                Complex.exp (-lam * (((|z| : ℝ) : ℂ) / (nu : ℂ)))) *
              Complex.exp (-Complex.I * (k : ℂ) * (z : ℂ))) -
            ((ai : ℂ) * (r : ℂ)) * ((1 / 2 : ℂ) *
              (Complex.exp (-((|z| : ℝ) : ℂ) * (r : ℂ)) *
                Complex.exp (-lam * (((|z| : ℝ) : ℂ) / (nu : ℂ)))) *
              Complex.exp (-Complex.I * (k : ℂ) * (z : ℂ))) := by ring
        _ = _ := by rw [he1, he2]
    simp_rw [hrew]
    obtain ⟨hi1, hv1⟩ := hsingle a1 k ha1
    obtain ⟨hi2, hv2⟩ := hsingle a2 k ha2
    rw [MeasureTheory.integral_sub (hi1.const_mul (ae : ℂ)) (hi2.const_mul ((ai : ℂ) * (r : ℂ))),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hv1, hv2]
    rfl
  · have htrue : trueEq51RHS 10 2 5 1 1 1 1 = (88 / 37 : ℂ) := by
      simp [trueEq51RHS, exactKernelTransform]
      norm_num
    have hpaper : paperEq51RHS 10 2 5 1 1 1 1 = (88 / 37 : ℂ) - (64 / 37 : ℂ) * Complex.I := by
      simp only [paperEq51RHS, htrue]
      norm_num
      ring
    refine ⟨htrue, hpaper, ?_⟩
    rw [htrue, hpaper]
    intro heq
    have him := congr_arg Complex.im heq
    simp at him

/-! ### Solution 6: Published Erratum 2 — Exact `k = 0` Quartic Hopf Theory & Counterexample -/

/-- **Solution 6 (Section 5.1, Erratum 2 — Eqs. 5.2–5.10)**:
    1. **Exact `k = 0` Quartic Equivalence**: Clearing denominators by `(1 + λ/ν)(r + λ/ν)`
       reduces Eq. (5.1) at `k = 0` identically to the quartic `exactHopfPoly = 0` (degree 4, not 6).
    2. **Exact Hopf Criterion**: For `α, τ, ν, r > 0` and `ω ≠ 0`,
       `exactHopfPoly (i ω) = 0 ↔ ω² = c₁ / c₃ ∧ hopfH3 = 0` (forcing `c₁ > 0`).
    3. **Genuine Transversal Hopf Counterexample to Printed Eqs. (5.5)–(5.6)**:
       At `(α = 13, τ = 1, ν = 2, r = 2, a_e = 170, a_i = 85, β = 1/4)` (satisfying `a_i = a_e / r`),
       `exactHopfPoly(λ) = (1/4)(λ² + 1)(λ² + 20 λ + 104)` has exact Hopf pair `λ = ±i` (`ω_c = 1`)
       and strictly stable companion eigenvalues `-10 ± 2i`, YET printed Eq. (5.5a) evaluates to
       `-705/8 ≠ 0` and printed Eq. (5.5b) evaluates to `409/8 ≠ 0`.
    4. **Exact Accounting of the Three Errors in Printed Eqs. (5.2)–(5.6)**:
       Proves the exact algebraic gap between true `Re`/`Im` at `λ = i ω` and the paper's `q₆..q₁`
       (dropped constant term `α r² > 0`, missing factor `r` giving `a_i β r (1 - r)` in `q₃, q₁`,
       and double `i`-substitution flipping `a₂ = -q₃`, `b₂ = -q₄`). -/
theorem solution_erratum2_hopf_quartic_and_counterexample :
    (∀ (alpha tau nu r ae ai beta : ℝ) (lam : ℂ),
      0 < nu → 1 + lam / (nu : ℂ) ≠ 0 → (r : ℂ) + lam / (nu : ℂ) ≠ 0 →
      (((tau : ℂ) * lam ^ 2 + ((tau : ℂ) * (alpha : ℂ) + 1) * lam + (alpha : ℂ) =
          trueEq51RHS ae ai r nu 0 beta lam) ↔
        exactHopfPoly alpha tau nu r ae ai beta lam = 0)) ∧
    (∀ (alpha tau nu r ae ai beta ω : ℝ),
      0 < alpha → 0 < tau → 0 < nu → 0 < r → ω ≠ 0 →
      (exactHopfPoly alpha tau nu r ae ai beta (Complex.I * (ω : ℂ)) = 0 ↔
        ω ^ 2 = hopfC1 alpha tau nu r ae ai beta / hopfC3 alpha tau nu r ∧
        hopfH3 alpha tau nu r ae ai beta = 0)) ∧
    ((∀ lam : ℂ, exactHopfPoly 13 1 2 2 170 85 (1 / 4) lam =
        (1 / 4 : ℂ) * (lam ^ 2 + 1) * (lam ^ 2 + 20 * lam + 104)) ∧
      exactHopfPoly 13 1 2 2 170 85 (1 / 4) Complex.I = 0 ∧
      hopfH3 13 1 2 2 170 85 (1 / 4) = 0 ∧
      paperHopfEq55a 13 1 2 2 170 85 (1 / 4) 1 = -705 / 8 ∧
      paperHopfEq55b 13 1 2 2 170 85 (1 / 4) 1 = 409 / 8) ∧
    (∀ (alpha tau nu r ae ai beta ω : ℝ), 0 < nu → 0 < r →
      let z : ℂ := ((tau : ℂ) * (Complex.I * (ω : ℂ)) ^ 2
          + ((tau * alpha + 1 : ℝ) : ℂ) * (Complex.I * (ω : ℂ))
          + (alpha : ℂ) - trueEq51RHS ae ai r nu 0 beta (Complex.I * (ω : ℂ))) *
        ((1 + ω ^ 2 / nu ^ 2 : ℝ) : ℂ) * ((r ^ 2 + ω ^ 2 / nu ^ 2 : ℝ) : ℂ)
      z.re = -(paperHopfQ6 tau nu * ω ^ 6 + paperHopfQ4 alpha tau nu r ae ai beta * ω ^ 4
                + paperHopfQ2 alpha tau nu r ae ai beta * ω ^ 2) + alpha * r ^ 2 ∧
      z.im = (paperHopfQ5 alpha tau nu * ω ^ 5 + paperHopfQ3 alpha tau nu r ae ai beta * ω ^ 3
                + paperHopfQ1 alpha tau r ae ai beta * ω)
              - ai * beta * r * (1 - r) * (ω ^ 3 / nu ^ 2 + ω) ∧
      paperHopfEq55a alpha tau nu r ae ai beta ω =
        paperHopfQ5 alpha tau nu * ω ^ 4 - paperHopfQ3 alpha tau nu r ae ai beta * ω ^ 2
          + paperHopfQ1 alpha tau r ae ai beta ∧
      paperHopfEq55b alpha tau nu r ae ai beta ω =
        paperHopfQ6 tau nu * ω ^ 4 - paperHopfQ4 alpha tau nu r ae ai beta * ω ^ 2
          + paperHopfQ2 alpha tau nu r ae ai beta) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro alpha tau nu r ae ai beta lam hnu ha1 ha2
    have hnu_ne : (nu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnu)
    have hnu_lam : (nu : ℂ) + lam ≠ 0 := by
      intro h0
      apply ha1
      have : 1 + lam / (nu : ℂ) = ((nu : ℂ) + lam) / (nu : ℂ) := by field_simp [hnu_ne]
      rw [this, h0, zero_div]
    have hnur_lam : (nu : ℂ) * (r : ℂ) + lam ≠ 0 := by
      intro h0
      apply ha2
      have : (r : ℂ) + lam / (nu : ℂ) = ((nu : ℂ) * (r : ℂ) + lam) / (nu : ℂ) := by
        field_simp [hnu_ne]
      rw [this, h0, zero_div]
    have hmul_eq :
        ((tau : ℂ) * lam ^ 2 + ((tau : ℂ) * (alpha : ℂ) + 1) * lam + (alpha : ℂ) -
          trueEq51RHS ae ai r nu 0 beta lam) *
        (1 + lam / (nu : ℂ)) * ((r : ℂ) + lam / (nu : ℂ)) =
        exactHopfPoly alpha tau nu r ae ai beta lam := by
      simp only [trueEq51RHS, exactKernelTransform, exactHopfPoly, hopfC4, hopfC3, hopfC2,
        hopfC1, hopfC0, Complex.ofReal_zero, sq, mul_zero, add_zero, Complex.ofReal_div,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      have h1 : (1 + lam / (nu : ℂ)) / ((1 + lam / (nu : ℂ)) * (1 + lam / (nu : ℂ))) =
          1 / (1 + lam / (nu : ℂ)) := by field_simp [ha1]
      have h2 : ((r : ℂ) + lam / (nu : ℂ)) / (((r : ℂ) + lam / (nu : ℂ)) * ((r : ℂ) + lam / (nu : ℂ))) =
          1 / ((r : ℂ) + lam / (nu : ℂ)) := by field_simp [ha2]
      rw [h1, h2]
      field_simp [ha1, ha2, hnu_ne, hnu_lam, hnur_lam]
      ring
    constructor
    · intro h
      rw [← hmul_eq, h, sub_self, zero_mul, zero_mul]
    · intro h
      rw [← hmul_eq] at h
      have hnz : (1 + lam / (nu : ℂ)) * ((r : ℂ) + lam / (nu : ℂ)) ≠ 0 := mul_ne_zero ha1 ha2
      have hsub : (tau : ℂ) * lam ^ 2 + ((tau : ℂ) * (alpha : ℂ) + 1) * lam + (alpha : ℂ) -
          trueEq51RHS ae ai r nu 0 beta lam = 0 := by
        rw [mul_assoc] at h
        exact (mul_eq_zero.mp h).resolve_right hnz
      exact sub_eq_zero.mp hsub
  · intro alpha tau nu r ae ai beta ω halpha htau hnu hr hω
    have hc3_pos : 0 < hopfC3 alpha tau nu r := by
      simp only [hopfC3]
      positivity
    have hc3_ne : hopfC3 alpha tau nu r ≠ 0 := ne_of_gt hc3_pos
    have hre_im :
        exactHopfPoly alpha tau nu r ae ai beta (Complex.I * (ω : ℂ)) = 0 ↔
        (hopfC4 tau nu * ω ^ 4 - hopfC2 alpha tau nu r ae ai beta * ω ^ 2 + hopfC0 alpha r = 0 ∧
         ω * (hopfC1 alpha tau nu r ae ai beta - hopfC3 alpha tau nu r * ω ^ 2) = 0) := by
      rw [Complex.ext_iff]
      simp only [exactHopfPoly, Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, pow_succ, pow_zero]
      constructor
      · rintro ⟨h1, h2⟩; constructor <;> linarith
      · rintro ⟨h1, h2⟩; constructor <;> linarith
    rw [hre_im]
    constructor
    · rintro ⟨hre, him⟩
      have him0 : hopfC1 alpha tau nu r ae ai beta - hopfC3 alpha tau nu r * ω ^ 2 = 0 :=
        (mul_eq_zero.mp him).resolve_left hω
      have hω2 : ω ^ 2 = hopfC1 alpha tau nu r ae ai beta / hopfC3 alpha tau nu r := by
        field_simp [hc3_ne]; linarith
      refine ⟨hω2, ?_⟩
      simp only [hopfH3]
      have hre' : hopfC4 tau nu * (ω ^ 2) ^ 2 - hopfC2 alpha tau nu r ae ai beta * ω ^ 2 +
          hopfC0 alpha r = 0 := by linarith
      rw [hω2] at hre'
      have hclr := congr_arg (fun x => x * (hopfC3 alpha tau nu r) ^ 2) hre'
      simp only [zero_mul] at hclr
      field_simp [hc3_ne] at hclr
      linarith
    · rintro ⟨hω2, hH3⟩
      simp only [hopfH3] at hH3
      constructor
      · have hre' : hopfC4 tau nu * (ω ^ 2) ^ 2 - hopfC2 alpha tau nu r ae ai beta * ω ^ 2 +
            hopfC0 alpha r = 0 := by
          rw [hω2]
          field_simp [hc3_ne]
          linarith
        linarith
      · rw [hω2]
        field_simp [hc3_ne]
        ring
  · have hfac : ∀ lam : ℂ, exactHopfPoly 13 1 2 2 170 85 (1 / 4) lam =
        (1 / 4 : ℂ) * (lam ^ 2 + 1) * (lam ^ 2 + 20 * lam + 104) := by
      intro lam
      simp only [exactHopfPoly, hopfC4, hopfC3, hopfC2, hopfC1, hopfC0]
      norm_num
      ring
    refine ⟨hfac, ?_, ?_, ?_, ?_⟩
    · rw [hfac Complex.I, Complex.I_sq]; ring
    · simp only [hopfH3, hopfC4, hopfC3, hopfC2, hopfC1, hopfC0]; norm_num
    · simp only [paperHopfEq55a]; norm_num
    · simp only [paperHopfEq55b]; norm_num
  · intro alpha tau nu r ae ai beta ω hnu hr
    have hnu_ne : nu ≠ 0 := ne_of_gt hnu
    have hnu_cne : (nu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnu_ne
    have h1_ne : (1 : ℂ) + Complex.I * (ω : ℂ) / (nu : ℂ) ≠ 0 := by
      intro h0
      have hr0 := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
        zero_mul, mul_zero, sub_self, zero_div, add_zero] at hr0
      norm_num at hr0
    have h2_ne : (r : ℂ) + Complex.I * (ω : ℂ) / (nu : ℂ) ≠ 0 := by
      intro h0
      have hr0 := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.div_ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
        zero_mul, mul_zero, sub_self, zero_div, add_zero] at hr0
      linarith
    have hnu_iw_ne : (nu : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
      intro h0
      have hr0 := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul, mul_zero,
        sub_self, add_zero] at hr0
      linarith
    have hnur_iw_ne : (nu : ℂ) * (r : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
      intro h0
      have hr0 := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul, mul_zero,
        sub_self, sub_zero, add_zero] at hr0
      nlinarith
    have hz_eq :
        ((tau : ℂ) * (Complex.I * (ω : ℂ)) ^ 2
            + ((tau * alpha + 1 : ℝ) : ℂ) * (Complex.I * (ω : ℂ))
            + (alpha : ℂ) - trueEq51RHS ae ai r nu 0 beta (Complex.I * (ω : ℂ))) *
          ((1 + ω ^ 2 / nu ^ 2 : ℝ) : ℂ) * ((r ^ 2 + ω ^ 2 / nu ^ 2 : ℝ) : ℂ) =
        ((-(paperHopfQ6 tau nu * ω ^ 6 + paperHopfQ4 alpha tau nu r ae ai beta * ω ^ 4
            + paperHopfQ2 alpha tau nu r ae ai beta * ω ^ 2) + alpha * r ^ 2 : ℝ) : ℂ) +
        Complex.I * (((paperHopfQ5 alpha tau nu * ω ^ 5 + paperHopfQ3 alpha tau nu r ae ai beta * ω ^ 3
            + paperHopfQ1 alpha tau r ae ai beta * ω)
            - ai * beta * r * (1 - r) * (ω ^ 3 / nu ^ 2 + ω) : ℝ) : ℂ) := by
      simp only [trueEq51RHS, exactKernelTransform, paperHopfQ6, paperHopfQ5, paperHopfQ4,
        paperHopfQ3, paperHopfQ2, paperHopfQ1, Complex.ofReal_zero, sq, mul_zero, add_zero]
      have hc1 : (1 + Complex.I * (ω : ℂ) / (nu : ℂ)) /
          ((1 + Complex.I * (ω : ℂ) / (nu : ℂ)) * (1 + Complex.I * (ω : ℂ) / (nu : ℂ))) =
          1 / (1 + Complex.I * (ω : ℂ) / (nu : ℂ)) := by field_simp [h1_ne]
      have hc2 : ((r : ℂ) + Complex.I * (ω : ℂ) / (nu : ℂ)) /
          (((r : ℂ) + Complex.I * (ω : ℂ) / (nu : ℂ)) * ((r : ℂ) + Complex.I * (ω : ℂ) / (nu : ℂ))) =
          1 / ((r : ℂ) + Complex.I * (ω : ℂ) / (nu : ℂ)) := by field_simp [h2_ne]
      have hfac1 : (1 : ℂ) + (ω : ℂ) * (ω : ℂ) / ((nu : ℂ) * (nu : ℂ)) =
          (1 + Complex.I * (ω : ℂ) / (nu : ℂ)) * (1 - Complex.I * (ω : ℂ) / (nu : ℂ)) := by
        field_simp [hnu_cne]
        ring_nf
        simp [Complex.I_sq]
      have hfac2 : (r : ℂ) * (r : ℂ) + (ω : ℂ) * (ω : ℂ) / ((nu : ℂ) * (nu : ℂ)) =
          ((r : ℂ) + Complex.I * (ω : ℂ) / (nu : ℂ)) * ((r : ℂ) - Complex.I * (ω : ℂ) / (nu : ℂ)) := by
        field_simp [hnu_cne]
        ring_nf
        simp [Complex.I_sq]
      rw [hc1, hc2]
      push_cast
      rw [hfac1, hfac2]
      field_simp [h1_ne, h2_ne, hnu_cne, hnu_iw_ne, hnur_iw_ne]
      ring_nf
      simp [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hz_eq]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      ring
    · rw [hz_eq]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
    · simp only [paperHopfEq55a, paperHopfQ5, paperHopfQ3, paperHopfQ1]
      field_simp [hnu_ne]
      ring
    · simp only [paperHopfEq55b, paperHopfQ6, paperHopfQ4, paperHopfQ2]
      field_simp [hnu_ne]
      ring

/-! ### Solution 7: Published Erratum 3 — Theorem 3 Bounds, Counterexample & Sharp Band -/

/-- **Solution 7 (Section 5.2, Theorem 3 Eqs. 5.11–5.15 & Erratum 3)**:
    1. **General Upper Bound (Eq. 5.11)**: For ANY non-constant complex polynomial `L`
       (`0 < L.natDegree`) and any `D : ℝ`, there exists `B > 0` such that
       `‖L.eval (i ω)‖ ≤ D → |ω| ≤ B`.
    2. **Counterexample to Unproved Eq. (5.12) for General `L`**: `L(λ) = λ` (`Polynomial.X`)
       has all roots in `{Re ≤ 0}` (unique root `0`), yet for ANY `α > 0`, `β`, `Jhat`,
       `ω = 0` solves `generalDispersionEq Polynomial.X α β Jhat (i · 0)`, refuting `0 < A ≤ |ω|`.
    3. **Corrected & Sharp Two-Sided Frequency Band for `L(λ) = τ λ + 1` (Eq. 5.13 + Corrected Eq. 5.12)**:
       Whenever `ω : ℝ` solves Eq. (3.6) with `|β| · ‖Jhat‖ ≤ D` (`α, τ > 0`):
       - Necessarily `1 + α τ ≤ D` (hence NO purely imaginary solution exists for `D < 1`, making
         Eq. (5.12) vacuous for `L(λ) = τ λ + 1` under `D < 1`!);
       - Exact quadratic band `τ² ω⁴ - (D² - 1 - α² τ²) ω² + α² ≤ 0`;
       - Strict upper bound `τ² ω² < D² - 1` (strengthening Eq. 5.13);
       - Exact positive lower bound `0 < α² / (D² - 1) ≤ ω²` (corrected Eq. 5.12, valid for `D ≥ 1 + α τ`). -/
theorem solution_erratum3_theorem3_bounds_and_counterexample :
    (∀ (L : Polynomial ℂ) (D : ℝ), 0 < L.natDegree →
      ∃ B : ℝ, 0 < B ∧ ∀ ω : ℝ, ‖L.eval (Complex.I * (ω : ℂ))‖ ≤ D → |ω| ≤ B) ∧
    ((∀ r : ℂ, (Polynomial.X : Polynomial ℂ).eval r = 0 → r.re ≤ 0) ∧
      (∀ (alpha beta : ℝ) (Jhat : ℂ), 0 < alpha →
        generalDispersionEq Polynomial.X alpha beta Jhat (Complex.I * (0 : ℂ))) ∧
      ¬ ∃ A : ℝ, 0 < A ∧ A ≤ |(0 : ℝ)|) ∧
    (∀ (alpha tau beta D ω : ℝ) (Jhat : ℂ),
      0 < alpha → 0 < tau →
      dispersionEq tau alpha beta Jhat (Complex.I * (ω : ℂ)) →
      |beta| * ‖Jhat‖ ≤ D →
      1 + alpha * tau ≤ D ∧
      tau ^ 2 * ω ^ 4 - (D ^ 2 - 1 - alpha ^ 2 * tau ^ 2) * ω ^ 2 + alpha ^ 2 ≤ 0 ∧
      tau ^ 2 * ω ^ 2 < D ^ 2 - 1 ∧
      0 < alpha ^ 2 / (D ^ 2 - 1) ∧
      alpha ^ 2 / (D ^ 2 - 1) ≤ ω ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L D hdeg_nat
    have hdeg : 0 < L.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_nat
    have ht_pos : Tendsto (fun ω : ℝ => ‖Complex.I * (ω : ℂ)‖) atTop atTop := by
      have h1 : ∀ ω : ℝ, ‖Complex.I * (ω : ℂ)‖ = |ω| := by
        intro ω; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      simp_rw [h1]
      exact tendsto_abs_atTop_atTop
    have ht_neg : Tendsto (fun ω : ℝ => ‖Complex.I * ((-ω : ℝ) : ℂ)‖) atTop atTop := by
      have h1 : ∀ ω : ℝ, ‖Complex.I * ((-ω : ℝ) : ℂ)‖ = |ω| := by
        intro ω
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      simp_rw [h1]
      exact tendsto_abs_atTop_atTop
    have hL_pos := Polynomial.tendsto_norm_atTop L hdeg ht_pos
    have hL_neg := Polynomial.tendsto_norm_atTop L hdeg ht_neg
    rw [tendsto_atTop_atTop] at hL_pos hL_neg
    obtain ⟨R1, hR1⟩ := hL_pos (D + 1)
    obtain ⟨R2, hR2⟩ := hL_neg (D + 1)
    refine ⟨max (max R1 R2) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    intro ω hle
    by_contra hgt
    push Not at hgt
    have hge1 : R1 ≤ |ω| := le_trans (le_trans (le_max_left R1 R2) (le_max_left _ 1)) (le_of_lt hgt)
    have hge2 : R2 ≤ |ω| := le_trans (le_trans (le_max_right R1 R2) (le_max_left _ 1)) (le_of_lt hgt)
    rcases le_or_gt 0 ω with h0 | h0
    · rw [abs_of_nonneg h0] at hge1
      have hbig := hR1 ω hge1
      linarith
    · rw [abs_of_neg h0] at hge2
      have hbig := hR2 (-ω) hge2
      simp only [neg_neg] at hbig
      linarith
  · refine ⟨?_, ?_, ?_⟩
    · intro r hr; simp at hr; simp [hr]
    · intro alpha beta Jhat halpha
      refine ⟨?_, ?_⟩
      · simp [Complex.ofReal_ne_zero.mpr (ne_of_gt halpha)]
      · simp
    · rintro ⟨A, hA, hle⟩; simp at hle; linarith
  · intro alpha tau beta D ω Jhat halpha htau ⟨hne, hdisp⟩ hbound
    have hD_nn : 0 ≤ D := le_trans (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hbound
    have hmul : linearOp tau (Complex.I * (ω : ℂ)) * ((alpha : ℂ) + Complex.I * (ω : ℂ)) =
        (beta : ℂ) * (Complex.I * (ω : ℂ)) * Jhat := by
      rw [hdisp]; field_simp [hne]
    have hnorm_eq : ‖linearOp tau (Complex.I * (ω : ℂ))‖ * ‖(alpha : ℂ) + Complex.I * (ω : ℂ)‖ =
        |beta| * |ω| * ‖Jhat‖ := by
      have h1 := congr_arg norm hmul
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, one_mul, Real.norm_eq_abs] at h1
      exact h1
    have hnorm_le : ‖linearOp tau (Complex.I * (ω : ℂ))‖ * ‖(alpha : ℂ) + Complex.I * (ω : ℂ)‖ ≤
        D * |ω| := by
      rw [hnorm_eq]
      have h1 : 0 ≤ |ω| := abs_nonneg ω
      nlinarith
    have hsq_le :
        (1 + tau ^ 2 * ω ^ 2) * (alpha ^ 2 + ω ^ 2) ≤ D ^ 2 * ω ^ 2 := by
      have h1 : (‖linearOp tau (Complex.I * (ω : ℂ))‖ * ‖(alpha : ℂ) + Complex.I * (ω : ℂ)‖) ^ 2 ≤
          (D * |ω|) ^ 2 :=
        sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hD_nn (abs_nonneg _)) |>.mpr
          hnorm_le
      rw [mul_pow, mul_pow, sq_abs, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at h1
      simp only [linearOp, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im] at h1
      linarith
    have hquad : tau ^ 2 * ω ^ 4 - (D ^ 2 - 1 - alpha ^ 2 * tau ^ 2) * ω ^ 2 + alpha ^ 2 ≤ 0 := by
      nlinarith
    have hω_ne : ω ≠ 0 := by
      intro h0
      subst h0
      nlinarith [sq_pos_of_pos halpha]
    have hω2_pos : 0 < ω ^ 2 := sq_pos_of_ne_zero hω_ne
    have hD_sq : (1 + alpha * tau) ^ 2 * ω ^ 2 ≤ D ^ 2 * ω ^ 2 := by
      have hsos : (1 + tau ^ 2 * ω ^ 2) * (alpha ^ 2 + ω ^ 2) - (1 + alpha * tau) ^ 2 * ω ^ 2 =
          (tau * ω ^ 2 - alpha) ^ 2 := by ring
      nlinarith [sq_nonneg (tau * ω ^ 2 - alpha)]
    have hD_ge : 1 + alpha * tau ≤ D := by
      have hle_sq : (1 + alpha * tau) ^ 2 ≤ D ^ 2 := by nlinarith
      have hpos1 : 0 ≤ 1 + alpha * tau := by positivity
      exact (sq_le_sq₀ hpos1 hD_nn).mp hle_sq
    have hD_gt1 : 1 < D := by nlinarith
    have hD2_gt1 : 0 < D ^ 2 - 1 := by nlinarith
    have hupper : tau ^ 2 * ω ^ 2 < D ^ 2 - 1 := by
      have h1 : (1 + tau ^ 2 * ω ^ 2) * ω ^ 2 < (1 + tau ^ 2 * ω ^ 2) * (alpha ^ 2 + ω ^ 2) := by
        have hpos1 : 0 < 1 + tau ^ 2 * ω ^ 2 := by positivity
        nlinarith [sq_pos_of_pos halpha]
      nlinarith
    have hlower : alpha ^ 2 / (D ^ 2 - 1) ≤ ω ^ 2 := by
      rw [div_le_iff₀ hD2_gt1]
      have h1 : alpha ^ 2 + ω ^ 2 ≤ (1 + tau ^ 2 * ω ^ 2) * (alpha ^ 2 + ω ^ 2) := by
        nlinarith [sq_nonneg (tau * ω), sq_pos_of_pos halpha]
      nlinarith
    exact ⟨hD_ge, hquad, hupper, div_pos (sq_pos_of_pos halpha) hD2_gt1, hlower⟩

/-! ### Solution 8: Exact Spatial Kernel Moments (Eq. 5.26) & Exponential Decay Bound (Eq. 5.22) -/

/-- **Solution 8 (Section 5.2, Eqs. 5.19, 5.22, 5.26)**:
    1. **Exact Moments for All `m : ℕ`**: For `r > 0`,
       `∫_{-∞}^{∞} J(z) |z|^m dz = m! (a_e - a_i / r^m)`, confirming Eq. (5.26):
       `J₀ = a_e - a_i`, `J₁ = (r a_e - a_i) / r`, `J₂ = 2 (r² a_e - a_i) / r²`.
    2. **Exponential Decay Moment Bound (Eq. 5.22)**: If `|J(z)| ≤ κ₁ exp(-κ₂ |z|)` with
       `κ₁ ≥ 0, κ₂ > 0`, then `|∫_{-∞}^{∞} J(z) |z|^m dz| ≤ 2 κ₁ m! / κ₂^(m + 1)`.
    3. **Exact `m`-th Term Series Bound (Clarifying `k ≠ 0` in Eq. 5.18)**:
       The `m`-th term `(1/2)(i^m / m!)[(ω/ν + k)^m + (ω/ν - k)^m] J_m` has norm bounded by
       `2 (κ₁ / κ₂) ((|ω| / ν + |k|) / κ₂)^m` (reducing to the paper's `(|ω| / (κ₂ ν))^m` at `k = 0`). -/
theorem solution_kernel_moments_and_decay_bound :
    (∀ (ae ai r : ℝ) (m : ℕ), 0 < r →
      ∫ z : ℝ, spatialKernel ae ai r z * |z| ^ m = kernelMomentExact ae ai r m) ∧
    (∀ (ae ai r : ℝ), 0 < r →
      kernelMomentExact ae ai r 0 = ae - ai ∧
      kernelMomentExact ae ai r 1 = (r * ae - ai) / r ∧
      kernelMomentExact ae ai r 2 = 2 * (r ^ 2 * ae - ai) / r ^ 2) ∧
    (∀ (J : ℝ → ℝ) (κ₁ κ₂ : ℝ) (m : ℕ),
      0 ≤ κ₁ → 0 < κ₂ →
      AEStronglyMeasurable J volume →
      (∀ z : ℝ, |J z| ≤ κ₁ * Real.exp (-κ₂ * |z|)) →
      |∫ z : ℝ, J z * |z| ^ m| ≤ 2 * κ₁ * ((Nat.factorial m : ℝ) / κ₂ ^ (m + 1))) ∧
    (∀ (κ₁ κ₂ ν ω k Jm : ℝ) (m : ℕ),
      0 ≤ κ₁ → 0 < κ₂ → 0 < ν →
      |Jm| ≤ 2 * κ₁ * ((Nat.factorial m : ℝ) / κ₂ ^ (m + 1)) →
      ‖((1 / 2 : ℂ) * (Complex.I ^ m / (Nat.factorial m : ℂ)) *
          (((ω / ν + k : ℝ) : ℂ) ^ m + ((ω / ν - k : ℝ) : ℂ) ^ m)) * (Jm : ℂ)‖ ≤
        2 * (κ₁ / κ₂) * ((|ω| / ν + |k|) / κ₂) ^ m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ae ai r m hr
    have hrew : ∀ z : ℝ, spatialKernel ae ai r z * |z| ^ m =
        (ae / 2) * (|z| ^ m * Real.exp (-1 * |z|)) -
        ((ai / 2) * r) * (|z| ^ m * Real.exp (-r * |z|)) := by
      intro z
      simp only [spatialKernel]
      have h1 : -1 * |z| = -|z| := by ring
      have h2 : -r * |z| = -|z| * r := by ring
      rw [h1, h2]
      ring
    simp_rw [hrew]
    have hi1 := (integrable_abs_pow_mul_exp_neg_mul_abs one_pos m).const_mul (ae / 2)
    have hi2 := (integrable_abs_pow_mul_exp_neg_mul_abs hr m).const_mul ((ai / 2) * r)
    rw [MeasureTheory.integral_sub hi1 hi2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      integral_abs_pow_mul_exp_neg_mul_abs one_pos m,
      integral_abs_pow_mul_exp_neg_mul_abs hr m]
    simp only [kernelMomentExact, one_pow, pow_succ]
    have hrne : r ≠ 0 := ne_of_gt hr
    field_simp [hrne]
  · intro ae ai r hr
    have hrne : r ≠ 0 := ne_of_gt hr
    refine ⟨?_, ?_, ?_⟩
    · simp [kernelMomentExact]
    · simp only [kernelMomentExact, Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
      field_simp [hrne]
    · simp only [kernelMomentExact, Nat.factorial_two, Nat.cast_ofNat]
      field_simp [hrne]
  · intro J κ₁ κ₂ m hκ₁ hκ₂ hmeas hdom
    have hdom_int : Integrable (fun z : ℝ => κ₁ * (|z| ^ m * Real.exp (-κ₂ * |z|))) volume :=
      (integrable_abs_pow_mul_exp_neg_mul_abs hκ₂ m).const_mul κ₁
    have hJ_int : Integrable (fun z : ℝ => J z * |z| ^ m) volume := by
      refine hdom_int.mono' (hmeas.mul (by fun_prop)) ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]
      have h1 := mul_le_mul_of_nonneg_right (hdom z) (pow_nonneg (abs_nonneg z) m)
      have h2 : κ₁ * Real.exp (-κ₂ * |z|) * |z| ^ m = κ₁ * (|z| ^ m * Real.exp (-κ₂ * |z|)) := by
        ring
      rwa [h2] at h1
    calc |∫ z : ℝ, J z * |z| ^ m|
        ≤ ∫ z : ℝ, |J z * |z| ^ m| := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm (fun z : ℝ => J z * |z| ^ m)
      _ ≤ ∫ z : ℝ, κ₁ * (|z| ^ m * Real.exp (-κ₂ * |z|)) := by
          refine MeasureTheory.integral_mono hJ_int.abs hdom_int (fun z => ?_)
          rw [abs_mul, abs_pow, abs_abs]
          have h1 := mul_le_mul_of_nonneg_right (hdom z) (pow_nonneg (abs_nonneg z) m)
          linarith
      _ = 2 * κ₁ * ((Nat.factorial m : ℝ) / κ₂ ^ (m + 1)) := by
          rw [MeasureTheory.integral_const_mul, integral_abs_pow_mul_exp_neg_mul_abs hκ₂ m]
          ring
  · intro κ₁ κ₂ ν ω k Jm m hκ₁ hκ₂ hν hJm
    have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hfact_ne : (Nat.factorial m : ℝ) ≠ 0 := ne_of_gt hfact_pos
    have hκ₂_ne : κ₂ ≠ 0 := ne_of_gt hκ₂
    have hplus : |ω / ν + k| ≤ |ω| / ν + |k| := by
      calc |ω / ν + k| ≤ |ω / ν| + |k| := abs_add_le _ _
        _ = |ω| / ν + |k| := by rw [abs_div, abs_of_pos hν]
    have hminus : |ω / ν - k| ≤ |ω| / ν + |k| := by
      calc |ω / ν - k| ≤ |ω / ν| + |k| := abs_sub _ _
        _ = |ω| / ν + |k| := by rw [abs_div, abs_of_pos hν]
    have hsum_norm :
        ‖((ω / ν + k : ℝ) : ℂ) ^ m + ((ω / ν - k : ℝ) : ℂ) ^ m‖ ≤
          2 * (|ω| / ν + |k|) ^ m := by
      calc ‖((ω / ν + k : ℝ) : ℂ) ^ m + ((ω / ν - k : ℝ) : ℂ) ^ m‖
          ≤ ‖((ω / ν + k : ℝ) : ℂ) ^ m‖ + ‖((ω / ν - k : ℝ) : ℂ) ^ m‖ := norm_add_le _ _
        _ = |ω / ν + k| ^ m + |ω / ν - k| ^ m := by
            simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (|ω| / ν + |k|) ^ m + (|ω| / ν + |k|) ^ m := by
            gcongr
        _ = 2 * (|ω| / ν + |k|) ^ m := by ring
    have hnorm_lhs :
        ‖((1 / 2 : ℂ) * (Complex.I ^ m / (Nat.factorial m : ℂ)) *
            (((ω / ν + k : ℝ) : ℂ) ^ m + ((ω / ν - k : ℝ) : ℂ) ^ m)) * (Jm : ℂ)‖ =
        (1 / 2 : ℝ) * (1 / (Nat.factorial m : ℝ)) *
          ‖((ω / ν + k : ℝ) : ℂ) ^ m + ((ω / ν - k : ℝ) : ℂ) ^ m‖ * |Jm| := by
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, norm_one, Complex.norm_ofNat]
    rw [hnorm_lhs]
    calc (1 / 2 : ℝ) * (1 / (Nat.factorial m : ℝ)) *
            ‖((ω / ν + k : ℝ) : ℂ) ^ m + ((ω / ν - k : ℝ) : ℂ) ^ m‖ * |Jm|
        ≤ (1 / 2 : ℝ) * (1 / (Nat.factorial m : ℝ)) *
            (2 * (|ω| / ν + |k|) ^ m) * (2 * κ₁ * ((Nat.factorial m : ℝ) / κ₂ ^ (m + 1))) := by
          gcongr
      _ = 2 * (κ₁ / κ₂) * ((|ω| / ν + |k|) / κ₂) ^ m := by
          rw [div_pow, pow_succ]
          field_simp [hfact_ne, hκ₂_ne]

/-! ### Solution 9: Published Erratum 4 — Turing–Hopf Sign Error (Eqs. 5.17–5.27) & Correction -/

/-- **Solution 9 (Section 5.2, Erratum 4 — Eqs. 5.17–5.27 & Figs. 5d, 6b, 7d, 8b)**:
    1. **Counterexample to Printed Eq. (5.17) Line 2 = Line 3**: At `ω = 1, ν = 1, k = 0, z = π/2`,
       line 2 equals `-i` while printed line 3 equals `+i ≠ -i` (dropped minus sign on `ω / ν`).
    2. **Corrected Eq. (5.17) Identity**: For all real `ω, ν, k, z` (`ν ≠ 0`),
       `(cos(ω |z| / ν) - i sin(ω |z| / ν)) cos(k z) = (1/2)[exp(i |z| (-ω/ν + k)) + exp(i |z| (-ω/ν - k))]`.
    3. **Corrected 2nd-Order Turing–Hopf System (Eqs. 5.20–5.27)**:
       From the exact 2nd-order complex truncation with `-i (ω/ν) J₁`, separating real and imaginary
       parts flips the sign of both `J₁` terms in Eq. (5.23) and yields `correctedEq527 = 0`.
    4. **Exact Difference & Nonzero Gap for Printed Eq. (5.27)**:
       `paperEq527 - correctedEq527 = 2 ((α τ + 1) / ν) ((r a_e - a_i) / r) ω²`, which is strictly
       nonzero whenever `ω ≠ 0`, `r a_e ≠ a_i`, `α, τ, ν, r > 0` (at Fig. 6b parameters, `(816/5) ω²`).
    5. **Balanced-Weight Degeneracy (`r = 1, a_i = a_e`, Figs. 5d & 7d)**:
       `J ≡ 0` makes both `paperEq527` and `correctedEq527` vanish identically (`0 = 0`) for all `ω, k`,
       yet the true dispersion relation (5.16) reduces to `1 + i τ ω = 0`, which has NO real root `ω`. -/
theorem solution_erratum4_turing_hopf_sign_error_and_correction :
    (let z0 : ℝ := Real.pi / 2
     (Complex.cos ((1 * |z0| / 1 : ℝ) : ℂ) - Complex.I * Complex.sin ((1 * |z0| / 1 : ℝ) : ℂ)) *
       Complex.cos ((0 * z0 : ℝ) : ℂ) = -Complex.I ∧
     (1 / 2 : ℂ) * (Complex.exp (Complex.I * ((|z0| : ℝ) : ℂ) * ((1 / 1 + 0 : ℝ) : ℂ)) +
       Complex.exp (Complex.I * ((|z0| : ℝ) : ℂ) * ((1 / 1 - 0 : ℝ) : ℂ))) = Complex.I ∧
     (-Complex.I : ℂ) ≠ Complex.I) ∧
    (∀ (ω ν k z : ℝ), ν ≠ 0 →
      (Complex.cos ((ω * |z| / ν : ℝ) : ℂ) - Complex.I * Complex.sin ((ω * |z| / ν : ℝ) : ℂ)) *
        Complex.cos ((k * z : ℝ) : ℂ) =
      (1 / 2 : ℂ) *
        (Complex.exp (Complex.I * ((|z| : ℝ) : ℂ) * ((-ω / ν + k : ℝ) : ℂ)) +
         Complex.exp (Complex.I * ((|z| : ℝ) : ℂ) * ((-ω / ν - k : ℝ) : ℂ)))) ∧
    (∀ (alpha tau nu r ae ai beta k ω : ℝ),
      0 < alpha → 0 < tau → 0 < nu → 0 < r → ω ≠ 0 →
      let J0 := kernelMomentExact ae ai r 0
      let J1 := kernelMomentExact ae ai r 1
      let J2 := kernelMomentExact ae ai r 2
      (1 + Complex.I * (tau : ℂ) * (ω : ℂ) =
        (beta : ℂ) * ((((ω : ℂ) ^ 2 + Complex.I * (alpha : ℂ) * (ω : ℂ)) /
          ((alpha : ℂ) ^ 2 + (ω : ℂ) ^ 2))) *
          ((J0 : ℂ) - Complex.I * ((ω / nu : ℝ) : ℂ) * (J1 : ℂ) -
            (1 / 2 : ℂ) * ((k ^ 2 + ω ^ 2 / nu ^ 2 : ℝ) : ℂ) * (J2 : ℂ))) →
      1 = (beta / (alpha ^ 2 + ω ^ 2)) *
            (ω ^ 2 * J0 + alpha * (ω ^ 2 / nu) * J1 -
              (ω ^ 2 / 2) * (k ^ 2 + ω ^ 2 / nu ^ 2) * J2) ∧
      tau = (beta / (alpha ^ 2 + ω ^ 2)) *
              (alpha * J0 - (ω ^ 2 / nu) * J1 -
                (alpha / 2) * (k ^ 2 + ω ^ 2 / nu ^ 2) * J2) ∧
      correctedEq527 alpha tau nu r ae ai k ω = 0) ∧
    ((∀ (alpha tau nu r ae ai k ω : ℝ), nu ≠ 0 → r ≠ 0 →
        paperEq527 alpha tau nu r ae ai k ω - correctedEq527 alpha tau nu r ae ai k ω =
          2 * ((alpha * tau + 1) / nu) * ((r * ae - ai) / r) * ω ^ 2) ∧
      (∀ (ω : ℝ),
        paperEq527 10 (3 / 4) 1 5 10 2 25 ω - correctedEq527 10 (3 / 4) 1 5 10 2 25 ω =
          (816 / 5) * ω ^ 2)) ∧
    (∀ (alpha tau nu ae k ω : ℝ),
      (∀ z : ℝ, spatialKernel ae ae 1 z = 0) ∧
      (∀ m : ℕ, kernelMomentExact ae ae 1 m = 0) ∧
      paperEq527 alpha tau nu 1 ae ae k ω = 0 ∧
      correctedEq527 alpha tau nu 1 ae ae k ω = 0 ∧
      (∀ beta : ℝ, ¬ dispersionEq tau alpha beta 0 (Complex.I * (ω : ℂ)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    have hpi : 0 ≤ Real.pi / 2 := le_of_lt (half_pos Real.pi_pos)
    have habs : |Real.pi / 2| = Real.pi / 2 := abs_of_nonneg hpi
    refine ⟨?_, ?_, ?_⟩
    · simp only [habs, one_mul, div_one, zero_mul, Complex.ofReal_zero, Complex.cos_zero, mul_one,
        Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      ring
    · simp only [habs, div_one, add_zero, sub_zero, Complex.ofReal_one, mul_one,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      have hexp : Complex.exp (Complex.I * (↑Real.pi / 2)) = Complex.I := by
        have h : Complex.I * (↑Real.pi / 2) = (↑Real.pi / 2) * Complex.I := by ring
        rw [h, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
        ring
      rw [hexp]
      ring
    · intro h
      have him := congr_arg Complex.im h
      simp at him
      norm_num at him
  · intro ω ν k z hν
    have hcos_abs : Complex.cos ((k * z : ℝ) : ℂ) = Complex.cos ((k * |z| : ℝ) : ℂ) := by
      rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hz]
      · rw [abs_of_neg hz, mul_neg, Complex.ofReal_neg, Complex.cos_neg]
    rw [hcos_abs]
    have h1 : Complex.cos ((ω * |z| / ν : ℝ) : ℂ) - Complex.I * Complex.sin ((ω * |z| / ν : ℝ) : ℂ) =
        Complex.exp (-(((ω * |z| / ν : ℝ) : ℂ)) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    have h2 : Complex.cos ((k * |z| : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (Complex.exp (((k * |z| : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-(((k * |z| : ℝ) : ℂ)) * Complex.I)) := by
      rw [Complex.cos]
      ring_nf
    rw [h1, h2]
    have hprod :
        Complex.exp (-(((ω * |z| / ν : ℝ) : ℂ)) * Complex.I) *
          ((1 / 2 : ℂ) * (Complex.exp (((k * |z| : ℝ) : ℂ) * Complex.I) +
            Complex.exp (-(((k * |z| : ℝ) : ℂ)) * Complex.I))) =
        (1 / 2 : ℂ) *
          (Complex.exp (-(((ω * |z| / ν : ℝ) : ℂ)) * Complex.I + ((k * |z| : ℝ) : ℂ) * Complex.I) +
           Complex.exp (-(((ω * |z| / ν : ℝ) : ℂ)) * Complex.I + -(((k * |z| : ℝ) : ℂ)) * Complex.I)) := by
      rw [mul_left_comm, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    rw [hprod]
    have hν_c : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
    congr 2
    · congr 1; push_cast; field_simp [hν_c]
    · congr 1; push_cast; field_simp [hν_c]; ring
  · intro alpha tau nu r ae ai beta k ω halpha htau hnu hr hω J0 J1 J2 hEq
    have hden_pos : 0 < alpha ^ 2 + ω ^ 2 := by positivity
    have hden_ne : alpha ^ 2 + ω ^ 2 ≠ 0 := ne_of_gt hden_pos
    have hden_cne : (alpha : ℂ) ^ 2 + (ω : ℂ) ^ 2 ≠ 0 := by
      have h : (alpha : ℂ) ^ 2 + (ω : ℂ) ^ 2 = ((alpha ^ 2 + ω ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h]
      exact Complex.ofReal_ne_zero.mpr hden_ne
    have hnu_ne : nu ≠ 0 := ne_of_gt hnu
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hEq_clr :
        (1 + Complex.I * (tau : ℂ) * (ω : ℂ)) * ((alpha : ℂ) ^ 2 + (ω : ℂ) ^ 2) =
        (beta : ℂ) * ((ω : ℂ) ^ 2 + Complex.I * (alpha : ℂ) * (ω : ℂ)) *
          ((J0 : ℂ) - Complex.I * ((ω / nu : ℝ) : ℂ) * (J1 : ℂ) -
            (1 / 2 : ℂ) * ((k ^ 2 + ω ^ 2 / nu ^ 2 : ℝ) : ℂ) * (J2 : ℂ)) := by
      have h1 := congr_arg (fun z : ℂ => z * ((alpha : ℂ) ^ 2 + (ω : ℂ) ^ 2)) hEq
      have hsimp :
          (beta : ℂ) * (((ω : ℂ) ^ 2 + Complex.I * (alpha : ℂ) * (ω : ℂ)) /
            ((alpha : ℂ) ^ 2 + (ω : ℂ) ^ 2)) *
            ((J0 : ℂ) - Complex.I * ((ω / nu : ℝ) : ℂ) * (J1 : ℂ) -
              (1 / 2 : ℂ) * ((k ^ 2 + ω ^ 2 / nu ^ 2 : ℝ) : ℂ) * (J2 : ℂ)) *
            ((alpha : ℂ) ^ 2 + (ω : ℂ) ^ 2) =
          (beta : ℂ) * ((ω : ℂ) ^ 2 + Complex.I * (alpha : ℂ) * (ω : ℂ)) *
            ((J0 : ℂ) - Complex.I * ((ω / nu : ℝ) : ℂ) * (J1 : ℂ) -
              (1 / 2 : ℂ) * ((k ^ 2 + ω ^ 2 / nu ^ 2 : ℝ) : ℂ) * (J2 : ℂ)) := by
        field_simp [hden_cne]
      rw [hsimp] at h1
      exact h1
    have hre_raw := congr_arg Complex.re hEq_clr
    have him_raw := congr_arg Complex.im hEq_clr
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, sq,
      zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add, one_mul] at hre_raw him_raw
    have hhalf_re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    have hhalf_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
    rw [hhalf_re, hhalf_im] at hre_raw him_raw
    simp only [zero_mul, sub_zero] at hre_raw him_raw
    have hre_simp : alpha ^ 2 + ω ^ 2 =
        beta * (ω ^ 2 * J0 + alpha * (ω ^ 2 / nu) * J1 -
          (ω ^ 2 / 2) * (k ^ 2 + ω ^ 2 / nu ^ 2) * J2) := by
      field_simp [hnu_ne] at hre_raw ⊢
      linarith
    have him_simp : tau * ω * (alpha ^ 2 + ω ^ 2) =
        beta * ω * (alpha * J0 - (ω ^ 2 / nu) * J1 -
          (alpha / 2) * (k ^ 2 + ω ^ 2 / nu ^ 2) * J2) := by
      field_simp [hnu_ne] at him_raw ⊢
      linarith
    have hre : 1 = (beta / (alpha ^ 2 + ω ^ 2)) *
        (ω ^ 2 * J0 + alpha * (ω ^ 2 / nu) * J1 -
          (ω ^ 2 / 2) * (k ^ 2 + ω ^ 2 / nu ^ 2) * J2) := by
      rw [div_mul_eq_mul_div, eq_div_iff hden_ne]
      linarith
    have him : tau = (beta / (alpha ^ 2 + ω ^ 2)) *
        (alpha * J0 - (ω ^ 2 / nu) * J1 -
          (alpha / 2) * (k ^ 2 + ω ^ 2 / nu ^ 2) * J2) := by
      have hfac : ω * (tau * (alpha ^ 2 + ω ^ 2) -
          beta * (alpha * J0 - (ω ^ 2 / nu) * J1 -
            (alpha / 2) * (k ^ 2 + ω ^ 2 / nu ^ 2) * J2)) = 0 := by linarith
      have him_div : tau * (alpha ^ 2 + ω ^ 2) =
          beta * (alpha * J0 - (ω ^ 2 / nu) * J1 -
            (alpha / 2) * (k ^ 2 + ω ^ 2 / nu ^ 2) * J2) := by
        linarith [(mul_eq_zero.mp hfac).resolve_left hω]
      rw [div_mul_eq_mul_div, eq_div_iff hden_ne]
      exact him_div
    have helim :
        alpha * J0 - (ω ^ 2 / nu) * J1 - (alpha / 2) * (k ^ 2 + ω ^ 2 / nu ^ 2) * J2 =
        tau * (ω ^ 2 * J0 + alpha * (ω ^ 2 / nu) * J1 -
          (ω ^ 2 / 2) * (k ^ 2 + ω ^ 2 / nu ^ 2) * J2) := by
      have hbeta_ne : beta ≠ 0 := by
        intro hb0
        rw [hb0, zero_div, zero_mul] at hre
        exact one_ne_zero hre
      have h1 : (beta / (alpha ^ 2 + ω ^ 2)) *
          ((alpha * J0 - (ω ^ 2 / nu) * J1 - (alpha / 2) * (k ^ 2 + ω ^ 2 / nu ^ 2) * J2) -
           tau * (ω ^ 2 * J0 + alpha * (ω ^ 2 / nu) * J1 -
             (ω ^ 2 / 2) * (k ^ 2 + ω ^ 2 / nu ^ 2) * J2)) = 0 := by
        have hA := him
        have hB := congr_arg (fun x => tau * x) hre
        linarith
      have hfac_ne : beta / (alpha ^ 2 + ω ^ 2) ≠ 0 := div_ne_zero hbeta_ne hden_ne
      linarith [(mul_eq_zero.mp h1).resolve_left hfac_ne]
    refine ⟨hre, him, ?_⟩
    simp only [correctedEq527]
    simp only [J0, J1, J2, kernelMomentExact, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, one_mul] at helim
    field_simp [hnu_ne, hr_ne] at helim ⊢
    linarith
  · refine ⟨?_, ?_⟩
    · intro alpha tau nu r ae ai k ω hnu hr
      simp only [paperEq527, correctedEq527]
      field_simp [hnu, hr]
      ring
    · intro ω
      simp only [paperEq527, correctedEq527]
      ring
  · intro alpha tau nu ae k ω
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z; simp [spatialKernel]
    · intro m; simp [kernelMomentExact]
    · simp [paperEq527]
    · simp [correctedEq527]
    · intro beta ⟨_, hdisp⟩
      simp only [linearOp, mul_zero] at hdisp
      have hre := congr_arg Complex.re hdisp
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.zero_re] at hre
      linarith

end BioProblems.ExponentialKernelNeuralField
