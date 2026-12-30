import BioProblems.Statements.StochasticNeuralFieldRigorous

/-!
# Proofs for Stochastic Neural Field Equations: A Rigorous Footing

Complete machine-checked Lean 4 proofs for Olivier Faugeras and James Inglis (2015),
*Journal of Mathematical Biology* 71(2):259–300
(DOI:10.1007/s00285-014-0807-6, PMC4496531, PMID:25069787).
-/

namespace BioProblems.StochasticNeuralFieldRigorous

open MeasureTheory
open scoped FourierTransform

/-! ## General Measure-Theoretic, Integral Cauchy–Schwarz, and Gaussian Helpers -/

private lemma integrable_mul_of_sq_integrable {f g : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hg_m : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun x => (f x) ^ 2) volume)
    (hg2 : Integrable (fun x => (g x) ^ 2) volume) :
    Integrable (fun x => f x * g x) volume := by
  have hdom : Integrable (fun x => ((f x) ^ 2 + (g x) ^ 2) / 2) volume :=
    (hf2.add hg2).div_const 2
  refine hdom.mono' (hf_m.mul hg_m) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul]
  have hsq : 0 ≤ (|f x| - |g x|) ^ 2 := sq_nonneg _
  nlinarith [sq_abs (f x), sq_abs (g x)]

private lemma integral_mul_sq_le_of_integrable {f g : ℝ → ℝ}
    (hf2 : Integrable (fun x => (f x) ^ 2) volume)
    (hg2 : Integrable (fun x => (g x) ^ 2) volume)
    (hfg : Integrable (fun x => f x * g x) volume) :
    (∫ x : ℝ, f x * g x) ^ 2 ≤ (∫ x : ℝ, (f x) ^ 2) * (∫ x : ℝ, (g x) ^ 2) := by
  set A := ∫ x : ℝ, (f x) ^ 2
  set B := ∫ x : ℝ, f x * g x
  set C := ∫ x : ℝ, (g x) ^ 2
  have hA0 : 0 ≤ A := integral_nonneg (fun x => sq_nonneg (f x))
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have h1 : Integrable (fun x => t ^ 2 * (f x) ^ 2) volume := hf2.const_mul (t ^ 2)
    have h2 : Integrable (fun x => 2 * t * (f x * g x)) volume := hfg.const_mul (2 * t)
    have h12 : Integrable (fun x => t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x)) volume := h1.sub h2
    have h_eq : (fun x => (t * f x - g x) ^ 2) =
        (fun x => (t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x)) + (g x) ^ 2) := by
      funext x; ring
    have h_nn : 0 ≤ ∫ x : ℝ, (t * f x - g x) ^ 2 :=
      integral_nonneg (fun x => sq_nonneg _)
    rw [h_eq, integral_add h12 hg2, integral_sub h1 h2,
      integral_const_mul, integral_const_mul] at h_nn
    exact h_nn
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h1 := hquad ((C + 1) / (2 * B))
      rw [← hA_eq] at h1
      have hcalc : (C + 1) / (2 * B) * (2 * B) = C + 1 :=
        div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hBne)
      nlinarith
    rw [hB0, ← hA_eq]
    norm_num
  · have h1 := hquad (B / A)
    have hAne : A ≠ 0 := ne_of_gt hA_pos
    have h2 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hAne]; ring
    rw [h2] at h1
    have h3 : B ^ 2 / A ≤ C := by linarith
    have h4 := (div_le_iff₀ hA_pos).mp h3
    linarith

private lemma weighted_cauchy_schwarz {w d : ℝ → ℝ}
    (hw_nn : ∀ y, 0 ≤ w y)
    (hw_int : Integrable w volume)
    (hwd_int : Integrable (fun y => w y * d y) volume)
    (hwd2_int : Integrable (fun y => w y * (d y) ^ 2) volume) :
    (∫ y : ℝ, w y * d y) ^ 2 ≤ (∫ y : ℝ, w y) * (∫ y : ℝ, w y * (d y) ^ 2) := by
  set A := ∫ y : ℝ, w y
  set B := ∫ y : ℝ, w y * d y
  set C := ∫ y : ℝ, w y * (d y) ^ 2
  have hA0 : 0 ≤ A := integral_nonneg hw_nn
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have h1 : Integrable (fun y => t ^ 2 * w y) volume := hw_int.const_mul (t ^ 2)
    have h2 : Integrable (fun y => 2 * t * (w y * d y)) volume := hwd_int.const_mul (2 * t)
    have h12 : Integrable (fun y => t ^ 2 * w y - 2 * t * (w y * d y)) volume := h1.sub h2
    have h_eq : (fun y => w y * (t - d y) ^ 2) =
        (fun y => (t ^ 2 * w y - 2 * t * (w y * d y)) + w y * (d y) ^ 2) := by
      funext y; ring
    have h_nn : 0 ≤ ∫ y : ℝ, w y * (t - d y) ^ 2 :=
      integral_nonneg (fun y => mul_nonneg (hw_nn y) (sq_nonneg _))
    rw [h_eq, integral_add h12 hwd2_int, integral_sub h1 h2,
      integral_const_mul, integral_const_mul] at h_nn
    exact h_nn
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h1 := hquad ((C + 1) / (2 * B))
      rw [← hA_eq] at h1
      have hcalc : (C + 1) / (2 * B) * (2 * B) = C + 1 :=
        div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hBne)
      nlinarith
    rw [hB0, ← hA_eq]; norm_num
  · have h1 := hquad (B / A)
    have hAne : A ≠ 0 := ne_of_gt hA_pos
    have h2 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hAne]; ring
    rw [h2] at h1
    have h3 : B ^ 2 / A ≤ C := by linarith
    have h4 := (div_le_iff₀ hA_pos).mp h3
    linarith

private lemma conv_sq_le {φ u : ℝ → ℝ}
    (hφ_m : AEStronglyMeasurable φ volume) (hu_m : AEStronglyMeasurable u volume)
    (hφ2 : Integrable (fun z => (φ z) ^ 2) volume)
    (hu2 : Integrable (fun z => (u z) ^ 2) volume) (x : ℝ) :
    (∫ y : ℝ, φ (x - y) * u y) ^ 2 ≤ l2NormSq φ * l2NormSq u := by
  have hφ_shift_m : AEStronglyMeasurable (fun y => φ (x - y)) volume :=
    hφ_m.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hφ_shift2 : Integrable (fun y => (φ (x - y)) ^ 2) volume :=
    hφ2.comp_sub_left x
  have hmul : Integrable (fun y => φ (x - y) * u y) volume :=
    integrable_mul_of_sq_integrable hφ_shift_m hu_m hφ_shift2 hu2
  have hcs := integral_mul_sq_le_of_integrable hφ_shift2 hu2 hmul
  have hshift_eq : (∫ y : ℝ, (φ (x - y)) ^ 2) = l2NormSq φ :=
    integral_sub_left_eq_self (fun z => (φ z) ^ 2) volume x
  rw [hshift_eq] at hcs
  exact hcs

private lemma not_integrable_const_pos {c : ℝ} (hc : 0 < c) :
    ¬ Integrable (fun _ : ℝ => c) volume := by
  intro hint
  have h := integrable_const_iff.mp hint
  rcases h with hc0 | hfin
  · linarith
  · have hlt := hfin.measure_univ_lt_top
    rw [Real.volume_univ] at hlt
    exact lt_irrefl _ hlt

private lemma integral_indicator_Icc_one {a b : ℝ} (hab : a ≤ b) :
    ∫ x : ℝ, Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) x = b - a := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma integral_indicator_Ico_one {a b : ℝ} (hab : a ≤ b) :
    ∫ x : ℝ, Set.indicator (Set.Ico a b) (fun _ => (1 : ℝ)) x = b - a := by
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma integral_indicator_Ioc_one {a b : ℝ} (hab : a ≤ b) :
    ∫ x : ℝ, Set.indicator (Set.Ioc a b) (fun _ => (1 : ℝ)) x = b - a := by
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma integral_exp_neg_mul_sq_shift {b a : ℝ} :
    ∫ x : ℝ, Real.exp (-b * (x - a) ^ 2) = Real.sqrt (Real.pi / b) := by
  rw [integral_sub_right_eq_self (fun x => Real.exp (-b * x ^ 2)) a, integral_gaussian]

private lemma integral_gauss_prod {a b m1 m2 : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x : ℝ, Real.exp (-a * (x - m1) ^ 2) * Real.exp (-b * (x - m2) ^ 2) =
      Real.sqrt (Real.pi / (a + b)) *
        Real.exp (-(a * b / (a + b)) * (m1 - m2) ^ 2) := by
  have hab : 0 < a + b := add_pos ha hb
  have habne : a + b ≠ 0 := ne_of_gt hab
  have h_eq : (fun x : ℝ => Real.exp (-a * (x - m1) ^ 2) * Real.exp (-b * (x - m2) ^ 2)) =
      (fun x : ℝ =>
        Real.exp (-(a * b / (a + b)) * (m1 - m2) ^ 2) *
          Real.exp (-(a + b) * (x - (a * m1 + b * m2) / (a + b)) ^ 2)) := by
    funext x
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [habne]
    ring
  rw [h_eq, integral_const_mul, integral_exp_neg_mul_sq_shift, mul_comm]

private lemma unitGaussBasis_norm_sq : l2NormSq unitGaussBasis = 1 := by
  unfold l2NormSq unitGaussBasis
  have h_eq : (fun z : ℝ => (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(z ^ 2) / 2)) ^ 2) =
      (fun z : ℝ => Real.pi ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 : ℝ) * z ^ 2)) := by
    funext z
    rw [mul_pow, ← Real.rpow_natCast (Real.pi ^ (-(1 / 4 : ℝ))) 2,
      ← Real.rpow_mul (le_of_lt Real.pi_pos), ← Real.exp_nat_mul]
    congr 1
    · congr 1; norm_num
    · congr 1; ring
  rw [h_eq, integral_const_mul, integral_gaussian, div_one]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
  norm_num

private lemma unitGaussBasis_conv_eq (x y : ℝ) :
    ∫ z : ℝ, unitGaussBasis (x - z) * unitGaussBasis (y - z) =
      Real.exp (-((x - y) ^ 2) / 4) := by
  unfold unitGaussBasis
  have h_eq : (fun z : ℝ =>
      (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-((x - z) ^ 2) / 2)) *
        (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-((y - z) ^ 2) / 2))) =
      (fun z : ℝ =>
        Real.pi ^ (-(1 / 2 : ℝ)) *
          (Real.exp (-(1 / 2 : ℝ) * (z - x) ^ 2) * Real.exp (-(1 / 2 : ℝ) * (z - y) ^ 2))) := by
    funext z
    have hp : Real.pi ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ)) = Real.pi ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add Real.pi_pos]; norm_num
    calc (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-((x - z) ^ 2) / 2)) *
            (Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-((y - z) ^ 2) / 2))
        = (Real.pi ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ))) *
            (Real.exp (-((x - z) ^ 2) / 2) * Real.exp (-((y - z) ^ 2) / 2)) := by ring
      _ = Real.pi ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-(1 / 2 : ℝ) * (z - x) ^ 2) * Real.exp (-(1 / 2 : ℝ) * (z - y) ^ 2)) := by
          rw [hp]; congr 2 <;> congr 1 <;> ring
  rw [h_eq, integral_const_mul, integral_gauss_prod (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have h2 : (1 / 2 : ℝ) * (1 / 2) / ((1 / 2) + 1 / 2) = 1 / 4 := by norm_num
  rw [h1, div_one, Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add Real.pi_pos]
  norm_num
  ring_nf

private lemma unitGaussBasis_conv_zero (x : ℝ) :
    ∫ z : ℝ, unitGaussBasis (x - z) * unitGaussBasis z = Real.exp (-(x ^ 2) / 4) := by
  have h := unitGaussBasis_conv_eq x 0
  have h_eq : (fun z : ℝ => unitGaussBasis (x - z) * unitGaussBasis (0 - z)) =
      (fun z : ℝ => unitGaussBasis (x - z) * unitGaussBasis z) := by
    funext z; unfold unitGaussBasis; congr 2; ring
  rw [h_eq] at h
  simpa using h

private lemma tendsto_conv_atTop_zero {φ e : ℝ → ℝ}
    (hφ_m : AEStronglyMeasurable φ volume) (he_m : AEStronglyMeasurable e volume)
    (hφ2 : Integrable (fun z => (φ z) ^ 2) volume)
    (he2 : Integrable (fun z => (e z) ^ 2) volume) :
    Filter.Tendsto (fun x : ℝ => ∫ z : ℝ, φ (x - z) * e z) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set Nφ := Real.sqrt (l2NormSq φ) + 1
  set Ne := Real.sqrt (l2NormSq e) + 1
  have hNφ_pos : 0 < Nφ := by positivity
  have hNe_pos : 0 < Ne := by positivity
  have h_tail_e : Filter.Tendsto
      (fun R : ℝ => ∫ z in (Set.Icc (-R) R)ᶜ, (e z) ^ 2) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun R : ℝ => ∫ z in Set.Icc (-R) R, (e z) ^ 2)
        Filter.atTop (nhds (∫ z : ℝ, (e z) ^ 2)) := by
      have h_sub := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun z => (e z) ^ 2)
        (F := fun (R : ℝ) z => Set.indicator (Set.Icc (-R) R) (fun y => (e y) ^ 2) z)
        (f := fun z => (e z) ^ 2)
        (l := Filter.atTop) (μ := volume)
        (Filter.Eventually.of_forall fun R =>
          (he2.aestronglyMeasurable.indicator measurableSet_Icc))
        (Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)]
          exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) z)
        he2
        (Filter.Eventually.of_forall fun z => by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop |z|] with R hR
          have hz : z ∈ Set.Icc (-R) R := abs_le.mp hR
          simp [Set.indicator_of_mem hz])
      refine h_sub.congr (fun R => ?_)
      rw [integral_indicator measurableSet_Icc]
    have h2 : (fun R : ℝ => ∫ z in (Set.Icc (-R) R)ᶜ, (e z) ^ 2) =
        (fun R : ℝ => (∫ z : ℝ, (e z) ^ 2) - ∫ z in Set.Icc (-R) R, (e z) ^ 2) := by
      funext R
      have hadd := integral_add_compl (s := Set.Icc (-R) R) measurableSet_Icc he2
      linarith
    rw [h2]
    have hsub_t := (tendsto_const_nhds (x := ∫ z : ℝ, (e z) ^ 2)).sub h1
    rwa [sub_self] at hsub_t
  have h_tail_φ : Filter.Tendsto
      (fun R : ℝ => ∫ u in Set.Ioi R, (φ u) ^ 2) Filter.atTop (nhds 0) := by
    have hsub := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u => (φ u) ^ 2)
      (F := fun (R : ℝ) u => Set.indicator (Set.Ioi R) (fun y => (φ y) ^ 2) u)
      (f := fun _ => (0 : ℝ))
      (l := Filter.atTop) (μ := volume)
      (Filter.Eventually.of_forall fun R =>
        (hφ2.aestronglyMeasurable.indicator measurableSet_Ioi))
      (Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)]
        exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) u)
      hφ2
      (Filter.Eventually.of_forall fun u => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop u] with R hR
        have hu : u ∉ Set.Ioi R := not_lt.mpr hR
        simp [Set.indicator_of_notMem hu])
    rw [integral_zero] at hsub
    exact hsub.congr (fun R => integral_indicator measurableSet_Ioi)
  obtain ⟨R1, hR1⟩ := (Metric.tendsto_atTop.mp h_tail_e) ((ε / (2 * Nφ)) ^ 2) (by positivity)
  obtain ⟨R2, hR2⟩ := (Metric.tendsto_atTop.mp h_tail_φ) ((ε / (2 * Ne)) ^ 2) (by positivity)
  set R := max (max R1 R2) 1
  have hR1_le : R1 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR2_le : R2 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have he_tail_lt : ∫ z in (Set.Icc (-R) R)ᶜ, (e z) ^ 2 < (ε / (2 * Nφ)) ^ 2 := by
    have hd := hR1 R hR1_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc.compl (fun _ _ => sq_nonneg _))] at hd
    exact hd
  have hφ_tail_lt : ∫ u in Set.Ioi R, (φ u) ^ 2 < (ε / (2 * Ne)) ^ 2 := by
    have hd := hR2 R hR2_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi (fun _ _ => sq_nonneg _))] at hd
    exact hd
  refine ⟨2 * R + 1, fun x hx => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hφ_shift_m : AEStronglyMeasurable (fun z => φ (x - z)) volume :=
    hφ_m.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hφ_shift2 : Integrable (fun z => (φ (x - z)) ^ 2) volume :=
    hφ2.comp_sub_left x
  have hmul : Integrable (fun z => φ (x - z) * e z) volume :=
    integrable_mul_of_sq_integrable hφ_shift_m he_m hφ_shift2 he2
  have hsplit := integral_add_compl (s := Set.Icc (-R) R) measurableSet_Icc hmul
  rw [← hsplit]
  have hpiece1 : |∫ z in Set.Icc (-R) R, φ (x - z) * e z| < ε / 2 := by
    let f1 := Set.indicator (Set.Icc (-R) R) (fun z => φ (x - z))
    have hf1_eq : (∫ z in Set.Icc (-R) R, φ (x - z) * e z) = ∫ z : ℝ, f1 z * e z := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; funext z
      by_cases hz : z ∈ Set.Icc (-R) R <;> simp [f1, hz]
    have hf1_2 : Integrable (fun z => (f1 z) ^ 2) volume := by
      have : (fun z => (f1 z) ^ 2) = Set.indicator (Set.Icc (-R) R) (fun z => (φ (x - z)) ^ 2) := by
        funext z; by_cases hz : z ∈ Set.Icc (-R) R <;> simp [f1, hz]
      rw [this]; exact hφ_shift2.indicator measurableSet_Icc
    have hcs1 := integral_mul_sq_le_of_integrable hf1_2 he2
      (integrable_mul_of_sq_integrable (hφ_shift_m.indicator measurableSet_Icc) he_m hf1_2 he2)
    have hf1_le : ∫ z : ℝ, (f1 z) ^ 2 ≤ ∫ u in Set.Ioi R, (φ u) ^ 2 := by
      have h_eq1 : (∫ z : ℝ, (f1 z) ^ 2) = ∫ z in Set.Icc (-R) R, (φ (x - z)) ^ 2 := by
        rw [← integral_indicator measurableSet_Icc]
        congr 1; funext z; by_cases hz : z ∈ Set.Icc (-R) R <;> simp [f1, hz]
      rw [h_eq1, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioi]
      have h_shift : (∫ z : ℝ, Set.indicator (Set.Icc (-R) R) (fun z => (φ (x - z)) ^ 2) z) =
          ∫ u : ℝ, Set.indicator (Set.Icc (x - R) (x + R)) (fun u => (φ u) ^ 2) u := by
        rw [← integral_sub_left_eq_self
          (fun u => Set.indicator (Set.Icc (x - R) (x + R)) (fun u => (φ u) ^ 2) u) volume x]
        congr 1; funext z
        by_cases hz : z ∈ Set.Icc (-R) R
        · have hx_mem : x - z ∈ Set.Icc (x - R) (x + R) := ⟨by linarith [hz.2], by linarith [hz.1]⟩
          simp [hz, hx_mem]
        · have hx_nmem : x - z ∉ Set.Icc (x - R) (x + R) := fun hm => hz ⟨by linarith [hm.2], by linarith [hm.1]⟩
          simp [hz, hx_nmem]
      rw [h_shift]
      refine integral_mono (hφ2.indicator measurableSet_Icc) (hφ2.indicator measurableSet_Ioi) fun u => ?_
      by_cases hu : u ∈ Set.Icc (x - R) (x + R)
      · have hu2 : u ∈ Set.Ioi R := by change R < u; linarith [hu.1]
        simp [hu, hu2]
      · simp [hu, Set.indicator_nonneg (fun _ _ => sq_nonneg _) u]
    have hsq_lt : (∫ z : ℝ, f1 z * e z) ^ 2 < (ε / 2) ^ 2 := by
      have hNe_gt : l2NormSq e < Ne ^ 2 := by
        have h0 : 0 ≤ l2NormSq e := integral_nonneg (fun _ => sq_nonneg _)
        have hsq : (Real.sqrt (l2NormSq e)) ^ 2 = l2NormSq e := Real.sq_sqrt h0
        have hsqrt_nn : 0 ≤ Real.sqrt (l2NormSq e) := Real.sqrt_nonneg _
        nlinarith
      have h1 : (∫ z : ℝ, f1 z * e z) ^ 2 ≤ (∫ u in Set.Ioi R, (φ u) ^ 2) * l2NormSq e :=
        le_trans hcs1 (mul_le_mul_of_nonneg_right hf1_le (integral_nonneg (fun _ => sq_nonneg _)))
      have h2 : (∫ u in Set.Ioi R, (φ u) ^ 2) * l2NormSq e < (ε / (2 * Ne)) ^ 2 * Ne ^ 2 := by
        have h_nn : 0 ≤ l2NormSq e := integral_nonneg (fun _ => sq_nonneg _)
        have h_t_nn : 0 ≤ ∫ u in Set.Ioi R, (φ u) ^ 2 :=
          setIntegral_nonneg measurableSet_Ioi (fun _ _ => sq_nonneg _)
        rcases eq_or_lt_of_le h_nn with he0 | he_pos
        · rw [← he0, mul_zero]; positivity
        · exact mul_lt_mul'' hφ_tail_lt hNe_gt h_t_nn h_nn
      have h3 : (ε / (2 * Ne)) ^ 2 * Ne ^ 2 = (ε / 2) ^ 2 := by
        field_simp [ne_of_gt hNe_pos]
      linarith
    rw [hf1_eq]
    have habs_sq : |∫ z : ℝ, f1 z * e z| ^ 2 < (ε / 2) ^ 2 := by simpa [sq_abs] using hsq_lt
    nlinarith [abs_nonneg (∫ z : ℝ, f1 z * e z)]
  have hpiece2 : |∫ z in (Set.Icc (-R) R)ᶜ, φ (x - z) * e z| < ε / 2 := by
    let g2 := Set.indicator (Set.Icc (-R) R)ᶜ e
    have hg2_eq : (∫ z in (Set.Icc (-R) R)ᶜ, φ (x - z) * e z) = ∫ z : ℝ, φ (x - z) * g2 z := by
      rw [← integral_indicator measurableSet_Icc.compl]
      congr 1; funext z
      by_cases hz : z ∈ (Set.Icc (-R) R)ᶜ <;> simp [g2, hz]
    have hg2_2 : Integrable (fun z => (g2 z) ^ 2) volume := by
      have : (fun z => (g2 z) ^ 2) = Set.indicator (Set.Icc (-R) R)ᶜ (fun z => (e z) ^ 2) := by
        funext z; by_cases hz : z ∈ (Set.Icc (-R) R)ᶜ <;> simp [g2, hz]
      rw [this]; exact he2.indicator measurableSet_Icc.compl
    have hcs2 := integral_mul_sq_le_of_integrable hφ_shift2 hg2_2
      (integrable_mul_of_sq_integrable hφ_shift_m (he_m.indicator measurableSet_Icc.compl) hφ_shift2 hg2_2)
    have hshift_eq : (∫ z : ℝ, (φ (x - z)) ^ 2) = l2NormSq φ :=
      integral_sub_left_eq_self (fun z => (φ z) ^ 2) volume x
    have hg2_int_eq : (∫ z : ℝ, (g2 z) ^ 2) = ∫ z in (Set.Icc (-R) R)ᶜ, (e z) ^ 2 := by
      rw [← integral_indicator measurableSet_Icc.compl]
      congr 1; funext z; by_cases hz : z ∈ (Set.Icc (-R) R)ᶜ <;> simp [g2, hz]
    rw [hshift_eq, hg2_int_eq] at hcs2
    have hsq_lt : (∫ z : ℝ, φ (x - z) * g2 z) ^ 2 < (ε / 2) ^ 2 := by
      have hNφ_gt : l2NormSq φ < Nφ ^ 2 := by
        have h0 : 0 ≤ l2NormSq φ := integral_nonneg (fun _ => sq_nonneg _)
        have hsq : (Real.sqrt (l2NormSq φ)) ^ 2 = l2NormSq φ := Real.sq_sqrt h0
        have hsqrt_nn : 0 ≤ Real.sqrt (l2NormSq φ) := Real.sqrt_nonneg _
        nlinarith
      have h_nn : 0 ≤ l2NormSq φ := integral_nonneg (fun _ => sq_nonneg _)
      have h_t_nn : 0 ≤ ∫ z in (Set.Icc (-R) R)ᶜ, (e z) ^ 2 :=
        setIntegral_nonneg measurableSet_Icc.compl (fun _ _ => sq_nonneg _)
      have h2 : l2NormSq φ * (∫ z in (Set.Icc (-R) R)ᶜ, (e z) ^ 2) < Nφ ^ 2 * (ε / (2 * Nφ)) ^ 2 := by
        rcases eq_or_lt_of_le h_t_nn with ht0 | ht_pos
        · rw [← ht0, mul_zero]; positivity
        · exact mul_lt_mul'' hNφ_gt he_tail_lt h_nn h_t_nn
      have h3 : Nφ ^ 2 * (ε / (2 * Nφ)) ^ 2 = (ε / 2) ^ 2 := by
        field_simp [ne_of_gt hNφ_pos]
      linarith
    rw [hg2_eq]
    have habs_sq : |∫ z : ℝ, φ (x - z) * g2 z| ^ 2 < (ε / 2) ^ 2 := by simpa [sq_abs] using hsq_lt
    nlinarith [abs_nonneg (∫ z : ℝ, φ (x - z) * g2 z)]
  calc |(∫ z in Set.Icc (-R) R, φ (x - z) * e z) + ∫ z in (Set.Icc (-R) R)ᶜ, φ (x - z) * e z|
      ≤ |∫ z in Set.Icc (-R) R, φ (x - z) * e z| + |∫ z in (Set.Icc (-R) R)ᶜ, φ (x - z) * e z| :=
        abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hpiece1 hpiece2
    _ = ε := by ring

private lemma tendsto_trace_class_var_zero {φ : ℝ → ℝ} {e : ℕ → ℝ → ℝ} {lam : ℕ → ℝ}
    (hφ_m : AEStronglyMeasurable φ volume)
    (hφ2 : Integrable (fun z => (φ z) ^ 2) volume)
    (he_m : ∀ k, AEStronglyMeasurable (e k) volume)
    (he2 : ∀ k, Integrable (fun z => (e k z) ^ 2) volume)
    (he_le : ∀ k, l2NormSq (e k) ≤ 1)
    (hlam : ∀ k, 0 ≤ lam k)
    (hsum : Summable lam) :
    Filter.Tendsto
      (fun x : ℝ => ∑' k : ℕ, lam k * (∫ z : ℝ, φ (x - z) * e k z) ^ 2)
      Filter.atTop (nhds 0) := by
  have hpt_tendsto : ∀ k : ℕ,
      Filter.Tendsto (fun x : ℝ => lam k * (∫ z : ℝ, φ (x - z) * e k z) ^ 2)
        Filter.atTop (nhds 0) := fun k => by
    have h1 := tendsto_conv_atTop_zero hφ_m (he_m k) hφ2 (he2 k)
    have h2 := (h1.pow 2).const_mul (lam k)
    simpa using h2
  have hbound : ∀ (k : ℕ) (x : ℝ),
      ‖lam k * (∫ z : ℝ, φ (x - z) * e k z) ^ 2‖ ≤ lam k * l2NormSq φ := fun k x => by
    rw [Real.norm_of_nonneg (mul_nonneg (hlam k) (sq_nonneg _))]
    have hcs := conv_sq_le hφ_m (he_m k) hφ2 (he2 k) x
    have hl2_nn : 0 ≤ l2NormSq φ := integral_nonneg (fun _ => sq_nonneg _)
    have h1 : (∫ z : ℝ, φ (x - z) * e k z) ^ 2 ≤ l2NormSq φ := by
      calc (∫ z : ℝ, φ (x - z) * e k z) ^ 2
          ≤ l2NormSq φ * l2NormSq (e k) := hcs
        _ ≤ l2NormSq φ * 1 := mul_le_mul_of_nonneg_left (he_le k) hl2_nn
        _ = l2NormSq φ := mul_one _
    exact mul_le_mul_of_nonneg_left h1 (hlam k)
  have h := tendsto_tsum_of_dominated_convergence
    (hsum.mul_right (l2NormSq φ)) hpt_tendsto
    (Filter.Eventually.of_forall fun x k => hbound k x)
  simpa using h

/-! ## Theorem 1: Q-Wiener Hilbert-Schmidt Embedding & Noise Operator Covariance Audit -/

theorem solution_q_wiener_hilbert_schmidt_and_noise_covariance_audit :
    StatementQWienerHilbertSchmidtAndNoiseCovarianceAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Example 2.1 Hilbert-Schmidt bound
    intro U H _ _ _ _ B e lam he hlam hsum
    have hpt : ∀ k, ‖B (Real.sqrt (lam k) • e k)‖ ^ 2 ≤ ‖B‖ ^ 2 * lam k := fun k => by
      have h1 : ‖B (Real.sqrt (lam k) • e k)‖ ≤ ‖B‖ * ‖Real.sqrt (lam k) • e k‖ :=
        B.le_opNorm _
      have h2 : ‖Real.sqrt (lam k) • e k‖ ≤ Real.sqrt (lam k) := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt (lam k) * ‖e k‖ ≤ Real.sqrt (lam k) * 1 :=
              mul_le_mul_of_nonneg_left (he k) (Real.sqrt_nonneg _)
          _ = Real.sqrt (lam k) := mul_one _
      have h3 : ‖B (Real.sqrt (lam k) • e k)‖ ≤ ‖B‖ * Real.sqrt (lam k) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg B))
      have h4 : ‖B (Real.sqrt (lam k) • e k)‖ ^ 2 ≤ (‖B‖ * Real.sqrt (lam k)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
      rw [mul_pow, Real.sq_sqrt (hlam k)] at h4
      exact h4
    have hsum_rhs : Summable (fun k => ‖B‖ ^ 2 * lam k) := hsum.mul_left (‖B‖ ^ 2)
    have hsum_lhs : Summable (fun k => ‖B (Real.sqrt (lam k) • e k)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun k => sq_nonneg _) hpt hsum_rhs
    refine ⟨hsum_lhs, ?_⟩
    calc ∑' k, ‖B (Real.sqrt (lam k) • e k)‖ ^ 2
        ≤ ∑' k, ‖B‖ ^ 2 * lam k := hsum_lhs.tsum_le_tsum hpt hsum_rhs
      _ = ‖B‖ ^ 2 * ∑' k, lam k := tsum_mul_left
  · -- Part 2: Corrected Sec. 2.7 boundedness & Sec. 2.3 H-Lipschitz for B(h)(u)
    intro Cσ σ φ ρ g h u hCσ hlip hgrow hρ_nn hφ_m hu_m hBh_m hBdiff_m hρ_int hφ2 hu2 hh2 hgh2
    have hconv_bound : ∀ x : ℝ, (∫ y : ℝ, φ (x - y) * u y) ^ 2 ≤ l2NormSq φ * l2NormSq u :=
      conv_sq_le hφ_m hu_m hφ2 hu2
    have hρ_abs : l1Norm ρ = ∫ x : ℝ, ρ x := by
      unfold l1Norm; congr 1; funext x; exact abs_of_nonneg (hρ_nn x)
    constructor
    · have hpt : ∀ x : ℝ, (noiseOp σ φ h u x) ^ 2 * ρ x ≤
          (2 * Cσ ^ 2 * l2NormSq u * l2NormSq φ) * (ρ x + (h x) ^ 2 * ρ x) := fun x => by
        unfold noiseOp
        rw [mul_pow]
        have hσ2 : (σ (h x)) ^ 2 ≤ 2 * Cσ ^ 2 * (1 + (h x) ^ 2) := by
          have ha := hgrow (h x)
          have hsq : (σ (h x)) ^ 2 ≤ (Cσ * (1 + |h x|)) ^ 2 := by
            rw [← sq_abs (σ (h x))]
            exact pow_le_pow_left₀ (abs_nonneg _) ha 2
          have h2 : (1 + |h x|) ^ 2 ≤ 2 * (1 + (h x) ^ 2) := by
            have : 0 ≤ (1 - |h x|) ^ 2 := sq_nonneg _
            nlinarith [sq_abs (h x)]
          have hC2 : 0 ≤ Cσ ^ 2 := sq_nonneg Cσ
          nlinarith [mul_pow Cσ (1 + |h x|) 2]
        have hcb := hconv_bound x
        have hmul_le : (σ (h x)) ^ 2 * (∫ y : ℝ, φ (x - y) * u y) ^ 2 ≤
            (2 * Cσ ^ 2 * (1 + (h x) ^ 2)) * (l2NormSq φ * l2NormSq u) :=
          mul_le_mul hσ2 hcb (sq_nonneg _) (by positivity)
        have hmul_ρ := mul_le_mul_of_nonneg_right hmul_le (hρ_nn x)
        linarith
      have hrhs_int : Integrable
          (fun x => (2 * Cσ ^ 2 * l2NormSq u * l2NormSq φ) * (ρ x + (h x) ^ 2 * ρ x)) volume :=
        (hρ_int.add hh2).const_mul _
      have hlhs_int : Integrable (fun x => (noiseOp σ φ h u x) ^ 2 * ρ x) volume := by
        refine hrhs_int.mono' ((hBh_m.pow 2).mul hρ_int.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hρ_nn x))]
        exact hpt x
      unfold weightedL2NormSq
      calc ∫ x : ℝ, (noiseOp σ φ h u x) ^ 2 * ρ x
          ≤ ∫ x : ℝ, (2 * Cσ ^ 2 * l2NormSq u * l2NormSq φ) * (ρ x + (h x) ^ 2 * ρ x) :=
            integral_mono hlhs_int hrhs_int hpt
        _ = (2 * Cσ ^ 2 * l2NormSq u * l2NormSq φ) * ((∫ x : ℝ, ρ x) + ∫ x : ℝ, (h x) ^ 2 * ρ x) := by
            rw [integral_const_mul, integral_add hρ_int hh2]
        _ = 2 * Cσ ^ 2 * l2NormSq u * l2NormSq φ * (l1Norm ρ + ∫ x : ℝ, (h x) ^ 2 * ρ x) := by
            rw [hρ_abs]
    · have hpt : ∀ x : ℝ, (noiseOp σ φ g u x - noiseOp σ φ h u x) ^ 2 * ρ x ≤
          (Cσ ^ 2 * l2NormSq φ * l2NormSq u) * ((g x - h x) ^ 2 * ρ x) := fun x => by
        unfold noiseOp
        have hfac : (σ (g x) * ∫ y : ℝ, φ (x - y) * u y) - (σ (h x) * ∫ y : ℝ, φ (x - y) * u y) =
            (σ (g x) - σ (h x)) * ∫ y : ℝ, φ (x - y) * u y := by ring
        rw [hfac, mul_pow]
        have hσ2 : (σ (g x) - σ (h x)) ^ 2 ≤ Cσ ^ 2 * (g x - h x) ^ 2 := by
          have ha := hlip (g x) (h x)
          have hsq : (σ (g x) - σ (h x)) ^ 2 ≤ (Cσ * |g x - h x|) ^ 2 := by
            rw [← sq_abs (σ (g x) - σ (h x))]
            exact pow_le_pow_left₀ (abs_nonneg _) ha 2
          rw [mul_pow, sq_abs] at hsq
          exact hsq
        have hcb := hconv_bound x
        have hmul_le : (σ (g x) - σ (h x)) ^ 2 * (∫ y : ℝ, φ (x - y) * u y) ^ 2 ≤
            (Cσ ^ 2 * (g x - h x) ^ 2) * (l2NormSq φ * l2NormSq u) :=
          mul_le_mul hσ2 hcb (sq_nonneg _) (by positivity)
        have hmul_ρ := mul_le_mul_of_nonneg_right hmul_le (hρ_nn x)
        linarith
      have hrhs_int : Integrable
          (fun x => (Cσ ^ 2 * l2NormSq φ * l2NormSq u) * ((g x - h x) ^ 2 * ρ x)) volume :=
        hgh2.const_mul _
      have hlhs_int : Integrable
          (fun x => (noiseOp σ φ g u x - noiseOp σ φ h u x) ^ 2 * ρ x) volume := by
        refine hrhs_int.mono' ((hBdiff_m.pow 2).mul hρ_int.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hρ_nn x))]
        exact hpt x
      unfold weightedL2NormSq
      calc ∫ x : ℝ, (noiseOp σ φ g u x - noiseOp σ φ h u x) ^ 2 * ρ x
          ≤ ∫ x : ℝ, (Cσ ^ 2 * l2NormSq φ * l2NormSq u) * ((g x - h x) ^ 2 * ρ x) :=
            integral_mono hlhs_int hrhs_int hpt
        _ = Cσ ^ 2 * l2NormSq φ * l2NormSq u * ∫ x : ℝ, (g x - h x) ^ 2 * ρ x :=
            integral_const_mul _ _
  · -- Part 3: Erratum 3a witness (Sec. 2.7 missing Cσ^2)
    dsimp only
    let φ : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ))
    have hu_sq : l2NormSq indUnit = 1 := by
      unfold l2NormSq indUnit
      have : (fun x : ℝ => (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) x) ^ 2) =
          Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) := by
        funext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
      rw [this, integral_indicator_Icc_one (by norm_num)]; norm_num
    have hφ_sq : l2NormSq φ = 2 := by
      unfold l2NormSq φ
      have : (fun x : ℝ => (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ)) x) ^ 2) =
          Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ)) := by
        funext x; by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx]
      rw [this, integral_indicator_Icc_one (by norm_num)]; norm_num
    have hρ_l1 : l1Norm indUnit = 1 := by
      unfold l1Norm indUnit
      have : (fun x : ℝ => |Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) x|) =
          Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) := by
        funext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
      rw [this, integral_indicator_Icc_one (by norm_num)]; norm_num
    have hh_zero : weightedL2NormSq indUnit (fun _ => (0 : ℝ)) = 0 := by
      unfold weightedL2NormSq; simp
    have hB_val : weightedL2NormSq indUnit (noiseOp (fun _ => 3) φ (fun _ => 0) indUnit) = 9 := by
      unfold weightedL2NormSq
      have h_eq : (fun x : ℝ => (noiseOp (fun _ => 3) φ (fun _ => 0) indUnit x) ^ 2 * indUnit x) =
          (fun x : ℝ => (9 : ℝ) * Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) x) := by
        funext x
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · have hconv : ∫ y : ℝ, φ (x - y) * indUnit y = 1 := by
            have hfn : (fun y : ℝ => φ (x - y) * indUnit y) =
                Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) := by
              funext y
              by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
              · have hxy : x - y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
                simp [φ, indUnit, hy, hxy]
              · simp [indUnit, hy]
            rw [hfn, integral_indicator_Icc_one (by norm_num)]; norm_num
          unfold noiseOp
          rw [hconv]
          unfold indUnit
          rw [Set.indicator_of_mem hx]
          norm_num
        · unfold indUnit
          rw [Set.indicator_of_notMem hx]
          norm_num
      rw [h_eq, integral_const_mul, integral_indicator_Icc_one (by norm_num)]; norm_num
    refine ⟨fun _ _ => by norm_num, fun a => by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; linarith [abs_nonneg a], hB_val, ?_, ?_⟩
    · rw [hu_sq, hφ_sq, hρ_l1, hh_zero]; norm_num
    · rw [hu_sq, hφ_sq, hρ_l1, hh_zero]; norm_num
  · -- Part 4: Erratum 1b witness (Sec. 2.3 wrong norm ||g - h||_U)
    dsimp only
    constructor
    · unfold weightedL2NormSq
      have h_eq : (fun x : ℝ => ((1 : ℝ) - 0) ^ 2 * Real.exp (-(x ^ 2) / 2)) =
          (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
        funext x; ring_nf
      rw [h_eq, integral_gaussian]
      congr 1; ring
    · have : (fun _ : ℝ => ((1 : ℝ) - 0) ^ 2) = (fun _ : ℝ => (1 : ℝ)) := by funext _; norm_num
      rw [this]
      exact not_integrable_const_pos zero_lt_one
  · -- Part 5: Erratum 3b concrete rank-1 Gaussian counterexample to Eq. (2.17)
    refine ⟨unitGaussBasis_norm_sq, fun x y => ⟨?_, unitGaussBasis_conv_eq x y⟩, ?_⟩
    · rw [unitGaussBasis_conv_zero x, unitGaussBasis_conv_zero y, ← Real.exp_add]
      congr 1; ring
    · exact Real.exp_lt_exp.mpr (by norm_num)
  · -- Part 6: General trace-class asymptotic decay to 0
    intro φ e lam hφ_m hφ2 he_m he2 he_le hlam hsum
    exact tendsto_trace_class_var_zero hφ_m hφ2 he_m he2 he_le hlam hsum

/-! ## Theorem 2: Neural Field Operator Well-Posedness & Kuehn-Riedler / Thm 2.2(c)(i) Audit -/

private lemma integral_inv_one_add_abs_sq :
    ∫ x : ℝ, (1 / (1 + |x|)) ^ 2 = 2 := by
  have hint_all : Integrable (fun x : ℝ => (1 / (1 + |x|)) ^ 2) volume := by
    have hdom : Integrable (fun x : ℝ => 2 * (1 + x ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul 2
    refine hdom.mono'
      ((continuous_const.div (continuous_const.add continuous_abs)
        (fun x => by change (1 : ℝ) + |x| ≠ 0; linarith [abs_nonneg x])).pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : 0 < 1 + |x| := by linarith [abs_nonneg x]
    have h2 : 0 < 1 + x ^ 2 := by positivity
    have hsq : 1 + x ^ 2 ≤ 2 * (1 + |x|) ^ 2 := by
      have : (1 + |x|) ^ 2 = 1 + 2 * |x| + x ^ 2 := by nlinarith [sq_abs x]
      nlinarith [abs_nonneg x]
    rw [div_pow, one_pow, mul_comm, ← div_eq_inv_mul, div_le_div_iff₀ (sq_pos_of_pos h1) h2]
    linarith
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), (1 / (1 + x)) ^ 2 = 1 := by
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => -(1 / (1 + t))) ((1 / (1 + x)) ^ 2) x := fun x hx => by
      have hpos : 1 + x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
      have h2 := h1.inv hpos |>.neg
      have hfn : (fun t : ℝ => -(1 / (1 + t))) = -(fun t : ℝ => 1 + t)⁻¹ := by
        funext t; simp [one_div]
      rw [hfn]
      exact h2.congr_deriv (by field_simp [hpos])
    have hcont : ContinuousWithinAt (fun t : ℝ => -(1 / (1 + t))) (Set.Ici (0 : ℝ)) 0 :=
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)).neg.continuousWithinAt
    have htend : Filter.Tendsto (fun t : ℝ => -(1 / (1 + t))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t : ℝ => (1 + t)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id)
      simpa [one_div] using h1.neg
    have hint_Ioi : IntegrableOn (fun x : ℝ => (1 / (1 + x)) ^ 2) (Set.Ioi (0 : ℝ)) volume := by
      refine (hint_all.integrableOn (s := Set.Ioi 0)).congr_fun (fun x hx => ?_) measurableSet_Ioi
      dsimp only
      rw [abs_of_pos (Set.mem_Ioi.mp hx)]
    have hres := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_Ioi htend
    have hval : (0 : ℝ) - -(1 / (1 + 0)) = 1 := by norm_num
    rw [hval] at hres
    exact hres
  have hIoi_abs : ∫ x in Set.Ioi (0 : ℝ), (1 / (1 + |x|)) ^ 2 = 1 :=
    (setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      rw [abs_of_pos (Set.mem_Ioi.mp hx)]).trans hIoi
  have hIic_abs : ∫ x in Set.Iic (0 : ℝ), (1 / (1 + |x|)) ^ 2 = 1 := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
    rw [← integral_neg_eq_self (Set.indicator (Set.Iio (0 : ℝ)) (fun x => (1 / (1 + |x|)) ^ 2))]
    have hfn : (fun x : ℝ => Set.indicator (Set.Iio (0 : ℝ)) (fun y => (1 / (1 + |y|)) ^ 2) (-x)) =
        Set.indicator (Set.Ioi (0 : ℝ)) (fun x => (1 / (1 + |x|)) ^ 2) := by
      funext x
      by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · have hneg : -x ∈ Set.Iio (0 : ℝ) := Set.mem_Iio.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hx))
        rw [Set.indicator_of_mem hneg, Set.indicator_of_mem hx, abs_neg]
      · have hneg : -x ∉ Set.Iio (0 : ℝ) := fun h => hx (Set.mem_Ioi.mpr (neg_lt_zero.mp (Set.mem_Iio.mp h)))
        rw [Set.indicator_of_notMem hneg, Set.indicator_of_notMem hx]
    rw [hfn, integral_indicator measurableSet_Ioi, hIoi_abs]
  have hsplit := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint_all
  rw [Set.compl_Iic] at hsplit
  linarith

theorem solution_neural_field_operator_well_posedness_and_kuehn_riedler_audit :
    StatementNeuralFieldOperatorWellPosednessAndKuehnRiedlerAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Kuehn-Riedler counterexample
    constructor
    · have hsep : (fun x : ℝ => ∫ y : ℝ, (kuehnRiedlerKernel x y) ^ 2) =
          (fun x : ℝ => (1 / (1 + |x|)) ^ 2 * ∫ y : ℝ, (1 / (1 + |y|)) ^ 2) := by
        funext x
        rw [← integral_const_mul]
        congr 1; funext y
        unfold kuehnRiedlerKernel
        rw [div_pow, div_pow, div_pow, one_pow, mul_pow, one_div, one_div, one_div, mul_inv]
      rw [hsep, integral_inv_one_add_abs_sq, integral_mul_const, integral_inv_one_add_abs_sq]
      norm_num
    · intro x hint
      have hpos_x : 0 < 1 + |x| := by linarith [abs_nonneg x]
      have hint_scaled : Integrable (fun y : ℝ => 1 / (1 + |y|)) volume := by
        have h := hint.const_mul (1 + |x|)
        refine h.congr (Filter.Eventually.of_forall fun y => ?_)
        unfold kuehnRiedlerKernel
        field_simp [ne_of_gt hpos_x]
      have hnot : ¬ IntegrableOn (fun u : ℝ => u ^ (-1 : ℝ)) (Set.Ioi (1 : ℝ)) volume := by
        rw [integrableOn_Ioi_rpow_iff zero_lt_one]
        norm_num
      apply hnot
      have hdom : IntegrableOn (fun u : ℝ => 2 * (1 / (1 + |u|))) (Set.Ioi (1 : ℝ)) volume :=
        (hint_scaled.const_mul 2).integrableOn
      refine hdom.mono'
        ((continuousOn_id.rpow_const (fun u hu => Or.inl (ne_of_gt (lt_trans zero_lt_one hu)))).aestronglyMeasurable measurableSet_Ioi)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : 1 < u := Set.mem_Ioi.mp hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu1
      rw [Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu0)),
        abs_of_pos hu0, one_div, ← one_div u, mul_comm, ← div_eq_inv_mul,
        div_le_div_iff₀ hu0 (by linarith : 0 < 1 + u)]
      linarith
  · -- Part 2: Sigmoid gain bounds & sharp 1/4 Lipschitz constant
    have hderiv : ∀ a : ℝ, HasDerivAt sigmoidGain (sigmoidGain a * (1 - sigmoidGain a)) a := fun a => by
      unfold sigmoidGain
      have hpos : 0 < 1 + Real.exp (-a) := by positivity
      have hd_exp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-a)) a := by
        have h := (Real.hasDerivAt_exp (-a)).comp a (hasDerivAt_neg a)
        exact h.congr_deriv (by ring)
      have hd_den : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t)) (-Real.exp (-a)) a :=
        hd_exp.const_add 1
      have hd_inv := hd_den.inv (ne_of_gt hpos)
      have hfn : (fun t : ℝ => 1 / (1 + Real.exp (-t))) = (fun t : ℝ => 1 + Real.exp (-t))⁻¹ := by
        funext t; simp [one_div]
      rw [hfn]
      exact hd_inv.congr_deriv (by field_simp [ne_of_gt hpos]; ring)
    have hbounds : ∀ a : ℝ, 0 < sigmoidGain a ∧ sigmoidGain a < 1 := fun a => by
      unfold sigmoidGain
      have he : 0 < Real.exp (-a) := Real.exp_pos _
      constructor
      · positivity
      · rw [div_lt_one (by linarith)]; linarith
    refine ⟨fun a => ⟨(hbounds a).1, (hbounds a).2, hderiv a⟩, ?_, ?_⟩
    · intro a b
      have hlip : LipschitzWith (1 / 4 : NNReal) sigmoidGain := by
        refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hderiv x).differentiableAt) (fun x => ?_)
        rw [(hderiv x).deriv]
        have h1 : 0 ≤ sigmoidGain x * (1 - sigmoidGain x) :=
          mul_nonneg (le_of_lt (hbounds x).1) (sub_nonneg.mpr (le_of_lt (hbounds x).2))
        have h2 : sigmoidGain x * (1 - sigmoidGain x) ≤ 1 / 4 := by
          nlinarith [sq_nonneg (sigmoidGain x - 1 / 2)]
        rw [Real.nnnorm_of_nonneg h1]
        exact_mod_cast h2
      have hdist := hlip.dist_le_mul a b
      simpa [Real.dist_eq] using hdist
    · unfold sigmoidGain; norm_num
  · -- Part 3: Theorem 2.2 Case (i) ((C1) + (C2))
    intro CG w G g h hCG hGb hGlip hw1 hw2 hC2 hC1 hg_m hh_m hFh_m hFdiff_m hgh2 hwh hwg
    constructor
    · have hpt : ∀ x : ℝ, (neuralFieldOp w G h x) ^ 2 ≤ CG ^ 2 * (l1Norm (w x)) ^ 2 := fun x => by
        unfold neuralFieldOp l1Norm
        have h1 : |∫ y : ℝ, w x y * G (h y)| ≤ ∫ y : ℝ, |w x y * G (h y)| :=
          abs_integral_le_integral_abs
        have h2 : ∫ y : ℝ, |w x y * G (h y)| ≤ ∫ y : ℝ, CG * |w x y| := by
          refine integral_mono (hwh x).abs ((hw1 x).abs.const_mul CG) fun y => ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hGb (h y)) (abs_nonneg _)
        rw [integral_const_mul] at h2
        have h3 : |∫ y : ℝ, w x y * G (h y)| ≤ CG * ∫ y : ℝ, |w x y| := le_trans h1 h2
        rw [← sq_abs]
        have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        rwa [mul_pow] at h4
      have hrhs_int : Integrable (fun x : ℝ => CG ^ 2 * (l1Norm (w x)) ^ 2) volume :=
        hC2.const_mul (CG ^ 2)
      have hlhs_int : Integrable (fun x : ℝ => (neuralFieldOp w G h x) ^ 2) volume := by
        refine hrhs_int.mono' (hFh_m.pow 2) ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt x
      unfold l2NormSq
      calc ∫ x : ℝ, (neuralFieldOp w G h x) ^ 2
          ≤ ∫ x : ℝ, CG ^ 2 * (l1Norm (w x)) ^ 2 := integral_mono hlhs_int hrhs_int hpt
        _ = CG ^ 2 * ∫ x : ℝ, (l1Norm (w x)) ^ 2 := integral_const_mul _ _
    · have hpt : ∀ x : ℝ, (neuralFieldOp w G g x - neuralFieldOp w G h x) ^ 2 ≤
          CG ^ 2 * (∫ y : ℝ, (w x y) ^ 2) * l2NormSq (fun y => g y - h y) := fun x => by
        unfold neuralFieldOp
        rw [← integral_sub (hwg x) (hwh x)]
        have hrew : (fun y => w x y * G (g y) - w x y * G (h y)) =
            (fun y => w x y * (G (g y) - G (h y))) := by funext y; ring
        have h_wd_int : Integrable (fun y : ℝ => |w x y| * |g y - h y|) volume := by
          refine integrable_mul_of_sq_integrable
            (continuous_abs.comp_aestronglyMeasurable (hw1 x).aestronglyMeasurable)
            (continuous_abs.comp_aestronglyMeasurable (hg_m.sub hh_m)) ?_ ?_
          · simpa [sq_abs] using hw2 x
          · simpa [sq_abs] using hgh2
        have h_diff_int : Integrable (fun y : ℝ => w x y * (G (g y) - G (h y))) volume := by
          rw [← hrew]; exact (hwg x).sub (hwh x)
        have h1 : |∫ y : ℝ, (w x y * G (g y) - w x y * G (h y))| ≤
            CG * ∫ y : ℝ, |w x y| * |g y - h y| := by
          rw [hrew, ← integral_const_mul]
          refine le_trans abs_integral_le_integral_abs ?_
          refine integral_mono h_diff_int.abs (h_wd_int.const_mul CG) fun y => ?_
          rw [abs_mul]
          have := mul_le_mul_of_nonneg_left (hGlip (g y) (h y)) (abs_nonneg (w x y))
          linarith
        have hsq : (∫ y : ℝ, (w x y * G (g y) - w x y * G (h y))) ^ 2 ≤
            CG ^ 2 * (∫ y : ℝ, |w x y| * |g y - h y|) ^ 2 := by
          rw [← sq_abs]
          have h4 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [mul_pow] at h4
        have hcs := integral_mul_sq_le_of_integrable
          (by simpa [sq_abs] using hw2 x)
          (by simpa [sq_abs] using hgh2) h_wd_int
        simp only [sq_abs] at hcs
        have h5 := mul_le_mul_of_nonneg_left hcs (sq_nonneg CG)
        unfold l2NormSq
        linarith
      have hrhs_int : Integrable
          (fun x : ℝ => (CG ^ 2 * l2NormSq (fun y => g y - h y)) * ∫ y : ℝ, (w x y) ^ 2) volume :=
        hC1.const_mul _
      have hlhs_int : Integrable
          (fun x : ℝ => (neuralFieldOp w G g x - neuralFieldOp w G h x) ^ 2) volume := by
        refine hrhs_int.mono' (hFdiff_m.pow 2) ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        linarith [hpt x]
      unfold l2NormSq
      calc ∫ x : ℝ, (neuralFieldOp w G g x - neuralFieldOp w G h x) ^ 2
          ≤ ∫ x : ℝ, (CG ^ 2 * l2NormSq (fun y => g y - h y)) * ∫ y : ℝ, (w x y) ^ 2 :=
            integral_mono hlhs_int hrhs_int (fun x => by linarith [hpt x])
        _ = CG ^ 2 * (∫ x : ℝ, ∫ y : ℝ, (w x y) ^ 2) * ∫ y : ℝ, (g y - h y) ^ 2 := by
            rw [integral_const_mul]; unfold l2NormSq; ring
  · -- Part 4: Theorem 2.2 Case (ii) ((C1') + (C2'))
    intro CG Cw Lam w ρw G g h hCG hCw hLam hGb hGlip hρ_nn hρ_int hw1 hC2p hC1p
      hprod_int hgh_ρ hg_m hh_m hFh_m hFdiff_m hwh hwg
    have hρ_abs : l1Norm ρw = ∫ x : ℝ, ρw x := by
      unfold l1Norm; congr 1; funext x; exact abs_of_nonneg (hρ_nn x)
    constructor
    · have hpt : ∀ x : ℝ, (neuralFieldOp w G h x) ^ 2 * ρw x ≤
          (CG ^ 2 * Cw ^ 2) * ρw x := fun x => by
        unfold neuralFieldOp
        have h1 : |∫ y : ℝ, w x y * G (h y)| ≤ CG * l1Norm (w x) := by
          unfold l1Norm
          calc |∫ y : ℝ, w x y * G (h y)|
              ≤ ∫ y : ℝ, |w x y * G (h y)| := abs_integral_le_integral_abs
            _ ≤ ∫ y : ℝ, CG * |w x y| := by
                refine integral_mono (hwh x).abs ((hw1 x).abs.const_mul CG) fun y => ?_
                rw [abs_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (hGb (h y)) (abs_nonneg _)
            _ = CG * ∫ y : ℝ, |w x y| := integral_const_mul _ _
        have h2 : |∫ y : ℝ, w x y * G (h y)| ≤ CG * Cw :=
          le_trans h1 (mul_le_mul_of_nonneg_left (hC2p x) hCG)
        have hsq : (∫ y : ℝ, w x y * G (h y)) ^ 2 ≤ CG ^ 2 * Cw ^ 2 := by
          rw [← sq_abs]
          have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
          rwa [mul_pow] at h3
        exact mul_le_mul_of_nonneg_right hsq (hρ_nn x)
      have hrhs_int : Integrable (fun x : ℝ => (CG ^ 2 * Cw ^ 2) * ρw x) volume :=
        hρ_int.const_mul _
      have hlhs_int : Integrable (fun x : ℝ => (neuralFieldOp w G h x) ^ 2 * ρw x) volume := by
        refine hrhs_int.mono' ((hFh_m.pow 2).mul hρ_int.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hρ_nn x))]
        exact hpt x
      unfold weightedL2NormSq
      calc ∫ x : ℝ, (neuralFieldOp w G h x) ^ 2 * ρw x
          ≤ ∫ x : ℝ, (CG ^ 2 * Cw ^ 2) * ρw x := integral_mono hlhs_int hrhs_int hpt
        _ = CG ^ 2 * Cw ^ 2 * l1Norm ρw := by rw [integral_const_mul, hρ_abs]
    · have h_inner_int_ae : ∀ᵐ x ∂volume,
          Integrable (fun y : ℝ => |w x y| * (g y - h y) ^ 2 * ρw x) volume :=
        hprod_int.prod_right_ae
      have hpt_ae : ∀ᵐ x ∂volume,
          (neuralFieldOp w G g x - neuralFieldOp w G h x) ^ 2 * ρw x ≤
            CG ^ 2 * Cw * ∫ y : ℝ, |w x y| * (g y - h y) ^ 2 * ρw x := by
        filter_upwards [h_inner_int_ae] with x hx_int
        rcases eq_or_lt_of_le (hρ_nn x) with hρ0 | hρ_pos
        · rw [← hρ0, mul_zero]
          have : (fun y : ℝ => |w x y| * (g y - h y) ^ 2 * 0) = fun _ => 0 := by funext _; ring
          rw [this, integral_zero, mul_zero]
        · have hx_int2 : Integrable (fun y : ℝ => |w x y| * (g y - h y) ^ 2) volume := by
            have h := hx_int.div_const (ρw x)
            refine h.congr (Filter.Eventually.of_forall fun y => ?_)
            field_simp [ne_of_gt hρ_pos]
          have hx_int1 : Integrable (fun y : ℝ => |w x y| * |g y - h y|) volume := by
            have hdom : Integrable (fun y : ℝ => (|w x y| + |w x y| * (g y - h y) ^ 2) / 2) volume :=
              ((hw1 x).abs.add hx_int2).div_const 2
            refine hdom.mono'
              ((continuous_abs.comp_aestronglyMeasurable (hw1 x).aestronglyMeasurable).mul
                (continuous_abs.comp_aestronglyMeasurable (hg_m.sub hh_m))) ?_
            filter_upwards with y
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
            have hsq : 0 ≤ (1 - |g y - h y|) ^ 2 := sq_nonneg _
            have hle : |g y - h y| ≤ (1 + (g y - h y) ^ 2) / 2 := by nlinarith [sq_abs (g y - h y)]
            have := mul_le_mul_of_nonneg_left hle (abs_nonneg (w x y))
            linarith
          unfold neuralFieldOp
          rw [← integral_sub (hwg x) (hwh x)]
          have hrew : (fun y => w x y * G (g y) - w x y * G (h y)) =
              (fun y => w x y * (G (g y) - G (h y))) := by funext y; ring
          have h_diff_int : Integrable (fun y : ℝ => w x y * (G (g y) - G (h y))) volume := by
            rw [← hrew]; exact (hwg x).sub (hwh x)
          have h1 : |∫ y : ℝ, (w x y * G (g y) - w x y * G (h y))| ≤
              CG * ∫ y : ℝ, |w x y| * |g y - h y| := by
            rw [hrew, ← integral_const_mul]
            refine le_trans abs_integral_le_integral_abs ?_
            refine integral_mono h_diff_int.abs (hx_int1.const_mul CG) fun y => ?_
            rw [abs_mul]
            have := mul_le_mul_of_nonneg_left (hGlip (g y) (h y)) (abs_nonneg (w x y))
            linarith
          have hsq : (∫ y : ℝ, (w x y * G (g y) - w x y * G (h y))) ^ 2 ≤
              CG ^ 2 * (∫ y : ℝ, |w x y| * |g y - h y|) ^ 2 := by
            rw [← sq_abs]
            have h4 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            rwa [mul_pow] at h4
          have hcs := weighted_cauchy_schwarz (fun y => abs_nonneg (w x y)) (hw1 x).abs hx_int1
            (by simpa [sq_abs] using hx_int2)
          simp only [sq_abs] at hcs
          have h_c2 : (∫ y : ℝ, |w x y|) ≤ Cw := hC2p x
          have h_nn2 : 0 ≤ ∫ y : ℝ, |w x y| * (g y - h y) ^ 2 :=
            integral_nonneg (fun y => mul_nonneg (abs_nonneg _) (sq_nonneg _))
          have hcomb : (∫ y : ℝ, |w x y| * |g y - h y|) ^ 2 ≤
              Cw * ∫ y : ℝ, |w x y| * (g y - h y) ^ 2 :=
            le_trans hcs (mul_le_mul_of_nonneg_right h_c2 h_nn2)
          have hmul1 : (∫ y : ℝ, (w x y * G (g y) - w x y * G (h y))) ^ 2 ≤
              CG ^ 2 * Cw * ∫ y : ℝ, |w x y| * (g y - h y) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hcomb (sq_nonneg CG)
            linarith
          have hmul2 := mul_le_mul_of_nonneg_right hmul1 (hρ_nn x)
          have hpull : (∫ y : ℝ, |w x y| * (g y - h y) ^ 2) * ρw x =
              ∫ y : ℝ, |w x y| * (g y - h y) ^ 2 * ρw x := by
            rw [← integral_mul_const]
          calc (∫ y : ℝ, (w x y * G (g y) - w x y * G (h y))) ^ 2 * ρw x
              ≤ (CG ^ 2 * Cw * ∫ y : ℝ, |w x y| * (g y - h y) ^ 2) * ρw x := hmul2
            _ = CG ^ 2 * Cw * ((∫ y : ℝ, |w x y| * (g y - h y) ^ 2) * ρw x) := by ring
            _ = CG ^ 2 * Cw * ∫ y : ℝ, |w x y| * (g y - h y) ^ 2 * ρw x := by rw [hpull]
      have hrhs_int : Integrable
          (fun x : ℝ => CG ^ 2 * Cw * ∫ y : ℝ, |w x y| * (g y - h y) ^ 2 * ρw x) volume :=
        hprod_int.integral_prod_left.const_mul _
      have hlhs_int : Integrable
          (fun x : ℝ => (neuralFieldOp w G g x - neuralFieldOp w G h x) ^ 2 * ρw x) volume := by
        refine hrhs_int.mono' ((hFdiff_m.pow 2).mul hρ_int.aestronglyMeasurable) ?_
        filter_upwards [hpt_ae] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hρ_nn x))]
        exact hx
      have hswap : (∫ x : ℝ, ∫ y : ℝ, |w x y| * (g y - h y) ^ 2 * ρw x) =
          ∫ y : ℝ, ∫ x : ℝ, |w x y| * (g y - h y) ^ 2 * ρw x :=
        integral_integral_swap hprod_int
      have houter_le : (∫ y : ℝ, ∫ x : ℝ, |w x y| * (g y - h y) ^ 2 * ρw x) ≤
          Lam * weightedL2NormSq ρw (fun y => g y - h y) := by
        unfold weightedL2NormSq
        rw [← integral_const_mul]
        refine integral_mono hprod_int.integral_prod_right (hgh_ρ.const_mul Lam) fun y => ?_
        have hrew : (fun x : ℝ => |w x y| * (g y - h y) ^ 2 * ρw x) =
            (fun x : ℝ => (g y - h y) ^ 2 * (|w x y| * ρw x)) := by funext x; ring
        rw [hrew, integral_const_mul]
        have := mul_le_mul_of_nonneg_left (hC1p y) (sq_nonneg (g y - h y))
        linarith
      unfold weightedL2NormSq
      calc ∫ x : ℝ, (neuralFieldOp w G g x - neuralFieldOp w G h x) ^ 2 * ρw x
          ≤ ∫ x : ℝ, CG ^ 2 * Cw * ∫ y : ℝ, |w x y| * (g y - h y) ^ 2 * ρw x :=
            integral_mono_ae hlhs_int hrhs_int hpt_ae
        _ = CG ^ 2 * Cw * ∫ x : ℝ, ∫ y : ℝ, |w x y| * (g y - h y) ^ 2 * ρw x :=
            integral_const_mul _ _
        _ = CG ^ 2 * Cw * ∫ y : ℝ, ∫ x : ℝ, |w x y| * (g y - h y) ^ 2 * ρw x := by rw [hswap]
        _ ≤ CG ^ 2 * Cw * (Lam * weightedL2NormSq ρw (fun y => g y - h y)) :=
            mul_le_mul_of_nonneg_left houter_le (by positivity)
        _ = CG ^ 2 * Lam * Cw * weightedL2NormSq ρw (fun y => g y - h y) := by ring
  · -- Part 5: Erratum 1a counterexample (Proof of Thm 2.2(c)(i) missing square)
    dsimp only
    let ind4 : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 4) (fun _ => (1 : ℝ))
    have hind4_sq : (fun x : ℝ => (ind4 x) ^ 2) = ind4 := by
      funext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 4 <;> simp [ind4, hx]
    have hind4_int : ∫ x : ℝ, ind4 x = 4 := by
      unfold ind4; rw [integral_indicator_Icc_one (by norm_num)]; norm_num
    have hclamp_bd : ∀ a : ℝ, |clampUnit a| ≤ 1 := fun a => by
      unfold clampUnit
      rw [abs_le]
      constructor
      · exact le_max_left _ _
      · exact max_le (by norm_num) (min_le_left _ _)
    have hclamp_lip : ∀ a b : ℝ, |clampUnit a - clampUnit b| ≤ |a - b| := fun a b => by
      have hmin : ∀ x y : ℝ, |min (1 : ℝ) x - min 1 y| ≤ |x - y| := fun x y => by
        rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy
        · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
        · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (sub_nonneg.mpr hy)]
          exact le_trans (by linarith) (le_abs_self (x - y))
        · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (sub_nonpos.mpr hx)]
          exact le_trans (by linarith) (neg_le_abs (x - y))
        · rw [min_eq_right hx, min_eq_right hy]
      have hmax : ∀ x y : ℝ, |max (-1 : ℝ) x - max (-1) y| ≤ |x - y| := fun x y => by
        rcases le_total (-1 : ℝ) x with hx | hx <;> rcases le_total (-1 : ℝ) y with hy | hy
        · rw [max_eq_right hx, max_eq_right hy]
        · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hx)]
          exact le_trans (by linarith) (le_abs_self (x - y))
        · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (sub_nonpos.mpr hy)]
          exact le_trans (by linarith) (neg_le_abs (x - y))
        · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
      unfold clampUnit
      exact le_trans (hmax _ _) (hmin a b)
    have hw_sq : (∫ x : ℝ, ∫ y : ℝ, (ind4 x * ind4 y) ^ 2) = 16 := by
      have h1 : (fun x : ℝ => ∫ y : ℝ, (ind4 x * ind4 y) ^ 2) =
          (fun x : ℝ => ind4 x * ∫ y : ℝ, ind4 y) := by
        funext x
        have : (fun y : ℝ => (ind4 x * ind4 y) ^ 2) = (fun y : ℝ => ind4 x * ind4 y) := by
          funext y
          rw [mul_pow]
          have h1x : (ind4 x) ^ 2 = ind4 x := congrFun hind4_sq x
          have h1y : (ind4 y) ^ 2 = ind4 y := congrFun hind4_sq y
          rw [h1x, h1y]
        rw [this, integral_const_mul]
      rw [h1, hind4_int, integral_mul_const, hind4_int]; norm_num
    have hdiff_sq : l2NormSq (fun y : ℝ => ind4 y - (0 : ℝ)) = 4 := by
      unfold l2NormSq
      have : (fun y : ℝ => (ind4 y - 0) ^ 2) = ind4 := by
        funext y; simp [congrFun hind4_sq y]
      rw [this, hind4_int]
    have hF_sq : l2NormSq (fun x =>
        neuralFieldOp (fun x y => ind4 x * ind4 y) clampUnit ind4 x -
          neuralFieldOp (fun x y => ind4 x * ind4 y) clampUnit (fun _ => 0) x) = 64 := by
      unfold l2NormSq neuralFieldOp
      have h0 : clampUnit 0 = 0 := by unfold clampUnit; norm_num
      have h1 : clampUnit 1 = 1 := by unfold clampUnit; norm_num
      have h_eq : (fun x : ℝ =>
          ((∫ y : ℝ, ind4 x * ind4 y * clampUnit (ind4 y)) -
            (∫ y : ℝ, ind4 x * ind4 y * clampUnit 0)) ^ 2) =
          (fun x : ℝ => (16 : ℝ) * ind4 x) := by
        funext x
        have hzero : ∫ y : ℝ, ind4 x * ind4 y * clampUnit 0 = 0 := by simp [h0]
        have hpos : ∫ y : ℝ, ind4 x * ind4 y * clampUnit (ind4 y) = 4 * ind4 x := by
          have : (fun y : ℝ => ind4 x * ind4 y * clampUnit (ind4 y)) =
              (fun y : ℝ => ind4 x * ind4 y) := by
            funext y
            by_cases hy : y ∈ Set.Icc (0 : ℝ) 4
            · simp [ind4, hy, h1]
            · simp [ind4, hy]
          rw [this, integral_const_mul, hind4_int]; ring
        rw [hzero, hpos, sub_zero, mul_pow]
        have hsqx : (ind4 x) ^ 2 = ind4 x := congrFun hind4_sq x
        rw [hsqx]; ring
      rw [h_eq, integral_const_mul, hind4_int]; norm_num
    refine ⟨hclamp_bd, hclamp_lip, hw_sq, ?_, hdiff_sq, hF_sq, by norm_num, by norm_num⟩
    rw [hdiff_sq]
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]

/-! ## Theorem 4: Walsh Picard Contraction, Gronwall Uniqueness & Hölder Regularity -/

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * x)) x :=
  ((Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id' x).const_mul c)).congr_deriv (by ring)

private lemma gronwall_general {T A L : ℝ} {ψ : ℝ → ℝ}
    (hT : 0 ≤ T) (_hA : 0 ≤ A) (hL : 0 ≤ L)
    (hcont : ContinuousOn ψ (Set.Icc 0 T))
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ ψ t ∧ ψ t ≤ A + L * ∫ s in (0 : ℝ)..t, ψ s) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ψ t ≤ A * Real.exp (L * t) := by
  intro t ht
  rcases eq_or_lt_of_le hL with hL0 | hL_pos
  · rw [← hL0, zero_mul, Real.exp_zero, mul_one]
    have h := (hbound t ht).2
    rw [← hL0, zero_mul, add_zero] at h
    exact h
  · let F : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, ψ s
    let h : ℝ → ℝ := fun u => Real.exp (-L * u) * F u - (A / L) * (1 - Real.exp (-L * u))
    have hF_cont : ContinuousOn F (Set.Icc 0 T) := by
      have hint_uIcc : IntegrableOn ψ (Set.uIcc 0 T) volume := by
        rw [Set.uIcc_of_le hT]
        exact hcont.integrableOn_Icc
      have h := intervalIntegral.continuousOn_primitive_interval hint_uIcc
      rwa [Set.uIcc_of_le hT] at h
    have hh_cont : ContinuousOn h (Set.Icc 0 T) := by
      have hexp_c : ContinuousOn (fun u : ℝ => Real.exp (-L * u)) (Set.Icc 0 T) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      exact (hexp_c.mul hF_cont).sub (continuousOn_const.mul (continuousOn_const.sub hexp_c))
    have hh_deriv_open : ∀ u ∈ Set.Ioo (0 : ℝ) T,
        HasDerivAt h (Real.exp (-L * u) * (ψ u - (A + L * F u))) u := fun u hu => by
      have hu_cc : u ∈ Set.Icc (0 : ℝ) T := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
      have h_int : IntervalIntegrable ψ volume 0 u :=
        (hcont.mono (Set.uIcc_subset_Icc ⟨le_refl 0, hT⟩ hu_cc)).intervalIntegrable
      have h_ca : ContinuousAt ψ u := hcont.continuousAt (Icc_mem_nhds hu.1 hu.2)
      have h_meas : StronglyMeasurableAtFilter ψ (nhds u) volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hcont.mono Set.Ioo_subset_Icc_self) u hu
      have hF_d : HasDerivAt F (ψ u) u :=
        intervalIntegral.integral_hasDerivAt_right h_int h_meas h_ca
      have hd_exp := hasDerivAt_exp_mul (-L) u
      have hd1 := hd_exp.mul hF_d
      have hd2 := ((hasDerivAt_const u (1 : ℝ)).sub hd_exp).const_mul (A / L)
      refine (hd1.sub hd2).congr_deriv ?_
      have hLne : L ≠ 0 := ne_of_gt hL_pos
      field_simp [hLne]
      ring
    have hh_anti : AntitoneOn h (Set.Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hh_cont
        (fun u hu => by
          rw [interior_Icc] at hu
          exact (hh_deriv_open u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          rw [(hh_deriv_open u hu).deriv]
          have hle := (hbound u ⟨le_of_lt hu.1, le_of_lt hu.2⟩).2
          have hsub : ψ u - (A + L * F u) ≤ 0 := by linarith
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hsub)
    have hh_le : h t ≤ h 0 := hh_anti ⟨le_refl 0, hT⟩ ht ht.1
    have hh0 : h 0 = 0 := by simp [h, F]
    rw [hh0] at hh_le
    have hF_le : L * F t ≤ A * (Real.exp (L * t) - 1) := by
      have h1 : Real.exp (-L * t) * F t ≤ (A / L) * (1 - Real.exp (-L * t)) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt hL_pos) (le_of_lt (Real.exp_pos (L * t))))
      have hexp : Real.exp (L * t) * Real.exp (-L * t) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hLne : L ≠ 0 := ne_of_gt hL_pos
      have h_lhs : L * Real.exp (L * t) * (Real.exp (-L * t) * F t) = L * F t := by
        calc L * Real.exp (L * t) * (Real.exp (-L * t) * F t)
            = L * (Real.exp (L * t) * Real.exp (-L * t)) * F t := by ring
          _ = L * F t := by rw [hexp]; ring
      have h_rhs : L * Real.exp (L * t) * ((A / L) * (1 - Real.exp (-L * t))) =
          A * (Real.exp (L * t) - 1) := by
        have : L * (A / L) = A := mul_div_cancel₀ A hLne
        calc L * Real.exp (L * t) * ((A / L) * (1 - Real.exp (-L * t)))
            = (L * (A / L)) * (Real.exp (L * t) - Real.exp (L * t) * Real.exp (-L * t)) := by ring
          _ = A * (Real.exp (L * t) - 1) := by rw [this, hexp]
      linarith
    have hbd := (hbound t ht).2
    linarith

private lemma integral_gauss_x2 {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = Real.sqrt (Real.pi / a) / (2 * a) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => -(t / (2 * a)) * Real.exp (-a * t ^ 2))
        (x ^ 2 * Real.exp (-a * x ^ 2) - (1 / (2 * a)) * Real.exp (-a * x ^ 2)) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -(t / (2 * a))) (-(1 / (2 * a))) x :=
      ((hasDerivAt_id' x).div_const (2 * a)).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t ^ 2))
        ((-2 * a * x) * Real.exp (-a * x ^ 2)) x := by
      have hp : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-2 * a * x) x := by
        have := (hasDerivAt_pow 2 x).const_mul (-a)
        exact this.congr_deriv (by norm_num; ring)
      have hc := (Real.hasDerivAt_exp (-a * x ^ 2)).comp x hp
      exact hc.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by field_simp [ne_of_gt ha]; ring)
  have h_tend_top : Filter.Tendsto (fun t : ℝ => -(t / (2 * a)) * Real.exp (-a * t ^ 2))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => u * Real.exp (-u)) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := h1.comp (Filter.tendsto_id.const_mul_atTop ha)
    have h3 : Filter.Tendsto (fun t : ℝ => t * Real.exp (-a * t ^ 2)) Filter.atTop (nhds 0) := by
      have hdom : ∀ t : ℝ, 1 ≤ t → ‖t * Real.exp (-a * t ^ 2)‖ ≤ (1 / a) * ((a * t) * Real.exp (-(a * t))) := by
        intro t ht
        have h_nn : 0 ≤ t * Real.exp (-a * t ^ 2) := by positivity
        rw [Real.norm_of_nonneg h_nn]
        have ht_sq : t ≤ t ^ 2 := by nlinarith
        have hle : -a * t ^ 2 ≤ -(a * t) := by nlinarith
        have hexp := Real.exp_le_exp.mpr hle
        have hane : a ≠ 0 := ne_of_gt ha
        calc t * Real.exp (-a * t ^ 2)
            ≤ t * Real.exp (-(a * t)) := mul_le_mul_of_nonneg_left hexp (by linarith)
          _ = (1 / a) * ((a * t) * Real.exp (-(a * t))) := by field_simp [hane]
      refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, hdom⟩) ?_
      have h2m := h2.const_mul (1 / a)
      rw [mul_zero] at h2m
      exact h2m
    have h4 := h3.const_mul (-(1 / (2 * a)))
    rw [mul_zero] at h4
    exact h4.congr (fun t => by ring)
  have h_tend_bot : Filter.Tendsto (fun t : ℝ => -(t / (2 * a)) * Real.exp (-a * t ^ 2))
      Filter.atBot (nhds 0) := by
    have h1 := (h_tend_top.comp Filter.tendsto_neg_atBot_atTop).neg
    rw [neg_zero] at h1
    exact h1.congr (fun t => by simp only [Function.comp_apply, neg_sq]; ring)
  have hint_x2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) volume := by
    have hdom : Integrable (fun x : ℝ => (2 / a) * Real.exp (-(a / 2) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul (2 / a)
    refine hdom.mono' ((continuous_pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : (a / 2) * x ^ 2 ≤ Real.exp ((a / 2) * x ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * x ^ 2)]
    have hx2 : x ^ 2 ≤ (2 / a) * Real.exp ((a / 2) * x ^ 2) := by
      have hane : a ≠ 0 := ne_of_gt ha
      calc x ^ 2 = (2 / a) * ((a / 2) * x ^ 2) := by field_simp [hane]
        _ ≤ (2 / a) * Real.exp ((a / 2) * x ^ 2) := mul_le_mul_of_nonneg_left hexp (by positivity)
    calc x ^ 2 * Real.exp (-a * x ^ 2)
        ≤ (2 / a) * Real.exp ((a / 2) * x ^ 2) * Real.exp (-a * x ^ 2) :=
          mul_le_mul_of_nonneg_right hx2 (le_of_lt (Real.exp_pos _))
      _ = (2 / a) * Real.exp (-(a / 2) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_e : Integrable (fun x : ℝ => (1 / (2 * a)) * Real.exp (-a * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq ha).const_mul _
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv (hint_x2.sub hint_e) h_tend_bot h_tend_top
  rw [sub_self, integral_sub hint_x2 hint_e, integral_const_mul, integral_gaussian] at hftc
  have : (1 / (2 * a)) * Real.sqrt (Real.pi / a) = Real.sqrt (Real.pi / a) / (2 * a) := by ring
  linarith

private lemma integral_gauss_x4 {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 4 * Real.exp (-a * x ^ 2) = 3 * Real.sqrt (Real.pi / a) / (4 * a ^ 2) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => -(t ^ 3 / (2 * a)) * Real.exp (-a * t ^ 2))
        (x ^ 4 * Real.exp (-a * x ^ 2) - (3 / (2 * a)) * (x ^ 2 * Real.exp (-a * x ^ 2))) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 3 / (2 * a))) (-(3 * x ^ 2 / (2 * a))) x := by
      have := ((hasDerivAt_pow 3 x).div_const (2 * a)).neg
      exact this.congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t ^ 2))
        ((-2 * a * x) * Real.exp (-a * x ^ 2)) x := by
      have hp : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-2 * a * x) x :=
        ((hasDerivAt_pow 2 x).const_mul (-a)).congr_deriv (by norm_num; ring)
      have hc := (Real.hasDerivAt_exp (-a * x ^ 2)).comp x hp
      exact hc.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by field_simp [ne_of_gt ha]; ring)
  have h_tend_top : Filter.Tendsto (fun t : ℝ => -(t ^ 3 / (2 * a)) * Real.exp (-a * t ^ 2))
      Filter.atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (Filter.tendsto_id.const_mul_atTop ha)
    have h3 : Filter.Tendsto (fun t : ℝ => t ^ 3 * Real.exp (-a * t ^ 2)) Filter.atTop (nhds 0) := by
      have hdom : ∀ t : ℝ, 1 ≤ t →
          ‖t ^ 3 * Real.exp (-a * t ^ 2)‖ ≤ (1 / a ^ 3) * ((a * t) ^ 3 * Real.exp (-(a * t))) := by
        intro t ht
        rw [Real.norm_of_nonneg (by positivity)]
        have ht_sq : t ≤ t ^ 2 := by nlinarith
        have hexp := Real.exp_le_exp.mpr (show -a * t ^ 2 ≤ -(a * t) by nlinarith)
        have hane : a ≠ 0 := ne_of_gt ha
        calc t ^ 3 * Real.exp (-a * t ^ 2)
            ≤ t ^ 3 * Real.exp (-(a * t)) := mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (1 / a ^ 3) * ((a * t) ^ 3 * Real.exp (-(a * t))) := by field_simp [hane]
      refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, hdom⟩) ?_
      have h1m := h1.const_mul (1 / a ^ 3)
      rw [mul_zero] at h1m
      exact h1m
    have h4 := h3.const_mul (-(1 / (2 * a)))
    rw [mul_zero] at h4
    exact h4.congr (fun t => by ring)
  have h_tend_bot : Filter.Tendsto (fun t : ℝ => -(t ^ 3 / (2 * a)) * Real.exp (-a * t ^ 2))
      Filter.atBot (nhds 0) := by
    have h1 := (h_tend_top.comp Filter.tendsto_neg_atBot_atTop).neg
    rw [neg_zero] at h1
    exact h1.congr (fun t => by simp only [Function.comp_apply, neg_sq]; ring)
  have hint_x4 : Integrable (fun x : ℝ => x ^ 4 * Real.exp (-a * x ^ 2)) volume := by
    have hdom : Integrable (fun x : ℝ => (8 / a ^ 2) * Real.exp (-(a / 2) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul (8 / a ^ 2)
    refine hdom.mono' ((continuous_pow 4).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (a / 2) * x ^ 2 by positivity) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have hx4 : x ^ 4 ≤ (8 / a ^ 2) * Real.exp ((a / 2) * x ^ 2) := by
      have hane : a ≠ 0 := ne_of_gt ha
      have hle : ((a / 2) * x ^ 2) ^ 2 / 2 ≤ Real.exp ((a / 2) * x ^ 2) := by nlinarith
      calc x ^ 4 = (8 / a ^ 2) * (((a / 2) * x ^ 2) ^ 2 / 2) := by field_simp [hane]; ring
        _ ≤ (8 / a ^ 2) * Real.exp ((a / 2) * x ^ 2) := mul_le_mul_of_nonneg_left hle (by positivity)
    calc x ^ 4 * Real.exp (-a * x ^ 2)
        ≤ (8 / a ^ 2) * Real.exp ((a / 2) * x ^ 2) * Real.exp (-a * x ^ 2) :=
          mul_le_mul_of_nonneg_right hx4 (le_of_lt (Real.exp_pos _))
      _ = (8 / a ^ 2) * Real.exp (-(a / 2) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_x2 : Integrable (fun x : ℝ => (3 / (2 * a)) * (x ^ 2 * Real.exp (-a * x ^ 2))) volume := by
    have hdom : Integrable (fun x : ℝ => (3 / a ^ 2) * Real.exp (-(a / 2) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul (3 / a ^ 2)
    refine hdom.mono' (continuous_const.mul ((continuous_pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))))).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : (a / 2) * x ^ 2 ≤ Real.exp ((a / 2) * x ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * x ^ 2)]
    have hane : a ≠ 0 := ne_of_gt ha
    calc (3 / (2 * a)) * (x ^ 2 * Real.exp (-a * x ^ 2))
        = (3 / a ^ 2) * ((a / 2) * x ^ 2) * Real.exp (-a * x ^ 2) := by field_simp [hane]
      _ ≤ (3 / a ^ 2) * Real.exp ((a / 2) * x ^ 2) * Real.exp (-a * x ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
            (le_of_lt (Real.exp_pos _))
      _ = (3 / a ^ 2) * Real.exp (-(a / 2) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv (hint_x4.sub hint_x2) h_tend_bot h_tend_top
  rw [sub_self, integral_sub hint_x4 hint_x2, integral_const_mul, integral_gauss_x2 ha] at hftc
  have hane : a ≠ 0 := ne_of_gt ha
  have h1 : ∫ x : ℝ, x ^ 4 * Real.exp (-a * x ^ 2) =
      (3 / (2 * a)) * (Real.sqrt (Real.pi / a) / (2 * a)) := by linarith
  rw [h1]; field_simp [hane]; ring

theorem solution_walsh_picard_contraction_gronwall_and_holder_regularity :
    StatementWalshPicardContractionGronwallAndHolderRegularity := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Walsh covariance symmetry, stationarity, peak, PSD
    intro φ hφ_m hφ2
    have hshift_m : ∀ x : ℝ, AEStronglyMeasurable (fun z => φ (x - z)) volume := fun x =>
      hφ_m.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
    have hshift2 : ∀ x : ℝ, Integrable (fun z => (φ (x - z)) ^ 2) volume := fun x =>
      hφ2.comp_sub_left x
    refine ⟨fun x y => by congr 1; funext z; ring, ?_, ?_, ?_⟩
    · intro x y a
      have h := integral_add_right_eq_self (μ := volume) (fun z => φ (x - z) * φ (y - z)) (-a)
      have hrew : (fun z : ℝ => φ (x - (z + -a)) * φ (y - (z + -a))) =
          (fun z : ℝ => φ ((x + a) - z) * φ ((y + a) - z)) := by
        funext z; congr 1 <;> congr 1 <;> ring
      rw [hrew] at h
      exact h
    · intro x y
      have hcs := integral_mul_sq_le_of_integrable (hshift2 x) (hshift2 y)
        (integrable_mul_of_sq_integrable (hshift_m x) (hshift_m y) (hshift2 x) (hshift2 y))
      have hx : ∫ z : ℝ, (φ (x - z)) ^ 2 = l2NormSq φ :=
        integral_sub_left_eq_self (fun z => (φ z) ^ 2) volume x
      have hy : ∫ z : ℝ, (φ (y - z)) ^ 2 = l2NormSq φ :=
        integral_sub_left_eq_self (fun z => (φ z) ^ 2) volume y
      rw [hx, hy, ← sq] at hcs
      have hnn : 0 ≤ l2NormSq φ := integral_nonneg (fun _ => sq_nonneg _)
      rw [← sq_abs] at hcs
      nlinarith [abs_nonneg (∫ z : ℝ, φ (x - z) * φ (y - z))]
    · intro m c xs
      have h_int : ∀ i j : Fin m, Integrable (fun z => c i * c j * (φ (xs i - z) * φ (xs j - z))) volume :=
        fun i j => (integrable_mul_of_sq_integrable (hshift_m (xs i)) (hshift_m (xs j))
          (hshift2 (xs i)) (hshift2 (xs j))).const_mul _
      have h_sum_eq : (∑ i : Fin m, ∑ j : Fin m, c i * c j * ∫ z : ℝ, φ (xs i - z) * φ (xs j - z)) =
          ∫ z : ℝ, (∑ i : Fin m, c i * φ (xs i - z)) ^ 2 := by
        have h1 : ∀ i : Fin m,
            (∑ j : Fin m, c i * c j * ∫ z : ℝ, φ (xs i - z) * φ (xs j - z)) =
              ∫ z : ℝ, ∑ j : Fin m, c i * c j * (φ (xs i - z) * φ (xs j - z)) := fun i => by
          rw [integral_finsetSum _ (fun j _ => h_int i j)]
          congr 1; funext j; rw [integral_const_mul]
        simp_rw [h1]
        rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h_int i j))]
        congr 1; funext z
        rw [sq, Finset.sum_mul]
        congr 1; funext i
        rw [Finset.mul_sum]
        congr 1; funext j; ring
      rw [h_sum_eq]
      exact integral_nonneg (fun _ => sq_nonneg _)
  · -- Part 2: Exact Gaussian 2nd & 4th moments + Erratum 5a refutation
    constructor
    · intro v hv
      have h2v : 0 < 2 * v := by linarith
      have ha : 0 < 1 / (2 * v) := by positivity
      have hpi_eq : Real.sqrt (Real.pi / (1 / (2 * v))) = Real.sqrt (2 * Real.pi * v) := by
        congr 1; field_simp [ne_of_gt hv]
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.mpr (by positivity)
      refine ⟨?_, ?_, ?_⟩
      · unfold gaussPDF
        have : (fun x : ℝ => (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(x ^ 2) / (2 * v))) =
            (fun x : ℝ => (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(1 / (2 * v)) * x ^ 2)) := by
          funext x; congr 2; ring
        rw [this, integral_const_mul, integral_gaussian, hpi_eq]
        field_simp [ne_of_gt hsqrt_pos]
      · unfold gaussPDF
        have : (fun x : ℝ => x ^ 2 * ((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(x ^ 2) / (2 * v)))) =
            (fun x : ℝ => (1 / Real.sqrt (2 * Real.pi * v)) * (x ^ 2 * Real.exp (-(1 / (2 * v)) * x ^ 2))) := by
          funext x; ring_nf
        rw [this, integral_const_mul, integral_gauss_x2 ha, hpi_eq]
        field_simp [ne_of_gt hsqrt_pos, ne_of_gt hv]
      · unfold gaussPDF
        have : (fun x : ℝ => x ^ 4 * ((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(x ^ 2) / (2 * v)))) =
            (fun x : ℝ => (1 / Real.sqrt (2 * Real.pi * v)) * (x ^ 4 * Real.exp (-(1 / (2 * v)) * x ^ 2))) := by
          funext x; ring_nf
        rw [this, integral_const_mul, integral_gauss_x4 ha, hpi_eq]
        field_simp [ne_of_gt hsqrt_pos, ne_of_gt hv]; ring
    · intro c4 s t M hc4 hst hM
      have hM_pos : 0 < M := lt_of_le_of_lt (Real.sqrt_nonneg _) hM
      have hM2 : c4 / 3 < M ^ 2 := by
        have h1 := pow_lt_pow_left₀ hM (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity : 0 ≤ c4 / 3)] at h1
      have hts2 : 0 < (t - s) ^ 2 := sq_pos_of_pos (sub_pos.mpr hst)
      have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
      exact mul_lt_mul_of_pos_right (by nlinarith : c4 * M ^ 2 < 3 * M ^ 4) hts2
  · -- Part 3: Remark 3.5 Nikolskii α = 1/2 shift norm for 1_{[0, 1]}
    have hnonneg : ∀ z : ℝ, 0 ≤ z →
        l2NormSq (fun y => indUnit y - indUnit (y + z)) = 2 * min z 1 := fun z hz => by
      unfold l2NormSq indUnit
      rcases le_total z 1 with hz1 | hz1
      · have h_eq : (fun y : ℝ =>
            (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) y -
              Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) (y + z)) ^ 2) =
            (fun y : ℝ =>
              Set.indicator (Set.Ico (-z) 0) (fun _ => (1 : ℝ)) y +
                Set.indicator (Set.Ioc (1 - z) 1) (fun _ => (1 : ℝ)) y) := by
          funext y
          rcases lt_or_ge y (-z) with hy1 | hy1
          · have h1 : y ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.1]
            have h2 : y + z ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.1]
            have h3 : y ∉ Set.Ico (-z) 0 := fun h => by linarith [h.1]
            have h4 : y ∉ Set.Ioc (1 - z) 1 := fun h => by linarith [h.1]
            simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
              Set.indicator_of_notMem h3, Set.indicator_of_notMem h4]; norm_num
          · rcases lt_or_ge y 0 with hy2 | hy2
            · have h1 : y ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.1]
              have h2 : y + z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
              have h3 : y ∈ Set.Ico (-z) 0 := ⟨hy1, hy2⟩
              have h4 : y ∉ Set.Ioc (1 - z) 1 := fun h => by linarith [h.1]
              simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
                Set.indicator_of_mem h3, Set.indicator_of_notMem h4]; norm_num
            · rcases le_or_gt y (1 - z) with hy3 | hy3
              · have h1 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy2, by linarith⟩
                have h2 : y + z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
                have h3 : y ∉ Set.Ico (-z) 0 := fun h => by linarith [h.2]
                have h4 : y ∉ Set.Ioc (1 - z) 1 := fun h => by linarith [h.1]
                simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
                  Set.indicator_of_notMem h3, Set.indicator_of_notMem h4]; norm_num
              · rcases le_or_gt y 1 with hy4 | hy4
                · have h1 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy2, hy4⟩
                  have h2 : y + z ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.2]
                  have h3 : y ∉ Set.Ico (-z) 0 := fun h => by linarith [h.2]
                  have h4 : y ∈ Set.Ioc (1 - z) 1 := ⟨hy3, hy4⟩
                  simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
                    Set.indicator_of_notMem h3, Set.indicator_of_mem h4]; norm_num
                · have h1 : y ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.2]
                  have h2 : y + z ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.2]
                  have h3 : y ∉ Set.Ico (-z) 0 := fun h => by linarith [h.2]
                  have h4 : y ∉ Set.Ioc (1 - z) 1 := fun h => by linarith [h.2]
                  simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
                    Set.indicator_of_notMem h3, Set.indicator_of_notMem h4]; norm_num
        have hi1 : Integrable (Set.indicator (Set.Ico (-z) 0) (fun _ => (1 : ℝ))) volume :=
          (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ico
        have hi2 : Integrable (Set.indicator (Set.Ioc (1 - z) 1) (fun _ => (1 : ℝ))) volume :=
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioc
        rw [h_eq, integral_add hi1 hi2, integral_indicator_Ico_one (by linarith),
          integral_indicator_Ioc_one (by linarith), min_eq_left hz1]
        ring
      · rcases eq_or_lt_of_le hz1 with rfl | hz1_lt
        · have h_eq : (fun y : ℝ =>
              (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) y -
                Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) (y + 1)) ^ 2) =
              (fun y : ℝ =>
                Set.indicator (Set.Ico (-1 : ℝ) 0) (fun _ => (1 : ℝ)) y +
                  Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℝ)) y) := by
            funext y
            rcases lt_or_ge y (-1) with hy1 | hy1
            · have h1 : y ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.1]
              have h2 : y + 1 ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.1]
              have h3 : y ∉ Set.Ico (-1 : ℝ) 0 := fun h => by linarith [h.1]
              have h4 : y ∉ Set.Ioc (0 : ℝ) 1 := fun h => by linarith [h.1]
              simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
                Set.indicator_of_notMem h3, Set.indicator_of_notMem h4]; norm_num
            · rcases lt_or_ge y 0 with hy2 | hy2
              · have h1 : y ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.1]
                have h2 : y + 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
                have h3 : y ∈ Set.Ico (-1 : ℝ) 0 := ⟨hy1, hy2⟩
                have h4 : y ∉ Set.Ioc (0 : ℝ) 1 := fun h => by linarith [h.1]
                simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
                  Set.indicator_of_mem h3, Set.indicator_of_notMem h4]; norm_num
              · rcases eq_or_lt_of_le hy2 with rfl | hy3
                · have h1 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
                  have h2 : (0 : ℝ) + 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
                  have h3 : (0 : ℝ) ∉ Set.Ico (-1 : ℝ) 0 := fun h => by linarith [h.2]
                  have h4 : (0 : ℝ) ∉ Set.Ioc (0 : ℝ) 1 := fun h => by linarith [h.1]
                  simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
                    Set.indicator_of_notMem h3, Set.indicator_of_notMem h4]; norm_num
                · rcases le_or_gt y 1 with hy4 | hy4
                  · have h1 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy2, hy4⟩
                    have h2 : y + 1 ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.2]
                    have h3 : y ∉ Set.Ico (-1 : ℝ) 0 := fun h => by linarith [h.2]
                    have h4 : y ∈ Set.Ioc (0 : ℝ) 1 := ⟨hy3, hy4⟩
                    simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
                      Set.indicator_of_notMem h3, Set.indicator_of_mem h4]; norm_num
                  · have h1 : y ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.2]
                    have h2 : y + 1 ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.2]
                    have h3 : y ∉ Set.Ico (-1 : ℝ) 0 := fun h => by linarith [h.2]
                    have h4 : y ∉ Set.Ioc (0 : ℝ) 1 := fun h => by linarith [h.2]
                    simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
                      Set.indicator_of_notMem h3, Set.indicator_of_notMem h4]; norm_num
          have hi1 : Integrable (Set.indicator (Set.Ico (-1 : ℝ) 0) (fun _ => (1 : ℝ))) volume :=
            (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ico
          have hi2 : Integrable (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℝ))) volume :=
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioc
          rw [h_eq, integral_add hi1 hi2, integral_indicator_Ico_one (by norm_num),
            integral_indicator_Ioc_one (by norm_num)]
          norm_num
        · have h_eq : (fun y : ℝ =>
              (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) y -
                Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) (y + z)) ^ 2) =
              (fun y : ℝ =>
                Set.indicator (Set.Icc (-z) (1 - z)) (fun _ => (1 : ℝ)) y +
                  Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) y) := by
            funext y
            rcases lt_or_ge y (-z) with hy1 | hy1
            · have h1 : y ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.1]
              have h2 : y + z ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.1]
              have h3 : y ∉ Set.Icc (-z) (1 - z) := fun h => by linarith [h.1]
              simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
                Set.indicator_of_notMem h3]; norm_num
            · rcases le_or_gt y (1 - z) with hy2 | hy2
              · have h1 : y ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.1]
                have h2 : y + z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
                have h3 : y ∈ Set.Icc (-z) (1 - z) := ⟨hy1, hy2⟩
                simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
                  Set.indicator_of_mem h3]; norm_num
              · rcases lt_or_ge y 0 with hy3 | hy3
                · have h1 : y ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.1]
                  have h2 : y + z ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.2]
                  have h3 : y ∉ Set.Icc (-z) (1 - z) := fun h => by linarith [h.2]
                  simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
                    Set.indicator_of_notMem h3]; norm_num
                · rcases le_or_gt y 1 with hy4 | hy4
                  · have h1 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy3, hy4⟩
                    have h2 : y + z ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.2]
                    have h3 : y ∉ Set.Icc (-z) (1 - z) := fun h => by linarith [h.2]
                    simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
                      Set.indicator_of_notMem h3]; norm_num
                  · have h1 : y ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.2]
                    have h2 : y + z ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.2]
                    have h3 : y ∉ Set.Icc (-z) (1 - z) := fun h => by linarith [h.2]
                    simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
                      Set.indicator_of_notMem h3]; norm_num
          have hi1 : Integrable (Set.indicator (Set.Icc (-z) (1 - z)) (fun _ => (1 : ℝ))) volume :=
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
          have hi2 : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ))) volume :=
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
          rw [h_eq, integral_add hi1 hi2, integral_indicator_Icc_one (by linarith),
            integral_indicator_Icc_one (by norm_num), min_eq_right hz1]
          ring
    have hshift : ∀ z : ℝ, l2NormSq (fun y => indUnit y - indUnit (y + z)) = 2 * min |z| 1 := fun z => by
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz]; exact hnonneg z hz
      · rw [abs_of_nonpos hz]
        have h1 : l2NormSq (fun y => indUnit y - indUnit (y + z)) =
            l2NormSq (fun y => indUnit y - indUnit (y + -z)) := by
          unfold l2NormSq
          rw [← integral_add_right_eq_self (fun y => (indUnit y - indUnit (y + z)) ^ 2) (-z)]
          congr 1; funext y
          have : y + -z + z = y := by ring
          rw [this]; ring
        rw [h1]
        exact hnonneg (-z) (neg_nonneg.mpr hz)
    refine ⟨hshift, ?_, ?_⟩
    · intro z
      rw [hshift z, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) (Real.sqrt_nonneg _)
    · intro α C hα hC
      set δ := α - 1 / 2
      have hδ : 0 < δ := sub_pos.mpr hα
      set z := min (1 / 2 : ℝ) ((1 / (2 * (C + 1))) ^ (1 / δ))
      have hz_pos : 0 < z := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
      have hz_le_half : z ≤ 1 / 2 := min_le_left _ _
      have hz_le1 : z ≤ 1 := le_trans hz_le_half (by norm_num)
      refine ⟨z, hz_pos, ?_⟩
      rw [hshift z, abs_of_pos hz_pos, min_eq_left hz_le1]
      have hzδ_le : z ^ δ ≤ 1 / (2 * (C + 1)) := by
        have h1 : z ^ δ ≤ ((1 / (2 * (C + 1))) ^ (1 / δ)) ^ δ :=
          Real.rpow_le_rpow (le_of_lt hz_pos) (min_le_right _ _) (le_of_lt hδ)
        rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / (2 * (C + 1))),
          one_div_mul_cancel (ne_of_gt hδ), Real.rpow_one] at h1
        exact h1
      have hα_split : z ^ α = Real.sqrt z * z ^ δ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hz_pos]
        congr 1; ring
      have hC_lt : C * (1 / (2 * (C + 1))) < 1 := by
        have hpos : 0 < 2 * (C + 1) := by linarith
        rw [mul_one_div, div_lt_one hpos]
        linarith
      have hsqrt_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
      have hsqrt_lt : Real.sqrt z < Real.sqrt (2 * z) :=
        Real.sqrt_lt_sqrt (le_of_lt hz_pos) (by linarith)
      calc C * z ^ α
          = Real.sqrt z * (C * z ^ δ) := by rw [hα_split]; ring
        _ ≤ Real.sqrt z * (C * (1 / (2 * (C + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzδ_le hC) (le_of_lt hsqrt_pos)
        _ < Real.sqrt z * 1 := mul_lt_mul_of_pos_left hC_lt hsqrt_pos
        _ = Real.sqrt z := mul_one _
        _ < Real.sqrt (2 * z) := hsqrt_lt
  · -- Part 4: Theorem 3.7 Gronwall uniqueness & Picard factorial decay
    refine ⟨?_, ?_⟩
    · intro T M H hT hM hcont hbd t ht
      have hle := gronwall_general hT (le_refl 0) hM hcont
        (fun u hu => ⟨(hbd u hu).1, by linarith [(hbd u hu).2]⟩) t ht
      linarith [(hbd t ht).1]
    · intro T M B H hT hM hB hcont hnn h0 hrec
      have hfact : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
          H n t ≤ B * (M * t) ^ n / (n.factorial : ℝ) := by
        intro n
        induction n with
        | zero =>
          intro t ht; simpa using h0 t ht
        | succ k ih =>
          intro t ht
          have h1 := hrec k t ht
          have hint_H : IntervalIntegrable (H k) volume 0 t :=
            ((hcont k).mono (Set.uIcc_subset_Icc ⟨le_refl 0, hT⟩ ht)).intervalIntegrable
          have hint_poly : IntervalIntegrable
              (fun s : ℝ => B * (M * s) ^ k / (k.factorial : ℝ)) volume 0 t :=
            (continuous_const.mul ((continuous_const.mul continuous_id).pow k) |>.div_const _).intervalIntegrable _ _
          have h_int_le : (∫ s in (0 : ℝ)..t, H k s) ≤
              ∫ s in (0 : ℝ)..t, B * (M * s) ^ k / (k.factorial : ℝ) :=
            intervalIntegral.integral_mono_on ht.1 hint_H hint_poly
              (fun s hs => ih s ⟨hs.1, le_trans hs.2 ht.2⟩)
          have h_eval : (∫ s in (0 : ℝ)..t, B * (M * s) ^ k / (k.factorial : ℝ)) =
              B * M ^ k * t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            have hrew : (fun s : ℝ => B * (M * s) ^ k / (k.factorial : ℝ)) =
                (fun s : ℝ => (B * M ^ k / (k.factorial : ℝ)) * s ^ k) := by
              funext s; rw [mul_pow]; ring
            rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
            rw [Nat.factorial_succ, Nat.cast_mul]
            push_cast
            have hfne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hfne, hk1]
          calc H (k + 1) t
              ≤ M * ∫ s in (0 : ℝ)..t, H k s := h1
            _ ≤ M * (B * M ^ k * t ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
                rw [← h_eval]; exact mul_le_mul_of_nonneg_left h_int_le hM
            _ = B * (M * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
                rw [mul_pow, pow_succ]; ring
      refine ⟨hfact, ?_⟩
      have hdom : Summable (fun n : ℕ => Real.sqrt B * Real.sqrt ((M * T) ^ n / (n.factorial : ℝ))) := by
        have h_u : 0 ≤ M * T := mul_nonneg hM hT
        have hsum_inner : Summable (fun n : ℕ => Real.sqrt ((M * T) ^ n / (n.factorial : ℝ))) := by
          rcases eq_or_lt_of_le h_u with hu0 | hu_pos
          · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
            have hn0 : n ≠ 0 := by simpa using hn
            rw [← hu0, zero_pow hn0, zero_div, Real.sqrt_zero]
          · refine summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num) ?_ ?_
            · refine Filter.Eventually.of_forall fun n => ne_of_gt ?_
              exact Real.sqrt_pos.mpr (div_pos (pow_pos hu_pos n) (Nat.cast_pos.mpr (Nat.factorial_pos n)))
            · have htend : Filter.Tendsto (fun n : ℕ => Real.sqrt (M * T / ((n : ℝ) + 1)))
                  Filter.atTop (nhds 0) := by
                have h1 : Filter.Tendsto (fun n : ℕ => M * T / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
                  tendsto_const_nhds.div_atTop
                    (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
                have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
                rwa [Real.sqrt_zero] at h2
              refine htend.congr (fun n => ?_)
              have hb_pos : 0 < (M * T) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
                div_pos (pow_pos hu_pos (n + 1)) (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))
              rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
                Real.norm_of_nonneg (Real.sqrt_nonneg _),
                ← Real.sqrt_div (le_of_lt hb_pos)]
              congr 1
              rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
              push_cast
              have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
              have hpow : (M * T) ^ n ≠ 0 := ne_of_gt (pow_pos hu_pos n)
              have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hfac, hpow, hn1]
        exact hsum_inner.mul_left (Real.sqrt B)
      refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hdom
      have h1 := hfact n T ⟨hT, le_refl T⟩
      calc Real.sqrt (H n T)
          ≤ Real.sqrt (B * ((M * T) ^ n / (n.factorial : ℝ))) := by
            rw [mul_div_assoc] at h1; exact Real.sqrt_le_sqrt h1
        _ = Real.sqrt B * Real.sqrt ((M * T) ^ n / (n.factorial : ℝ)) := Real.sqrt_mul hB _
  · -- Part 5: Theorem 3.10 2^(p-1) & general Gronwall
    refine ⟨?_, fun T A L ψ hT hA hL hcont hbd => gronwall_general hT hA hL hcont hbd⟩
    intro p a b hp ha hb
    have hconv := convexOn_pow (𝕜 := ℝ) p
    have hmem_a : a ∈ Set.Ici (0 : ℝ) := ha
    have hmem_b : b ∈ Set.Ici (0 : ℝ) := hb
    have hj := hconv.2 hmem_a hmem_b (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hj
    have h1 : ((a + b) / 2) ^ p ≤ (a ^ p + b ^ p) / 2 := by
      have ha1 : (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 := by ring
      have ha2 : (1 / 2 : ℝ) * a ^ p + 1 / 2 * b ^ p = (a ^ p + b ^ p) / 2 := by ring
      rw [ha1, ha2] at hj
      exact hj
    rw [div_pow] at h1
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt h2p)
    rw [div_mul_cancel₀ _ (ne_of_gt h2p)] at h2
    have hpow : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) * 2 := by
      cases p with
      | zero => omega
      | succ k => simp [pow_succ]
    rw [hpow] at h2
    linarith

/-! ## Theorem 5: Equivalence Theorem 4.1 Audit (Cylindrical vs Trace-Class) & Example 4.2 -/

private lemma integral_exp_neg_mul_Ioi {c a : ℝ} (hc : 0 < c) :
    ∫ x in Set.Ioi a, Real.exp (-c * x) = Real.exp (-c * a) / c := by
  have hderiv : ∀ x ∈ Set.Ioi a,
      HasDerivAt (fun t : ℝ => -Real.exp (-c * t) / c) (Real.exp (-c * x)) x := fun x _ => by
    have h1 := ((hasDerivAt_exp_mul (-c) x).neg).div_const c
    exact h1.congr_deriv (by field_simp [ne_of_gt hc])
  have hcont : ContinuousWithinAt (fun t : ℝ => -Real.exp (-c * t) / c) (Set.Ici a) a :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.div_const c).continuousAt.continuousWithinAt
  have htend : Filter.Tendsto (fun t : ℝ => -Real.exp (-c * t) / c) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => Real.exp (-c * t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (r := -c) (neg_lt_zero.mpr hc) Filter.tendsto_id)
    simpa using (h1.neg).div_const c
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Set.Ioi a) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) a
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  simpa [neg_div] using hres

private lemma integral_exp_mul_Iic {c a : ℝ} (hc : 0 < c) :
    ∫ x in Set.Iic a, Real.exp (c * x) = Real.exp (c * a) / c := by
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  rw [← integral_neg_eq_self (Set.indicator (Set.Iio a) (fun x => Real.exp (c * x)))]
  have hfn : (fun x : ℝ => Set.indicator (Set.Iio a) (fun t => Real.exp (c * t)) (-x)) =
      Set.indicator (Set.Ioi (-a)) (fun x => Real.exp (-c * x)) := by
    funext x
    by_cases hx : x ∈ Set.Ioi (-a)
    · have hneg : -x ∈ Set.Iio a := by change -x < a; linarith [Set.mem_Ioi.mp hx]
      rw [Set.indicator_of_mem hneg, Set.indicator_of_mem hx]; congr 1; ring
    · have hneg : -x ∉ Set.Iio a := fun h => hx (by change -a < x; linarith [Set.mem_Iio.mp h])
      rw [Set.indicator_of_notMem hneg, Set.indicator_of_notMem hx]
  rw [hfn, integral_indicator measurableSet_Ioi, integral_exp_neg_mul_Ioi hc]
  congr 2; ring

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-c * |x|)) volume := by
  have hi_pos : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Set.Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun x hx => by dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp hx)]) measurableSet_Ioi
  have hi_neg : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Set.Iic (0 : ℝ)) volume := by
    rw [integrableOn_Iic_iff_integrableOn_Iio, ← integrable_indicator_iff measurableSet_Iio]
    have h1 := (hi_pos.integrable_indicator measurableSet_Ioi).comp_neg
    refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ Set.Iio (0 : ℝ)
    · have hpos : -x ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp hx))
      rw [Set.indicator_of_mem hpos, Set.indicator_of_mem hx, abs_neg]
    · have hpos : -x ∉ Set.Ioi (0 : ℝ) := fun h => hx (Set.mem_Iio.mpr (neg_pos.mp (Set.mem_Ioi.mp h)))
      rw [Set.indicator_of_notMem hpos, Set.indicator_of_notMem hx]
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := Set.Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hi_neg.union hi_pos

private lemma integral_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, Real.exp (-c * |x|) = 2 / c := by
  have hint := integrable_exp_neg_mul_abs hc
  have hsplit := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint
  rw [Set.compl_Iic] at hsplit
  have hpos : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * |x|) = 1 / c := by
    have h1 : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * |x|)) =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos (Set.mem_Ioi.mp hx)]
    rw [h1, integral_exp_neg_mul_Ioi hc]; simp
  have hneg : ∫ x in Set.Iic (0 : ℝ), Real.exp (-c * |x|) = 1 / c := by
    have h1 : (∫ x in Set.Iic (0 : ℝ), Real.exp (-c * |x|)) =
        ∫ x in Set.Iic (0 : ℝ), Real.exp (c * x) :=
      setIntegral_congr_fun measurableSet_Iic fun x hx => by
        rw [abs_of_nonpos (Set.mem_Iic.mp hx)]; congr 1; ring
    rw [h1, integral_exp_mul_Iic hc]; simp
  rw [hpos, hneg] at hsplit
  rw [← hsplit]; ring

private lemma expKernelBW_conv_exp_abs_nonneg {β α y : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hαβ : α < 1 / β) (hy : 0 ≤ y) :
    (∫ x : ℝ, expKernelBW β x y * Real.exp (-α * |x|)) =
      (Real.exp (-α * y) - α * β * Real.exp (-y / β)) / (1 - α ^ 2 * β ^ 2) := by
  have hβne : β ≠ 0 := ne_of_gt hβ
  have hαβ_lt : α * β < 1 := (lt_div_iff₀ hβ).mp hαβ
  have hdiff_pos : 0 < 1 / β - α := sub_pos.mpr hαβ
  have hsum_pos : 0 < 1 / β + α := by positivity
  have hint_all : Integrable (fun x : ℝ => expKernelBW β x y * Real.exp (-α * |x|)) volume := by
    have hdom : Integrable (fun x : ℝ => (1 / (2 * β)) * Real.exp (-α * |x|)) volume :=
      (integrable_exp_neg_mul_abs hα).const_mul _
    refine hdom.mono'
      (((continuous_const.mul (Real.continuous_exp.comp
        (((continuous_id.sub continuous_const).abs.neg).div_const β))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs)))).aestronglyMeasurable ?_
    filter_upwards with x
    unfold expKernelBW
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp_le : Real.exp (-|x - y| / β) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (le_of_lt hβ))
    have h1 := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 1 / (2 * β))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-α * |x|)))
    linarith
  have hsplit1 := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint_all
  rw [Set.compl_Iic] at hsplit1
  have hsplit2 : (∫ x in Set.Ioi (0 : ℝ), expKernelBW β x y * Real.exp (-α * |x|)) =
      (∫ x in Set.Ioc (0 : ℝ) y, expKernelBW β x y * Real.exp (-α * |x|)) +
      (∫ x in Set.Ioi y, expKernelBW β x y * Real.exp (-α * |x|)) := by
    have hunion : Set.Ioc (0 : ℝ) y ∪ Set.Ioi y = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hy
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) y) (Set.Ioi y) := Set.Ioc_disjoint_Ioi_same
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint_all.integrableOn) (hint_all.integrableOn)]
  -- Piece 1: x ≤ 0
  have hP1 : ∫ x in Set.Iic (0 : ℝ), expKernelBW β x y * Real.exp (-α * |x|) =
      Real.exp (-y / β) / (2 * (1 + α * β)) := by
    have hcongr : (∫ x in Set.Iic (0 : ℝ), expKernelBW β x y * Real.exp (-α * |x|)) =
        ((1 / (2 * β)) * Real.exp (-y / β)) * ∫ x in Set.Iic (0 : ℝ), Real.exp ((1 / β + α) * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
      have hx0 : x ≤ 0 := Set.mem_Iic.mp hx
      unfold expKernelBW
      rw [abs_of_nonpos (show x - y ≤ 0 by linarith), abs_of_nonpos hx0,
        mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2; field_simp [hβne]; ring
    rw [hcongr, integral_exp_mul_Iic hsum_pos, mul_zero, Real.exp_zero]
    field_simp [hβne, ne_of_gt hsum_pos]
  -- Piece 2: 0 < x ≤ y
  have hP2 : ∫ x in Set.Ioc (0 : ℝ) y, expKernelBW β x y * Real.exp (-α * |x|) =
      (Real.exp (-α * y) - Real.exp (-y / β)) / (2 * (1 - α * β)) := by
    have hcongr : (∫ x in Set.Ioc (0 : ℝ) y, expKernelBW β x y * Real.exp (-α * |x|)) =
        ((1 / (2 * β)) * Real.exp (-y / β)) *
          ∫ x in (0 : ℝ)..y, Real.exp ((1 / β - α) * x) := by
      rw [intervalIntegral.integral_of_le hy, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      unfold expKernelBW
      rw [abs_of_nonpos (show x - y ≤ 0 by linarith [hx.2]), abs_of_pos hx.1,
        mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2; field_simp [hβne]; ring
    have hint_mid : (∫ x in (0 : ℝ)..y, Real.exp ((1 / β - α) * x)) =
        (Real.exp ((1 / β - α) * y) - 1) / (1 / β - α) := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) y,
          HasDerivAt (fun t : ℝ => Real.exp ((1 / β - α) * t) / (1 / β - α))
            (Real.exp ((1 / β - α) * x)) x := fun x _ => by
        refine ((hasDerivAt_exp_mul (1 / β - α) x).div_const _).congr_deriv ?_
        rw [mul_div_cancel_left₀ _ (ne_of_gt hdiff_pos)]
      have hi : IntervalIntegrable (fun x : ℝ => Real.exp ((1 / β - α) * x)) volume 0 y :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 y
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      simp [sub_div]
    rw [hcongr, hint_mid]
    have hcomb : Real.exp (-y / β) * Real.exp ((1 / β - α) * y) = Real.exp (-α * y) := by
      rw [← Real.exp_add]; congr 1; field_simp [hβne]; ring
    have h1 : (1 - α * β) ≠ 0 := by linarith
    have h2 : (1 / β - α) ≠ 0 := ne_of_gt hdiff_pos
    calc 1 / (2 * β) * Real.exp (-y / β) * ((Real.exp ((1 / β - α) * y) - 1) / (1 / β - α))
        = (Real.exp (-y / β) * Real.exp ((1 / β - α) * y) - Real.exp (-y / β)) / (2 * β * (1 / β - α)) := by
          field_simp [hβne, h2]
      _ = (Real.exp (-α * y) - Real.exp (-y / β)) / (2 * (1 - α * β)) := by
          rw [hcomb]; congr 1; field_simp [hβne]
  -- Piece 3: y < x
  have hP3 : ∫ x in Set.Ioi y, expKernelBW β x y * Real.exp (-α * |x|) =
      Real.exp (-α * y) / (2 * (1 + α * β)) := by
    have hcongr : (∫ x in Set.Ioi y, expKernelBW β x y * Real.exp (-α * |x|)) =
        ((1 / (2 * β)) * Real.exp (y / β)) * ∫ x in Set.Ioi y, Real.exp (-(1 / β + α) * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hxy : y < x := Set.mem_Ioi.mp hx
      unfold expKernelBW
      rw [abs_of_pos (sub_pos.mpr hxy), abs_of_pos (lt_of_le_of_lt hy hxy),
        mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2; field_simp [hβne]; ring
    rw [hcongr, integral_exp_neg_mul_Ioi hsum_pos]
    have hcomb : Real.exp (y / β) * Real.exp (-(1 / β + α) * y) = Real.exp (-α * y) := by
      rw [← Real.exp_add]; congr 1; field_simp [hβne]; ring
    have h2 : (1 / β + α) ≠ 0 := ne_of_gt hsum_pos
    calc 1 / (2 * β) * Real.exp (y / β) * (Real.exp (-(1 / β + α) * y) / (1 / β + α))
        = (Real.exp (y / β) * Real.exp (-(1 / β + α) * y)) / (2 * β * (1 / β + α)) := by
          field_simp [hβne, h2]
      _ = Real.exp (-α * y) / (2 * (1 + α * β)) := by
          rw [hcomb]; congr 1; field_simp [hβne]
  rw [← hsplit1, hsplit2, hP1, hP2, hP3]
  have hp1 : (1 + α * β) ≠ 0 := by positivity
  have hm1 : (1 - α * β) ≠ 0 := by linarith
  have hsq : (1 - α ^ 2 * β ^ 2) ≠ 0 := by
    have : 1 - α ^ 2 * β ^ 2 = (1 - α * β) * (1 + α * β) := by ring
    rw [this]; exact mul_ne_zero hm1 hp1
  set E1 := Real.exp (-α * y)
  set E2 := Real.exp (-y / β)
  have hcalc : E2 / (2 * (1 + α * β)) + (E1 - E2) / (2 * (1 - α * β)) + E1 / (2 * (1 + α * β)) =
      (E1 - α * β * E2) / (1 - α ^ 2 * β ^ 2) := by
    have hfac : 1 - α ^ 2 * β ^ 2 = (1 - α * β) * (1 + α * β) := by ring
    rw [hfac]
    field_simp [hp1, hm1]
    ring
  linarith [hcalc]

theorem solution_equivalence_theorem41_and_cylindrical_trace_class_audit :
    StatementEquivalenceTheorem41AndCylindricalTraceClassAudit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Hilbert-Schmidt property B(h) ∈ L_2(U, H)
    intro Cσ σ φ ρ h e hCσ hgrow hρ_nn _hφ_m _hφ2 hρ_int hh2 hσh_int hBe_m hBe_int hsum_x hparseval
    have hF_eq : ∀ k x, (noiseOp σ φ h (e k) x) ^ 2 * ρ x =
        ((σ (h x)) ^ 2 * ρ x) * (∫ y : ℝ, φ (x - y) * e k y) ^ 2 := fun k x => by
      unfold noiseOp; ring
    have hF_nn : ∀ k x, 0 ≤ (noiseOp σ φ h (e k) x) ^ 2 * ρ x := fun k x =>
      mul_nonneg (sq_nonneg _) (hρ_nn x)
    have htsum_pt : ∀ x : ℝ,
        ∑' k : ℕ, (noiseOp σ φ h (e k) x) ^ 2 * ρ x =
          l2NormSq φ * ((σ (h x)) ^ 2 * ρ x) := fun x => by
      simp_rw [hF_eq _ x]
      rw [tsum_mul_left, hparseval x, mul_comm]
    have hfin_enn : ∑' k : ℕ, ∫⁻ x : ℝ, ‖(noiseOp σ φ h (e k) x) ^ 2 * ρ x‖ₑ ∂volume ≠ ⊤ := by
      have h_aem : ∀ k : ℕ, AEMeasurable
          (fun x : ℝ => ‖(noiseOp σ φ h (e k) x) ^ 2 * ρ x‖ₑ) volume := fun k =>
        ((hBe_m k).pow 2 |>.mul hρ_int.aestronglyMeasurable).enorm
      rw [← lintegral_tsum h_aem]
      have h_eq_fn : (fun x : ℝ => ∑' k : ℕ, ‖(noiseOp σ φ h (e k) x) ^ 2 * ρ x‖ₑ) =
          (fun x : ℝ => ENNReal.ofReal (l2NormSq φ * ((σ (h x)) ^ 2 * ρ x))) := by
        funext x
        have h1 : ∀ k, ‖(noiseOp σ φ h (e k) x) ^ 2 * ρ x‖ₑ =
            ENNReal.ofReal ((noiseOp σ φ h (e k) x) ^ 2 * ρ x) := fun k => by
          rw [Real.enorm_eq_ofReal (hF_nn k x)]
        simp_rw [h1]
        have hsum_F : Summable (fun k : ℕ => (noiseOp σ φ h (e k) x) ^ 2 * ρ x) := by
          simp_rw [hF_eq _ x]
          exact (hsum_x x).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => hF_nn k x) hsum_F, htsum_pt x]
      rw [h_eq_fn]
      have hint_rhs : Integrable (fun x : ℝ => l2NormSq φ * ((σ (h x)) ^ 2 * ρ x)) volume :=
        hσh_int.const_mul _
      have hlt : ∫⁻ x : ℝ, ENNReal.ofReal (l2NormSq φ * ((σ (h x)) ^ 2 * ρ x)) ∂volume < ⊤ := by
        have hnn : ∀ x, 0 ≤ l2NormSq φ * ((σ (h x)) ^ 2 * ρ x) := fun x =>
          mul_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (mul_nonneg (sq_nonneg _) (hρ_nn x))
        have h_eq_norm : (fun x => ENNReal.ofReal (l2NormSq φ * ((σ (h x)) ^ 2 * ρ x))) =
            (fun x => ‖l2NormSq φ * ((σ (h x)) ^ 2 * ρ x)‖ₑ) := by
          funext x; rw [Real.enorm_eq_ofReal (hnn x)]
        rw [h_eq_norm]
        exact hint_rhs.2
      exact ne_of_lt hlt
    have hswap := integral_tsum (f := fun k x => (noiseOp σ φ h (e k) x) ^ 2 * ρ x)
      (fun k => ((hBe_m k).pow 2).mul hρ_int.aestronglyMeasurable) hfin_enn
    constructor
    · unfold weightedL2NormSq
      rw [← hswap]
      simp_rw [htsum_pt]
      rw [integral_const_mul]
    · have hσ2 : ∀ x : ℝ, (σ (h x)) ^ 2 * ρ x ≤ 2 * Cσ ^ 2 * (ρ x + (h x) ^ 2 * ρ x) := fun x => by
        have ha := hgrow (h x)
        have hsq : (σ (h x)) ^ 2 ≤ (Cσ * (1 + |h x|)) ^ 2 := by
          rw [← sq_abs (σ (h x))]
          exact pow_le_pow_left₀ (abs_nonneg _) ha 2
        have h2 : (1 + |h x|) ^ 2 ≤ 2 * (1 + (h x) ^ 2) := by
          have : 0 ≤ (1 - |h x|) ^ 2 := sq_nonneg _
          nlinarith [sq_abs (h x)]
        have hC2 : 0 ≤ Cσ ^ 2 := sq_nonneg Cσ
        have h3 : (σ (h x)) ^ 2 ≤ 2 * Cσ ^ 2 * (1 + (h x) ^ 2) := by
          nlinarith [mul_pow Cσ (1 + |h x|) 2]
        have h4 := mul_le_mul_of_nonneg_right h3 (hρ_nn x)
        linarith
      have hρ_abs : l1Norm ρ = ∫ x : ℝ, ρ x := by
        unfold l1Norm; congr 1; funext x; exact abs_of_nonneg (hρ_nn x)
      have hint_le : ∫ x : ℝ, (σ (h x)) ^ 2 * ρ x ≤ 2 * Cσ ^ 2 * (l1Norm ρ + weightedL2NormSq ρ h) := by
        calc ∫ x : ℝ, (σ (h x)) ^ 2 * ρ x
            ≤ ∫ x : ℝ, 2 * Cσ ^ 2 * (ρ x + (h x) ^ 2 * ρ x) :=
              integral_mono hσh_int ((hρ_int.add hh2).const_mul _) hσ2
          _ = 2 * Cσ ^ 2 * ((∫ x : ℝ, ρ x) + ∫ x : ℝ, (h x) ^ 2 * ρ x) := by
              rw [integral_const_mul, integral_add hρ_int hh2]
          _ = 2 * Cσ ^ 2 * (l1Norm ρ + weightedL2NormSq ρ h) := by rw [hρ_abs]; rfl
      have hl2_nn : 0 ≤ l2NormSq φ := integral_nonneg (fun _ => sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hint_le hl2_nn
      linarith
  · -- Part 2: Time variance factor & cylindrical / rescaled-Q equivalence
    refine ⟨?_, ?_, ?_⟩
    · intro t _ht
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun u : ℝ => Real.exp (-(2 * (t - u))) / 2)
            (Real.exp (-(2 * (t - s)))) s := fun s _ => by
        have hp : HasDerivAt (fun u : ℝ => -(2 * (t - u))) 2 s := by
          have h1 := ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).const_mul 2 |>.neg
          exact h1.congr_deriv (by ring)
        have he := ((Real.hasDerivAt_exp (-(2 * (t - s)))).comp s hp).div_const 2
        exact he.congr_deriv (by ring)
      have hi : IntervalIntegrable (fun s : ℝ => Real.exp (-(2 * (t - s)))) volume 0 t :=
        (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_const.sub continuous_id)).neg)).intervalIntegrable 0 t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      unfold timeVarFactor
      simp [sub_div]
    · intro t ht
      unfold timeVarFactor
      exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) two_pos
    · intro t φ e lam x hlam hparseval
      have hsimp : (fun k : ℕ =>
          (Real.sqrt (lam k) * ((1 / Real.sqrt (lam k)) * ∫ y : ℝ, φ (x - y) * e k y)) ^ 2) =
          (fun k : ℕ => (∫ y : ℝ, φ (x - y) * e k y) ^ 2) := by
        funext k
        have hsq_ne : Real.sqrt (lam k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hlam k))
        field_simp [hsq_ne]
      rw [hsimp, hparseval]
  · -- Part 3: Refutation of Theorem 4.1 & Appendix Eq. (6.3) for trace-class Q
    constructor
    · intro t e ht he0 horth
      dsimp only
      have htf_pos : 0 < timeVarFactor t := by
        unfold timeVarFactor
        exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) two_pos
      have hsum_lam : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
        have h1 : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = fun k : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
          funext k; rw [pow_succ']
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      have h0_conv : ∫ z : ℝ, unitGaussBasis (0 - z) * e 0 z = 1 := by
        rw [he0]
        have h := unitGaussBasis_conv_zero 0
        simpa using h
      have hk_zero : ∀ k : ℕ, k ≠ 0 → ∫ z : ℝ, unitGaussBasis (0 - z) * e k z = 0 := fun k hk => by
        simpa [zero_sub] using horth k hk
      have htsum1 : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
          (∫ z : ℝ, unitGaussBasis (0 - z) * e k z) ^ 2) = 1 / 2 := by
        rw [tsum_eq_single 0]
        · rw [h0_conv]; norm_num
        · intro k hk; rw [hk_zero k hk]; norm_num
      have htsum2 : (∑' k : ℕ, (Real.sqrt ((1 / 2 : ℝ) ^ (k + 1)) - 1) ^ 2 *
          (∫ z : ℝ, unitGaussBasis (0 - z) * e k z) ^ 2) = (1 - 1 / Real.sqrt 2) ^ 2 := by
        rw [tsum_eq_single 0]
        · rw [h0_conv, pow_one, Real.sqrt_div (by norm_num), Real.sqrt_one]; ring
        · intro k hk; rw [hk_zero k hk]; norm_num
      refine ⟨hsum_lam, ?_, ?_, ?_, ?_⟩
      · rw [htsum1]; ring
      · rw [unitGaussBasis_norm_sq, mul_one]; linarith
      · rw [htsum2]
      · have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
          have : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 2]
        have hdiff_pos : 0 < 1 - 1 / Real.sqrt 2 := by
          have : 1 / Real.sqrt 2 < 1 := (div_lt_one (by linarith)).mpr hsqrt2_gt
          linarith
        exact mul_pos htf_pos (sq_pos_of_pos hdiff_pos)
    · intro t φ e lam ht hφ_m hφ2 hφ_pos he_m he2 he_le hlam hsum
      have htf_pos : 0 < timeVarFactor t := by
        unfold timeVarFactor
        exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) two_pos
      constructor
      · intro htr x
        have hpt : ∀ k : ℕ, lam k * (∫ z : ℝ, φ (x - z) * e k z) ^ 2 ≤ lam k * l2NormSq φ := fun k => by
          have hcs := conv_sq_le hφ_m (he_m k) hφ2 (he2 k) x
          have h1 : (∫ z : ℝ, φ (x - z) * e k z) ^ 2 ≤ l2NormSq φ := by
            calc (∫ z : ℝ, φ (x - z) * e k z) ^ 2
                ≤ l2NormSq φ * l2NormSq (e k) := hcs
              _ ≤ l2NormSq φ * 1 := mul_le_mul_of_nonneg_left (he_le k) (le_of_lt hφ_pos)
              _ = l2NormSq φ := mul_one _
          exact mul_le_mul_of_nonneg_left h1 (hlam k)
        have hsum_rhs : Summable (fun k : ℕ => lam k * l2NormSq φ) := hsum.mul_right _
        have hsum_lhs : Summable (fun k : ℕ => lam k * (∫ z : ℝ, φ (x - z) * e k z) ^ 2) :=
          Summable.of_nonneg_of_le (fun k => mul_nonneg (hlam k) (sq_nonneg _)) hpt hsum_rhs
        have hle : (∑' k : ℕ, lam k * (∫ z : ℝ, φ (x - z) * e k z) ^ 2) ≤ (∑' k : ℕ, lam k) * l2NormSq φ := by
          calc ∑' k : ℕ, lam k * (∫ z : ℝ, φ (x - z) * e k z) ^ 2
              ≤ ∑' k : ℕ, lam k * l2NormSq φ := hsum_lhs.tsum_le_tsum hpt hsum_rhs
            _ = (∑' k : ℕ, lam k) * l2NormSq φ := tsum_mul_right
        have hlt : (∑' k : ℕ, lam k) * l2NormSq φ < l2NormSq φ := by
          have := mul_lt_mul_of_pos_right htr hφ_pos
          rwa [one_mul] at this
        exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hle hlt) htf_pos
      · have htend := tendsto_trace_class_var_zero
          hφ_m hφ2 he_m he2 he_le hlam hsum
        obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp htend) (l2NormSq φ / 2) (by linarith)
        refine ⟨R, fun x hx => ?_⟩
        have hd := hR x hx
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (tsum_nonneg fun k => mul_nonneg (hlam k) (sq_nonneg _))] at hd
        have hmul := mul_lt_mul_of_pos_left hd htf_pos
        linarith
  · -- Part 4: Example 4.2 (Bressloff-Webber exponential kernel + linear noise)
    constructor
    · intro β α hβ hα hαβ
      have hβne : β ≠ 0 := ne_of_gt hβ
      have hαβ_lt : α * β < 1 := (lt_div_iff₀ hβ).mp hαβ
      have h1_sub_pos : 0 < 1 - α ^ 2 * β ^ 2 := by
        have : 1 - α ^ 2 * β ^ 2 = (1 - α * β) * (1 + α * β) := by ring
        rw [this]; exact mul_pos (by linarith) (by positivity)
      have hconv_all : ∀ y : ℝ,
          (∫ x : ℝ, expKernelBW β x y * Real.exp (-α * |x|)) =
            (Real.exp (-α * |y|) - α * β * Real.exp (-|y| / β)) / (1 - α ^ 2 * β ^ 2) := fun y => by
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]
          exact expKernelBW_conv_exp_abs_nonneg hβ hα hαβ hy
        · rw [abs_of_nonpos hy]
          rw [← integral_neg_eq_self (fun x => expKernelBW β x y * Real.exp (-α * |x|))]
          have hfn : (fun x : ℝ => expKernelBW β (-x) y * Real.exp (-α * |-x|)) =
              (fun x : ℝ => expKernelBW β x (-y) * Real.exp (-α * |x|)) := by
            funext x
            unfold expKernelBW
            have hab : |-x - y| = |x - -y| := by
              rw [show -x - y = -(x - -y) by ring, abs_neg]
            rw [hab, abs_neg]
          rw [hfn]
          exact expKernelBW_conv_exp_abs_nonneg hβ hα hαβ (neg_nonneg.mpr hy)
      refine ⟨?_, ?_, integral_exp_neg_mul_abs hα, hconv_all, ?_⟩
      · intro x
        unfold expKernelBW
        rw [integral_const_mul, integral_sub_left_eq_self (fun u => Real.exp (-|u| / β)) volume x]
        have hrew : (fun u : ℝ => Real.exp (-|u| / β)) = (fun u : ℝ => Real.exp (-(1 / β) * |u|)) := by
          funext u; congr 1; ring
        rw [hrew, integral_exp_neg_mul_abs (by positivity : 0 < 1 / β)]
        field_simp [hβne]
      · intro x
        exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])⟩
      · intro y
        rw [hconv_all y, one_div_mul_eq_div]
        have hnum : Real.exp (-α * |y|) - α * β * Real.exp (-|y| / β) < Real.exp (-α * |y|) := by
          have : 0 < α * β * Real.exp (-|y| / β) := by positivity
          linarith
        exact div_lt_div_of_pos_right hnum h1_sub_pos
    · intro lam a b
      constructor
      · rw [show lam * a - lam * b = lam * (a - b) by ring, abs_mul]
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg a]) (abs_nonneg lam)

/-! ## Theorem 3: Cortical Connectivity Kernels, V1 `w_lr` Audit & Homogeneous Weight Eq. (2.19) Audit -/

private lemma integral_quadForm2D {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hdet : 0 < a * c - b ^ 2) :
    ∫ p : ℝ × ℝ, Real.exp (-(a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2)) =
      Real.pi / Real.sqrt (a * c - b ^ 2) := by
  set δ := (a * c - b ^ 2) / (a + c)
  have hδ : 0 < δ := div_pos hdet (add_pos ha hc)
  have hquad_lb : ∀ x y : ℝ, δ * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
    intro x y
    have hdiff : (a + c) * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) -
        (a * c - b ^ 2) * (x ^ 2 + y ^ 2) = (a * x + b * y) ^ 2 + (b * x + c * y) ^ 2 := by ring
    have hnn : 0 ≤ (a + c) * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) -
        (a * c - b ^ 2) * (x ^ 2 + y ^ 2) := by rw [hdiff]; positivity
    have hac : 0 < a + c := add_pos ha hc
    have h1 : (a * c - b ^ 2) * (x ^ 2 + y ^ 2) ≤
        (a + c) * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by linarith
    have h2 := (div_le_iff₀ hac).mpr (by linarith : (a * c - b ^ 2) * (x ^ 2 + y ^ 2) ≤
      (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) * (a + c))
    have h3 : (a * c - b ^ 2) * (x ^ 2 + y ^ 2) / (a + c) = δ * (x ^ 2 + y ^ 2) := by
      unfold δ; ring
    linarith
  have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-δ * p.1 ^ 2) * Real.exp (-δ * p.2 ^ 2))
      (volume.prod volume) :=
    (integrable_exp_neg_mul_sq hδ).mul_prod (integrable_exp_neg_mul_sq hδ)
  have hint : Integrable
      (fun p : ℝ × ℝ => Real.exp (-(a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2)))
      volume := by
    change Integrable _ (volume.prod volume)
    refine hdom.mono' ?_ ?_
    · exact (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_fst.pow 2)).add
          ((continuous_const.mul continuous_fst).mul continuous_snd)).add
          (continuous_const.mul (continuous_snd.pow 2))).neg).aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlb := hquad_lb p.1 p.2
      linarith
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod _ hint]
  have hcne : c ≠ 0 := ne_of_gt hc
  have hinner : ∀ u1 : ℝ,
      (∫ u2 : ℝ, Real.exp (-(a * u1 ^ 2 + 2 * b * u1 * u2 + c * u2 ^ 2))) =
        Real.exp (-((a * c - b ^ 2) / c) * u1 ^ 2) * Real.sqrt (Real.pi / c) := fun u1 => by
    have h_eq : (fun u2 : ℝ => Real.exp (-(a * u1 ^ 2 + 2 * b * u1 * u2 + c * u2 ^ 2))) =
        (fun u2 : ℝ => Real.exp (-((a * c - b ^ 2) / c) * u1 ^ 2) *
          Real.exp (-c * (u2 + (b / c) * u1) ^ 2)) := by
      funext u2
      rw [← Real.exp_add]
      congr 1
      field_simp [hcne]
      ring
    rw [h_eq, integral_const_mul,
      integral_add_right_eq_self (μ := volume) (fun t => Real.exp (-c * t ^ 2)) ((b / c) * u1),
      integral_gaussian]
  simp_rw [hinner]
  rw [integral_mul_const, integral_gaussian]
  rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / ((a * c - b ^ 2) / c))]
  have hsimpl : Real.pi / ((a * c - b ^ 2) / c) * (Real.pi / c) =
      Real.pi ^ 2 / (a * c - b ^ 2) := by
    field_simp [hcne, ne_of_gt hdet]
  rw [hsimpl, Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq (le_of_lt Real.pi_pos)]

private lemma not_integrable_prod_of_ge_pos {c : ℝ} (hc : 0 < c) {f : ℝ × ℝ → ℝ}
    (hf : ∀ p : ℝ × ℝ, c ≤ f p) : ¬ Integrable f (volume : Measure (ℝ × ℝ)) := by
  intro hint
  have hconst : Integrable (fun _ : ℝ × ℝ => c) (volume : Measure (ℝ × ℝ)) := by
    refine hint.mono' aestronglyMeasurable_const ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (le_of_lt hc)]
    exact hf p
  rcases integrable_const_iff.mp hconst with hc0 | hfin
  · linarith
  · have hlt := hfin.measure_univ_lt_top
    have huniv : (volume : Measure (ℝ × ℝ)) Set.univ = ⊤ := by
      change (volume.prod volume) Set.univ = ⊤
      rw [← Set.univ_prod_univ, Measure.prod_prod, Real.volume_univ, ENNReal.top_mul_top]
    rw [huniv] at hlt
    exact lt_irrefl _ hlt

private lemma neumannGaussTerm_nonneg {Lam : ℝ} (hLam : 0 < Lam) (c : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ neumannGaussTerm Lam c n x := by
  unfold neumannGaussTerm
  positivity

private lemma neumannGaussTerm_integrable {Lam : ℝ} (_hLam : 0 < Lam) (c : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => neumannGaussTerm Lam c n x) volume := by
  unfold neumannGaussTerm
  have hb : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  have hrew : (fun x : ℝ =>
      1 / Lam ^ (n + 1) * ((2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt ((n : ℝ) + 1)) *
        Real.exp (-((x - (n : ℝ) * c) ^ 2) / (2 * ((n : ℝ) + 1)))) =
      (fun x : ℝ =>
      (1 / Lam ^ (n + 1) * ((2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt ((n : ℝ) + 1))) *
        Real.exp (-(1 / (2 * ((n : ℝ) + 1))) * (x - (n : ℝ) * c) ^ 2)) := by
    funext x; congr 2; ring
  rw [hrew]
  exact ((integrable_exp_neg_mul_sq hb).comp_sub_right ((n : ℝ) * c)).const_mul _

private lemma neumannGaussTerm_integral {Lam : ℝ} (hLam : 0 < Lam) (c : ℝ) (n : ℕ) :
    ∫ x : ℝ, neumannGaussTerm Lam c n x =
      (1 / Lam) * (Real.sqrt (2 * Real.pi) / Lam) ^ n * Real.sqrt (2 * Real.pi) := by
  unfold neumannGaussTerm
  have hb : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  have hrew : (fun x : ℝ =>
      1 / Lam ^ (n + 1) * ((2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt ((n : ℝ) + 1)) *
        Real.exp (-((x - (n : ℝ) * c) ^ 2) / (2 * ((n : ℝ) + 1)))) =
      (fun x : ℝ =>
      (1 / Lam ^ (n + 1) * ((2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt ((n : ℝ) + 1))) *
        Real.exp (-(1 / (2 * ((n : ℝ) + 1))) * (x - (n : ℝ) * c) ^ 2)) := by
    funext x; congr 2; ring
  rw [hrew, integral_const_mul, integral_exp_neg_mul_sq_shift]
  have hsq_eq : Real.sqrt (Real.pi / (1 / (2 * ((n : ℝ) + 1)))) =
      Real.sqrt (2 * Real.pi) * Real.sqrt ((n : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    congr 1; field_simp
  have hrpow : (2 * Real.pi) ^ ((n : ℝ) / 2) = (Real.sqrt (2 * Real.pi)) ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) n,
      ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi)]
    congr 1; ring
  rw [hsq_eq, hrpow, pow_succ, div_pow]
  have hsn : Real.sqrt ((n : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hLam_ne : Lam ≠ 0 := ne_of_gt hLam
  field_simp [hsn, hLam_ne]

private lemma neumannGaussTerm_conv {Lam : ℝ} (hLam : 0 < Lam) (c : ℝ) (n : ℕ) (y : ℝ) :
    ∫ x : ℝ, shiftedGaussKernel c (y - x) * neumannGaussTerm Lam c n x =
      Lam * neumannGaussTerm Lam c (n + 1) y := by
  unfold shiftedGaussKernel neumannGaussTerm
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  have hrew : (fun x : ℝ =>
      Real.exp (-((y - x - c) ^ 2) / 2) *
        (1 / Lam ^ (n + 1) * ((2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt ((n : ℝ) + 1)) *
          Real.exp (-((x - (n : ℝ) * c) ^ 2) / (2 * ((n : ℝ) + 1))))) =
      (fun x : ℝ =>
      (1 / Lam ^ (n + 1) * ((2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt ((n : ℝ) + 1))) *
        (Real.exp (-(1 / 2 : ℝ) * (x - (y - c)) ^ 2) *
          Real.exp (-(1 / (2 * ((n : ℝ) + 1))) * (x - (n : ℝ) * c) ^ 2))) := by
    funext x
    have h1 : -((y - x - c) ^ 2) / 2 = -(1 / 2 : ℝ) * (x - (y - c)) ^ 2 := by ring
    have h2 : -((x - (n : ℝ) * c) ^ 2) / (2 * ((n : ℝ) + 1)) =
        -(1 / (2 * ((n : ℝ) + 1))) * (x - (n : ℝ) * c) ^ 2 := by ring
    rw [h1, h2]; ring
  rw [hrew, integral_const_mul, integral_gauss_prod ha hb]
  have hab : (1 / 2 : ℝ) + 1 / (2 * ((n : ℝ) + 1)) = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
    field_simp [ne_of_gt hn1]; ring
  have hprod_div : (1 / 2 : ℝ) * (1 / (2 * ((n : ℝ) + 1))) /
      ((1 / 2 : ℝ) + 1 / (2 * ((n : ℝ) + 1))) = 1 / (2 * ((n : ℝ) + 2)) := by
    rw [hab]; field_simp [ne_of_gt hn1, ne_of_gt hn2]
  rw [hprod_div, hab]
  have hsq : Real.sqrt (Real.pi / (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)))) =
      Real.sqrt (2 * Real.pi) * Real.sqrt ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 2) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      ← Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi * ((n : ℝ) + 1))]
    congr 1; field_simp [ne_of_gt hn1, ne_of_gt hn2]
  have hrpow1 : (2 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) =
      (2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]
    congr 1; push_cast; ring
  have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  have hexp_eq : Real.exp (-(1 / (2 * ((n : ℝ) + 2))) * (y - c - (n : ℝ) * c) ^ 2) =
      Real.exp (-((y - ((n + 1 : ℕ) : ℝ) * c) ^ 2) / (2 * ((n : ℝ) + 2))) := by
    congr 1; push_cast; ring
  rw [hsq, hrpow1, hcast, hexp_eq, pow_succ Lam (n + 1)]
  have hsn1 : Real.sqrt ((n : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn1)
  have hsn2 : Real.sqrt ((n : ℝ) + 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn2)
  have hLam_ne : Lam ≠ 0 := ne_of_gt hLam
  field_simp [hsn1, hsn2, hLam_ne]

private lemma neumannGauss_adjoint_identity (c : ℝ) :
    let Lam := Real.sqrt (2 * Real.pi) + 1
    (∀ y : ℝ, 0 < ∑' n : ℕ, neumannGaussTerm Lam c n y) ∧
    Integrable (fun x : ℝ => ∑' n : ℕ, neumannGaussTerm Lam c n x) volume ∧
    (∫ x : ℝ, ∑' n : ℕ, neumannGaussTerm Lam c n x) = Real.sqrt (2 * Real.pi) ∧
    (∀ y : ℝ,
      Lam * (∑' n : ℕ, neumannGaussTerm Lam c n y) -
        ∫ x : ℝ, shiftedGaussKernel c (y - x) * (∑' n : ℕ, neumannGaussTerm Lam c n x) =
          Real.exp (-(y ^ 2) / 2)) := by
  dsimp only
  set Lam := Real.sqrt (2 * Real.pi) + 1
  have hLam : 0 < Lam := by positivity
  set r := Real.sqrt (2 * Real.pi) / Lam
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt1 : r < 1 := (div_lt_one hLam).mpr (by linarith)
  have hsum_r : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr_nn hr_lt1
  have hpt_le : ∀ (n : ℕ) (x : ℝ), neumannGaussTerm Lam c n x ≤ (1 / Lam) * r ^ n := fun n x => by
    unfold neumannGaussTerm
    have hrpow : (2 * Real.pi) ^ ((n : ℝ) / 2) = (Real.sqrt (2 * Real.pi)) ^ n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) n,
        ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi)]
      congr 1; ring
    have hexp : Real.exp (-((x - (n : ℝ) * c) ^ 2) / (2 * ((n : ℝ) + 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hinv_le : (2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt ((n : ℝ) + 1) ≤ (Real.sqrt (2 * Real.pi)) ^ n := by
      rw [hrpow]; exact div_le_self (by positivity) hsq1
    rw [pow_succ', div_pow]
    have hstep1 : 1 / (Lam * Lam ^ n) * ((2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt ((n : ℝ) + 1)) *
        Real.exp (-((x - (n : ℝ) * c) ^ 2) / (2 * ((n : ℝ) + 1))) ≤
        1 / (Lam * Lam ^ n) * (Real.sqrt (2 * Real.pi)) ^ n * 1 := by
      have h1 := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ 1 / (Lam * Lam ^ n))
      exact mul_le_mul h1 hexp (le_of_lt (Real.exp_pos _)) (by positivity)
    have hstep2 : 1 / (Lam * Lam ^ n) * (Real.sqrt (2 * Real.pi)) ^ n * 1 =
        (1 / Lam) * ((Real.sqrt (2 * Real.pi)) ^ n / Lam ^ n) := by ring
    linarith
  have hsum_x : ∀ x : ℝ, Summable (fun n : ℕ => neumannGaussTerm Lam c n x) := fun x =>
    Summable.of_nonneg_of_le (fun n => neumannGaussTerm_nonneg hLam c n x)
      (fun n => hpt_le n x) (hsum_r.mul_left _)
  have hsum_int_norm : Summable (fun n : ℕ => ∫ x : ℝ, ‖neumannGaussTerm Lam c n x‖) := by
    have hrew : (fun n : ℕ => ∫ x : ℝ, ‖neumannGaussTerm Lam c n x‖) =
        fun n : ℕ => ((1 / Lam) * Real.sqrt (2 * Real.pi)) * r ^ n := by
      funext n
      have h1 : (fun x : ℝ => ‖neumannGaussTerm Lam c n x‖) =
          fun x : ℝ => neumannGaussTerm Lam c n x := by
        funext x; exact Real.norm_of_nonneg (neumannGaussTerm_nonneg hLam c n x)
      rw [h1, neumannGaussTerm_integral hLam c n]
      ring
    rw [hrew]
    exact hsum_r.mul_left _
  have hint_tsum : Integrable (fun x : ℝ => ∑' n : ℕ, neumannGaussTerm Lam c n x) volume := by
    refine ⟨?_, ?_⟩
    · refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (f := fun (N : ℕ) (x : ℝ) => ∑ n ∈ Finset.range N, neumannGaussTerm Lam c n x)
        (fun N => (continuous_finsetSum _ fun n _ => by
          unfold neumannGaussTerm
          exact continuous_const.mul (Real.continuous_exp.comp
            ((((continuous_id.sub continuous_const).pow 2).neg).div_const _))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => (hsum_x x).hasSum.tendsto_sum_nat)
    · change ∫⁻ x : ℝ, ‖∑' n : ℕ, neumannGaussTerm Lam c n x‖ₑ ∂volume < ⊤
      have h_eq1 : (fun x : ℝ => ‖∑' n : ℕ, neumannGaussTerm Lam c n x‖ₑ) =
          fun x : ℝ => ∑' n : ℕ, ‖neumannGaussTerm Lam c n x‖ₑ := by
        funext x
        rw [Real.enorm_eq_ofReal (tsum_nonneg (fun n => neumannGaussTerm_nonneg hLam c n x)),
          ENNReal.ofReal_tsum_of_nonneg (fun n => neumannGaussTerm_nonneg hLam c n x) (hsum_x x)]
        congr 1; funext n
        rw [Real.enorm_eq_ofReal (neumannGaussTerm_nonneg hLam c n x)]
      rw [h_eq1, lintegral_tsum (fun n => (neumannGaussTerm_integrable hLam c n).aestronglyMeasurable.enorm)]
      have h_eq2 : (fun n : ℕ => ∫⁻ x : ℝ, ‖neumannGaussTerm Lam c n x‖ₑ ∂volume) =
          fun n : ℕ => ENNReal.ofReal (∫ x : ℝ, ‖neumannGaussTerm Lam c n x‖) := by
        funext n
        rw [← ofReal_integral_norm_eq_lintegral_enorm (neumannGaussTerm_integrable hLam c n)]
      rw [h_eq2, ← ENNReal.ofReal_tsum_of_nonneg
        (fun n => integral_nonneg (fun _ => norm_nonneg _)) hsum_int_norm]
      exact ENNReal.ofReal_lt_top
  have hint_val : (∫ x : ℝ, ∑' n : ℕ, neumannGaussTerm Lam c n x) = Real.sqrt (2 * Real.pi) := by
    have hhs := hasSum_integral_of_summable_integral_norm
      (fun n => neumannGaussTerm_integrable hLam c n) hsum_int_norm
    rw [← hhs.tsum_eq]
    simp_rw [neumannGaussTerm_integral hLam c]
    have hrew : (fun n : ℕ => 1 / Lam * r ^ n * Real.sqrt (2 * Real.pi)) =
        fun n : ℕ => (Real.sqrt (2 * Real.pi) / Lam) * r ^ n := by funext n; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
    have h1r : 1 - r = 1 / Lam := by unfold r Lam; field_simp [ne_of_gt hLam]; ring
    rw [h1r]
    field_simp [ne_of_gt hLam]
  refine ⟨?_, hint_tsum, hint_val, ?_⟩
  · intro y
    have h0_pos : 0 < neumannGaussTerm Lam c 0 y := by
      unfold neumannGaussTerm; positivity
    have hle : neumannGaussTerm Lam c 0 y ≤ ∑' n : ℕ, neumannGaussTerm Lam c n y :=
      (hsum_x y).le_tsum 0 (fun n _ => neumannGaussTerm_nonneg hLam c n y)
    linarith
  · intro y
    have hterm_int : ∀ n : ℕ,
        Integrable (fun x : ℝ => shiftedGaussKernel c (y - x) * neumannGaussTerm Lam c n x) volume := fun n => by
      refine (neumannGaussTerm_integrable hLam c n).mono' ?_ ?_
      · exact (Real.continuous_exp.comp
          ((((continuous_const.sub continuous_id).sub continuous_const).pow 2).neg.div_const 2)).aestronglyMeasurable.mul
          (neumannGaussTerm_integrable hLam c n).aestronglyMeasurable
      · filter_upwards with x
        have hexp_pos : 0 < shiftedGaussKernel c (y - x) := by unfold shiftedGaussKernel; positivity
        rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hexp_pos) (neumannGaussTerm_nonneg hLam c n x))]
        have hexp : shiftedGaussKernel c (y - x) ≤ 1 := by
          unfold shiftedGaussKernel
          exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (y - x - c)])
        have := mul_le_mul_of_nonneg_right hexp (neumannGaussTerm_nonneg hLam c n x)
        linarith
    have hsum_conv_norm : Summable (fun n : ℕ =>
        ∫ x : ℝ, ‖shiftedGaussKernel c (y - x) * neumannGaussTerm Lam c n x‖) := by
      have hrew : (fun n : ℕ => ∫ x : ℝ, ‖shiftedGaussKernel c (y - x) * neumannGaussTerm Lam c n x‖) =
          fun n : ℕ => Lam * neumannGaussTerm Lam c (n + 1) y := by
        funext n
        have h1 : (fun x : ℝ => ‖shiftedGaussKernel c (y - x) * neumannGaussTerm Lam c n x‖) =
            fun x : ℝ => shiftedGaussKernel c (y - x) * neumannGaussTerm Lam c n x := by
          funext x
          exact Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (neumannGaussTerm_nonneg hLam c n x))
        rw [h1, neumannGaussTerm_conv hLam c n y]
      rw [hrew]
      exact ((hsum_x y).comp_injective Nat.succ_injective).mul_left Lam
    have hhs_conv := hasSum_integral_of_summable_integral_norm hterm_int hsum_conv_norm
    have hpull : (fun x : ℝ => shiftedGaussKernel c (y - x) * ∑' n : ℕ, neumannGaussTerm Lam c n x) =
        fun x : ℝ => ∑' n : ℕ, shiftedGaussKernel c (y - x) * neumannGaussTerm Lam c n x := by
      funext x; rw [← tsum_mul_left]
    rw [hpull, ← hhs_conv.tsum_eq]
    simp_rw [neumannGaussTerm_conv hLam c _ y]
    rw [tsum_mul_left]
    have htelescope := (hsum_x y).tsum_eq_zero_add
    rw [htelescope, mul_add]
    have h0_eval : Lam * neumannGaussTerm Lam c 0 y = Real.exp (-(y ^ 2) / 2) := by
      unfold neumannGaussTerm
      simp only [zero_add, pow_one, Nat.cast_zero, zero_div, Real.rpow_zero, Real.sqrt_one,
        div_one, zero_mul, sub_zero, mul_one, one_div]
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hLam), one_mul]
    linarith

private lemma algKernel_integrable : Integrable algKernel volume := by
  have hdom : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  refine hdom.mono'
    (continuous_const.div ((continuous_const.add (continuous_pow 2)).pow 2)
      (fun x => by
        have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
        exact ne_of_gt (sq_pos_of_pos hx))).aestronglyMeasurable ?_
  filter_upwards with x
  unfold algKernel
  have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity), one_div, inv_le_inv₀ (sq_pos_of_pos hx) hx]
  nlinarith [sq_nonneg x]

private lemma algKernel_x2_integrable : Integrable (fun x : ℝ => x ^ 2 * algKernel x) volume := by
  have hdom : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  refine hdom.mono'
    ((continuous_pow 2).mul (continuous_const.div ((continuous_const.add (continuous_pow 2)).pow 2)
      (fun x => by
        have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
        exact ne_of_gt (sq_pos_of_pos hx)))).aestronglyMeasurable ?_
  filter_upwards with x
  unfold algKernel
  have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity), mul_one_div, ← one_div,
    div_le_div_iff₀ (sq_pos_of_pos hx) hx]
  nlinarith [sq_nonneg x]

private lemma tendsto_x_div_one_add_sq_atTop :
    Filter.Tendsto (fun x : ℝ => x / (2 * (1 + x ^ 2))) Filter.atTop (nhds 0) := by
  have hdom : ∀ x : ℝ, 1 ≤ x → ‖x / (2 * (1 + x ^ 2))‖ ≤ (1 / 2) * x⁻¹ := fun x hx => by
    have hx0 : 0 < x := by linarith
    have h1x : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have hrew : (1 / 2 : ℝ) * x⁻¹ = 1 / (2 * x) := by field_simp [ne_of_gt hx0]
    rw [Real.norm_of_nonneg (by positivity), hrew,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg x]
  refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, hdom⟩) ?_
  have h := tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ)
  rwa [mul_zero] at h

private lemma tendsto_x_div_one_add_sq_atBot :
    Filter.Tendsto (fun x : ℝ => x / (2 * (1 + x ^ 2))) Filter.atBot (nhds 0) := by
  have h := (tendsto_x_div_one_add_sq_atTop.comp Filter.tendsto_neg_atBot_atTop).neg
  rw [neg_zero] at h
  exact h.congr (fun x => by simp only [Function.comp_apply, neg_sq]; ring)

private lemma integral_algKernel : ∫ x : ℝ, algKernel x = Real.pi / 2 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => Real.arctan t / 2 + t / (2 * (1 + t ^ 2))) (algKernel x) x := fun x => by
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => Real.arctan t / 2) ((1 / (1 + x ^ 2)) / 2) x :=
      (Real.hasDerivAt_arctan x).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => t / (2 * (1 + t ^ 2)))
        ((1 - x ^ 2) / (2 * (1 + x ^ 2) ^ 2)) x := by
      have hd : HasDerivAt (fun t : ℝ => 2 * (1 + t ^ 2)) (4 * x) x := by
        have hsq := ((hasDerivAt_pow 2 x).const_add 1).const_mul 2
        exact hsq.congr_deriv (by norm_num; ring)
      exact ((hasDerivAt_id' x).div hd (by positivity)).congr_deriv
        (by field_simp [ne_of_gt hpos]; ring)
    refine (h1.add h2).congr_deriv ?_
    unfold algKernel
    field_simp [ne_of_gt hpos]; ring
  have ht_top : Filter.Tendsto (fun t : ℝ => Real.arctan t / 2 + t / (2 * (1 + t ^ 2)))
      Filter.atTop (nhds (Real.pi / 4)) := by
    have h1 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).div_const 2).add
      tendsto_x_div_one_add_sq_atTop
    have hval : Real.pi / 2 / 2 + 0 = Real.pi / 4 := by ring
    rwa [hval] at h1
  have ht_bot : Filter.Tendsto (fun t : ℝ => Real.arctan t / 2 + t / (2 * (1 + t ^ 2)))
      Filter.atBot (nhds (-(Real.pi / 4))) := by
    have h1 := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).div_const 2).add
      tendsto_x_div_one_add_sq_atBot
    have hval : -(Real.pi / 2) / 2 + 0 = -(Real.pi / 4) := by ring
    rwa [hval] at h1
  have hres := integral_of_hasDerivAt_of_tendsto hderiv algKernel_integrable ht_bot ht_top
  linarith

private lemma integral_x2_algKernel : ∫ x : ℝ, x ^ 2 * algKernel x = Real.pi / 2 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => Real.arctan t / 2 - t / (2 * (1 + t ^ 2)))
        (x ^ 2 * algKernel x) x := fun x => by
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => Real.arctan t / 2) ((1 / (1 + x ^ 2)) / 2) x :=
      (Real.hasDerivAt_arctan x).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => t / (2 * (1 + t ^ 2)))
        ((1 - x ^ 2) / (2 * (1 + x ^ 2) ^ 2)) x := by
      have hd : HasDerivAt (fun t : ℝ => 2 * (1 + t ^ 2)) (4 * x) x := by
        have hsq := ((hasDerivAt_pow 2 x).const_add 1).const_mul 2
        exact hsq.congr_deriv (by norm_num; ring)
      exact ((hasDerivAt_id' x).div hd (by positivity)).congr_deriv
        (by field_simp [ne_of_gt hpos]; ring)
    refine (h1.sub h2).congr_deriv ?_
    unfold algKernel
    field_simp [ne_of_gt hpos]; ring
  have ht_top : Filter.Tendsto (fun t : ℝ => Real.arctan t / 2 - t / (2 * (1 + t ^ 2)))
      Filter.atTop (nhds (Real.pi / 4)) := by
    have h1 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).div_const 2).sub
      tendsto_x_div_one_add_sq_atTop
    have hval : Real.pi / 2 / 2 - 0 = Real.pi / 4 := by ring
    rwa [hval] at h1
  have ht_bot : Filter.Tendsto (fun t : ℝ => Real.arctan t / 2 - t / (2 * (1 + t ^ 2)))
      Filter.atBot (nhds (-(Real.pi / 4))) := by
    have h1 := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).div_const 2).sub
      tendsto_x_div_one_add_sq_atBot
    have hval : -(Real.pi / 2) / 2 - 0 = -(Real.pi / 4) := by ring
    rwa [hval] at h1
  have hres := integral_of_hasDerivAt_of_tendsto hderiv algKernel_x2_integrable ht_bot ht_top
  linarith

private lemma integral_exp_neg_cos_Ioi {a b : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u) * Real.cos (b * u) = a / (a ^ 2 + b ^ 2) := by
  have hden : 0 < a ^ 2 + b ^ 2 := by positivity
  let F : ℝ → ℝ := fun u =>
    Real.exp (-a * u) * (-a * Real.cos (b * u) + b * Real.sin (b * u)) / (a ^ 2 + b ^ 2)
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt F (Real.exp (-a * u) * Real.cos (b * u)) u := fun u _ => by
    have h1 := hasDerivAt_exp_mul (-a) u
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (b * t)) (-Real.sin (b * u) * b) u :=
      ((Real.hasDerivAt_cos (b * u)).comp u ((hasDerivAt_id' u).const_mul b)).congr_deriv (by ring)
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (b * t)) (Real.cos (b * u) * b) u :=
      ((Real.hasDerivAt_sin (b * u)).comp u ((hasDerivAt_id' u).const_mul b)).congr_deriv (by ring)
    have h2 := (hcos.const_mul (-a)).add (hsin.const_mul b)
    have hprod := (h1.mul h2).div_const (a ^ 2 + b ^ 2)
    refine hprod.congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
    have hden_ne : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hden
    field_simp [hden_ne]; ring
  have hcont : ContinuousWithinAt F (Set.Ici (0 : ℝ)) 0 := by
    have hc : Continuous F :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).div_const _
    exact hc.continuousAt.continuousWithinAt
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto (fun u : ℝ => Real.exp (-a * u)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (r := -a) (neg_lt_zero.mpr ha) Filter.tendsto_id)
    have hlim : Filter.Tendsto (fun u : ℝ => ((|a| + |b|) / (a ^ 2 + b ^ 2)) * Real.exp (-a * u))
        Filter.atTop (nhds 0) := by
      have h := hexp.const_mul ((|a| + |b|) / (a ^ 2 + b ^ 2))
      rwa [mul_zero] at h
    refine squeeze_zero_norm (fun u => ?_) hlim
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, abs_mul, abs_of_pos (Real.exp_pos _)]
    have htrig : |-a * Real.cos (b * u) + b * Real.sin (b * u)| ≤ |a| + |b| := by
      calc |-a * Real.cos (b * u) + b * Real.sin (b * u)|
          ≤ |-a * Real.cos (b * u)| + |b * Real.sin (b * u)| := abs_add_le _ _
        _ = |a| * |Real.cos (b * u)| + |b| * |Real.sin (b * u)| := by rw [abs_mul, abs_neg, abs_mul]
        _ ≤ |a| * 1 + |b| * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
        _ = |a| + |b| := by ring
    have h1 := mul_le_mul_of_nonneg_left htrig (le_of_lt (Real.exp_pos (-a * u)))
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hden)
    linarith [show Real.exp (-a * u) * (|a| + |b|) / (a ^ 2 + b ^ 2) =
      (|a| + |b|) / (a ^ 2 + b ^ 2) * Real.exp (-a * u) by ring]
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-a * u) * Real.cos (b * u)) (Set.Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-a * u) * |Real.cos (b * u)|
        ≤ Real.exp (-a * u) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-a * u) := mul_one _
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hF0 : F 0 = -a / (a ^ 2 + b ^ 2) := by simp [F]
  rw [hF0] at hres
  simpa [neg_div] using hres

private lemma integral_u_exp_neg_cos_Ioi {a b : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-a * u) * Real.cos (b * u) =
      (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) ^ 2 := by
  have hden : 0 < a ^ 2 + b ^ 2 := by positivity
  let F : ℝ → ℝ := fun u =>
    Real.exp (-a * u) *
      (u * (-a * Real.cos (b * u) + b * Real.sin (b * u)) / (a ^ 2 + b ^ 2) -
        ((a ^ 2 - b ^ 2) * Real.cos (b * u) - 2 * a * b * Real.sin (b * u)) / (a ^ 2 + b ^ 2) ^ 2)
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (u * Real.exp (-a * u) * Real.cos (b * u)) u := fun u _ => by
    have h1 := hasDerivAt_exp_mul (-a) u
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (b * t)) (-Real.sin (b * u) * b) u :=
      ((Real.hasDerivAt_cos (b * u)).comp u ((hasDerivAt_id' u).const_mul b)).congr_deriv (by ring)
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (b * t)) (Real.cos (b * u) * b) u :=
      ((Real.hasDerivAt_sin (b * u)).comp u ((hasDerivAt_id' u).const_mul b)).congr_deriv (by ring)
    have ha1 := ((hasDerivAt_id' u).mul ((hcos.const_mul (-a)).add (hsin.const_mul b))).div_const (a ^ 2 + b ^ 2)
    have ha2 := ((hcos.const_mul (a ^ 2 - b ^ 2)).sub (hsin.const_mul (2 * a * b))).div_const ((a ^ 2 + b ^ 2) ^ 2)
    have hprod := h1.mul (ha1.sub ha2)
    refine hprod.congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
    have hden_ne : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hden
    field_simp [hden_ne]; ring
  have hcont : ContinuousWithinAt F (Set.Ici (0 : ℝ)) 0 := by
    have hce : Continuous (fun u : ℝ => Real.exp (-a * u)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hcc : Continuous (fun u : ℝ => Real.cos (b * u)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hcs : Continuous (fun u : ℝ => Real.sin (b * u)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    have hc : Continuous F :=
      hce.mul (((continuous_id.mul ((continuous_const.mul hcc).add (continuous_const.mul hcs))).div_const _).sub
        (((continuous_const.mul hcc).sub (continuous_const.mul hcs)).div_const _))
    exact hc.continuousAt.continuousWithinAt
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto (fun u : ℝ => Real.exp (-a * u)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (r := -a) (neg_lt_zero.mpr ha) Filter.tendsto_id)
    have huexp : Filter.Tendsto (fun u : ℝ => u * Real.exp (-a * u)) Filter.atTop (nhds 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Filter.tendsto_id.const_mul_atTop ha)
      have h2 := h1.const_mul (1 / a)
      rw [mul_zero] at h2
      refine h2.congr (fun u => ?_)
      simp only [Function.comp_apply, pow_one, id_eq]
      have harg : -(a * u) = -a * u := by ring
      rw [harg]; field_simp [ne_of_gt ha]
    set C1 := (|a| + |b|) / (a ^ 2 + b ^ 2)
    set C2 := (|a ^ 2 - b ^ 2| + |2 * a * b|) / (a ^ 2 + b ^ 2) ^ 2
    have hlim : Filter.Tendsto (fun u : ℝ => C1 * (u * Real.exp (-a * u)) + C2 * Real.exp (-a * u))
        Filter.atTop (nhds 0) := by
      have h := (huexp.const_mul C1).add (hexp.const_mul C2)
      rwa [mul_zero, mul_zero, add_zero] at h
    refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨0, fun u hu => ?_⟩) hlim
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb1 : |u * (-a * Real.cos (b * u) + b * Real.sin (b * u)) / (a ^ 2 + b ^ 2)| ≤ C1 * u := by
      rw [abs_div, abs_of_pos hden, abs_mul, abs_of_nonneg hu]
      have htrig : |-a * Real.cos (b * u) + b * Real.sin (b * u)| ≤ |a| + |b| := by
        calc |-a * Real.cos (b * u) + b * Real.sin (b * u)|
            ≤ |-a * Real.cos (b * u)| + |b * Real.sin (b * u)| := abs_add_le _ _
          _ = |a| * |Real.cos (b * u)| + |b| * |Real.sin (b * u)| := by rw [abs_mul, abs_neg, abs_mul]
          _ ≤ |a| * 1 + |b| * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
          _ = |a| + |b| := by ring
      have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htrig hu) (le_of_lt hden)
      have h2 : u * (|a| + |b|) / (a ^ 2 + b ^ 2) = C1 * u := by unfold C1; ring
      linarith
    have hb2 : |((a ^ 2 - b ^ 2) * Real.cos (b * u) - 2 * a * b * Real.sin (b * u)) / (a ^ 2 + b ^ 2) ^ 2| ≤ C2 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hden)]
      have htrig : |(a ^ 2 - b ^ 2) * Real.cos (b * u) - 2 * a * b * Real.sin (b * u)| ≤
          |a ^ 2 - b ^ 2| + |2 * a * b| := by
        calc |(a ^ 2 - b ^ 2) * Real.cos (b * u) - 2 * a * b * Real.sin (b * u)|
            ≤ |(a ^ 2 - b ^ 2) * Real.cos (b * u)| + |2 * a * b * Real.sin (b * u)| := abs_sub _ _
          _ = |a ^ 2 - b ^ 2| * |Real.cos (b * u)| + |2 * a * b| * |Real.sin (b * u)| := by rw [abs_mul, abs_mul]
          _ ≤ |a ^ 2 - b ^ 2| * 1 + |2 * a * b| * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
          _ = |a ^ 2 - b ^ 2| + |2 * a * b| := by ring
      exact div_le_div_of_nonneg_right htrig (le_of_lt (sq_pos_of_pos hden))
    have hsum_abs := le_trans (abs_sub _ _) (add_le_add hb1 hb2)
    have hmul := mul_le_mul_of_nonneg_left hsum_abs (le_of_lt (Real.exp_pos (-a * u)))
    linarith
  have hint : IntegrableOn (fun u : ℝ => u * Real.exp (-a * u) * Real.cos (b * u))
      (Set.Ioi (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun u : ℝ => (2 / a) * Real.exp (-(a / 2) * u))
        (Set.Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul (2 / a)
    refine hdom.mono'
      ((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu0, abs_of_pos (Real.exp_pos _)]
    have hexp : (a / 2) * u ≤ Real.exp ((a / 2) * u) := by linarith [Real.add_one_le_exp ((a / 2) * u)]
    have hu_le : u ≤ (2 / a) * Real.exp ((a / 2) * u) := by
      have hane : a ≠ 0 := ne_of_gt ha
      calc u = (2 / a) * ((a / 2) * u) := by field_simp [hane]
        _ ≤ (2 / a) * Real.exp ((a / 2) * u) := mul_le_mul_of_nonneg_left hexp (by positivity)
    calc u * Real.exp (-a * u) * |Real.cos (b * u)|
        ≤ u * Real.exp (-a * u) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = u * Real.exp (-a * u) := mul_one _
      _ ≤ (2 / a) * Real.exp ((a / 2) * u) * Real.exp (-a * u) :=
          mul_le_mul_of_nonneg_right hu_le (le_of_lt (Real.exp_pos _))
      _ = (2 / a) * Real.exp (-(a / 2) * u) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hF0 : F 0 = -((a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) ^ 2) := by
    simp [F]
  rw [hF0, sub_neg_eq_add, zero_add] at hres
  exact hres

private lemma algKernelFT_integrable : Integrable algKernelFT volume := by
  have hdom : Integrable (fun ξ : ℝ => Real.pi * Real.exp (-Real.pi * |ξ|)) volume :=
    (integrable_exp_neg_mul_abs Real.pi_pos).const_mul Real.pi
  refine hdom.mono'
    (((continuous_const.mul (continuous_const.add (continuous_const.mul continuous_abs))).mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg)))).aestronglyMeasurable ?_
  filter_upwards with ξ
  unfold algKernelFT
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : 1 + 2 * Real.pi * |ξ| ≤ 2 * Real.exp (Real.pi * |ξ|) := by
    have h := Real.add_one_le_exp (Real.pi * |ξ|)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi / 2)
  have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos (-(2 * Real.pi * |ξ|))))
  have hexp : Real.exp (Real.pi * |ξ|) * Real.exp (-(2 * Real.pi * |ξ|)) = Real.exp (-Real.pi * |ξ|) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.pi / 2 * (1 + 2 * Real.pi * |ξ|) * Real.exp (-(2 * Real.pi * |ξ|))
      ≤ Real.pi / 2 * (2 * Real.exp (Real.pi * |ξ|)) * Real.exp (-(2 * Real.pi * |ξ|)) := h3
    _ = Real.pi * (Real.exp (Real.pi * |ξ|) * Real.exp (-(2 * Real.pi * |ξ|))) := by ring
    _ = Real.pi * Real.exp (-Real.pi * |ξ|) := by rw [hexp]

private lemma fourierInv_algKernelFT (x : ℝ) :
    FourierTransform.fourierInv (fun ξ : ℝ => (algKernelFT ξ : ℂ)) x = (algKernel x : ℂ) := by
  rw [Real.fourierInv_eq']
  have h_eq : (fun ξ : ℝ => Complex.exp ((↑(2 * Real.pi * inner ℝ ξ x)) * Complex.I) • (algKernelFT ξ : ℂ)) =
      fun ξ : ℝ => Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * (algKernelFT ξ : ℂ) := by
    funext ξ; simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]; congr 3; ring
  rw [h_eq]
  have hint_c : Integrable (fun ξ : ℝ => Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * (algKernelFT ξ : ℂ)) volume := by
    refine algKernelFT_integrable.mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
          continuous_const)).mul
        (Complex.continuous_ofReal.comp
          ((continuous_const.mul (continuous_const.add (continuous_const.mul continuous_abs))).mul
            (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg))))).aestronglyMeasurable
    · filter_upwards with ξ
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by unfold algKernelFT; positivity)]
  apply Complex.ext
  · -- Real part = algKernel x
    rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    have hre : (fun ξ : ℝ => Complex.reCLM (Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * (algKernelFT ξ : ℂ))) =
        fun ξ : ℝ => Real.cos (2 * Real.pi * x * ξ) * algKernelFT ξ := by
      funext ξ
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      congr 1; congr 1; ring
    rw [hre]
    have hint_re : Integrable (fun ξ : ℝ => Real.cos (2 * Real.pi * x * ξ) * algKernelFT ξ) volume := by
      have h := Complex.reCLM.integrable_comp hint_c
      rwa [hre] at h
    have hsplit := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint_re
    rw [Set.compl_Iic] at hsplit
    have heven : (∫ ξ in Set.Iic (0 : ℝ), Real.cos (2 * Real.pi * x * ξ) * algKernelFT ξ) =
        ∫ ξ in Set.Ioi (0 : ℝ), Real.cos (2 * Real.pi * x * ξ) * algKernelFT ξ := by
      rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_neg_eq_self (Set.indicator (Set.Iio (0 : ℝ))
          (fun ξ => Real.cos (2 * Real.pi * x * ξ) * algKernelFT ξ)),
        ← integral_indicator measurableSet_Ioi]
      congr 1; funext ξ
      by_cases hξ : ξ ∈ Set.Ioi (0 : ℝ)
      · have hneg : -ξ ∈ Set.Iio (0 : ℝ) := Set.mem_Iio.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hξ))
        rw [Set.indicator_of_mem hneg, Set.indicator_of_mem hξ]
        unfold algKernelFT
        rw [abs_neg, show 2 * Real.pi * x * -ξ = -(2 * Real.pi * x * ξ) by ring, Real.cos_neg]
      · have hneg : -ξ ∉ Set.Iio (0 : ℝ) := fun h => hξ (Set.mem_Ioi.mpr (neg_lt_zero.mp (Set.mem_Iio.mp h)))
        rw [Set.indicator_of_notMem hneg, Set.indicator_of_notMem hξ]
    have hIoi : (∫ ξ in Set.Ioi (0 : ℝ), Real.cos (2 * Real.pi * x * ξ) * algKernelFT ξ) =
        algKernel x / 2 := by
      have ha : 0 < 2 * Real.pi := by positivity
      have hcongr : (∫ ξ in Set.Ioi (0 : ℝ), Real.cos (2 * Real.pi * x * ξ) * algKernelFT ξ) =
          ∫ ξ in Set.Ioi (0 : ℝ),
            ((Real.pi / 2) * (Real.exp (-(2 * Real.pi) * ξ) * Real.cos ((2 * Real.pi * x) * ξ)) +
              Real.pi ^ 2 * (ξ * Real.exp (-(2 * Real.pi) * ξ) * Real.cos ((2 * Real.pi * x) * ξ))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
        unfold algKernelFT
        rw [abs_of_pos (Set.mem_Ioi.mp hξ)]
        have harg : -(2 * Real.pi * ξ) = -(2 * Real.pi) * ξ := by ring
        rw [harg]; ring
      have hi1 : IntegrableOn (fun ξ : ℝ =>
          (Real.pi / 2) * (Real.exp (-(2 * Real.pi) * ξ) * Real.cos ((2 * Real.pi * x) * ξ)))
          (Set.Ioi (0 : ℝ)) volume := by
        refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul (Real.pi / 2)).mono'
          (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable ?_
        filter_upwards with ξ
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2),
          abs_of_pos (Real.exp_pos _)]
        have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ((2 * Real.pi * x) * ξ))
          (by positivity : 0 ≤ Real.pi / 2 * Real.exp (-(2 * Real.pi) * ξ))
        linarith
      have hi2 : IntegrableOn (fun ξ : ℝ =>
          Real.pi ^ 2 * (ξ * Real.exp (-(2 * Real.pi) * ξ) * Real.cos ((2 * Real.pi * x) * ξ)))
          (Set.Ioi (0 : ℝ)) volume := by
        have hdom : IntegrableOn (fun ξ : ℝ => Real.pi * Real.exp (-Real.pi * ξ))
            (Set.Ioi (0 : ℝ)) volume :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr Real.pi_pos) 0).const_mul Real.pi
        refine hdom.mono'
          (continuous_const.mul ((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
        have hξ0 : 0 < ξ := Set.mem_Ioi.mp hξ
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos Real.pi_pos),
          abs_of_pos hξ0, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.pi * ξ ≤ Real.exp (Real.pi * ξ) := by linarith [Real.add_one_le_exp (Real.pi * ξ)]
        have h1 : Real.pi ^ 2 * (ξ * Real.exp (-(2 * Real.pi) * ξ) * |Real.cos (2 * Real.pi * x * ξ)|) ≤
            Real.pi ^ 2 * (ξ * Real.exp (-(2 * Real.pi) * ξ) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
            (sq_nonneg Real.pi)
        have h2 : Real.pi ^ 2 * (ξ * Real.exp (-(2 * Real.pi) * ξ) * 1) =
            Real.pi * ((Real.pi * ξ) * Real.exp (-(2 * Real.pi) * ξ)) := by ring
        have h3 : (Real.pi * ξ) * Real.exp (-(2 * Real.pi) * ξ) ≤ Real.exp (-Real.pi * ξ) := by
          calc (Real.pi * ξ) * Real.exp (-(2 * Real.pi) * ξ)
              ≤ Real.exp (Real.pi * ξ) * Real.exp (-(2 * Real.pi) * ξ) :=
                mul_le_mul_of_nonneg_right hexp (le_of_lt (Real.exp_pos _))
            _ = Real.exp (-Real.pi * ξ) := by rw [← Real.exp_add]; congr 1; ring
        have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt Real.pi_pos)
        linarith
      rw [hcongr, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        integral_exp_neg_cos_Ioi ha, integral_u_exp_neg_cos_Ioi ha]
      unfold algKernel
      have hpne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hx2 : (0 : ℝ) < 1 + x ^ 2 := by positivity
      have hden1 : (2 * Real.pi) ^ 2 + (2 * Real.pi * x) ^ 2 = 4 * Real.pi ^ 2 * (1 + x ^ 2) := by ring
      rw [hden1]
      field_simp [hpne, ne_of_gt hx2]; ring
    rw [← hsplit, heven, hIoi]; ring
  · -- Imaginary part = 0 (odd integrand)
    rw [Complex.ofReal_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_c]
    have him : (fun ξ : ℝ => Complex.imCLM (Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I) * (algKernelFT ξ : ℂ))) =
        fun ξ : ℝ => Real.sin (2 * Real.pi * x * ξ) * algKernelFT ξ := by
      funext ξ
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      congr 1; congr 1; ring
    rw [him]
    have hodd : (∫ ξ : ℝ, Real.sin (2 * Real.pi * x * ξ) * algKernelFT ξ) =
        -(∫ ξ : ℝ, Real.sin (2 * Real.pi * x * ξ) * algKernelFT ξ) := by
      conv_lhs => rw [← integral_neg_eq_self (fun ξ => Real.sin (2 * Real.pi * x * ξ) * algKernelFT ξ)]
      rw [← integral_neg]
      congr 1; funext ξ
      unfold algKernelFT
      rw [abs_neg, show 2 * Real.pi * x * -ξ = -(2 * Real.pi * x * ξ) by ring, Real.sin_neg]
      ring
    linarith

private lemma rhoHatAlg_not_diff2_at_zero :
    ¬ DifferentiableAt ℝ (deriv (deriv rhoHatAlg)) 0 := by
  -- Define smooth right-hand branch N(ξ) / D(ξ) for ξ ≥ 0
  let N : ℝ → ℝ := fun ξ => Real.sqrt (2 * Real.pi) * Real.exp (-(2 * Real.pi ^ 2 * ξ ^ 2))
  let D : ℝ → ℝ := fun ξ => (Real.pi / 2 + 1) - (Real.pi / 2) * (1 + 2 * Real.pi * ξ) * Real.exp (-(2 * Real.pi * ξ))
  let N1 : ℝ → ℝ := fun ξ => -(4 * Real.pi ^ 2 * ξ) * N ξ
  let N2 : ℝ → ℝ := fun ξ => (-4 * Real.pi ^ 2 + 16 * Real.pi ^ 4 * ξ ^ 2) * N ξ
  let D1 : ℝ → ℝ := fun ξ => 2 * Real.pi ^ 3 * ξ * Real.exp (-(2 * Real.pi * ξ))
  let D2 : ℝ → ℝ := fun ξ => 2 * Real.pi ^ 3 * (1 - 2 * Real.pi * ξ) * Real.exp (-(2 * Real.pi * ξ))
  let D3 : ℝ → ℝ := fun ξ => 4 * Real.pi ^ 4 * (2 * Real.pi * ξ - 2) * Real.exp (-(2 * Real.pi * ξ))
  have hD_pos : ∀ ξ : ℝ, 0 ≤ ξ → 1 ≤ D ξ := fun ξ hξ => by
    unfold D
    have h1 : 1 + 2 * Real.pi * ξ ≤ Real.exp (2 * Real.pi * ξ) := by
      linarith [Real.add_one_le_exp (2 * Real.pi * ξ)]
    have h2 : (1 + 2 * Real.pi * ξ) * Real.exp (-(2 * Real.pi * ξ)) ≤ 1 := by
      calc (1 + 2 * Real.pi * ξ) * Real.exp (-(2 * Real.pi * ξ))
          ≤ Real.exp (2 * Real.pi * ξ) * Real.exp (-(2 * Real.pi * ξ)) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
        _ = 1 := by rw [← Real.exp_add]; simp
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.pi / 2)
    linarith
  have hN_d1 : ∀ ξ : ℝ, HasDerivAt N (N1 ξ) ξ := fun ξ => by
    have hp : HasDerivAt (fun t : ℝ => -(2 * Real.pi ^ 2 * t ^ 2)) (-(4 * Real.pi ^ 2 * ξ)) ξ := by
      have := ((hasDerivAt_pow 2 ξ).const_mul (2 * Real.pi ^ 2)).neg
      exact this.congr_deriv (by norm_num; ring)
    exact (((Real.hasDerivAt_exp _).comp ξ hp).const_mul (Real.sqrt (2 * Real.pi))).congr_deriv
      (by unfold N1 N; ring)
  have hN_d2 : ∀ ξ : ℝ, HasDerivAt N1 (N2 ξ) ξ := fun ξ => by
    have h1 : HasDerivAt (fun t : ℝ => -(4 * Real.pi ^ 2 * t)) (-(4 * Real.pi ^ 2)) ξ :=
      (((hasDerivAt_id' ξ).const_mul (4 * Real.pi ^ 2)).neg).congr_deriv (by ring)
    exact (h1.mul (hN_d1 ξ)).congr_deriv (by unfold N2 N1 N; ring)
  have hN_d3_0 : HasDerivAt N2 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -4 * Real.pi ^ 2 + 16 * Real.pi ^ 4 * t ^ 2) 0 0 := by
      have := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (16 * Real.pi ^ 4)).const_add (-4 * Real.pi ^ 2)
      exact this.congr_deriv (by norm_num)
    exact (h1.mul (hN_d1 0)).congr_deriv (by unfold N1; simp)
  have hD_d1 : ∀ ξ : ℝ, HasDerivAt D (D1 ξ) ξ := fun ξ => by
    have h1 : HasDerivAt (fun t : ℝ => (Real.pi / 2) * (1 + 2 * Real.pi * t)) (Real.pi ^ 2) ξ := by
      have := (((hasDerivAt_id' ξ).const_mul (2 * Real.pi)).const_add 1).const_mul (Real.pi / 2)
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(2 * Real.pi * t)))
        (-(2 * Real.pi) * Real.exp (-(2 * Real.pi * ξ))) ξ := by
      have h := hasDerivAt_exp_mul (-(2 * Real.pi)) ξ
      have hfn : (fun t : ℝ => Real.exp (-(2 * Real.pi) * t)) = fun t : ℝ => Real.exp (-(2 * Real.pi * t)) := by
        funext t; congr 1; ring
      rw [hfn] at h
      exact h.congr_deriv (by congr 2; ring)
    exact ((hasDerivAt_const ξ (Real.pi / 2 + 1)).sub (h1.mul h2)).congr_deriv (by unfold D1; ring)
  have hD_d2 : ∀ ξ : ℝ, HasDerivAt D1 (D2 ξ) ξ := fun ξ => by
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi ^ 3 * t) (2 * Real.pi ^ 3) ξ :=
      ((hasDerivAt_id' ξ).const_mul (2 * Real.pi ^ 3)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(2 * Real.pi * t)))
        (-(2 * Real.pi) * Real.exp (-(2 * Real.pi * ξ))) ξ := by
      have h := hasDerivAt_exp_mul (-(2 * Real.pi)) ξ
      have hfn : (fun t : ℝ => Real.exp (-(2 * Real.pi) * t)) = fun t : ℝ => Real.exp (-(2 * Real.pi * t)) := by
        funext t; congr 1; ring
      rw [hfn] at h
      exact h.congr_deriv (by congr 2; ring)
    exact (h1.mul h2).congr_deriv (by unfold D2; ring)
  have hD_d3 : ∀ ξ : ℝ, HasDerivAt D2 (D3 ξ) ξ := fun ξ => by
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi ^ 3 * (1 - 2 * Real.pi * t)) (-(4 * Real.pi ^ 4)) ξ := by
      have := ((hasDerivAt_const ξ (1 : ℝ)).sub ((hasDerivAt_id' ξ).const_mul (2 * Real.pi))).const_mul (2 * Real.pi ^ 3)
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(2 * Real.pi * t)))
        (-(2 * Real.pi) * Real.exp (-(2 * Real.pi * ξ))) ξ := by
      have h := hasDerivAt_exp_mul (-(2 * Real.pi)) ξ
      have hfn : (fun t : ℝ => Real.exp (-(2 * Real.pi) * t)) = fun t : ℝ => Real.exp (-(2 * Real.pi * t)) := by
        funext t; congr 1; ring
      rw [hfn] at h
      exact h.congr_deriv (by congr 2; ring)
    exact (h1.mul h2).congr_deriv (by unfold D3; ring)
  have hf_even : ∀ ξ : ℝ, rhoHatAlg (-ξ) = rhoHatAlg ξ := fun ξ => by
    unfold rhoHatAlg algKernelFT; simp [abs_neg]
  have hf_eq_pos : ∀ ξ : ℝ, 0 ≤ ξ → rhoHatAlg ξ = N ξ / D ξ := fun ξ hξ => by
    unfold rhoHatAlg algKernelFT N D; rw [abs_of_nonneg hξ]
  let R : ℝ → ℝ := fun ξ => N ξ / D ξ
  let R1 : ℝ → ℝ := fun ξ => (N1 ξ * D ξ - N ξ * D1 ξ) / (D ξ) ^ 2
  have hR_d1 : ∀ ξ : ℝ, 0 ≤ ξ → HasDerivAt R (R1 ξ) ξ := fun ξ hξ => by
    have hDne : D ξ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hD_pos ξ hξ))
    exact (hN_d1 ξ).div (hD_d1 ξ) hDne
  have hR1_0 : R1 0 = 0 := by unfold R1 N1 D1; simp
  have hf_d0 : HasDerivAt rhoHatAlg 0 0 := by
    have hright : HasDerivWithinAt rhoHatAlg 0 (Set.Ici (0 : ℝ)) 0 := by
      have h1 := (hR_d1 0 (le_refl 0)).hasDerivWithinAt (s := Set.Ici 0)
      rw [hR1_0] at h1
      exact h1.congr (fun ξ hξ => hf_eq_pos ξ hξ) (hf_eq_pos 0 (le_refl 0))
    have hleft : HasDerivWithinAt rhoHatAlg 0 (Set.Iic (0 : ℝ)) 0 := by
      have hneg : HasDerivAt (fun ξ : ℝ => R (-ξ)) (-R1 0) 0 := by
        have h0 : HasDerivAt R (R1 0) (-(0 : ℝ)) := by
          simpa only [neg_zero] using hR_d1 (0 : ℝ) (le_refl 0)
        have hcomp := h0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        simpa [Function.comp_def] using hcomp
      rw [hR1_0, neg_zero] at hneg
      refine hneg.hasDerivWithinAt.congr (fun ξ hξ => ?_) (by simpa using hf_eq_pos 0 (le_refl 0))
      rw [← hf_even ξ, hf_eq_pos (-ξ) (neg_nonneg.mpr hξ)]
    have h1 := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h1
  have hf1_eq_pos : ∀ ξ : ℝ, 0 ≤ ξ → deriv rhoHatAlg ξ = R1 ξ := fun ξ hξ => by
    rcases eq_or_lt_of_le hξ with rfl | hξ_pos
    · rw [hf_d0.deriv, hR1_0]
    · have hev : rhoHatAlg =ᶠ[nhds ξ] R := by
        filter_upwards [Ioi_mem_nhds hξ_pos] with t ht
        exact hf_eq_pos t (le_of_lt ht)
      rw [hev.deriv_eq, (hR_d1 ξ (le_of_lt hξ_pos)).deriv]
  have hf1_odd : ∀ ξ : ℝ, deriv rhoHatAlg (-ξ) = -deriv rhoHatAlg ξ := fun ξ => by
    have hcomp : deriv (fun t : ℝ => rhoHatAlg (-t)) ξ = -deriv rhoHatAlg (-ξ) := by
      have h := deriv_comp_neg rhoHatAlg ξ
      simpa using h
    have hfn : (fun t : ℝ => rhoHatAlg (-t)) = rhoHatAlg := funext hf_even
    rw [hfn] at hcomp
    linarith
  have hR1_diff : ∀ ξ : ℝ, 0 ≤ ξ → DifferentiableAt ℝ R1 ξ := fun ξ hξ => by
    have hDne : D ξ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hD_pos ξ hξ))
    have hnum : DifferentiableAt ℝ (fun t => N1 t * D t - N t * D1 t) ξ :=
      ((hN_d2 ξ).differentiableAt.mul (hD_d1 ξ).differentiableAt).sub
        ((hN_d1 ξ).differentiableAt.mul (hD_d2 ξ).differentiableAt)
    exact hnum.div ((hD_d1 ξ).differentiableAt.pow 2) (pow_ne_zero 2 hDne)
  have hf1_d0 : HasDerivAt (deriv rhoHatAlg) (deriv R1 0) 0 := by
    have hright : HasDerivWithinAt (deriv rhoHatAlg) (deriv R1 0) (Set.Ici (0 : ℝ)) 0 :=
      (hR1_diff 0 (le_refl 0)).hasDerivAt.hasDerivWithinAt.congr
        (fun ξ hξ => hf1_eq_pos ξ hξ) (hf1_eq_pos 0 (le_refl 0))
    have hleft : HasDerivWithinAt (deriv rhoHatAlg) (deriv R1 0) (Set.Iic (0 : ℝ)) 0 := by
      have hneg : HasDerivAt (fun ξ : ℝ => -R1 (-ξ)) (deriv R1 0) 0 := by
        have h0 : HasDerivAt R1 (deriv R1 0) (-(0 : ℝ)) := by
          simpa only [neg_zero] using (hR1_diff (0 : ℝ) (le_refl 0)).hasDerivAt
        have hcomp : HasDerivAt (fun ξ : ℝ => R1 (-ξ)) (-deriv R1 0) 0 := by
          simpa [Function.comp_def] using h0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        have hneg1 := (hcomp.const_mul (-1 : ℝ)).congr_deriv (by ring)
        exact hneg1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ => by ring)
      refine hneg.hasDerivWithinAt.congr (fun ξ hξ => ?_) (by simp [hf_d0.deriv, hR1_0])
      have h := hf1_odd ξ
      have hp := hf1_eq_pos (-ξ) (neg_nonneg.mpr hξ)
      linarith
    have h1 := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h1
  have hf2_eq_pos : ∀ ξ : ℝ, 0 ≤ ξ → deriv (deriv rhoHatAlg) ξ = deriv R1 ξ := fun ξ hξ => by
    rcases eq_or_lt_of_le hξ with rfl | hξ_pos
    · exact hf1_d0.deriv
    · have hev : deriv rhoHatAlg =ᶠ[nhds ξ] R1 := by
        filter_upwards [Ioi_mem_nhds hξ_pos] with t ht
        exact hf1_eq_pos t (le_of_lt ht)
      exact hev.deriv_eq
  have hf2_even : ∀ ξ : ℝ, deriv (deriv rhoHatAlg) (-ξ) = deriv (deriv rhoHatAlg) ξ := fun ξ => by
    have hcomp : deriv (fun t : ℝ => deriv rhoHatAlg (-t)) ξ = -deriv (deriv rhoHatAlg) (-ξ) := by
      have h := deriv_comp_neg (deriv rhoHatAlg) ξ
      simpa using h
    have hfn : (fun t : ℝ => deriv rhoHatAlg (-t)) = -(deriv rhoHatAlg) := funext hf1_odd
    rw [hfn, deriv.neg] at hcomp
    linarith
  have hid2 : ∀ ξ : ℝ, 0 ≤ ξ →
      D ξ * deriv (deriv rhoHatAlg) ξ + 2 * D1 ξ * deriv rhoHatAlg ξ + D2 ξ * rhoHatAlg ξ = N2 ξ := by
    intro ξ hξ
    have hDR1 : ∀ t : ℝ, 0 ≤ t → D1 t * R t + D t * R1 t = N1 t := fun t ht => by
      have hDt : D t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hD_pos t ht))
      unfold R R1; field_simp [hDt]; ring
    have hd_lhs : HasDerivWithinAt (fun t => D1 t * R t + D t * R1 t)
        (D2 ξ * R ξ + D1 ξ * R1 ξ + (D1 ξ * R1 ξ + D ξ * deriv R1 ξ)) (Set.Ici 0) ξ := by
      have hd1 := ((hD_d2 ξ).mul (hR_d1 ξ hξ)).hasDerivWithinAt (s := Set.Ici 0)
      have hd2 := ((hD_d1 ξ).mul (hR1_diff ξ hξ).hasDerivAt).hasDerivWithinAt (s := Set.Ici 0)
      exact hd1.add hd2
    have hd_rhs : HasDerivWithinAt N1 (N2 ξ) (Set.Ici 0) ξ := (hN_d2 ξ).hasDerivWithinAt
    have hd_eq : HasDerivWithinAt (fun t => D1 t * R t + D t * R1 t) (N2 ξ) (Set.Ici 0) ξ :=
      hd_rhs.congr (fun t ht => hDR1 t ht) (hDR1 ξ hξ)
    have huniq : D2 ξ * R ξ + D1 ξ * R1 ξ + (D1 ξ * R1 ξ + D ξ * deriv R1 ξ) = N2 ξ := by
      rw [← hd_lhs.derivWithin (uniqueDiffOn_Ici 0 ξ hξ),
        hd_eq.derivWithin (uniqueDiffOn_Ici 0 ξ hξ)]
    rw [hf2_eq_pos ξ hξ, hf1_eq_pos ξ hξ, hf_eq_pos ξ hξ]
    change D ξ * deriv R1 ξ + 2 * D1 ξ * R1 ξ + D2 ξ * R ξ = N2 ξ
    linarith
  intro hdiff2
  set L := deriv (deriv (deriv rhoHatAlg)) 0
  have hL : HasDerivAt (deriv (deriv rhoHatAlg)) L 0 := hdiff2.hasDerivAt
  have hL0 : L = 0 := by
    have hneg : HasDerivAt (fun t : ℝ => deriv (deriv rhoHatAlg) (-t)) (-L) 0 := by
      have h0 : HasDerivAt (deriv (deriv rhoHatAlg)) L (-(0 : ℝ)) := by
        simpa only [neg_zero] using hL
      have hcomp := h0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simpa [Function.comp_def] using hcomp
    have hfn : (fun t : ℝ => deriv (deriv rhoHatAlg) (-t)) = deriv (deriv rhoHatAlg) := funext hf2_even
    rw [hfn] at hneg
    have heq := hL.unique hneg
    linarith
  have hd_lhs3 : HasDerivWithinAt
      (fun t => D t * deriv (deriv rhoHatAlg) t + 2 * D1 t * deriv rhoHatAlg t + D2 t * rhoHatAlg t)
      (D1 0 * deriv (deriv rhoHatAlg) 0 + D 0 * L +
        (2 * D2 0 * deriv rhoHatAlg 0 + 2 * D1 0 * deriv (deriv rhoHatAlg) 0) +
        (D3 0 * rhoHatAlg 0 + D2 0 * deriv rhoHatAlg 0)) (Set.Ici 0) 0 := by
    have ha := ((hD_d1 0).mul hL).hasDerivWithinAt (s := Set.Ici 0)
    have hb := (((hD_d2 0).const_mul 2).mul hf1_d0).hasDerivWithinAt (s := Set.Ici 0)
    have hc := ((hD_d3 0).mul hf_d0).hasDerivWithinAt (s := Set.Ici 0)
    refine ((ha.add hb).add hc).congr_deriv ?_
    rw [hf_d0.deriv, hf1_d0.deriv]
  have hd_rhs3 : HasDerivWithinAt
      (fun t => D t * deriv (deriv rhoHatAlg) t + 2 * D1 t * deriv rhoHatAlg t + D2 t * rhoHatAlg t)
      0 (Set.Ici 0) 0 :=
    hN_d3_0.hasDerivWithinAt.congr (fun t ht => hid2 t ht) (hid2 0 (le_refl 0))
  have huniq3 : D1 0 * deriv (deriv rhoHatAlg) 0 + D 0 * L +
      (2 * D2 0 * deriv rhoHatAlg 0 + 2 * D1 0 * deriv (deriv rhoHatAlg) 0) +
      (D3 0 * rhoHatAlg 0 + D2 0 * deriv rhoHatAlg 0) = 0 := by
    rw [← hd_lhs3.derivWithin (uniqueDiffOn_Ici 0 0 (Set.mem_Ici.mpr (le_refl (0 : ℝ)))),
      hd_rhs3.derivWithin (uniqueDiffOn_Ici 0 0 (Set.mem_Ici.mpr (le_refl (0 : ℝ))))]
  have hD0 : D 0 = 1 := by unfold D; norm_num
  have hD1_0 : D1 0 = 0 := by unfold D1; norm_num
  have hD3_0 : D3 0 = -(8 * Real.pi ^ 4) := by unfold D3; norm_num; ring
  have hf0 : rhoHatAlg 0 = Real.sqrt (2 * Real.pi) := by
    rw [hf_eq_pos 0 (le_refl 0), hD0, div_one]; unfold N; simp
  rw [hL0, hD0, hD1_0, hD3_0, hf0, hf_d0.deriv] at huniq3
  have hpos_val : 0 < 8 * Real.pi ^ 4 * Real.sqrt (2 * Real.pi) := by positivity
  linarith

private lemma v1_rot_envelope_integrals (χ βlr α : ℝ) (x : ℝ × ℝ)
    (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hβlr : 0 < βlr) :
    (∫ y : ℝ × ℝ,
      (anisoEnvelopeV1 χ βlr
        (rot2D α (x.1 - y.1) (x.2 - y.2)).1
        (rot2D α (x.1 - y.1) (x.2 - y.2)).2) ^ 2) =
      Real.pi * βlr ^ 2 / (1 - χ) ∧
    (∫ y : ℝ × ℝ,
      anisoEnvelopeV1 χ βlr
        (rot2D α (x.1 - y.1) (x.2 - y.2)).1
        (rot2D α (x.1 - y.1) (x.2 - y.2)).2) =
      2 * Real.pi * βlr ^ 2 / (1 - χ) := by
  have h1χ : 0 < 1 - χ := sub_pos.mpr hχ1
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  set qA := (1 - χ) ^ 2 * Real.cos α ^ 2 + Real.sin α ^ 2
  set qB := (1 - (1 - χ) ^ 2) * Real.sin α * Real.cos α
  set qC := (1 - χ) ^ 2 * Real.sin α ^ 2 + Real.cos α ^ 2
  have h1χ_le1 : (1 - χ) ^ 2 ≤ 1 := by nlinarith
  have hqA : 0 < qA := by
    have h1 : (1 - χ) ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) ≤ qA := by
      unfold qA; nlinarith [sq_nonneg (Real.sin α)]
    rw [hsc, mul_one] at h1
    linarith [sq_pos_of_pos h1χ]
  have hqC : 0 < qC := by
    have h1 : (1 - χ) ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) ≤ qC := by
      unfold qC; nlinarith [sq_nonneg (Real.cos α)]
    rw [hsc, mul_one] at h1
    linarith [sq_pos_of_pos h1χ]
  have hdet_q : qA * qC - qB ^ 2 = (1 - χ) ^ 2 := by
    unfold qA qB qC
    calc ((1 - χ) ^ 2 * Real.cos α ^ 2 + Real.sin α ^ 2) *
          ((1 - χ) ^ 2 * Real.sin α ^ 2 + Real.cos α ^ 2) -
          ((1 - (1 - χ) ^ 2) * Real.sin α * Real.cos α) ^ 2
        = (1 - χ) ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) ^ 2 := by ring
      _ = (1 - χ) ^ 2 := by rw [hsc]; ring
  have hquad_id : ∀ u1 u2 : ℝ,
      (1 - χ) ^ 2 * (rot2D α u1 u2).1 ^ 2 + (rot2D α u1 u2).2 ^ 2 =
        qA * u1 ^ 2 + 2 * qB * u1 * u2 + qC * u2 ^ 2 := fun u1 u2 => by
    unfold rot2D qA qB qC; ring
  constructor
  · have hshift := integral_sub_left_eq_self
      (fun p : ℝ × ℝ => (anisoEnvelopeV1 χ βlr (rot2D α p.1 p.2).1 (rot2D α p.1 p.2).2) ^ 2)
      (volume : Measure (ℝ × ℝ)) x
    have hsub_eq : (fun y : ℝ × ℝ =>
        (anisoEnvelopeV1 χ βlr (rot2D α (x.1 - y.1) (x.2 - y.2)).1 (rot2D α (x.1 - y.1) (x.2 - y.2)).2) ^ 2) =
        fun y : ℝ × ℝ => (anisoEnvelopeV1 χ βlr (rot2D α (x - y).1 (x - y).2).1 (rot2D α (x - y).1 (x - y).2).2) ^ 2 := rfl
    rw [hsub_eq, hshift]
    have h_eq : (fun p : ℝ × ℝ =>
        (anisoEnvelopeV1 χ βlr (rot2D α p.1 p.2).1 (rot2D α p.1 p.2).2) ^ 2) =
        fun p : ℝ × ℝ => Real.exp (-((qA / βlr ^ 2) * p.1 ^ 2 +
          2 * (qB / βlr ^ 2) * p.1 * p.2 + (qC / βlr ^ 2) * p.2 ^ 2)) := by
      funext p
      unfold anisoEnvelopeV1
      rw [← Real.exp_nat_mul, hquad_id]
      congr 1; push_cast; field_simp [ne_of_gt hβlr]
    rw [h_eq]
    have hdet : (qA / βlr ^ 2) * (qC / βlr ^ 2) - (qB / βlr ^ 2) ^ 2 =
        ((1 - χ) / βlr ^ 2) ^ 2 := by
      have : (qA / βlr ^ 2) * (qC / βlr ^ 2) - (qB / βlr ^ 2) ^ 2 =
          (qA * qC - qB ^ 2) / βlr ^ 4 := by ring
      rw [this, hdet_q]; ring
    rw [integral_quadForm2D (div_pos hqA (sq_pos_of_pos hβlr))
      (div_pos hqC (sq_pos_of_pos hβlr)) (by rw [hdet]; positivity),
      hdet, Real.sqrt_sq (by positivity : 0 ≤ (1 - χ) / βlr ^ 2)]
    rw [div_div_eq_mul_div]
  · have hshift := integral_sub_left_eq_self
      (fun p : ℝ × ℝ => anisoEnvelopeV1 χ βlr (rot2D α p.1 p.2).1 (rot2D α p.1 p.2).2)
      (volume : Measure (ℝ × ℝ)) x
    have hsub_eq : (fun y : ℝ × ℝ =>
        anisoEnvelopeV1 χ βlr (rot2D α (x.1 - y.1) (x.2 - y.2)).1 (rot2D α (x.1 - y.1) (x.2 - y.2)).2) =
        fun y : ℝ × ℝ => anisoEnvelopeV1 χ βlr (rot2D α (x - y).1 (x - y).2).1 (rot2D α (x - y).1 (x - y).2).2 := rfl
    rw [hsub_eq, hshift]
    have h_eq : (fun p : ℝ × ℝ =>
        anisoEnvelopeV1 χ βlr (rot2D α p.1 p.2).1 (rot2D α p.1 p.2).2) =
        fun p : ℝ × ℝ => Real.exp (-((qA / (2 * βlr ^ 2)) * p.1 ^ 2 +
          2 * (qB / (2 * βlr ^ 2)) * p.1 * p.2 + (qC / (2 * βlr ^ 2)) * p.2 ^ 2)) := by
      funext p
      unfold anisoEnvelopeV1
      rw [hquad_id]
      congr 1; field_simp [ne_of_gt hβlr]
    rw [h_eq]
    have hdet : (qA / (2 * βlr ^ 2)) * (qC / (2 * βlr ^ 2)) - (qB / (2 * βlr ^ 2)) ^ 2 =
        ((1 - χ) / (2 * βlr ^ 2)) ^ 2 := by
      have : (qA / (2 * βlr ^ 2)) * (qC / (2 * βlr ^ 2)) - (qB / (2 * βlr ^ 2)) ^ 2 =
          (qA * qC - qB ^ 2) / (4 * βlr ^ 4) := by ring
      rw [this, hdet_q]; ring
    rw [integral_quadForm2D (div_pos hqA (by positivity))
      (div_pos hqC (by positivity)) (by rw [hdet]; positivity),
      hdet, Real.sqrt_sq (by positivity : 0 ≤ (1 - χ) / (2 * βlr ^ 2))]
    rw [div_div_eq_mul_div]; ring

private lemma v1_long_range_kernel_audit (εlr χ βlr βθ : ℝ) (θ : ℝ × ℝ → ℝ)
    (hεlr : 0 < εlr) (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hβlr : 0 < βlr) (hβθ : 0 < βθ)
    (hθ_m : Measurable θ) (hθ_bd : ∀ p, 0 ≤ θ p ∧ θ p < Real.pi) :
    (∀ x : ℝ × ℝ,
      (εlr ^ 2 * βlr ^ 2 / (2 * (1 - χ) * βθ ^ 2)) * Real.exp (-(Real.pi ^ 2 / βθ ^ 2)) ≤
        ∫ y : ℝ × ℝ, (v1LongRangeKernel εlr χ βlr βθ θ x y) ^ 2 ∧
      (εlr * Real.sqrt (2 * Real.pi) * βlr ^ 2 / ((1 - χ) * βθ)) *
        Real.exp (-(Real.pi ^ 2 / (2 * βθ ^ 2))) ≤
        ∫ y : ℝ × ℝ, |v1LongRangeKernel εlr χ βlr βθ θ x y|) ∧
    ¬ Integrable (fun x : ℝ × ℝ => ∫ y : ℝ × ℝ, (v1LongRangeKernel εlr χ βlr βθ θ x y) ^ 2) volume ∧
    ¬ Integrable (fun x : ℝ × ℝ => (∫ y : ℝ × ℝ, |v1LongRangeKernel εlr χ βlr βθ θ x y|) ^ 2) volume ∧
    (∀ x y : ℝ × ℝ,
      0 ≤ v1LongRangeKernel εlr χ βlr βθ θ x y ∧
      v1LongRangeKernel εlr χ βlr βθ θ x y ≤
        (εlr / (Real.sqrt (2 * Real.pi) * βθ)) *
          Real.exp (-((1 - χ) ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / (2 * βlr ^ 2)))) := by
  have h1χ : 0 < 1 - χ := sub_pos.mpr hχ1
  have hG_lb : ∀ x y : ℝ × ℝ,
      (1 / (Real.sqrt (2 * Real.pi) * βθ)) * Real.exp (-(Real.pi ^ 2 / (2 * βθ ^ 2))) ≤
        gaussDensity1D βθ (θ x - θ y) := fun x y => by
    unfold gaussDensity1D
    have hsq : (θ x - θ y) ^ 2 ≤ Real.pi ^ 2 := by
      have h1 := (hθ_bd x).1; have h2 := (hθ_bd x).2
      have h3 := (hθ_bd y).1; have h4 := (hθ_bd y).2
      nlinarith
    have hdiv : -Real.pi ^ 2 / (2 * βθ ^ 2) ≤ -((θ x - θ y) ^ 2) / (2 * βθ ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hexp := Real.exp_le_exp.mpr hdiv
    have hrew : -(Real.pi ^ 2 / (2 * βθ ^ 2)) = -Real.pi ^ 2 / (2 * βθ ^ 2) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hA_le_iso : ∀ x y : ℝ × ℝ,
      anisoEnvelopeV1 χ βlr
        (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1
        (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2 ≤
        Real.exp (-((1 - χ) ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / (2 * βlr ^ 2))) := fun x y => by
    have hrot_norm : (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1 ^ 2 +
        (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2 ^ 2 =
        (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
      unfold rot2D
      have hsc := Real.sin_sq_add_cos_sq (-2 * θ x)
      calc (Real.cos (-2 * θ x) * (x.1 - y.1) - Real.sin (-2 * θ x) * (x.2 - y.2)) ^ 2 +
            (Real.sin (-2 * θ x) * (x.1 - y.1) + Real.cos (-2 * θ x) * (x.2 - y.2)) ^ 2
          = (Real.sin (-2 * θ x) ^ 2 + Real.cos (-2 * θ x) ^ 2) *
              ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by ring
        _ = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by rw [hsc, one_mul]
    have h1χ_le1 : (1 - χ) ^ 2 ≤ 1 := by nlinarith
    have hq_ge : (1 - χ) ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) ≤
        (1 - χ) ^ 2 * (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1 ^ 2 +
          (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2 ^ 2 := by
      rw [← hrot_norm]
      nlinarith [sq_nonneg (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2]
    unfold anisoEnvelopeV1
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hq_ge (by positivity)))
  have hdom_pt : ∀ x y : ℝ × ℝ,
      0 ≤ v1LongRangeKernel εlr χ βlr βθ θ x y ∧
      v1LongRangeKernel εlr χ βlr βθ θ x y ≤
        (εlr / (Real.sqrt (2 * Real.pi) * βθ)) *
          Real.exp (-((1 - χ) ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / (2 * βlr ^ 2))) := fun x y => by
    constructor
    · unfold v1LongRangeKernel anisoEnvelopeV1 gaussDensity1D; positivity
    · unfold v1LongRangeKernel
      have hexpG : gaussDensity1D βθ (θ x - θ y) ≤ 1 / (Real.sqrt (2 * Real.pi) * βθ) := by
        unfold gaussDensity1D
        have h1 : Real.exp (-((θ x - θ y) ^ 2) / (2 * βθ ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (Real.sqrt (2 * Real.pi) * βθ))
        linarith
      have h1 := mul_le_mul_of_nonneg_left (hA_le_iso x y) (le_of_lt hεlr)
      have h2 := mul_le_mul h1 hexpG (by unfold gaussDensity1D; positivity) (by positivity)
      linarith [show εlr * Real.exp (-((1 - χ) ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / (2 * βlr ^ 2))) *
          (1 / (Real.sqrt (2 * Real.pi) * βθ)) =
        εlr / (Real.sqrt (2 * Real.pi) * βθ) *
          Real.exp (-((1 - χ) ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / (2 * βlr ^ 2))) by ring]
  have hdom_int : ∀ x : ℝ × ℝ,
      Integrable (fun y : ℝ × ℝ =>
        Real.exp (-((1 - χ) ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / (2 * βlr ^ 2))))
        (volume : Measure (ℝ × ℝ)) := fun x => by
    have hb : 0 < (1 - χ) ^ 2 / (2 * βlr ^ 2) := by positivity
    have h1 : Integrable (fun y : ℝ × ℝ =>
        Real.exp (-((1 - χ) ^ 2 / (2 * βlr ^ 2)) * (x.1 - y.1) ^ 2) *
          Real.exp (-((1 - χ) ^ 2 / (2 * βlr ^ 2)) * (x.2 - y.2) ^ 2))
        (volume.prod volume) :=
      ((integrable_exp_neg_mul_sq hb).comp_sub_left x.1).mul_prod
        ((integrable_exp_neg_mul_sq hb).comp_sub_left x.2)
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  have hw_meas : ∀ x : ℝ × ℝ, Measurable (fun y : ℝ × ℝ => v1LongRangeKernel εlr χ βlr βθ θ x y) := fun x => by
    unfold v1LongRangeKernel anisoEnvelopeV1 gaussDensity1D rot2D
    have hA_cont : Continuous (fun y : ℝ × ℝ =>
        εlr * Real.exp (-(((1 - χ) ^ 2 *
          (Real.cos (-2 * θ x) * (x.1 - y.1) - Real.sin (-2 * θ x) * (x.2 - y.2)) ^ 2 +
          (Real.sin (-2 * θ x) * (x.1 - y.1) + Real.cos (-2 * θ x) * (x.2 - y.2)) ^ 2) /
          (2 * βlr ^ 2)))) := by
      have hu1 : Continuous (fun y : ℝ × ℝ => x.1 - y.1) := continuous_const.sub continuous_fst
      have hu2 : Continuous (fun y : ℝ × ℝ => x.2 - y.2) := continuous_const.sub continuous_snd
      have hr1 : Continuous (fun y : ℝ × ℝ =>
          Real.cos (-2 * θ x) * (x.1 - y.1) - Real.sin (-2 * θ x) * (x.2 - y.2)) :=
        (continuous_const.mul hu1).sub (continuous_const.mul hu2)
      have hr2 : Continuous (fun y : ℝ × ℝ =>
          Real.sin (-2 * θ x) * (x.1 - y.1) + Real.cos (-2 * θ x) * (x.2 - y.2)) :=
        (continuous_const.mul hu1).add (continuous_const.mul hu2)
      exact continuous_const.mul (Real.continuous_exp.comp
        ((((continuous_const.mul (hr1.pow 2)).add (hr2.pow 2)).div_const _).neg))
    have hG_meas : Measurable (fun y : ℝ × ℝ =>
        (1 / (Real.sqrt (2 * Real.pi) * βθ)) *
          Real.exp (-((θ x - θ y) ^ 2) / (2 * βθ ^ 2))) :=
      measurable_const.mul (Real.continuous_exp.measurable.comp
        ((((measurable_const.sub hθ_m).pow_const 2).neg).div_const _))
    exact hA_cont.measurable.mul hG_meas
  have hlb_both : ∀ x : ℝ × ℝ,
      (εlr ^ 2 * βlr ^ 2 / (2 * (1 - χ) * βθ ^ 2)) * Real.exp (-(Real.pi ^ 2 / βθ ^ 2)) ≤
        ∫ y : ℝ × ℝ, (v1LongRangeKernel εlr χ βlr βθ θ x y) ^ 2 ∧
      (εlr * Real.sqrt (2 * Real.pi) * βlr ^ 2 / ((1 - χ) * βθ)) *
        Real.exp (-(Real.pi ^ 2 / (2 * βθ ^ 2))) ≤
        ∫ y : ℝ × ℝ, |v1LongRangeKernel εlr χ βlr βθ θ x y| := fun x => by
    have hw_int1 : Integrable (fun y : ℝ × ℝ => v1LongRangeKernel εlr χ βlr βθ θ x y)
        (volume : Measure (ℝ × ℝ)) := by
      refine ((hdom_int x).const_mul (εlr / (Real.sqrt (2 * Real.pi) * βθ))).mono'
        (hw_meas x).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (hdom_pt x y).1]
      exact (hdom_pt x y).2
    have hw_int2 : Integrable (fun y : ℝ × ℝ => (v1LongRangeKernel εlr χ βlr βθ θ x y) ^ 2)
        (volume : Measure (ℝ × ℝ)) := by
      have hdom2 : Integrable (fun y : ℝ × ℝ =>
          (εlr / (Real.sqrt (2 * Real.pi) * βθ)) ^ 2 *
            Real.exp (-((1 - χ) ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / (2 * βlr ^ 2))))
          (volume : Measure (ℝ × ℝ)) :=
        (hdom_int x).const_mul _
      refine hdom2.mono' ((hw_meas x).pow_const 2).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsq := pow_le_pow_left₀ (hdom_pt x y).1 (hdom_pt x y).2 2
      rw [mul_pow, ← Real.exp_nat_mul] at hsq
      have hexp_le : Real.exp (↑(2 : ℕ) * -((1 - χ) ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / (2 * βlr ^ 2))) ≤
          Real.exp (-((1 - χ) ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / (2 * βlr ^ 2))) :=
        Real.exp_le_exp.mpr (by
          have hnn : 0 ≤ (1 - χ) ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / (2 * βlr ^ 2) := by positivity
          push_cast; linarith)
      exact le_trans hsq (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _))
    have hA_cont : Continuous (fun y : ℝ × ℝ =>
        anisoEnvelopeV1 χ βlr
          (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1
          (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2) := by
      unfold anisoEnvelopeV1 rot2D
      have hu1 : Continuous (fun y : ℝ × ℝ => x.1 - y.1) := continuous_const.sub continuous_fst
      have hu2 : Continuous (fun y : ℝ × ℝ => x.2 - y.2) := continuous_const.sub continuous_snd
      have hr1 : Continuous (fun y : ℝ × ℝ =>
          Real.cos (-2 * θ x) * (x.1 - y.1) - Real.sin (-2 * θ x) * (x.2 - y.2)) :=
        (continuous_const.mul hu1).sub (continuous_const.mul hu2)
      have hr2 : Continuous (fun y : ℝ × ℝ =>
          Real.sin (-2 * θ x) * (x.1 - y.1) + Real.cos (-2 * θ x) * (x.2 - y.2)) :=
        (continuous_const.mul hu1).add (continuous_const.mul hu2)
      exact Real.continuous_exp.comp
        ((((continuous_const.mul (hr1.pow 2)).add (hr2.pow 2)).div_const _).neg)
    have hA_int1 : Integrable (fun y : ℝ × ℝ =>
        anisoEnvelopeV1 χ βlr
          (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1
          (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2) (volume : Measure (ℝ × ℝ)) := by
      refine (hdom_int x).mono' hA_cont.aestronglyMeasurable ?_
      filter_upwards with y
      have hposA : 0 ≤ anisoEnvelopeV1 χ βlr
          (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1
          (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2 := by unfold anisoEnvelopeV1; positivity
      rw [Real.norm_of_nonneg hposA]
      exact hA_le_iso x y
    have hA_int2 : Integrable (fun y : ℝ × ℝ =>
        (anisoEnvelopeV1 χ βlr
          (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1
          (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2) ^ 2) (volume : Measure (ℝ × ℝ)) := by
      refine hA_int1.mono' (hA_cont.pow 2).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle1 : anisoEnvelopeV1 χ βlr (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1
          (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2 ≤ 1 := by
        unfold anisoEnvelopeV1
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by positivity) (by positivity)))
      have hnnA : 0 ≤ anisoEnvelopeV1 χ βlr (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1
          (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2 := by unfold anisoEnvelopeV1; positivity
      nlinarith
    set cθ := (1 / (Real.sqrt (2 * Real.pi) * βθ)) * Real.exp (-(Real.pi ^ 2 / (2 * βθ ^ 2)))
    constructor
    · have hle : ∫ y : ℝ × ℝ, (εlr * cθ) ^ 2 *
          (anisoEnvelopeV1 χ βlr
            (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1
            (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2) ^ 2 ≤
          ∫ y : ℝ × ℝ, (v1LongRangeKernel εlr χ βlr βθ θ x y) ^ 2 := by
        refine integral_mono (hA_int2.const_mul _) hw_int2 fun y => ?_
        unfold v1LongRangeKernel
        have hnnA : 0 ≤ anisoEnvelopeV1 χ βlr (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1
            (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2 := by unfold anisoEnvelopeV1; positivity
        have h1 := mul_le_mul_of_nonneg_left (hG_lb x y) (mul_nonneg (le_of_lt hεlr) hnnA)
        have hsq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (le_of_lt hεlr) hnnA) (by unfold cθ; positivity)) h1 2
        linarith [show (εlr * anisoEnvelopeV1 χ βlr (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1
            (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2 * cθ) ^ 2 =
          (εlr * cθ) ^ 2 * (anisoEnvelopeV1 χ βlr (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1
            (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2) ^ 2 by ring]
      rw [integral_const_mul, (v1_rot_envelope_integrals χ βlr (-2 * θ x) x hχ0 hχ1 hβlr).1] at hle
      have heq_const : (εlr * cθ) ^ 2 * (Real.pi * βlr ^ 2 / (1 - χ)) =
          εlr ^ 2 * βlr ^ 2 / (2 * (1 - χ) * βθ ^ 2) * Real.exp (-(Real.pi ^ 2 / βθ ^ 2)) := by
        unfold cθ
        rw [mul_pow, mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi),
          ← Real.exp_nat_mul]
        have hexp : Real.exp (↑(2 : ℕ) * -(Real.pi ^ 2 / (2 * βθ ^ 2))) =
            Real.exp (-(Real.pi ^ 2 / βθ ^ 2)) := by congr 1; push_cast; ring
        rw [hexp]
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi, ne_of_gt h1χ, ne_of_gt hβθ]
      linarith
    · have hle : ∫ y : ℝ × ℝ, (εlr * cθ) *
          anisoEnvelopeV1 χ βlr
            (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1
            (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2 ≤
          ∫ y : ℝ × ℝ, |v1LongRangeKernel εlr χ βlr βθ θ x y| := by
        refine integral_mono (hA_int1.const_mul _) hw_int1.abs fun y => ?_
        rw [abs_of_nonneg (hdom_pt x y).1]
        unfold v1LongRangeKernel
        have hnnA : 0 ≤ anisoEnvelopeV1 χ βlr (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).1
            (rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)).2 := by unfold anisoEnvelopeV1; positivity
        have h1 := mul_le_mul_of_nonneg_left (hG_lb x y) (mul_nonneg (le_of_lt hεlr) hnnA)
        linarith
      rw [integral_const_mul, (v1_rot_envelope_integrals χ βlr (-2 * θ x) x hχ0 hχ1 hβlr).2] at hle
      have heq_const : (εlr * cθ) * (2 * Real.pi * βlr ^ 2 / (1 - χ)) =
          εlr * Real.sqrt (2 * Real.pi) * βlr ^ 2 / ((1 - χ) * βθ) *
            Real.exp (-(Real.pi ^ 2 / (2 * βθ ^ 2))) := by
        unfold cθ
        have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
          Real.mul_self_sqrt (by positivity)
        have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        field_simp [hsq_ne, ne_of_gt h1χ, ne_of_gt hβθ]
        nlinarith [hsq]
      linarith
  refine ⟨hlb_both, ?_, ?_, hdom_pt⟩
  · exact not_integrable_prod_of_ge_pos
      (by positivity : 0 < εlr ^ 2 * βlr ^ 2 / (2 * (1 - χ) * βθ ^ 2) * Real.exp (-(Real.pi ^ 2 / βθ ^ 2)))
      (fun x => (hlb_both x).1)
  · exact not_integrable_prod_of_ge_pos
      (by positivity : 0 < (εlr * Real.sqrt (2 * Real.pi) * βlr ^ 2 / ((1 - χ) * βθ) *
        Real.exp (-(Real.pi ^ 2 / (2 * βθ ^ 2)))) ^ 2)
      (fun x => pow_le_pow_left₀ (by positivity) (hlb_both x).2 2)

private lemma eq219_asymmetric_audit :
    let Lam := Real.sqrt (2 * Real.pi) + 1
    (∀ y : ℝ,
      Lam * rhoPrintedEq219 4 y -
        ∫ x : ℝ, shiftedGaussKernel 4 (y - x) * rhoPrintedEq219 4 x = Real.exp (-(y ^ 2) / 2)) ∧
    Lam * rhoPrintedEq219 4 (-4) ≤ Lam * Real.exp (-8) ∧
    Real.sqrt Real.pi / Lam ≤
      ∫ x : ℝ, shiftedGaussKernel 4 (x - (-4)) * rhoPrintedEq219 4 x ∧
    Lam * Real.exp (-8) < Real.sqrt Real.pi / Lam ∧
    (∀ y : ℝ, 0 < rhoCorrectedEq219 4 y) ∧
    Integrable (rhoCorrectedEq219 4) volume ∧
    (∫ x : ℝ, rhoCorrectedEq219 4 x) = Real.sqrt (2 * Real.pi) ∧
    (∀ y : ℝ,
      Lam * rhoCorrectedEq219 4 y -
        ∫ x : ℝ, shiftedGaussKernel 4 (x - y) * rhoCorrectedEq219 4 x = Real.exp (-(y ^ 2) / 2)) := by
  dsimp only
  set Lam := Real.sqrt (2 * Real.pi) + 1
  have hLam : 0 < Lam := by positivity
  have hPr := neumannGauss_adjoint_identity 4
  have hCo := neumannGauss_adjoint_identity (-4)
  have hshift_flip : ∀ y x : ℝ, shiftedGaussKernel (-4) (y - x) = shiftedGaussKernel 4 (x - y) := fun y x => by
    unfold shiftedGaussKernel; congr 1; ring
  have hupper : Lam * rhoPrintedEq219 4 (-4) ≤ Lam * Real.exp (-8) := by
    unfold rhoPrintedEq219
    set r := Real.sqrt (2 * Real.pi) / Lam
    have hr_nn : 0 ≤ r := by positivity
    have hr_lt1 : r < 1 := (div_lt_one hLam).mpr (by linarith)
    have hterm_le : ∀ n : ℕ, neumannGaussTerm Lam 4 n (-4) ≤ (1 / Lam) * Real.exp (-8) * r ^ n := fun n => by
      unfold neumannGaussTerm
      have hrpow : (2 * Real.pi) ^ ((n : ℝ) / 2) = (Real.sqrt (2 * Real.pi)) ^ n := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) n,
          ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi)]
        congr 1; ring
      have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hinv_le : (2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt ((n : ℝ) + 1) ≤ (Real.sqrt (2 * Real.pi)) ^ n := by
        rw [hrpow]; exact div_le_self (by positivity) hsq1
      have hexp_le : Real.exp (-(((-4 : ℝ) - (n : ℝ) * 4) ^ 2) / (2 * ((n : ℝ) + 1))) ≤ Real.exp (-8) := by
        apply Real.exp_le_exp.mpr
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hcalc : -(((-4 : ℝ) - (n : ℝ) * 4) ^ 2) / (2 * ((n : ℝ) + 1)) = -8 * ((n : ℝ) + 1) := by
          field_simp [ne_of_gt hn1]; ring
        rw [hcalc]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [pow_succ', div_pow]
      have h1 := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ 1 / (Lam * Lam ^ n))
      have h2 := mul_le_mul h1 hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
      have h3 : 1 / (Lam * Lam ^ n) * (Real.sqrt (2 * Real.pi)) ^ n * Real.exp (-8) =
          1 / Lam * Real.exp (-8) * ((Real.sqrt (2 * Real.pi)) ^ n / Lam ^ n) := by ring
      linarith
    have hsum_rhs : Summable (fun n : ℕ => (1 / Lam) * Real.exp (-8) * r ^ n) :=
      (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
    have hsum_lhs : Summable (fun n : ℕ => neumannGaussTerm Lam 4 n (-4)) :=
      Summable.of_nonneg_of_le (fun n => neumannGaussTerm_nonneg hLam 4 n (-4)) hterm_le hsum_rhs
    have hle := hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1] at hle
    have h1r : 1 - r = 1 / Lam := by unfold r Lam; field_simp [ne_of_gt hLam]; ring
    rw [h1r] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hLam)
    have hsimp : Lam * (1 / Lam * Real.exp (-8) * (1 / Lam)⁻¹) = Lam * Real.exp (-8) := by
      field_simp [ne_of_gt hLam]
    linarith
  have hlower : Real.sqrt Real.pi / Lam ≤
      ∫ x : ℝ, shiftedGaussKernel 4 (x - (-4)) * rhoPrintedEq219 4 x := by
    have hterm0_eq : (fun x : ℝ => shiftedGaussKernel 4 (x - (-4)) * neumannGaussTerm Lam 4 0 x) =
        fun x : ℝ => (1 / Lam) * Real.exp (-(1 : ℝ) * x ^ 2) := by
      funext x
      unfold shiftedGaussKernel neumannGaussTerm
      simp only [zero_add, pow_one, Nat.cast_zero, zero_div, Real.rpow_zero, Real.sqrt_one,
        div_one, zero_mul, sub_zero, mul_one]
      rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hint_lhs : Integrable (fun x : ℝ => shiftedGaussKernel 4 (x - (-4)) * neumannGaussTerm Lam 4 0 x) volume := by
      rw [hterm0_eq]
      exact (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
    have hint_rhs : Integrable (fun x : ℝ => shiftedGaussKernel 4 (x - (-4)) * rhoPrintedEq219 4 x) volume := by
      refine hPr.2.1.mono' ?_ ?_
      · exact (Real.continuous_exp.comp
          ((((continuous_id.sub continuous_const).sub continuous_const).pow 2).neg.div_const 2)).aestronglyMeasurable.mul
          hPr.2.1.aestronglyMeasurable
      · filter_upwards with x
        have hrho_nn : 0 ≤ rhoPrintedEq219 4 x := le_of_lt (hPr.1 x)
        have hexp_pos : 0 < shiftedGaussKernel 4 (x - (-4)) := by unfold shiftedGaussKernel; positivity
        rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hexp_pos) hrho_nn)]
        have hexp : shiftedGaussKernel 4 (x - (-4)) ≤ 1 := by
          unfold shiftedGaussKernel
          exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (x - -4 - 4)])
        have := mul_le_mul_of_nonneg_right hexp hrho_nn
        change shiftedGaussKernel 4 (x - (-4)) * rhoPrintedEq219 4 x ≤ rhoPrintedEq219 4 x
        linarith
    have hterm0 : ∀ x : ℝ, neumannGaussTerm Lam 4 0 x ≤ rhoPrintedEq219 4 x := fun x => by
      unfold rhoPrintedEq219
      set r := Real.sqrt (2 * Real.pi) / Lam
      have hsum_x : Summable (fun n : ℕ => neumannGaussTerm Lam 4 n x) := by
        refine Summable.of_nonneg_of_le (fun n => neumannGaussTerm_nonneg hLam 4 n x) (fun n => ?_)
          ((summable_geometric_of_lt_one (by positivity : 0 ≤ r) ((div_lt_one hLam).mpr (by linarith))).mul_left (1 / Lam))
        unfold neumannGaussTerm
        have hrpow : (2 * Real.pi) ^ ((n : ℝ) / 2) = (Real.sqrt (2 * Real.pi)) ^ n := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) n,
            ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi)]; congr 1; ring
        have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hinv_le : (2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt ((n : ℝ) + 1) ≤ (Real.sqrt (2 * Real.pi)) ^ n := by
          rw [hrpow]; exact div_le_self (by positivity) hsq1
        have hexp : Real.exp (-((x - (n : ℝ) * 4) ^ 2) / (2 * ((n : ℝ) + 1))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        rw [pow_succ', div_pow]
        have h1 := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ 1 / (Lam * Lam ^ n))
        have h2 := mul_le_mul h1 hexp (le_of_lt (Real.exp_pos _)) (by positivity)
        linarith [show 1 / (Lam * Lam ^ n) * (Real.sqrt (2 * Real.pi)) ^ n * 1 =
          1 / Lam * ((Real.sqrt (2 * Real.pi)) ^ n / Lam ^ n) by ring]
      exact hsum_x.le_tsum 0 (fun n _ => neumannGaussTerm_nonneg hLam 4 n x)
    have hmono : ∫ x : ℝ, shiftedGaussKernel 4 (x - (-4)) * neumannGaussTerm Lam 4 0 x ≤
        ∫ x : ℝ, shiftedGaussKernel 4 (x - (-4)) * rhoPrintedEq219 4 x :=
      integral_mono hint_lhs hint_rhs fun x =>
        mul_le_mul_of_nonneg_left (hterm0 x) (by unfold shiftedGaussKernel; positivity)
    have hval0 : (∫ x : ℝ, shiftedGaussKernel 4 (x - (-4)) * neumannGaussTerm Lam 4 0 x) =
        Real.sqrt Real.pi / Lam := by
      rw [hterm0_eq, integral_const_mul, integral_gaussian, div_one]; ring
    linarith
  have hgap : Lam * Real.exp (-8) < Real.sqrt Real.pi / Lam := by
    have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
    have hpi_gt1 : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have hLam_lt4 : Lam < 4 := by
      have hsq : Real.sqrt (2 * Real.pi) < 3 := by
        calc Real.sqrt (2 * Real.pi) < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
          _ = 3 := Real.sqrt_sq (by norm_num)
      unfold Lam; linarith
    have hsq_pi_gt1 : 1 < Real.sqrt Real.pi := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt Real.pi := Real.sqrt_lt_sqrt zero_le_one hpi_gt1
    have hexp8_gt : (41 : ℝ) ≤ Real.exp 8 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hexp_inv : Real.exp (-8) = (Real.exp 8)⁻¹ := Real.exp_neg 8
    rw [hexp_inv, lt_div_iff₀ hLam]
    have hmul : Lam * (Real.exp 8)⁻¹ * Lam = Lam ^ 2 / Real.exp 8 := by ring
    rw [hmul, div_lt_iff₀ (Real.exp_pos 8)]
    nlinarith
  refine ⟨hPr.2.2.2, hupper, hlower, hgap, hCo.1, hCo.2.1, hCo.2.2.1, ?_⟩
  intro y
  have h := hCo.2.2.2 y
  simp_rw [hshift_flip y] at h
  exact h

theorem solution_visual_cortex_kernels_and_homogeneous_weight_audit :
    StatementVisualCortexKernelsAndHomogeneousWeightAudit := by
  refine ⟨?_, ?_, ?_, eq219_asymmetric_audit, ?_⟩
  · -- Part 1: Local Gaussian, failure of (C2), Mexican hat zero-crossing & sign zones
    refine ⟨?_, ?_, ?_⟩
    · intro K β x _hK hβ
      unfold localGaussKernel
      rw [integral_const_mul]
      have hrew : (fun y : ℝ => Real.exp (-((x - y) ^ 2) / (2 * β ^ 2))) =
          fun y : ℝ => Real.exp (-(1 / (2 * β ^ 2)) * (y - x) ^ 2) := by
        funext y; congr 1; ring
      rw [hrew, integral_exp_neg_mul_sq_shift]
      have hsq : Real.sqrt (Real.pi / (1 / (2 * β ^ 2))) = Real.sqrt (2 * Real.pi) * β := by
        calc Real.sqrt (Real.pi / (1 / (2 * β ^ 2)))
            = Real.sqrt (2 * Real.pi * β ^ 2) := by
              congr 1; rw [div_div_eq_mul_div, div_one]; ring
          _ = Real.sqrt (2 * Real.pi) * Real.sqrt (β ^ 2) := Real.sqrt_mul (by positivity) _
          _ = Real.sqrt (2 * Real.pi) * β := by rw [Real.sqrt_sq (le_of_lt hβ)]
      rw [hsq]; ring
    · intro K β hK hβ
      have hconst : (fun x : ℝ => (l1Norm (localGaussKernel K β x)) ^ 2) =
          fun _ : ℝ => (K * Real.sqrt (2 * Real.pi) * β) ^ 2 := by
        funext x
        congr 1
        unfold l1Norm localGaussKernel
        have hnn : (fun y : ℝ => |K * Real.exp (-((x - y) ^ 2) / (2 * β ^ 2))|) =
            fun y : ℝ => K * Real.exp (-(1 / (2 * β ^ 2)) * (y - x) ^ 2) := by
          funext y
          rw [abs_of_pos (by positivity)]; congr 2; ring
        rw [hnn, integral_const_mul, integral_exp_neg_mul_sq_shift]
        have hsq : Real.sqrt (Real.pi / (1 / (2 * β ^ 2))) = Real.sqrt (2 * Real.pi) * β := by
          calc Real.sqrt (Real.pi / (1 / (2 * β ^ 2)))
              = Real.sqrt (2 * Real.pi * β ^ 2) := by
                congr 1; rw [div_div_eq_mul_div, div_one]; ring
            _ = Real.sqrt (2 * Real.pi) * Real.sqrt (β ^ 2) := Real.sqrt_mul (by positivity) _
            _ = Real.sqrt (2 * Real.pi) * β := by rw [Real.sqrt_sq (le_of_lt hβ)]
        rw [hsq]; ring
      rw [hconst]
      exact not_integrable_const_pos (by positivity)
    · intro K1 K2 β1 β2 hK2 hK12 hβ1 hβ12
      dsimp only
      set uStar := Real.sqrt (2 * β1 ^ 2 * β2 ^ 2 * Real.log (K1 / K2) / (β2 ^ 2 - β1 ^ 2))
      have hK1 : 0 < K1 := lt_trans hK2 hK12
      have hβ2 : 0 < β2 := lt_trans hβ1 hβ12
      have hlog_pos : 0 < Real.log (K1 / K2) := Real.log_pos ((one_lt_div hK2).mpr hK12)
      have hdiff_pos : 0 < β2 ^ 2 - β1 ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hβ12 (le_of_lt hβ1) (by norm_num))
      have hrad_pos : 0 < 2 * β1 ^ 2 * β2 ^ 2 * Real.log (K1 / K2) / (β2 ^ 2 - β1 ^ 2) := by positivity
      have huStar_pos : 0 < uStar := Real.sqrt_pos.mpr hrad_pos
      have huStar_sq : uStar ^ 2 = 2 * β1 ^ 2 * β2 ^ 2 * Real.log (K1 / K2) / (β2 ^ 2 - β1 ^ 2) :=
        Real.sq_sqrt (le_of_lt hrad_pos)
      have hcoeff_pos : 0 < 1 / (2 * β1 ^ 2) - 1 / (2 * β2 ^ 2) := by
        rw [sub_pos]; exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
      have hkey : ∀ u : ℝ,
          Real.log (K1 / K2) - u ^ 2 * (1 / (2 * β1 ^ 2) - 1 / (2 * β2 ^ 2)) =
            (uStar ^ 2 - u ^ 2) * (1 / (2 * β1 ^ 2) - 1 / (2 * β2 ^ 2)) := fun u => by
        rw [huStar_sq]
        field_simp [ne_of_gt hβ1, ne_of_gt hβ2, ne_of_gt hdiff_pos]
      have hfactor : ∀ u : ℝ, mexicanHatKernel K1 K2 β1 β2 u 0 =
          K2 * Real.exp (-(u ^ 2) / (2 * β2 ^ 2)) *
            (Real.exp (Real.log (K1 / K2) - u ^ 2 * (1 / (2 * β1 ^ 2) - 1 / (2 * β2 ^ 2))) - 1) := fun u => by
        unfold mexicanHatKernel
        rw [sub_zero, Real.exp_sub, Real.exp_log (div_pos hK1 hK2)]
        have hexp_mul : Real.exp (-(u ^ 2) / (2 * β2 ^ 2)) /
            Real.exp (u ^ 2 * (1 / (2 * β1 ^ 2) - 1 / (2 * β2 ^ 2))) =
            Real.exp (-(u ^ 2) / (2 * β1 ^ 2)) := by
          rw [← Real.exp_sub]; congr 1
          field_simp [ne_of_gt hβ1, ne_of_gt hβ2]; ring
        have hK2ne : K2 ≠ 0 := ne_of_gt hK2
        calc K1 * Real.exp (-(u ^ 2) / (2 * β1 ^ 2)) - K2 * Real.exp (-(u ^ 2) / (2 * β2 ^ 2))
            = K1 * (Real.exp (-(u ^ 2) / (2 * β2 ^ 2)) /
                Real.exp (u ^ 2 * (1 / (2 * β1 ^ 2) - 1 / (2 * β2 ^ 2)))) -
              K2 * Real.exp (-(u ^ 2) / (2 * β2 ^ 2)) := by rw [hexp_mul]
          _ = K2 * Real.exp (-(u ^ 2) / (2 * β2 ^ 2)) *
              (K1 / K2 / Real.exp (u ^ 2 * (1 / (2 * β1 ^ 2) - 1 / (2 * β2 ^ 2))) - 1) := by
                field_simp [hK2ne]
      refine ⟨huStar_pos, ?_, ?_, ?_⟩
      · rw [hfactor uStar, hkey uStar, sub_self, zero_mul, Real.exp_zero, sub_self, mul_zero]
      · intro u hu
        rw [hfactor u, hkey u]
        have hu2 : u ^ 2 < uStar ^ 2 := by
          rw [← sq_abs u]
          exact pow_lt_pow_left₀ hu (abs_nonneg u) (by norm_num)
        have hexp : 1 < Real.exp ((uStar ^ 2 - u ^ 2) * (1 / (2 * β1 ^ 2) - 1 / (2 * β2 ^ 2))) :=
          Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hu2) hcoeff_pos)
        exact mul_pos (by positivity) (sub_pos.mpr hexp)
      · intro u hu
        rw [hfactor u, hkey u]
        have hu2 : uStar ^ 2 < u ^ 2 := by
          rw [← sq_abs u]
          exact pow_lt_pow_left₀ hu (le_of_lt huStar_pos) (by norm_num)
        have hexp : Real.exp ((uStar ^ 2 - u ^ 2) * (1 / (2 * β1 ^ 2) - 1 / (2 * β2 ^ 2))) < 1 :=
          Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hu2) hcoeff_pos)
        exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hexp)
  · -- Part 2: Example 1 positive-cone spectral-radius lower bound
    intro K Ω m hΩ hm hK_nn hK_lb hint_iter k
    induction k with
    | zero =>
      intro y
      unfold iteratePosKernel
      constructor
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) y
      · intro hy; rw [Set.indicator_of_mem hy, pow_zero]
    | succ n ih =>
      intro y
      unfold iteratePosKernel
      constructor
      · exact integral_nonneg (fun x => mul_nonneg (hK_nn x y) (ih x).1)
      · intro hy
        have hstep1 : ∫ x in Ω, K x y * iteratePosKernel K n (Set.indicator Ω (fun _ => (1 : ℝ))) x ≤
            ∫ x : ℝ, K x y * iteratePosKernel K n (Set.indicator Ω (fun _ => (1 : ℝ))) x :=
          setIntegral_le_integral (hint_iter n y)
            (Filter.Eventually.of_forall fun x => mul_nonneg (hK_nn x y) (ih x).1)
        have hK_int_Ω : IntegrableOn (fun x => K x y) Ω volume := by
          have h0 := (hint_iter 0 y).integrableOn (s := Ω)
          refine h0.congr_fun (fun x hx => ?_) hΩ
          dsimp only
          unfold iteratePosKernel
          rw [Set.indicator_of_mem hx, mul_one]
        have hstep2 : ∫ x in Ω, m ^ n * K x y ≤
            ∫ x in Ω, K x y * iteratePosKernel K n (Set.indicator Ω (fun _ => (1 : ℝ))) x := by
          refine setIntegral_mono_on (hK_int_Ω.const_mul (m ^ n)) (hint_iter n y).integrableOn hΩ ?_
          intro x hx
          have hmul := mul_le_mul_of_nonneg_left ((ih x).2 hx) (hK_nn x y)
          linarith
        rw [integral_const_mul] at hstep2
        have hstep3 : m ^ (n + 1) ≤ m ^ n * ∫ x in Ω, K x y := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_left (hK_lb y hy) (pow_nonneg (le_of_lt hm) n)
        linarith
  · -- Part 3: Erratum 2 (Sec. 2.6 V1 long-range kernel w_lr)
    exact ⟨v1_rot_envelope_integrals, v1_long_range_kernel_audit⟩
  · -- Part 5: Erratum 4b (algKernel integrals, Fourier transform, & non-C^3 rhoHatAlg)
    refine ⟨integral_algKernel, integral_x2_algKernel, ?_, rhoHatAlg_not_diff2_at_zero⟩
    have hg_cont : Continuous (fun ξ : ℝ => (algKernelFT ξ : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.mul (continuous_const.add (continuous_const.mul continuous_abs))).mul
          (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg)))
    have hg_int : Integrable (fun ξ : ℝ => (algKernelFT ξ : ℂ)) volume :=
      algKernelFT_integrable.ofReal
    have hinv_eq : FourierTransform.fourierInv (fun ξ : ℝ => (algKernelFT ξ : ℂ)) =
        fun x : ℝ => (algKernel x : ℂ) := funext fourierInv_algKernelFT
    have hfg_eq : FourierTransform.fourier (fun ξ : ℝ => (algKernelFT ξ : ℂ)) =
        fun x : ℝ => (algKernel x : ℂ) := by
      funext x
      have h := Real.fourierInv_eq_fourier_neg (fun ξ : ℝ => (algKernelFT ξ : ℂ)) (-x)
      rw [neg_neg] at h
      rw [← h, fourierInv_algKernelFT (-x)]
      unfold algKernel; simp
    have hfg_int : Integrable (FourierTransform.fourier (fun ξ : ℝ => (algKernelFT ξ : ℂ))) volume := by
      rw [hfg_eq]; exact algKernel_integrable.ofReal
    have hinv := hg_cont.fourier_fourierInv_eq hg_int hfg_int
    rw [hinv_eq] at hinv
    intro ξ
    exact congrFun hinv ξ

end BioProblems.StochasticNeuralFieldRigorous
