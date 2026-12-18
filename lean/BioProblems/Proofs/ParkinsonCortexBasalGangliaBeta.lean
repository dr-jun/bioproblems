import BioProblems.Statements.ParkinsonCortexBasalGangliaBeta
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for the Cortex-Pallidum Beta Oscillation DDE Network Model

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites analyzing and auditing
M. Xu, B. Hu, Z. Wang, L. Zhu, J. Lin & D. Wang (2024),
*Mathematical derivation and mechanism analysis of beta oscillations in a cortex-pallidum model*,
*Cognitive Neurodynamics* 18(3):1359-1379, PMC11143146, PMID:38826645,
DOI:10.1007/s11571-023-09951-1 (Eqs. 1-60, Tables 1-2):

1. `solution_sigmoid_invariance_and_unique_equilibrium`
2. `solution_characteristic_factorization_and_zero_delay_hurwitz`
3. `solution_hopf_critical_curves_transversality_and_envelopes`
4. `solution_adr_window_and_parallel_strip_geometry`
5. `solution_cortical_adr_unimodality_mechanism`
6. `solution_refutation_wG2G2_bidirectional_hopf`
7. `solution_published_errata_audit_and_heterogeneous_tau_bounds`
-/

namespace BioProblems.ParkinsonCortexBasalGangliaBeta

noncomputable section

/-! ### Helper Lemmas: Sigmoid Analysis & Fixed-Point Uniqueness -/

private lemma sigmoidF_denom_pos {M B : ℝ} (hB : 0 < B) (hBM : B < M) (u : ℝ) :
    0 < 1 + ((M - B) / B) * Real.exp (-4 * u / M) := by
  have h1 : 0 < (M - B) / B := div_pos (sub_pos.mpr hBM) hB
  have h2 : 0 < Real.exp (-4 * u / M) := Real.exp_pos _
  linarith [mul_pos h1 h2]

private lemma sigmoidF_zero {M B : ℝ} (hB : 0 < B) (hBM : B < M) :
    sigmoidF M B 0 = B := by
  unfold sigmoidF
  have hBne : B ≠ 0 := ne_of_gt hB
  have hMne : M ≠ 0 := ne_of_gt (lt_trans hB hBM)
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
  field_simp [hBne, hMne]
  ring

private lemma sigmoidF_pos {M B : ℝ} (hB : 0 < B) (hBM : B < M) (u : ℝ) :
    0 < sigmoidF M B u :=
  div_pos (lt_trans hB hBM) (sigmoidF_denom_pos hB hBM u)

private lemma sigmoidF_lt_M {M B : ℝ} (hB : 0 < B) (hBM : B < M) (u : ℝ) :
    sigmoidF M B u < M := by
  unfold sigmoidF
  have hM : 0 < M := lt_trans hB hBM
  have hd : 1 < 1 + ((M - B) / B) * Real.exp (-4 * u / M) := by
    have h1 : 0 < (M - B) / B := div_pos (sub_pos.mpr hBM) hB
    have h2 : 0 < Real.exp (-4 * u / M) := Real.exp_pos _
    linarith [mul_pos h1 h2]
  rw [div_lt_iff₀ (by linarith : 0 < 1 + ((M - B) / B) * Real.exp (-4 * u / M))]
  nlinarith

private lemma sigmoidF_strictMono {M B : ℝ} (hB : 0 < B) (hBM : B < M) :
    StrictMono (sigmoidF M B) := by
  intro u₁ u₂ hu
  unfold sigmoidF
  have hM : 0 < M := lt_trans hB hBM
  have h1 : 0 < (M - B) / B := div_pos (sub_pos.mpr hBM) hB
  have hexp : Real.exp (-4 * u₂ / M) < Real.exp (-4 * u₁ / M) := by
    apply Real.exp_lt_exp.mpr
    have : -4 * u₂ < -4 * u₁ := by linarith
    exact div_lt_div_of_pos_right this hM
  have hd : 1 + ((M - B) / B) * Real.exp (-4 * u₂ / M) <
      1 + ((M - B) / B) * Real.exp (-4 * u₁ / M) := by
    nlinarith
  exact div_lt_div_of_pos_left hM (sigmoidF_denom_pos hB hBM u₂) hd

private lemma sigmoidF_hasDerivAt {M B : ℝ} (hB : 0 < B) (hBM : B < M) (u : ℝ) :
    HasDerivAt (sigmoidF M B) (sigmoidFDeriv M B u) u := by
  have hM : 0 < M := lt_trans hB hBM
  have hMne : M ≠ 0 := ne_of_gt hM
  have hd_pos : 0 < 1 + ((M - B) / B) * Real.exp (-4 * u / M) := sigmoidF_denom_pos hB hBM u
  have hd_ne : 1 + ((M - B) / B) * Real.exp (-4 * u / M) ≠ 0 := ne_of_gt hd_pos
  have harg : HasDerivAt (fun x : ℝ => -4 * x / M) (-4 / M) u := by
    have h1 : HasDerivAt (fun x : ℝ => (-4 / M) * x) ((-4 / M) * 1) u :=
      (hasDerivAt_id u).const_mul (-4 / M)
    convert h1 using 1
    · ext x; ring
    · ring
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-4 * x / M))
      (Real.exp (-4 * u / M) * (-4 / M)) u := harg.exp
  have hden : HasDerivAt (fun x : ℝ => 1 + ((M - B) / B) * Real.exp (-4 * x / M))
      (((M - B) / B) * (Real.exp (-4 * u / M) * (-4 / M))) u := by
    have h0 := (hasDerivAt_const u (1 : ℝ)).add (hexp.const_mul ((M - B) / B))
    rw [zero_add] at h0
    exact h0
  have hq : HasDerivAt (sigmoidF M B)
      ((0 * (1 + ((M - B) / B) * Real.exp (-4 * u / M)) -
        M * (((M - B) / B) * (Real.exp (-4 * u / M) * (-4 / M)))) /
        (1 + ((M - B) / B) * Real.exp (-4 * u / M)) ^ 2) u :=
    (hasDerivAt_const u M).div hden hd_ne
  convert hq using 1
  unfold sigmoidFDeriv sigmoidF
  set e : ℝ := Real.exp (-4 * u / M)
  set d : ℝ := 1 + ((M - B) / B) * e
  have hBne : B ≠ 0 := ne_of_gt hB
  have hMd : M - M / d = M * ((M - B) / B * e) / d := by
    have hdB : (d - 1) * B = (M - B) * e := by dsimp [d]; field_simp [hBne]; ring
    field_simp [hd_ne, hBne]
    nlinarith [hdB]
  rw [hMd]
  field_simp [hMne, hd_ne, hBne]
  ring

private lemma sigmoidF_continuous {M B : ℝ} (hB : 0 < B) (hBM : B < M) :
    Continuous (sigmoidF M B) :=
  continuous_iff_continuousAt.mpr fun u => (sigmoidF_hasDerivAt hB hBM u).continuousAt

private lemma sigmoidF_at_inflection {M B : ℝ} (hB : 0 < B) (hBM : B < M) :
    sigmoidF M B ((M / 4) * Real.log ((M - B) / B)) = M / 2 := by
  unfold sigmoidF
  have hM : 0 < M := lt_trans hB hBM
  have hMne : M ≠ 0 := ne_of_gt hM
  have hr : 0 < (M - B) / B := div_pos (sub_pos.mpr hBM) hB
  have harg : -4 * ((M / 4) * Real.log ((M - B) / B)) / M = -Real.log ((M - B) / B) := by
    field_simp [hMne]
  rw [harg, Real.exp_neg, Real.exp_log hr]
  have hrne : (M - B) / B ≠ 0 := ne_of_gt hr
  have hBne : B ≠ 0 := ne_of_gt hB
  have hMBne : M - B ≠ 0 := ne_of_gt (sub_pos.mpr hBM)
  field_simp [hrne, hBne, hMBne]
  ring

private lemma gainParabola_bounds {M y : ℝ} (hM : 0 < M) (hy0 : 0 < y) (hyM : y < M) :
    0 < gainParabola M y ∧ gainParabola M y ≤ 1 := by
  unfold gainParabola
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  constructor
  · exact div_pos (mul_pos (mul_pos (by norm_num) hy0) (sub_pos.mpr hyM)) hM2
  · rw [div_le_one hM2]
    nlinarith [sq_nonneg (2 * y - M)]

private lemma gainParabola_eq_one_iff {M y : ℝ} (hM : 0 < M) :
    gainParabola M y = 1 ↔ y = M / 2 := by
  unfold gainParabola
  have hM2 : M ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hM)
  rw [div_eq_one_iff_eq hM2]
  constructor
  · intro h
    have hsq : (2 * y - M) ^ 2 = 0 := by linarith
    have h0 : 2 * y - M = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro hy
    rw [hy]
    ring

/-- Any continuous strictly decreasing map `φ : ℝ → ℝ` with `φ(0) > 0` and `φ(M) < 0`
    has a unique root in `ℝ`, and that root lies strictly in `(0, M)`. -/
private lemma existsUnique_root_of_strictAnti {φ : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hcont : Continuous φ) (hanti : StrictAnti φ) (h0 : 0 < φ 0) (hMneg : φ M < 0) :
    ∃! x : ℝ, φ x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (φ M) (φ 0) := ⟨le_of_lt hMneg, le_of_lt h0⟩
  have hivt := intermediate_value_Icc' (le_of_lt hM) hcont.continuousOn hmem
  rcases hivt with ⟨x, _, hx⟩
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact hanti.injective (hy.trans hx.symm)

/-- Existence and uniqueness of the scalar GPe fixed point `sigmoidF M B (-w * g + c2) = g`. -/
private lemma existsUnique_gpe_fixedPoint {M B w : ℝ} (hB : 0 < B) (hBM : B < M)
    (hw : 0 < w) (c2 : ℝ) :
    ∃! g : ℝ, sigmoidF M B (-w * g + c2) = g := by
  have hM : 0 < M := lt_trans hB hBM
  let φ : ℝ → ℝ := fun g => sigmoidF M B (-w * g + c2) - g
  have hcont : Continuous φ :=
    ((sigmoidF_continuous hB hBM).comp (by fun_prop)).sub continuous_id
  have hanti : StrictAnti φ := by
    intro g₁ g₂ hg
    have hin : -w * g₂ + c2 < -w * g₁ + c2 := by nlinarith
    have hF : sigmoidF M B (-w * g₂ + c2) < sigmoidF M B (-w * g₁ + c2) :=
      sigmoidF_strictMono hB hBM hin
    dsimp [φ]
    linarith
  have h0 : 0 < φ 0 := by
    dsimp [φ]
    linarith [sigmoidF_pos hB hBM (-w * 0 + c2)]
  have hMneg : φ M < 0 := by
    dsimp [φ]
    linarith [sigmoidF_lt_M hB hBM (-w * M + c2)]
  rcases existsUnique_root_of_strictAnti hM hcont hanti h0 hMneg with ⟨g, hg, huniq⟩
  refine ⟨g, sub_eq_zero.mp hg, fun g' hg' => huniq g' (sub_eq_zero.mpr hg')⟩

/-- Existence and uniqueness of the cortical `E` fixed point for any fixed `(cE, cI)` and
    positive cortical weights `(wIE, wEI)`. -/
private lemma existsUnique_cortexE_fixedPoint {ME BE MI BI wIE wEI : ℝ}
    (hBE : 0 < BE) (hBEM : BE < ME) (hBI : 0 < BI) (hBIM : BI < MI)
    (hwIE : 0 < wIE) (hwEI : 0 < wEI) (cE cI : ℝ) :
    ∃! e : ℝ, sigmoidF ME BE (cE - wIE * sigmoidF MI BI (cI + wEI * e)) = e := by
  have hME : 0 < ME := lt_trans hBE hBEM
  let ψ : ℝ → ℝ := fun e => sigmoidF ME BE (cE - wIE * sigmoidF MI BI (cI + wEI * e)) - e
  have hcont : Continuous ψ := by
    have hI : Continuous (fun e : ℝ => sigmoidF MI BI (cI + wEI * e)) :=
      (sigmoidF_continuous hBI hBIM).comp (by fun_prop)
    have hE : Continuous (fun e : ℝ => sigmoidF ME BE (cE - wIE * sigmoidF MI BI (cI + wEI * e))) :=
      (sigmoidF_continuous hBE hBEM).comp (continuous_const.sub (continuous_const.mul hI))
    exact hE.sub continuous_id
  have hanti : StrictAnti ψ := by
    intro e₁ e₂ he
    have hIin : cI + wEI * e₁ < cI + wEI * e₂ := by nlinarith
    have hI : sigmoidF MI BI (cI + wEI * e₁) < sigmoidF MI BI (cI + wEI * e₂) :=
      sigmoidF_strictMono hBI hBIM hIin
    have hEin : cE - wIE * sigmoidF MI BI (cI + wEI * e₂) <
        cE - wIE * sigmoidF MI BI (cI + wEI * e₁) := by nlinarith
    have hE : sigmoidF ME BE (cE - wIE * sigmoidF MI BI (cI + wEI * e₂)) <
        sigmoidF ME BE (cE - wIE * sigmoidF MI BI (cI + wEI * e₁)) :=
      sigmoidF_strictMono hBE hBEM hEin
    dsimp [ψ]
    linarith
  have h0 : 0 < ψ 0 := by
    dsimp [ψ]
    linarith [sigmoidF_pos hBE hBEM (cE - wIE * sigmoidF MI BI (cI + wEI * 0))]
  have hMneg : ψ ME < 0 := by
    dsimp [ψ]
    linarith [sigmoidF_lt_M hBE hBEM (cE - wIE * sigmoidF MI BI (cI + wEI * ME))]
  rcases existsUnique_root_of_strictAnti hME hcont hanti h0 hMneg with ⟨e, he, huniq⟩
  refine ⟨e, sub_eq_zero.mp he, fun e' he' => huniq e' (sub_eq_zero.mpr he')⟩

/-! ### Helper Lemmas: 4x4 Block Determinant & Complex Hurwitz / RHP Exclusion -/

private lemma det_lower_block_tri4 (a11 a12 a21 a22 c11 c12 c21 c22 d11 d12 d21 d22 : ℂ) :
    Matrix.det !![a11, a12, (0 : ℂ), 0;
                  a21, a22, 0, 0;
                  c11, c12, d11, d12;
                  c21, c22, d21, d22] =
      (a11 * a22 - a12 * a21) * (d11 * d22 - d12 * d21) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![a11, a12; a21, a22]
  let C : Matrix (Fin 2) (Fin 2) ℂ := !![c11, c12; c21, c22]
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![d11, d12; d21, d22]
  have h : !![a11, a12, (0 : ℂ), 0; a21, a22, 0, 0; c11, c12, d11, d12; c21, c22, d21, d22] =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C D) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fin_two, Matrix.det_fin_two]
  rfl

private lemma complex_quadratic_hurwitz {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {z : ℂ}
    (hz : z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) : z.re < 0 := by
  have hre : z.re ^ 2 - z.im ^ 2 + b * z.re + c = 0 := by
    have := congr_arg Complex.re hz
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, sq] at this
    linarith
  have him : z.im * (2 * z.re + b) = 0 := by
    have := congr_arg Complex.im hz
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, sq] at this
    linarith
  rcases mul_eq_zero.mp him with hy | h2x
  · rw [hy] at hre
    by_contra hge
    push Not at hge
    have hsq : 0 ≤ z.re ^ 2 := sq_nonneg z.re
    have hbx : 0 ≤ b * z.re := mul_nonneg hb.le hge
    linarith
  · linarith

private lemma complex_norm_one_add_mul_ge_one {tau : ℝ} (htau : 0 < tau) {s : ℂ} (hs : 0 ≤ s.re) :
    1 ≤ ‖(tau : ℂ) * s + 1‖ := by
  have hre : 1 ≤ ((tau : ℂ) * s + 1).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, zero_mul, sub_zero]
    nlinarith
  exact le_trans hre (Complex.re_le_norm _)

private lemma complex_norm_one_add_mul_gt_one {tau : ℝ} (htau : 0 < tau) {s : ℂ}
    (hs : 0 ≤ s.re) (hne : s ≠ 0) :
    1 < ‖(tau : ℂ) * s + 1‖ := by
  have hsq : 1 < ‖(tau : ℂ) * s + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      zero_mul, sub_zero, add_zero]
    have hre_or_im : s.re ≠ 0 ∨ s.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Complex.ext h.1 h.2)
    rcases hre_or_im with hre | him
    · have hsre : 0 < s.re := lt_of_le_of_ne hs (Ne.symm hre)
      have hts : 0 < tau * s.re := mul_pos htau hsre
      have him_nn : 0 ≤ (tau * s.im) * (tau * s.im) := mul_self_nonneg _
      nlinarith
    · have hts : 0 ≤ tau * s.re := mul_nonneg htau.le hs
      have him2 : 0 < (tau * s.im) * (tau * s.im) :=
        mul_self_pos.mpr (mul_ne_zero (ne_of_gt htau) him)
      nlinarith
  nlinarith [norm_nonneg ((tau : ℂ) * s + 1)]

private lemma complex_norm_exp_neg_mul_le_one {T : ℝ} (hT : 0 ≤ T) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖Complex.exp (-s * (T : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre : (-s * (T : ℂ)).re ≤ 0 := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    nlinarith
  exact Real.exp_le_one_iff.mpr hre

/-! ### Helper Lemmas: Trigonometric & Arctan Identities for Hopf Curves -/

private lemma arctan_lt_self_of_pos {u : ℝ} (hu : 0 < u) : Real.arctan u < u := by
  let f : ℝ → ℝ := fun t => t - Real.arctan t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (t ^ 2 / (1 + t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := Real.hasDerivAt_arctan t
    have hsub : HasDerivAt (fun x : ℝ => x - Real.arctan x) (1 - 1 / (1 + t ^ 2)) t := h1.sub h2
    have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    have hval : (1 : ℝ) - 1 / (1 + t ^ 2) = t ^ 2 / (1 + t ^ 2) := by field_simp [hpos]; ring
    rw [hval] at hsub
    exact hsub
  have hf_mono : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hf_deriv t).continuousAt).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hf_deriv t).deriv]
      exact div_pos (sq_pos_of_pos ht) (by positivity)
  have h0lt : f 0 < f u := hf_mono (Set.self_mem_Ici) (le_of_lt hu) hu
  dsimp [f] at h0lt
  rw [Real.arctan_zero, sub_zero] at h0lt
  linarith

private lemma self_div_one_add_sq_lt_arctan {u : ℝ} (hu : 0 < u) :
    u / (1 + u ^ 2) < Real.arctan u := by
  let g : ℝ → ℝ := fun t => Real.arctan t - t / (1 + t ^ 2)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (2 * t ^ 2 / (1 + t ^ 2) ^ 2) t := by
    intro t
    have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := Real.hasDerivAt_arctan t
    have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
      have h0 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x ^ 2) (0 + (2 : ℕ) * t ^ (2 - 1)) t :=
        (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
      have hval : (0 : ℝ) + (2 : ℕ) * t ^ (2 - 1) = 2 * t := by norm_num
      rwa [hval] at h0
    have h2 : HasDerivAt (fun x : ℝ => x / (1 + x ^ 2))
        ((1 * (1 + t ^ 2) - t * (2 * t)) / (1 + t ^ 2) ^ 2) t :=
      (hasDerivAt_id t).div hden hpos
    have hsub : HasDerivAt g
        (1 / (1 + t ^ 2) - (1 * (1 + t ^ 2) - t * (2 * t)) / (1 + t ^ 2) ^ 2) t := h1.sub h2
    have hval : 1 / (1 + t ^ 2) - (1 * (1 + t ^ 2) - t * (2 * t)) / (1 + t ^ 2) ^ 2 =
        2 * t ^ 2 / (1 + t ^ 2) ^ 2 := by field_simp [hpos]; ring
    rwa [hval] at hsub
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hg_deriv t).deriv]
      exact div_pos (mul_pos two_pos (sq_pos_of_pos ht)) (by positivity)
  have h0lt : g 0 < g u := hg_mono (Set.self_mem_Ici) (le_of_lt hu) hu
  dsimp [g] at h0lt
  simp only [Real.arctan_zero, zero_div, sub_self] at h0lt
  linarith

private lemma arccos_one_sub_two_div_eq_two_arctan {k : ℝ} (hk : 1 < k) :
    Real.arccos (1 - 2 / k) = 2 * Real.arctan (1 / Real.sqrt (k - 1)) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  have hsq : 0 < Real.sqrt (k - 1) := Real.sqrt_pos.mpr hk1
  let α : ℝ := Real.arctan (1 / Real.sqrt (k - 1))
  have hα_pos : 0 < α := Real.arctan_pos.mpr (div_pos one_pos hsq)
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hcos_α : Real.cos α = 1 / Real.sqrt (1 + (1 / Real.sqrt (k - 1)) ^ 2) :=
    Real.cos_arctan _
  have hsq_sum : 1 + (1 / Real.sqrt (k - 1)) ^ 2 = k / (k - 1) := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hk1)]
    have hk1ne : k - 1 ≠ 0 := ne_of_gt hk1
    field_simp [hk1ne]
    ring
  have hcos2 : Real.cos (2 * α) = 1 - 2 / k := by
    rw [Real.cos_two_mul, hcos_α, div_pow, one_pow, Real.sq_sqrt (by positivity), hsq_sum]
    have hkne : k ≠ 0 := ne_of_gt hk0
    have hk1ne : k - 1 ≠ 0 := ne_of_gt hk1
    field_simp [hkne, hk1ne]
    ring
  rw [← hcos2, Real.arccos_cos (by linarith) (by linarith)]

private lemma complex_exp_I_mul_real (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I]

private lemma complex_exp_neg_I_mul_real (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  have h : -(Complex.I * (θ : ℂ)) = Complex.I * ((-θ : ℝ) : ℂ) := by push_cast; ring
  rw [h, complex_exp_I_mul_real (-θ), Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma hopfInvVelocity_re_core {tau T omega : ℝ} (htau : 0 < tau) (homega : 0 < omega) :
    let s : ℂ := Complex.I * (omega : ℂ)
    ((-((tau : ℂ) / (s * ((tau : ℂ) * s + 1)))) - (T : ℂ) / s).re =
      tau ^ 2 / (1 + tau ^ 2 * omega ^ 2) := by
  intro s
  have hwne : omega ≠ 0 := ne_of_gt homega
  have hden_pos : 0 < 1 + tau ^ 2 * omega ^ 2 := by positivity
  have hden_ne : (1 : ℝ) + tau ^ 2 * omega ^ 2 ≠ 0 := ne_of_gt hden_pos
  have hs_ne : s ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hwne)
  have hts_ne : (tau : ℂ) * s + 1 ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [s, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hTdiv : (T : ℂ) / s = Complex.I * ((-T / omega : ℝ) : ℂ) := by
    apply (div_eq_iff hs_ne).mpr
    simp only [s]
    push_cast
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (T : ℂ) = (T : ℂ) * 1 := (mul_one _).symm
      _ = (T : ℂ) * (-(Complex.I * Complex.I)) := by rw [this]; ring
      _ = Complex.I * (-(T : ℂ) / (omega : ℂ)) * (Complex.I * (omega : ℂ)) := by
          field_simp [Complex.ofReal_ne_zero.mpr hwne]
  have hfirst : -((tau : ℂ) / (s * ((tau : ℂ) * s + 1))) =
      ((tau ^ 2 / (1 + tau ^ 2 * omega ^ 2) : ℝ) : ℂ) +
        Complex.I * ((tau / (omega * (1 + tau ^ 2 * omega ^ 2)) : ℝ) : ℂ) := by
    have hprod_ne : s * ((tau : ℂ) * s + 1) ≠ 0 := mul_ne_zero hs_ne hts_ne
    rw [neg_eq_iff_eq_neg]
    apply (div_eq_iff hprod_ne).mpr
    simp only [s]
    have hprod : Complex.I * (omega : ℂ) * ((tau : ℂ) * (Complex.I * (omega : ℂ)) + 1) =
        -((tau : ℂ) * (omega : ℂ) ^ 2) + Complex.I * (omega : ℂ) := by
      linear_combination (tau : ℂ) * (omega : ℂ) ^ 2 * Complex.I_sq
    rw [hprod]
    push_cast
    have hwC : (omega : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwne
    have hdC : (1 : ℂ) + (tau : ℂ) ^ 2 * (omega : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast hden_ne
    field_simp [hwC, hdC]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hfirst, hTdiv]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]

/-! ### Theorem 1: Sigmoid Properties, Bounding-Hypercube Invariance & Unique Equilibrium -/

/-- **Theorem 1 (Eqs. 1-7, 46)**: Complete analysis of the sigmoidal activation functions
    `F_X(u)`, positively invariant bounding hypercube `[0, M_G1] × [0, M_G2] × [0, M_E] × [0, M_I]`
    of the 4D cortex-pallidum DDE, and global existence & uniqueness of the equilibrium
    `(G1*, G2*, E*, I*)` (unique global zero of Eq. 46's sum-of-squares residual `R`). -/
theorem solution_sigmoid_invariance_and_unique_equilibrium
    (p : CortexPallidumParams) :
    -- (1) Sigmoid properties for every nucleus parameter pair `0 < B < M`
    (∀ M B : ℝ, 0 < B → B < M →
      sigmoidF M B 0 = B ∧
      (∀ u, 0 < sigmoidF M B u ∧ sigmoidF M B u < M) ∧
      StrictMono (sigmoidF M B) ∧
      (∀ u, HasDerivAt (sigmoidF M B) (sigmoidFDeriv M B u) u) ∧
      (∀ u, 0 < sigmoidFDeriv M B u ∧ sigmoidFDeriv M B u ≤ 1) ∧
      (∀ u, sigmoidFDeriv M B u = 1 ↔ sigmoidF M B u = M / 2) ∧
      sigmoidFDeriv M B ((M / 4) * Real.log ((M - B) / B)) = 1) ∧
    -- (2) Strictly inward-pointing boundary vector field on the bounding hypercube
    (∀ g1d g2d ed id_ : ℝ,
      0 < rhsG1 p 0 g2d ∧ rhsG1 p p.G1.M g2d < 0 ∧
      0 < rhsG2 p 0 g2d ∧ rhsG2 p p.G2.M g2d < 0 ∧
      0 < rhsE p 0 g1d g2d id_ ∧ rhsE p p.E.M g1d g2d id_ < 0 ∧
      0 < rhsI p 0 g1d g2d ed ∧ rhsI p p.I.M g1d g2d ed < 0) ∧
    -- (3) Global existence & uniqueness of the 4D equilibrium inside the open hypercube
    (∃! x : ℝ × ℝ × ℝ × ℝ, IsEquilibrium p x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
    (∀ g1 g2 e i, IsEquilibrium p g1 g2 e i →
      0 < g1 ∧ g1 < p.G1.M ∧ 0 < g2 ∧ g2 < p.G2.M ∧
      0 < e ∧ e < p.E.M ∧ 0 < i ∧ i < p.I.M) ∧
    (∀ g1 g2 e i, 0 ≤ eqResidualR p g1 g2 e i ∧
      (eqResidualR p g1 g2 e i = 0 ↔ IsEquilibrium p g1 g2 e i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M B hB hBM
    have hM : 0 < M := lt_trans hB hBM
    refine ⟨sigmoidF_zero hB hBM,
      fun u => ⟨sigmoidF_pos hB hBM u, sigmoidF_lt_M hB hBM u⟩,
      sigmoidF_strictMono hB hBM,
      fun u => sigmoidF_hasDerivAt hB hBM u,
      fun u => gainParabola_bounds hM (sigmoidF_pos hB hBM u) (sigmoidF_lt_M hB hBM u),
      fun u => gainParabola_eq_one_iff hM, ?_⟩
    rw [show sigmoidFDeriv M B ((M / 4) * Real.log ((M - B) / B)) =
      gainParabola M (sigmoidF M B ((M / 4) * Real.log ((M - B) / B))) from rfl]
    rw [sigmoidF_at_inflection hB hBM, (gainParabola_eq_one_iff hM).mpr rfl]
  · intro g1d g2d ed id_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold rhsG1
      exact div_pos (by linarith [sigmoidF_pos p.G1.hB_pos p.G1.hB_lt_M (inputG1 p g2d)]) p.G1.htau_pos
    · unfold rhsG1
      exact div_neg_of_neg_of_pos
        (by linarith [sigmoidF_lt_M p.G1.hB_pos p.G1.hB_lt_M (inputG1 p g2d)]) p.G1.htau_pos
    · unfold rhsG2
      exact div_pos (by linarith [sigmoidF_pos p.G2.hB_pos p.G2.hB_lt_M (inputG2 p g2d)]) p.G2.htau_pos
    · unfold rhsG2
      exact div_neg_of_neg_of_pos
        (by linarith [sigmoidF_lt_M p.G2.hB_pos p.G2.hB_lt_M (inputG2 p g2d)]) p.G2.htau_pos
    · unfold rhsE
      exact div_pos (by linarith [sigmoidF_pos p.E.hB_pos p.E.hB_lt_M (inputE p g1d g2d id_)]) p.E.htau_pos
    · unfold rhsE
      exact div_neg_of_neg_of_pos
        (by linarith [sigmoidF_lt_M p.E.hB_pos p.E.hB_lt_M (inputE p g1d g2d id_)]) p.E.htau_pos
    · unfold rhsI
      exact div_pos (by linarith [sigmoidF_pos p.I.hB_pos p.I.hB_lt_M (inputI p g1d g2d ed)]) p.I.htau_pos
    · unfold rhsI
      exact div_neg_of_neg_of_pos
        (by linarith [sigmoidF_lt_M p.I.hB_pos p.I.hB_lt_M (inputI p g1d g2d ed)]) p.I.htau_pos
  · rcases existsUnique_gpe_fixedPoint p.G2.hB_pos p.G2.hB_lt_M p.hwG2G2 (extInputG2 p) with
      ⟨g2, hg2, hg2_uniq⟩
    let g1 := sigmoidF p.G1.M p.G1.B (inputG1 p g2)
    let cE := -p.wG1E * g1 - p.wG2E * g2 + p.wCE * p.C
    let cI := -p.wG1I * g1 - p.wG2I * g2
    rcases existsUnique_cortexE_fixedPoint p.E.hB_pos p.E.hB_lt_M p.I.hB_pos p.I.hB_lt_M
      p.hwIE p.hwEI cE cI with ⟨e, he, he_uniq⟩
    let i := sigmoidF p.I.M p.I.B (cI + p.wEI * e)
    refine ⟨(g1, g2, e, i), ?_, ?_⟩
    · refine ⟨rfl, hg2, ?_, ?_⟩
      · have hE_arg : inputE p g1 g2 i = cE - p.wIE * i := by unfold inputE; dsimp [cE]; ring
        rw [hE_arg]; exact he
      · have hI_arg : inputI p g1 g2 e = cI + p.wEI * e := by unfold inputI; dsimp [cI]
        rw [hI_arg]
    · rintro ⟨g1', g2', e', i'⟩ ⟨h1', h2', h3', h4'⟩
      have hg2_eq : g2' = g2 := hg2_uniq g2' h2'
      subst hg2_eq
      have hg1_eq : g1' = g1 := h1'.symm
      subst hg1_eq
      have hi'_eq : i' = sigmoidF p.I.M p.I.B (cI + p.wEI * e') := by
        have hI_arg : inputI p g1 g2' e' = cI + p.wEI * e' := by unfold inputI; dsimp [cI]
        rw [← hI_arg]; exact h4'.symm
      have he_eq : e' = e := by
        apply he_uniq e'
        rw [← hi'_eq]
        have hE_arg : inputE p g1 g2' i' = cE - p.wIE * i' := by unfold inputE; dsimp [cE]; ring
        rw [← hE_arg]
        exact h3'
      subst he_eq
      have hi_eq : i' = i := hi'_eq
      subst hi_eq
      rfl
  · intro g1 g2 e i ⟨h1, h2, h3, h4⟩
    rw [← h1, ← h2, ← h3, ← h4]
    exact ⟨sigmoidF_pos p.G1.hB_pos p.G1.hB_lt_M _, sigmoidF_lt_M p.G1.hB_pos p.G1.hB_lt_M _,
      sigmoidF_pos p.G2.hB_pos p.G2.hB_lt_M _, sigmoidF_lt_M p.G2.hB_pos p.G2.hB_lt_M _,
      sigmoidF_pos p.E.hB_pos p.E.hB_lt_M _, sigmoidF_lt_M p.E.hB_pos p.E.hB_lt_M _,
      sigmoidF_pos p.I.hB_pos p.I.hB_lt_M _, sigmoidF_lt_M p.I.hB_pos p.I.hB_lt_M _⟩
  · intro g1 g2 e i
    unfold eqResidualR IsEquilibrium
    constructor
    · positivity
    · constructor
      · intro h0
        have h1 : (sigmoidF p.G1.M p.G1.B (inputG1 p g2) - g1) ^ 2 = 0 := by
          nlinarith [sq_nonneg (sigmoidF p.G1.M p.G1.B (inputG1 p g2) - g1),
            sq_nonneg (sigmoidF p.G2.M p.G2.B (inputG2 p g2) - g2),
            sq_nonneg (sigmoidF p.E.M p.E.B (inputE p g1 g2 i) - e),
            sq_nonneg (sigmoidF p.I.M p.I.B (inputI p g1 g2 e) - i)]
        have h2 : (sigmoidF p.G2.M p.G2.B (inputG2 p g2) - g2) ^ 2 = 0 := by
          nlinarith [sq_nonneg (sigmoidF p.G1.M p.G1.B (inputG1 p g2) - g1),
            sq_nonneg (sigmoidF p.G2.M p.G2.B (inputG2 p g2) - g2),
            sq_nonneg (sigmoidF p.E.M p.E.B (inputE p g1 g2 i) - e),
            sq_nonneg (sigmoidF p.I.M p.I.B (inputI p g1 g2 e) - i)]
        have h3 : (sigmoidF p.E.M p.E.B (inputE p g1 g2 i) - e) ^ 2 = 0 := by
          nlinarith [sq_nonneg (sigmoidF p.G1.M p.G1.B (inputG1 p g2) - g1),
            sq_nonneg (sigmoidF p.G2.M p.G2.B (inputG2 p g2) - g2),
            sq_nonneg (sigmoidF p.E.M p.E.B (inputE p g1 g2 i) - e),
            sq_nonneg (sigmoidF p.I.M p.I.B (inputI p g1 g2 e) - i)]
        have h4 : (sigmoidF p.I.M p.I.B (inputI p g1 g2 e) - i) ^ 2 = 0 := by
          nlinarith [sq_nonneg (sigmoidF p.G1.M p.G1.B (inputG1 p g2) - g1),
            sq_nonneg (sigmoidF p.G2.M p.G2.B (inputG2 p g2) - g2),
            sq_nonneg (sigmoidF p.E.M p.E.B (inputE p g1 g2 i) - e),
            sq_nonneg (sigmoidF p.I.M p.I.B (inputI p g1 g2 e) - i)]
        exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2),
          sub_eq_zero.mp (sq_eq_zero_iff.mp h3), sub_eq_zero.mp (sq_eq_zero_iff.mp h4)⟩
      · rintro ⟨h1, h2, h3, h4⟩
        rw [h1, h2, h3, h4]
        ring

/-! ### Theorem 2: Exact 4x4 Characteristic Factorization, Zero-Delay Hurwitz & RHP Exclusion -/

/-- **Theorem 2 (Eqs. 8-14, 21-25, 48-49, 54-56)**:
    (1) Exact `4 × 4` block-triangular determinant factorization for both the full heterogeneous
        matrix (`τ_G1, τ_G2, τ_E, τ_I` and pathway delays `T_XY`) and the homogeneous matrix
        (Eqs. 23, 54), proving complete cancellation of all 5 feedforward pallidal/pallido-cortical
        weights `(w_G2G1, w_G1E, w_G2E, w_G1I, w_G2I)` and their 5 delays from `det(sI + A_1(s) + B)`.
    (2) Unconditional zero-delay Hurwitz stability (`Re(s) < 0` for all 4 eigenvalues when `T = 0`),
        proving synaptic transmission delay is mathematically required for oscillations.
    (3) Delay-independent closed right-half-plane root exclusion (`Re(s) ≥ 0`) whenever `k1 ≤ 1`
        (for Branch 1) or `k2 ≤ 1` (for Branch 2), for all delays `T ≥ 0` and all `τ_X > 0`. -/
theorem solution_characteristic_factorization_and_zero_delay_hurwitz :
    -- (1) Exact 4x4 heterogeneous and homogeneous determinant factorizations
    (∀ tauG1 tauG2 tauE tauI TG2G1 TG2G2 TG1E TG2E TIE TG1I TG2I TEI
        fG1 fG2 fE fI wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI : ℝ, ∀ s : ℂ,
      Matrix.det (charMatHet tauG1 tauG2 tauE tauI TG2G1 TG2G2 TG1E TG2E TIE TG1I TG2I TEI
          fG1 fG2 fE fI wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI s) =
        delta1Het tauG1 tauG2 TG2G2 (fG2 * wG2G2) s *
        delta2Het tauE tauI (TEI + TIE) (fE * fI * wEI * wIE) s) ∧
    (∀ tau T fG1 fG2 fE fI wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI : ℝ, ∀ s : ℂ,
      Matrix.det (charMatHom tau T fG1 fG2 fE fI wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI s) =
        delta1Hom tau T (fG2 * wG2G2) s *
        delta2Hom tau T (fE * fI * wEI * wIE) s) ∧
    -- (2) Zero-delay unconditional Hurwitz stability (all roots have Re(s) < 0)
    (∀ tauG1 tauG2 tauE tauI k1 k2 : ℝ,
      0 < tauG1 → 0 < tauG2 → 0 < tauE → 0 < tauI → 0 ≤ k1 → 0 ≤ k2 →
      ∀ s : ℂ, delta1Het tauG1 tauG2 0 k1 s * delta2Het tauE tauI 0 k2 s = 0 → s.re < 0) ∧
    -- (3) Delay-independent closed RHP root exclusion for k1 ≤ 1 and k2 ≤ 1
    (∀ tauG1 tauG2 T k1 : ℝ, 0 < tauG1 → 0 < tauG2 → 0 ≤ T → 0 ≤ k1 → k1 ≤ 1 →
      ∀ s : ℂ, 0 ≤ s.re → delta1Het tauG1 tauG2 T k1 s ≠ 0) ∧
    (∀ tauE tauI Tbar k2 : ℝ, 0 < tauE → 0 < tauI → 0 ≤ Tbar → 0 ≤ k2 → k2 ≤ 1 →
      ∀ s : ℂ, 0 ≤ s.re → delta2Het tauE tauI Tbar k2 s ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro tauG1 tauG2 tauE tauI TG2G1 TG2G2 TG1E TG2E TIE TG1I TG2I TEI
      fG1 fG2 fE fI wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI s
    unfold charMatHet delta1Het delta2Het
    rw [det_lower_block_tri4]
    have hexp : Complex.exp (-s * (TIE : ℂ)) * Complex.exp (-s * (TEI : ℂ)) =
        Complex.exp (-s * ((TEI + TIE : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hinv : ((tauE : ℂ))⁻¹ * ((tauI : ℂ))⁻¹ = ((tauE : ℂ) * (tauI : ℂ))⁻¹ := by
      rw [mul_inv_rev, mul_comm]
    push_cast
    calc ((s + (tauG1 : ℂ)⁻¹) * (s + (tauG2 : ℂ)⁻¹ + (fG2 : ℂ) * (wG2G2 : ℂ) * (tauG2 : ℂ)⁻¹ *
            Complex.exp (-s * (TG2G2 : ℂ))) -
          (fG1 : ℂ) * (wG2G1 : ℂ) * (tauG1 : ℂ)⁻¹ * Complex.exp (-s * (TG2G1 : ℂ)) * 0) *
          ((s + (tauE : ℂ)⁻¹) * (s + (tauI : ℂ)⁻¹) -
            (fE : ℂ) * (wIE : ℂ) * (tauE : ℂ)⁻¹ * Complex.exp (-s * (TIE : ℂ)) *
            -((fI : ℂ) * (wEI : ℂ) * (tauI : ℂ)⁻¹ * Complex.exp (-s * (TEI : ℂ))))
        = (s + (tauG1 : ℂ)⁻¹) * (s + (tauG2 : ℂ)⁻¹ + (fG2 : ℂ) * (wG2G2 : ℂ) * (tauG2 : ℂ)⁻¹ *
            Complex.exp (-s * (TG2G2 : ℂ))) *
          ((s + (tauE : ℂ)⁻¹) * (s + (tauI : ℂ)⁻¹) +
            (fE : ℂ) * (fI : ℂ) * (wEI : ℂ) * (wIE : ℂ) * (((tauE : ℂ))⁻¹ * ((tauI : ℂ))⁻¹) *
            (Complex.exp (-s * (TIE : ℂ)) * Complex.exp (-s * (TEI : ℂ)))) := by ring
      _ = _ := by rw [hexp, hinv]; push_cast; ring
  · intro tau T fG1 fG2 fE fI wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI s
    unfold charMatHom delta1Hom delta2Hom
    rw [det_lower_block_tri4]
    have hexp : Complex.exp (-s * (T : ℂ)) * Complex.exp (-s * (T : ℂ)) =
        Complex.exp (-(2 : ℂ) * s * (T : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hinv : ((tau : ℂ))⁻¹ * ((tau : ℂ))⁻¹ = (((tau : ℂ)) ^ 2)⁻¹ := by
      rw [sq, mul_inv_rev]
    push_cast
    calc ((s + (tau : ℂ)⁻¹) * (s + (tau : ℂ)⁻¹ + (fG2 : ℂ) * (wG2G2 : ℂ) * (tau : ℂ)⁻¹ *
            Complex.exp (-s * (T : ℂ))) -
          (fG1 : ℂ) * (wG2G1 : ℂ) * (tau : ℂ)⁻¹ * Complex.exp (-s * (T : ℂ)) * 0) *
          ((s + (tau : ℂ)⁻¹) * (s + (tau : ℂ)⁻¹) -
            (fE : ℂ) * (wIE : ℂ) * (tau : ℂ)⁻¹ * Complex.exp (-s * (T : ℂ)) *
            -((fI : ℂ) * (wEI : ℂ) * (tau : ℂ)⁻¹ * Complex.exp (-s * (T : ℂ))))
        = (s + (tau : ℂ)⁻¹) * (s + (tau : ℂ)⁻¹ + (fG2 : ℂ) * (wG2G2 : ℂ) * (tau : ℂ)⁻¹ *
            Complex.exp (-s * (T : ℂ))) *
          ((s + (tau : ℂ)⁻¹) ^ 2 +
            (fE : ℂ) * (fI : ℂ) * (wEI : ℂ) * (wIE : ℂ) * (((tau : ℂ))⁻¹ * ((tau : ℂ))⁻¹) *
            (Complex.exp (-s * (T : ℂ)) * Complex.exp (-s * (T : ℂ)))) := by ring
      _ = _ := by rw [hexp, hinv]
  · intro tauG1 tauG2 tauE tauI k1 k2 h1 h2 hE hI hk1 hk2 s hs
    unfold delta1Het delta2Het at hs
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hs
    rcases mul_eq_zero.mp hs with hd1 | hd2
    · rcases mul_eq_zero.mp hd1 with hfac1 | hfac2
      · rw [← Complex.ofReal_inv] at hfac1
        have hre := congr_arg Complex.re hfac1
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
        have : 0 < tauG1⁻¹ := inv_pos.mpr h1
        linarith
      · rw [← Complex.ofReal_inv] at hfac2
        have hre := congr_arg Complex.re hfac2
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, Complex.zero_re] at hre
        have hpos : 0 < tauG2⁻¹ + k1 * tauG2⁻¹ := by
          have : 0 < tauG2⁻¹ := inv_pos.mpr h2
          nlinarith
        linarith
    · have hquad : s ^ 2 + (((tauE⁻¹ + tauI⁻¹ : ℝ) : ℂ)) * s +
          ((((1 + k2) * (tauE * tauI)⁻¹ : ℝ) : ℂ)) = 0 := by
        have hEq : (s + (tauE : ℂ)⁻¹) * (s + (tauI : ℂ)⁻¹) +
            (k2 : ℂ) * ((tauE : ℂ) * (tauI : ℂ))⁻¹ =
            s ^ 2 + (((tauE⁻¹ + tauI⁻¹ : ℝ) : ℂ)) * s +
              ((((1 + k2) * (tauE * tauI)⁻¹ : ℝ) : ℂ)) := by
          have hinv : ((tauE : ℂ))⁻¹ * ((tauI : ℂ))⁻¹ = ((tauE : ℂ) * (tauI : ℂ))⁻¹ := by
            rw [mul_inv_rev, mul_comm]
          push_cast
          linear_combination hinv
        rw [← hEq]
        exact hd2
      exact complex_quadratic_hurwitz
        (add_pos (inv_pos.mpr hE) (inv_pos.mpr hI))
        (mul_pos (by linarith) (inv_pos.mpr (mul_pos hE hI)))
        hquad
  · intro tauG1 tauG2 T k1 h1 h2 hT hk1_nonneg hk1_le s hs hzero
    unfold delta1Het at hzero
    rcases mul_eq_zero.mp hzero with hfac1 | hfac2
    · rw [← Complex.ofReal_inv] at hfac1
      have hre := congr_arg Complex.re hfac1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      have : 0 < tauG1⁻¹ := inv_pos.mpr h1
      linarith
    · have htau2C : (tauG2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h2)
      have hmul : (tauG2 : ℂ) * s + 1 = -(k1 : ℂ) * Complex.exp (-s * (T : ℂ)) := by
        have hstep : (tauG2 : ℂ) * (s + (tauG2 : ℂ)⁻¹ + (k1 : ℂ) * (tauG2 : ℂ)⁻¹ *
            Complex.exp (-s * (T : ℂ))) = 0 := by rw [hfac2, mul_zero]
        have hsimp : (tauG2 : ℂ) * s + 1 + (k1 : ℂ) * Complex.exp (-s * (T : ℂ)) = 0 := by
          have h1' : (tauG2 : ℂ) * (tauG2 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ htau2C
          linear_combination hstep - h1' - (k1 : ℂ) * Complex.exp (-s * (T : ℂ)) * h1'
        linear_combination hsimp
      by_cases hs0 : s = 0
      · subst hs0
        simp only [mul_zero, zero_add, neg_zero, zero_mul, Complex.exp_zero, mul_one] at hmul
        have hre := congr_arg Complex.re hmul
        simp only [Complex.one_re, Complex.neg_re, Complex.ofReal_re] at hre
        linarith
      · have hnorm_lhs : 1 < ‖(tauG2 : ℂ) * s + 1‖ :=
          complex_norm_one_add_mul_gt_one h2 hs hs0
        have hnorm_rhs : ‖-(k1 : ℂ) * Complex.exp (-s * (T : ℂ))‖ ≤ 1 := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hk1_nonneg]
          calc k1 * ‖Complex.exp (-s * (T : ℂ))‖ ≤ k1 * 1 :=
                mul_le_mul_of_nonneg_left (complex_norm_exp_neg_mul_le_one hT hs) hk1_nonneg
            _ = k1 := mul_one k1
            _ ≤ 1 := hk1_le
        rw [hmul] at hnorm_lhs
        linarith
  · intro tauE tauI Tbar k2 hE hI hT hk2_nonneg hk2_le s hs hzero
    unfold delta2Het at hzero
    have hEC : (tauE : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hE)
    have hIC : (tauI : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hI)
    have hmul : ((tauE : ℂ) * s + 1) * ((tauI : ℂ) * s + 1) =
        -(k2 : ℂ) * Complex.exp (-s * (Tbar : ℂ)) := by
      have hstep : ((tauE : ℂ) * (tauI : ℂ)) *
          ((s + (tauE : ℂ)⁻¹) * (s + (tauI : ℂ)⁻¹) +
            (k2 : ℂ) * ((tauE : ℂ) * (tauI : ℂ))⁻¹ * Complex.exp (-s * (Tbar : ℂ))) = 0 := by
        rw [hzero, mul_zero]
      have hsimp : ((tauE : ℂ) * s + 1) * ((tauI : ℂ) * s + 1) +
          (k2 : ℂ) * Complex.exp (-s * (Tbar : ℂ)) = 0 := by
        have hE1 : (tauE : ℂ) * (tauE : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hEC
        have hI1 : (tauI : ℂ) * (tauI : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hIC
        have hEI1 : ((tauE : ℂ) * (tauI : ℂ)) * ((tauE : ℂ) * (tauI : ℂ))⁻¹ = 1 :=
          mul_inv_cancel₀ (mul_ne_zero hEC hIC)
        have hfacE : (tauE : ℂ) * (s + (tauE : ℂ)⁻¹) = (tauE : ℂ) * s + 1 := by
          rw [mul_add, hE1]
        have hfacI : (tauI : ℂ) * (s + (tauI : ℂ)⁻¹) = (tauI : ℂ) * s + 1 := by
          rw [mul_add, hI1]
        calc ((tauE : ℂ) * s + 1) * ((tauI : ℂ) * s + 1) +
              (k2 : ℂ) * Complex.exp (-s * (Tbar : ℂ))
            = ((tauE : ℂ) * (s + (tauE : ℂ)⁻¹)) * ((tauI : ℂ) * (s + (tauI : ℂ)⁻¹)) +
              (((tauE : ℂ) * (tauI : ℂ)) * ((tauE : ℂ) * (tauI : ℂ))⁻¹) *
                ((k2 : ℂ) * Complex.exp (-s * (Tbar : ℂ))) := by
                  rw [hfacE, hfacI, hEI1, one_mul]
          _ = ((tauE : ℂ) * (tauI : ℂ)) *
              ((s + (tauE : ℂ)⁻¹) * (s + (tauI : ℂ)⁻¹) +
                (k2 : ℂ) * ((tauE : ℂ) * (tauI : ℂ))⁻¹ * Complex.exp (-s * (Tbar : ℂ))) := by ring
          _ = 0 := hstep
      linear_combination hsimp
    by_cases hs0 : s = 0
    · subst hs0
      simp only [mul_zero, zero_add, mul_one, neg_zero, zero_mul, Complex.exp_zero] at hmul
      have hre := congr_arg Complex.re hmul
      simp only [Complex.one_re, Complex.neg_re, Complex.ofReal_re] at hre
      linarith
    · have hnormE : 1 < ‖(tauE : ℂ) * s + 1‖ := complex_norm_one_add_mul_gt_one hE hs hs0
      have hnormI : 1 < ‖(tauI : ℂ) * s + 1‖ := complex_norm_one_add_mul_gt_one hI hs hs0
      have hnorm_lhs : 1 < ‖((tauE : ℂ) * s + 1) * ((tauI : ℂ) * s + 1)‖ := by
        rw [norm_mul]
        nlinarith
      have hnorm_rhs : ‖-(k2 : ℂ) * Complex.exp (-s * (Tbar : ℂ))‖ ≤ 1 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hk2_nonneg]
        calc k2 * ‖Complex.exp (-s * (Tbar : ℂ))‖ ≤ k2 * 1 :=
              mul_le_mul_of_nonneg_left (complex_norm_exp_neg_mul_le_one hT hs) hk2_nonneg
          _ = k2 := mul_one k2
          _ ≤ 1 := hk2_le
      rw [hmul] at hnorm_lhs
      linarith

/-! ### Theorem 3: Hopf Critical Curves, Transversality, Monotonicity & Sharp Envelopes -/

private lemma hopfDelay1_strictAnti :
    ∀ {k₁ k₂ : ℝ}, 1 < k₁ → k₁ < k₂ → hopfDelay1 k₂ < hopfDelay1 k₁ := by
  intro k₁ k₂ hk₁ hk12
  have hk₂ : 1 < k₂ := lt_trans hk₁ hk12
  have hinv_lt : 1 / k₂ < 1 / k₁ := one_div_lt_one_div_of_lt (by linarith) hk12
  have harccos_lt : Real.arccos (1 / k₁) < Real.arccos (1 / k₂) :=
    Real.arccos_lt_arccos (by linarith [div_pos one_pos (by linarith : 0 < k₂)])
      hinv_lt (by rw [div_le_one (by linarith)]; linarith)
  have hnum_lt : Real.pi - Real.arccos (1 / k₂) < Real.pi - Real.arccos (1 / k₁) := by linarith
  have harccos_le : Real.arccos (1 / k₂) < Real.pi / 2 := by
    have : Real.arccos (1 / k₂) < Real.arccos 0 :=
      Real.arccos_lt_arccos (by norm_num) (by positivity)
        (by rw [div_le_one (by linarith)]; linarith)
    rwa [Real.arccos_zero] at this
  have hnum_pos : 0 < Real.pi - Real.arccos (1 / k₂) := by linarith [Real.pi_pos]
  have hsq_pos1 : 0 < Real.sqrt (k₁ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hsq_lt : Real.sqrt (k₁ ^ 2 - 1) < Real.sqrt (k₂ ^ 2 - 1) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  unfold hopfDelay1
  calc (Real.pi - Real.arccos (1 / k₂)) / Real.sqrt (k₂ ^ 2 - 1)
      < (Real.pi - Real.arccos (1 / k₁)) / Real.sqrt (k₂ ^ 2 - 1) :=
        div_lt_div_of_pos_right hnum_lt (lt_trans hsq_pos1 hsq_lt)
    _ < (Real.pi - Real.arccos (1 / k₁)) / Real.sqrt (k₁ ^ 2 - 1) :=
        div_lt_div_of_pos_left (lt_trans hnum_pos hnum_lt) hsq_pos1 hsq_lt

private lemma hopfDelay2_strictAnti :
    ∀ {k₁ k₂ : ℝ}, 1 < k₁ → k₁ < k₂ → hopfDelay2 k₂ < hopfDelay2 k₁ := by
  intro k₁ k₂ hk₁ hk12
  have hk₂ : 1 < k₂ := lt_trans hk₁ hk12
  have harg_lt : 1 - 2 / k₁ < 1 - 2 / k₂ := by
    have : 2 / k₂ < 2 / k₁ := div_lt_div_of_pos_left two_pos (by linarith) hk12
    linarith
  have hge : -1 ≤ 1 - 2 / k₁ := by
    have : 2 / k₁ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hle : 1 - 2 / k₂ ≤ 1 := by
    have : 0 ≤ 2 / k₂ := by positivity
    linarith
  have harccos_lt : Real.arccos (1 - 2 / k₂) < Real.arccos (1 - 2 / k₁) :=
    Real.arccos_lt_arccos hge harg_lt hle
  have hnum_pos : 0 < Real.arccos (1 - 2 / k₂) := by
    rw [arccos_one_sub_two_div_eq_two_arctan hk₂]
    exact mul_pos two_pos (Real.arctan_pos.mpr (div_pos one_pos (Real.sqrt_pos.mpr (by linarith))))
  have hsq_pos1 : 0 < Real.sqrt (k₁ - 1) := Real.sqrt_pos.mpr (by linarith)
  have hsq_lt : Real.sqrt (k₁ - 1) < Real.sqrt (k₂ - 1) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  unfold hopfDelay2
  calc Real.arccos (1 - 2 / k₂) / (2 * Real.sqrt (k₂ - 1))
      < Real.arccos (1 - 2 / k₁) / (2 * Real.sqrt (k₂ - 1)) :=
        div_lt_div_of_pos_right harccos_lt (by linarith)
    _ < Real.arccos (1 - 2 / k₁) / (2 * Real.sqrt (k₁ - 1)) :=
        div_lt_div_of_pos_left (lt_trans hnum_pos harccos_lt) (by linarith) (by linarith)

/-- **Theorem 3 (Eqs. 26-45, 57-60)**: Complete analytical theory of both Hopf bifurcation
    branches:
    (1) Branch 1 (GPe self-loop) exact imaginary-axis root verification at `T = τ T_1(k1)`
        with frequency uniqueness `λ = √(k1^2 - 1)` and positive transversality
        `Re((ds/dT)⁻¹) = τ^2 / k1^2 > 0`.
    (2) Branch 2 (cortical E-I loop) exact imaginary-axis root verification at `T = τ T_2(k2)`
        with frequency uniqueness `λ = √(k2 - 1)`, exact arctan equivalence
        `T_2(k2) = arctan(1/√(k2-1))/√(k2-1)`, and positive transversality
        `Re((ds/dT)⁻¹) = τ^2 / k2 > 0` (plus heterogeneous E-I transversality
        `τ_E^2/(1 + τ_E^2 ω^2) + τ_I^2/(1 + τ_I^2 ω^2) > 0`).
    (3) Strict monotonicity of both critical delay curves `T_1, T_2` (explaining Fig. 15A's
        decreasing oscillation frequency with increasing delay), sharp global envelopes
        `π/(2√(k^2 - 1)) < T_1(k) < π/√(k^2 - 1)` and `1/k < T_2(k) < 1/(k - 1)`, and exact
        `k = 2` benchmarks `T_1(2) = 2π/(3√3)` and `T_2(2) = π/4`. -/
theorem solution_hopf_critical_curves_transversality_and_envelopes :
    -- (1) Branch 1 exact Hopf root, frequency uniqueness, and transversality
    (∀ k1 tau : ℝ, 1 < k1 → 0 < tau →
      delta1Hom tau (tau * hopfDelay1 k1) k1 (Complex.I * ((hopfFreq1 k1 / tau : ℝ) : ℂ)) = 0 ∧
      (hopfInvVelocity1 tau (tau * hopfDelay1 k1) (hopfFreq1 k1 / tau)).re = tau ^ 2 / k1 ^ 2 ∧
      0 < (hopfInvVelocity1 tau (tau * hopfDelay1 k1) (hopfFreq1 k1 / tau)).re) ∧
    (∀ k1 tau T lam : ℝ, 0 ≤ k1 → 0 < tau → 0 < lam →
      delta1Hom tau T k1 (Complex.I * ((lam / tau : ℝ) : ℂ)) = 0 →
      1 < k1 ∧ lam = hopfFreq1 k1) ∧
    -- (2) Branch 2 exact Hopf root, arctan equivalence, frequency uniqueness, and transversality
    (∀ k2 tau : ℝ, 1 < k2 → 0 < tau →
      delta2Hom tau (tau * hopfDelay2 k2) k2 (Complex.I * ((hopfFreq2 k2 / tau : ℝ) : ℂ)) = 0 ∧
      hopfDelay2 k2 = Real.arctan (1 / Real.sqrt (k2 - 1)) / Real.sqrt (k2 - 1) ∧
      (hopfInvVelocity2 tau (tau * hopfDelay2 k2) (hopfFreq2 k2 / tau)).re = tau ^ 2 / k2 ∧
      0 < (hopfInvVelocity2 tau (tau * hopfDelay2 k2) (hopfFreq2 k2 / tau)).re) ∧
    (∀ k2 tau T lam : ℝ, 0 ≤ k2 → 0 < tau → 0 < lam →
      delta2Hom tau T k2 (Complex.I * ((lam / tau : ℝ) : ℂ)) = 0 →
      1 < k2 ∧ lam = hopfFreq2 k2) ∧
    (∀ tauE tauI Tbar omega : ℝ, 0 < tauE → 0 < tauI → 0 < omega →
      (hopfInvVelocityHetEI tauE tauI Tbar omega).re =
        tauE ^ 2 / (1 + tauE ^ 2 * omega ^ 2) + tauI ^ 2 / (1 + tauI ^ 2 * omega ^ 2) ∧
      0 < (hopfInvVelocityHetEI tauE tauI Tbar omega).re) ∧
    -- (3) Strict monotonicity, sharp global envelopes, and exact k = 2 benchmarks
    (∀ k₁ k₂ : ℝ, 1 < k₁ → k₁ < k₂ →
      hopfDelay1 k₂ < hopfDelay1 k₁ ∧ hopfDelay2 k₂ < hopfDelay2 k₁ ∧
      hopfFreq1 k₁ < hopfFreq1 k₂ ∧ hopfFreq2 k₁ < hopfFreq2 k₂) ∧
    (∀ k : ℝ, 1 < k →
      Real.pi / (2 * Real.sqrt (k ^ 2 - 1)) < hopfDelay1 k ∧
      hopfDelay1 k < Real.pi / Real.sqrt (k ^ 2 - 1) ∧
      1 / k < hopfDelay2 k ∧
      hopfDelay2 k < 1 / (k - 1)) ∧
    (hopfDelay1 2 = 2 * Real.pi / (3 * Real.sqrt 3) ∧ hopfDelay2 2 = Real.pi / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k1 tau hk1 htau
    have hlam_pos : 0 < hopfFreq1 k1 := Real.sqrt_pos.mpr (by nlinarith)
    have hlam_ne : hopfFreq1 k1 ≠ 0 := ne_of_gt hlam_pos
    have htau_ne : tau ≠ 0 := ne_of_gt htau
    have hk1_pos : 0 < k1 := by linarith
    have hk1_ne : k1 ≠ 0 := ne_of_gt hk1_pos
    have hphase : (hopfFreq1 k1 / tau) * (tau * hopfDelay1 k1) =
        Real.pi - Real.arccos (1 / k1) := by
      have hsq_ne : Real.sqrt (k1 ^ 2 - 1) ≠ 0 := hlam_ne
      unfold hopfDelay1 hopfFreq1
      field_simp [htau_ne, hsq_ne]
    have hinv_mem : 1 / k1 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [div_pos one_pos hk1_pos], (div_le_one hk1_pos).mpr (le_of_lt hk1)⟩
    have hcos : Real.cos (Real.pi - Real.arccos (1 / k1)) = -(1 / k1) := by
      rw [Real.cos_pi_sub, Real.cos_arccos hinv_mem.1 hinv_mem.2]
    have hsin : Real.sin (Real.pi - Real.arccos (1 / k1)) = hopfFreq1 k1 / k1 := by
      rw [Real.sin_pi_sub, Real.sin_arccos]
      unfold hopfFreq1
      have : 1 - (1 / k1) ^ 2 = (k1 ^ 2 - 1) / k1 ^ 2 := by field_simp [hk1_ne]
      rw [this, Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt hk1_pos)]
    have hdelta : delta1Hom tau (tau * hopfDelay1 k1) k1
        (Complex.I * ((hopfFreq1 k1 / tau : ℝ) : ℂ)) = 0 := by
      unfold delta1Hom
      have hexp_arg : -(Complex.I * ((hopfFreq1 k1 / tau : ℝ) : ℂ)) *
          ((tau * hopfDelay1 k1 : ℝ) : ℂ) =
          -(Complex.I * ((Real.pi - Real.arccos (1 / k1) : ℝ) : ℂ)) := by
        rw [← hphase]; push_cast; ring
      have hfac2 : Complex.I * ((hopfFreq1 k1 / tau : ℝ) : ℂ) + (tau : ℂ)⁻¹ +
          (k1 : ℂ) * (tau : ℂ)⁻¹ *
            Complex.exp (-(Complex.I * ((hopfFreq1 k1 / tau : ℝ) : ℂ)) *
              ((tau * hopfDelay1 k1 : ℝ) : ℂ)) = 0 := by
        rw [hexp_arg, complex_exp_neg_I_mul_real, hcos, hsin]
        have htauC : (tau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htau_ne
        have hk1C : (k1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk1_ne
        push_cast
        field_simp [htauC, hk1C]
        ring
      rw [hfac2, mul_zero]
    have hvel : (hopfInvVelocity1 tau (tau * hopfDelay1 k1) (hopfFreq1 k1 / tau)).re =
        tau ^ 2 / k1 ^ 2 := by
      unfold hopfInvVelocity1
      rw [hopfInvVelocity_re_core htau (div_pos hlam_pos htau)]
      have hlam2 : (hopfFreq1 k1) ^ 2 = k1 ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
      have hsimp : 1 + tau ^ 2 * (hopfFreq1 k1 / tau) ^ 2 = k1 ^ 2 := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 htau_ne), hlam2]; ring
      rw [hsimp]
    exact ⟨hdelta, hvel, by rw [hvel]; positivity⟩
  · intro k1 tau T lam hk1 htau hlam hzero
    unfold delta1Hom at hzero
    rcases mul_eq_zero.mp hzero with hfac1 | hfac2
    · exfalso
      rw [← Complex.ofReal_inv] at hfac1
      have hre := congr_arg Complex.re hfac1
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero, zero_add, Complex.zero_re] at hre
      linarith [inv_pos.mpr htau]
    · have htauC : (tau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htau)
      have heq : (1 : ℂ) + Complex.I * (lam : ℂ) =
          -(k1 : ℂ) * Complex.exp (-(Complex.I * ((lam / tau : ℝ) : ℂ)) * (T : ℂ)) := by
        have hstep : (tau : ℂ) * (Complex.I * ((lam / tau : ℝ) : ℂ) + (tau : ℂ)⁻¹ +
            (k1 : ℂ) * (tau : ℂ)⁻¹ *
              Complex.exp (-(Complex.I * ((lam / tau : ℝ) : ℂ)) * (T : ℂ))) = 0 := by
          rw [hfac2, mul_zero]
        have h1 : (tau : ℂ) * (tau : ℂ)⁻¹ = 1 := mul_inv_cancel₀ htauC
        have h2 : (tau : ℂ) * ((lam / tau : ℝ) : ℂ) = (lam : ℂ) := by
          push_cast; field_simp [htauC]
        linear_combination hstep - h1 - (k1 : ℂ) *
          Complex.exp (-(Complex.I * ((lam / tau : ℝ) : ℂ)) * (T : ℂ)) * h1 -
          Complex.I * h2
      have hnorm : ‖(1 : ℂ) + Complex.I * (lam : ℂ)‖ = k1 := by
        rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hk1]
        have hexp1 : ‖Complex.exp (-(Complex.I * ((lam / tau : ℝ) : ℂ)) * (T : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]
          have hre : (-(Complex.I * ((lam / tau : ℝ) : ℂ)) * (T : ℂ)).re = 0 := by
            simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, neg_zero]
          rw [hre, Real.exp_zero]
        rw [hexp1, mul_one]
      have hsq : 1 + lam ^ 2 = k1 ^ 2 := by
        have := congr_arg (fun x : ℝ => x ^ 2) hnorm
        rw [Complex.sq_norm, Complex.normSq_apply] at this
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
          one_mul, zero_add, add_zero] at this
        linarith
      have hk1_gt : 1 < k1 := by nlinarith
      refine ⟨hk1_gt, ?_⟩
      unfold hopfFreq1
      rw [show k1 ^ 2 - 1 = lam ^ 2 by linarith, Real.sqrt_sq (le_of_lt hlam)]
  · intro k2 tau hk2 htau
    have hlam_pos : 0 < hopfFreq2 k2 := Real.sqrt_pos.mpr (by linarith)
    have hlam_ne : hopfFreq2 k2 ≠ 0 := ne_of_gt hlam_pos
    have htau_ne : tau ≠ 0 := ne_of_gt htau
    have hk2_pos : 0 < k2 := by linarith
    have hk2_ne : k2 ≠ 0 := ne_of_gt hk2_pos
    have hlam2 : (hopfFreq2 k2) ^ 2 = k2 - 1 := Real.sq_sqrt (by linarith)
    have hphase : 2 * (hopfFreq2 k2 / tau) * (tau * hopfDelay2 k2) =
        Real.arccos (1 - 2 / k2) := by
      have hsq_ne : Real.sqrt (k2 - 1) ≠ 0 := hlam_ne
      unfold hopfDelay2 hopfFreq2
      field_simp [htau_ne, hsq_ne]
    have harg_mem : 1 - 2 / k2 ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor
      · have : 2 / k2 ≤ 2 := by rw [div_le_iff₀ hk2_pos]; linarith
        linarith
      · have : 0 ≤ 2 / k2 := by positivity
        linarith
    have hcos : Real.cos (Real.arccos (1 - 2 / k2)) = 1 - 2 / k2 :=
      Real.cos_arccos harg_mem.1 harg_mem.2
    have hsin : Real.sin (Real.arccos (1 - 2 / k2)) = 2 * hopfFreq2 k2 / k2 := by
      rw [Real.sin_arccos]
      unfold hopfFreq2
      have : 1 - (1 - 2 / k2) ^ 2 = 4 * (k2 - 1) / k2 ^ 2 := by field_simp [hk2_ne]; ring
      rw [this, Real.sqrt_div (by nlinarith), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by norm_num, Real.sqrt_sq (le_of_lt hk2_pos)]
    have hdelta : delta2Hom tau (tau * hopfDelay2 k2) k2
        (Complex.I * ((hopfFreq2 k2 / tau : ℝ) : ℂ)) = 0 := by
      unfold delta2Hom
      have hexp_arg : -(2 : ℂ) * (Complex.I * ((hopfFreq2 k2 / tau : ℝ) : ℂ)) *
          ((tau * hopfDelay2 k2 : ℝ) : ℂ) =
          -(Complex.I * ((Real.arccos (1 - 2 / k2) : ℝ) : ℂ)) := by
        rw [← hphase]; push_cast; ring
      rw [hexp_arg, complex_exp_neg_I_mul_real, hcos, hsin]
      have htauC : (tau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htau_ne
      have hk2C : (k2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk2_ne
      have hlam2C : ((hopfFreq2 k2 : ℝ) : ℂ) ^ 2 = (k2 : ℂ) - 1 := by exact_mod_cast hlam2
      push_cast
      field_simp [htauC, hk2C]
      ring_nf
      rw [Complex.I_sq, hlam2C]
      ring
    have harctan : hopfDelay2 k2 =
        Real.arctan (1 / Real.sqrt (k2 - 1)) / Real.sqrt (k2 - 1) := by
      unfold hopfDelay2
      rw [arccos_one_sub_two_div_eq_two_arctan hk2]
      field_simp [hlam_ne]
    have hvel : (hopfInvVelocity2 tau (tau * hopfDelay2 k2) (hopfFreq2 k2 / tau)).re =
        tau ^ 2 / k2 := by
      unfold hopfInvVelocity2
      rw [hopfInvVelocity_re_core htau (div_pos hlam_pos htau)]
      have hsimp : 1 + tau ^ 2 * (hopfFreq2 k2 / tau) ^ 2 = k2 := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 htau_ne), hlam2]; ring
      rw [hsimp]
    exact ⟨hdelta, harctan, hvel, by rw [hvel]; positivity⟩
  · intro k2 tau T lam hk2 htau hlam hzero
    unfold delta2Hom at hzero
    have htauC : (tau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htau)
    have heq : ((1 : ℂ) + Complex.I * (lam : ℂ)) ^ 2 =
        -(k2 : ℂ) * Complex.exp (-(2 : ℂ) * (Complex.I * ((lam / tau : ℝ) : ℂ)) * (T : ℂ)) := by
      have hstep : (tau : ℂ) ^ 2 *
          ((Complex.I * ((lam / tau : ℝ) : ℂ) + (tau : ℂ)⁻¹) ^ 2 +
            (k2 : ℂ) * ((tau : ℂ) ^ 2)⁻¹ *
              Complex.exp (-(2 : ℂ) * (Complex.I * ((lam / tau : ℝ) : ℂ)) * (T : ℂ))) = 0 := by
        rw [hzero, mul_zero]
      have h1 : (tau : ℂ) * (tau : ℂ)⁻¹ = 1 := mul_inv_cancel₀ htauC
      have h2 : (tau : ℂ) ^ 2 * ((tau : ℂ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 htauC)
      have h3 : (tau : ℂ) * (Complex.I * ((lam / tau : ℝ) : ℂ) + (tau : ℂ)⁻¹) =
          (1 : ℂ) + Complex.I * (lam : ℂ) := by
        rw [mul_add, h1]
        have : (tau : ℂ) * (Complex.I * ((lam / tau : ℝ) : ℂ)) = Complex.I * (lam : ℂ) := by
          push_cast; field_simp [htauC]
        rw [this, add_comm]
      have hsimp : ((1 : ℂ) + Complex.I * (lam : ℂ)) ^ 2 +
          (k2 : ℂ) * Complex.exp (-(2 : ℂ) * (Complex.I * ((lam / tau : ℝ) : ℂ)) * (T : ℂ)) = 0 := by
        calc ((1 : ℂ) + Complex.I * (lam : ℂ)) ^ 2 +
              (k2 : ℂ) * Complex.exp (-(2 : ℂ) * (Complex.I * ((lam / tau : ℝ) : ℂ)) * (T : ℂ))
            = ((tau : ℂ) * (Complex.I * ((lam / tau : ℝ) : ℂ) + (tau : ℂ)⁻¹)) ^ 2 +
              ((tau : ℂ) ^ 2 * ((tau : ℂ) ^ 2)⁻¹) *
                ((k2 : ℂ) * Complex.exp (-(2 : ℂ) * (Complex.I * ((lam / tau : ℝ) : ℂ)) * (T : ℂ))) := by
                  rw [h3, h2, one_mul]
          _ = (tau : ℂ) ^ 2 *
              ((Complex.I * ((lam / tau : ℝ) : ℂ) + (tau : ℂ)⁻¹) ^ 2 +
                (k2 : ℂ) * ((tau : ℂ) ^ 2)⁻¹ *
                  Complex.exp (-(2 : ℂ) * (Complex.I * ((lam / tau : ℝ) : ℂ)) * (T : ℂ))) := by ring
          _ = 0 := hstep
      linear_combination hsimp
    have hnorm : ‖(1 : ℂ) + Complex.I * (lam : ℂ)‖ ^ 2 = k2 := by
      have h := congr_arg norm heq
      rw [norm_pow, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hk2] at h
      have hexp1 : ‖Complex.exp (-(2 : ℂ) * (Complex.I * ((lam / tau : ℝ) : ℂ)) * (T : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have harg : -(2 : ℂ) * (Complex.I * ((lam / tau : ℝ) : ℂ)) * (T : ℂ) =
            Complex.I * (((-2 * (lam / tau) * T : ℝ)) : ℂ) := by push_cast; ring
        rw [harg]
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, mul_zero, sub_self, Real.exp_zero]
      rw [hexp1, mul_one] at h
      exact h
    have hsq : 1 + lam ^ 2 = k2 := by
      rw [Complex.sq_norm, Complex.normSq_apply] at hnorm
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
        one_mul, zero_add, add_zero] at hnorm
      linarith
    have hk2_gt : 1 < k2 := by nlinarith
    refine ⟨hk2_gt, ?_⟩
    unfold hopfFreq2
    rw [show k2 - 1 = lam ^ 2 by linarith, Real.sqrt_sq (le_of_lt hlam)]
  · intro tauE tauI Tbar omega hE hI hw
    unfold hopfInvVelocityHetEI
    set s : ℂ := Complex.I * (omega : ℂ)
    have hsplit : (-((tauE : ℂ) / (s * ((tauE : ℂ) * s + 1)))) -
        ((tauI : ℂ) / (s * ((tauI : ℂ) * s + 1))) - (Tbar : ℂ) / s =
        ((-((tauE : ℂ) / (s * ((tauE : ℂ) * s + 1)))) - (Tbar : ℂ) / s) +
        ((-((tauI : ℂ) / (s * ((tauI : ℂ) * s + 1)))) - (0 : ℂ) / s) := by
      simp only [zero_div, sub_zero]
      ring
    have hre : ((-((tauE : ℂ) / (s * ((tauE : ℂ) * s + 1)))) -
        ((tauI : ℂ) / (s * ((tauI : ℂ) * s + 1))) - (Tbar : ℂ) / s).re =
        tauE ^ 2 / (1 + tauE ^ 2 * omega ^ 2) + tauI ^ 2 / (1 + tauI ^ 2 * omega ^ 2) := by
      rw [hsplit, Complex.add_re]
      have h1 := hopfInvVelocity_re_core (T := Tbar) hE hw
      have h2 := hopfInvVelocity_re_core (T := 0) hI hw
      simp only [Complex.ofReal_zero] at h2
      rw [h1, h2]
    exact ⟨hre, by rw [hre]; positivity⟩
  · intro k₁ k₂ hk₁ hk12
    exact ⟨hopfDelay1_strictAnti hk₁ hk12, hopfDelay2_strictAnti hk₁ hk12,
      Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith),
      Real.sqrt_lt_sqrt (by linarith) (by linarith)⟩
  · intro k hk
    have hk0 : 0 < k := by linarith
    have hk1 : 0 < k - 1 := sub_pos.mpr hk
    have hsq1 : 0 < Real.sqrt (k ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
    have hsq2 : 0 < Real.sqrt (k - 1) := Real.sqrt_pos.mpr hk1
    have harccos_pos : 0 < Real.arccos (1 / k) := by
      have : Real.arccos 1 < Real.arccos (1 / k) :=
        Real.arccos_lt_arccos (by linarith [div_pos one_pos hk0]) ((div_lt_one hk0).mpr hk) (le_refl 1)
      rwa [Real.arccos_one] at this
    have harccos_lt : Real.arccos (1 / k) < Real.pi / 2 := by
      have : Real.arccos (1 / k) < Real.arccos 0 :=
        Real.arccos_lt_arccos (by norm_num) (div_pos one_pos hk0) ((div_le_one hk0).mpr (le_of_lt hk))
      rwa [Real.arccos_zero] at this
    have hT2_eq : hopfDelay2 k = Real.arctan (1 / Real.sqrt (k - 1)) / Real.sqrt (k - 1) := by
      unfold hopfDelay2
      rw [arccos_one_sub_two_div_eq_two_arctan hk]
      have hne : Real.sqrt (k - 1) ≠ 0 := ne_of_gt hsq2
      field_simp [hne]
    have hu : 0 < 1 / Real.sqrt (k - 1) := div_pos one_pos hsq2
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold hopfDelay1
      rw [div_lt_div_iff₀ (by linarith) hsq1]
      nlinarith
    · unfold hopfDelay1
      exact div_lt_div_of_pos_right (by linarith) hsq1
    · rw [hT2_eq]
      have hlb := self_div_one_add_sq_lt_arctan hu
      have hsimp : (1 / Real.sqrt (k - 1)) / (1 + (1 / Real.sqrt (k - 1)) ^ 2) =
          Real.sqrt (k - 1) / k := by
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hk1)]
        have hsqne : Real.sqrt (k - 1) ≠ 0 := ne_of_gt hsq2
        have hk1ne : k - 1 ≠ 0 := ne_of_gt hk1
        have hkne : k ≠ 0 := ne_of_gt hk0
        field_simp [hsqne, hk1ne, hkne]
        rw [Real.sq_sqrt (le_of_lt hk1)]
        ring
      rw [hsimp] at hlb
      calc 1 / k = (Real.sqrt (k - 1) / k) / Real.sqrt (k - 1) := by
            field_simp [ne_of_gt hsq2, ne_of_gt hk0]
        _ < Real.arctan (1 / Real.sqrt (k - 1)) / Real.sqrt (k - 1) :=
            div_lt_div_of_pos_right hlb hsq2
    · rw [hT2_eq]
      have hub := arctan_lt_self_of_pos hu
      calc Real.arctan (1 / Real.sqrt (k - 1)) / Real.sqrt (k - 1)
          < (1 / Real.sqrt (k - 1)) / Real.sqrt (k - 1) := div_lt_div_of_pos_right hub hsq2
        _ = 1 / (k - 1) := by
            rw [div_div, ← sq, Real.sq_sqrt (le_of_lt hk1)]
  · constructor
    · unfold hopfDelay1
      have harc : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
        rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
      rw [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num, harc]
      field_simp
      ring
    · unfold hopfDelay2
      rw [show (1 : ℝ) - 2 / 2 = 0 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
        Real.arccos_zero, Real.sqrt_one]
      ring

/-! ### Theorem 4: Parabolic ADR Window, Parallel-Strip Geometry & Cortical E-I Monotonicity -/

private lemma gpeLoopGain_gt_iff_adr_window {M w y : ℝ} (hM : 0 < M) (hw : 0 < w)
    (_hy0 : 0 < y) (_hyM : y < M) :
    1 < gpeLoopGain M w y ↔ 1 < w ∧ adrCritLow M w < y ∧ y < adrCritHigh M w := by
  unfold gpeLoopGain gainParabola adrCritLow adrCritHigh
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  have hrew : 1 < w * (4 * y * (M - y) / M ^ 2) ↔
      (2 * y - M) ^ 2 < M ^ 2 * (1 - 1 / w) := by
    have h1 : w * (4 * y * (M - y) / M ^ 2) = 4 * w * y * (M - y) / M ^ 2 := by ring
    rw [h1, one_lt_div hM2]
    have h2 : M ^ 2 * (1 - 1 / w) = M ^ 2 - M ^ 2 / w := by ring
    rw [h2]
    constructor
    · intro h
      have hdiv : M ^ 2 / w < 4 * y * (M - y) := by
        rw [div_lt_iff₀ hw]; linarith
      linarith [show (2 * y - M) ^ 2 = M ^ 2 - 4 * y * (M - y) by ring]
    · intro h
      have hdiv : M ^ 2 / w < 4 * y * (M - y) := by
        linarith [show (2 * y - M) ^ 2 = M ^ 2 - 4 * y * (M - y) by ring]
      rw [div_lt_iff₀ hw] at hdiv
      linarith
  rw [hrew]
  constructor
  · intro h
    have hrad_pos : 0 < 1 - 1 / w := by
      have hnn : 0 ≤ (2 * y - M) ^ 2 := sq_nonneg _
      have : 0 < M ^ 2 * (1 - 1 / w) := lt_of_le_of_lt hnn h
      nlinarith
    have hw1 : 1 < w := by
      have : 1 / w < 1 := by linarith
      rwa [div_lt_one hw] at this
    have hsq_eq : M ^ 2 * (1 - 1 / w) = (M * Real.sqrt (1 - 1 / w)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
    rw [hsq_eq] at h
    have habs : |2 * y - M| < M * Real.sqrt (1 - 1 / w) := by
      have hpos : 0 ≤ M * Real.sqrt (1 - 1 / w) := by positivity
      nlinarith [sq_abs (2 * y - M), abs_nonneg (2 * y - M)]
    rw [abs_lt] at habs
    exact ⟨hw1, by linarith, by linarith⟩
  · rintro ⟨hw1, hlo, hhi⟩
    have hrad_pos : 0 < 1 - 1 / w := by
      have : 1 / w < 1 := (div_lt_one hw).mpr hw1
      linarith
    have habs : |2 * y - M| < M * Real.sqrt (1 - 1 / w) :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq : (2 * y - M) ^ 2 < (M * Real.sqrt (1 - 1 / w)) ^ 2 := by
      rw [← sq_abs (2 * y - M)]
      nlinarith [abs_nonneg (2 * y - M)]
    rwa [mul_pow, Real.sq_sqrt (le_of_lt hrad_pos)] at hsq

/-- Inverse of the sigmoid `F(u) = y` for `y ∈ (0, M)`: `u = (M/4) * log(((M-B)/B) * y/(M-y))`. -/
private def sigmoidInv (M B y : ℝ) : ℝ :=
  (M / 4) * Real.log (((M - B) / B) * (y / (M - y)))

private lemma sigmoidF_sigmoidInv {M B y : ℝ} (hB : 0 < B) (hBM : B < M)
    (hy0 : 0 < y) (hyM : y < M) :
    sigmoidF M B (sigmoidInv M B y) = y := by
  unfold sigmoidF sigmoidInv
  have hM : 0 < M := lt_trans hB hBM
  have hMne : M ≠ 0 := ne_of_gt hM
  have hr : 0 < ((M - B) / B) * (y / (M - y)) :=
    mul_pos (div_pos (sub_pos.mpr hBM) hB) (div_pos hy0 (sub_pos.mpr hyM))
  have harg : -4 * ((M / 4) * Real.log (((M - B) / B) * (y / (M - y)))) / M =
      -Real.log (((M - B) / B) * (y / (M - y))) := by
    field_simp [hMne]
  rw [harg, Real.exp_neg, Real.exp_log hr]
  have hBne : B ≠ 0 := ne_of_gt hB
  have hMBne : M - B ≠ 0 := ne_of_gt (sub_pos.mpr hBM)
  have hyne : y ≠ 0 := ne_of_gt hy0
  have hMyne : M - y ≠ 0 := ne_of_gt (sub_pos.mpr hyM)
  field_simp [hMne, hBne, hMBne, hyne, hMyne]
  ring

/-- **Theorem 4 (Abstract, Figs. 6-7, 9-12)**:
    (1) Exact parabolic ADR window characterizing HPB1 (lower ADR boundary) and HPB2 (upper ADR
        boundary): `k > 1 ↔ w > 1 ∧ adrCritLow M w < X* < adrCritHigh M w`.
    (2) Exact parallel-strip geometry in the `(w_SG2, w_XG2)`-plane: for fixed `w_G2G2 > 1`
        and critical loop gain `1 < kCrit < w_G2G2`, the oscillatory region is an exact parallel
        strip bounded by two straight lines of constant positive slope `S / Str` (`26000/2151`
        at Table 1), proving both the monotonically increasing `(w_SG2, w_XG2)` critical curve
        and genuine bidirectional Hopf bifurcation in `(w_SG2, w_XG2)`.
    (3) Exact cortical E-I equilibrium monotonicity in `(w_IE, w_EI)`: increasing `w_IE` strictly
        decreases both `E*` and `I*` (HPB2 in both `E, I`, Fig. 10), whereas increasing `w_EI`
        strictly decreases `E*` (HPB2) while strictly increasing `I*` (HPB1, Fig. 11). -/
theorem solution_adr_window_and_parallel_strip_geometry :
    -- (1) Exact parabolic ADR window for HPB1 / HPB2
    (∀ M w y : ℝ, 0 < M → 0 < w → 0 < y → y < M →
      (1 < gpeLoopGain M w y ↔ 1 < w ∧ adrCritLow M w < y ∧ y < adrCritHigh M w)) ∧
    (∀ M w : ℝ, 0 < M → 1 < w →
      0 < adrCritLow M w ∧ adrCritLow M w < M / 2 ∧
      M / 2 < adrCritHigh M w ∧ adrCritHigh M w < M ∧
      adrCritLow M w + adrCritHigh M w = M) ∧
    -- (2) Exact parallel-strip geometry in (w_SG2, w_XG2) with positive slope S / Str
    (∀ M B wG2G2 S Str kCrit : ℝ, 0 < B → B < M → 0 < S → 0 < Str →
      1 < kCrit → kCrit < wG2G2 →
      ∃ cLow cHigh : ℝ, cLow < cHigh ∧
        ∀ wSG2 wXG2 g : ℝ,
          sigmoidF M B (-wG2G2 * g + (wSG2 * S - wXG2 * Str)) = g →
          (kCrit < gpeLoopGain M wG2G2 g ↔
            cLow < wSG2 * S - wXG2 * Str ∧ wSG2 * S - wXG2 * Str < cHigh) ∧
          (gpeLoopGain M wG2G2 g = kCrit ↔
            wXG2 = (S / Str) * wSG2 - cLow / Str ∨
            wXG2 = (S / Str) * wSG2 - cHigh / Str)) ∧
    -- (3) Exact cortical E-I equilibrium monotonicity in w_IE and w_EI
    (∀ ME BE MI BI cE cI wEI wIE₁ wIE₂ e₁ e₂ : ℝ,
      0 < BE → BE < ME → 0 < BI → BI < MI → 0 < wEI → 0 < wIE₁ → wIE₁ < wIE₂ →
      sigmoidF ME BE (cE - wIE₁ * sigmoidF MI BI (cI + wEI * e₁)) = e₁ →
      sigmoidF ME BE (cE - wIE₂ * sigmoidF MI BI (cI + wEI * e₂)) = e₂ →
      e₂ < e₁ ∧ sigmoidF MI BI (cI + wEI * e₂) < sigmoidF MI BI (cI + wEI * e₁)) ∧
    (∀ ME BE MI BI cE cI wIE wEI₁ wEI₂ e₁ e₂ : ℝ,
      0 < BE → BE < ME → 0 < BI → BI < MI → 0 < wIE → 0 < wEI₁ → wEI₁ < wEI₂ →
      sigmoidF ME BE (cE - wIE * sigmoidF MI BI (cI + wEI₁ * e₁)) = e₁ →
      sigmoidF ME BE (cE - wIE * sigmoidF MI BI (cI + wEI₂ * e₂)) = e₂ →
      e₂ < e₁ ∧ sigmoidF MI BI (cI + wEI₁ * e₁) < sigmoidF MI BI (cI + wEI₂ * e₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M w y hM hw hy0 hyM
    exact gpeLoopGain_gt_iff_adr_window hM hw hy0 hyM
  · intro M w hM hw1
    unfold adrCritLow adrCritHigh
    have hrad0 : 0 < 1 - 1 / w := by
      have : 1 / w < 1 := (div_lt_one (by linarith)).mpr hw1
      linarith
    have hrad1 : 1 - 1 / w < 1 := by
      have : 0 < 1 / w := div_pos one_pos (by linarith)
      linarith
    have hsq0 : 0 < Real.sqrt (1 - 1 / w) := Real.sqrt_pos.mpr hrad0
    have hsq1 : Real.sqrt (1 - 1 / w) < 1 :=
      calc Real.sqrt (1 - 1 / w) < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hrad0) hrad1
        _ = 1 := Real.sqrt_one
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by ring⟩
  · intro M B wG2G2 S Str kCrit hB hBM hS hStr hk1 hkw
    have hM : 0 < M := lt_trans hB hBM
    have hwG_pos : 0 < wG2G2 := by linarith
    have hk_pos : 0 < kCrit := by linarith
    let r : ℝ := wG2G2 / kCrit
    have hr1 : 1 < r := (one_lt_div hk_pos).mpr hkw
    let gLow : ℝ := adrCritLow M r
    let gHigh : ℝ := adrCritHigh M r
    have hrad0 : 0 < 1 - 1 / r := by
      have : 1 / r < 1 := (div_lt_one (by linarith)).mpr hr1
      linarith
    have hrad1 : 1 - 1 / r < 1 := by
      have : 0 < 1 / r := div_pos one_pos (by linarith)
      linarith
    have hsq0 : 0 < Real.sqrt (1 - 1 / r) := Real.sqrt_pos.mpr hrad0
    have hsq1 : Real.sqrt (1 - 1 / r) < 1 :=
      calc Real.sqrt (1 - 1 / r) < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hrad0) hrad1
        _ = 1 := Real.sqrt_one
    have hgLow0 : 0 < gLow := by dsimp [gLow, adrCritLow]; nlinarith
    have hgHighM : gHigh < M := by dsimp [gHigh, adrCritHigh]; nlinarith
    have hgLH : gLow < gHigh := by dsimp [gLow, gHigh, adrCritLow, adrCritHigh]; nlinarith
    let cLow : ℝ := wG2G2 * gLow + sigmoidInv M B gLow
    let cHigh : ℝ := wG2G2 * gHigh + sigmoidInv M B gHigh
    have hinv_mono : sigmoidInv M B gLow < sigmoidInv M B gHigh := by
      by_contra hge
      push Not at hge
      have hF := (sigmoidF_strictMono hB hBM).monotone hge
      rw [sigmoidF_sigmoidInv hB hBM hgLow0 (lt_trans hgLH hgHighM),
        sigmoidF_sigmoidInv hB hBM (lt_trans hgLow0 hgLH) hgHighM] at hF
      linarith
    have hcLH : cLow < cHigh := by dsimp [cLow, cHigh]; nlinarith
    refine ⟨cLow, cHigh, hcLH, ?_⟩
    intro wSG2 wXG2 g hg
    have hg0 : 0 < g := by rw [← hg]; exact sigmoidF_pos hB hBM _
    have hgM : g < M := by rw [← hg]; exact sigmoidF_lt_M hB hBM _
    let c2 : ℝ := wSG2 * S - wXG2 * Str
    have hgt_equiv : kCrit < gpeLoopGain M wG2G2 g ↔ gLow < g ∧ g < gHigh := by
      have hscale : kCrit < gpeLoopGain M wG2G2 g ↔ 1 < gpeLoopGain M r g := by
        unfold gpeLoopGain
        dsimp [r]
        rw [div_mul_eq_mul_div, one_lt_div hk_pos]
      rw [hscale, gpeLoopGain_gt_iff_adr_window hM (by linarith) hg0 hgM]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hr1, h.1, h.2⟩⟩
    -- Relate g and c2 strictly monotonically via the fixed point equation
    have hg_cmp_c : ∀ g₀ : ℝ, 0 < g₀ → g₀ < M →
        let c₀ := wG2G2 * g₀ + sigmoidInv M B g₀
        (g₀ < g ↔ c₀ < c2) ∧ (g < g₀ ↔ c2 < c₀) ∧ (g = g₀ ↔ c2 = c₀) := by
      intro g₀ hg₀0 hg₀M c₀
      have hg₀_fp : sigmoidF M B (-wG2G2 * g₀ + c₀) = g₀ := by
        have : -wG2G2 * g₀ + c₀ = sigmoidInv M B g₀ := by dsimp [c₀]; ring
        rw [this, sigmoidF_sigmoidInv hB hBM hg₀0 hg₀M]
      have h1 : g₀ < g → c₀ < c2 := by
        intro hlt
        by_contra hle; push Not at hle
        have hin : -wG2G2 * g + c2 < -wG2G2 * g₀ + c₀ := by nlinarith
        have hF := sigmoidF_strictMono hB hBM hin
        rw [hg, hg₀_fp] at hF
        linarith
      have h2 : c₀ < c2 → g₀ < g := by
        intro hlt
        by_contra hle; push Not at hle
        have hin : -wG2G2 * g₀ + c₀ < -wG2G2 * g + c2 := by nlinarith
        have hF := sigmoidF_strictMono hB hBM hin
        rw [hg, hg₀_fp] at hF
        linarith
      have h3 : g < g₀ → c2 < c₀ := by
        intro hlt
        by_contra hle; push Not at hle
        have hin : -wG2G2 * g₀ + c₀ < -wG2G2 * g + c2 := by nlinarith
        have hF := sigmoidF_strictMono hB hBM hin
        rw [hg, hg₀_fp] at hF
        linarith
      have h4 : c2 < c₀ → g < g₀ := by
        intro hlt
        by_contra hle; push Not at hle
        have hin : -wG2G2 * g + c2 < -wG2G2 * g₀ + c₀ := by nlinarith
        have hF := sigmoidF_strictMono hB hBM hin
        rw [hg, hg₀_fp] at hF
        linarith
      refine ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨?_, ?_⟩⟩
      · intro heq
        rcases lt_trichotomy c2 c₀ with hlt | hEq | hgt
        · exact absurd (h4 hlt) (by linarith)
        · exact hEq
        · exact absurd (h2 hgt) (by linarith)
      · intro heq
        rcases lt_trichotomy g g₀ with hlt | hEq | hgt
        · exact absurd (h3 hlt) (by linarith)
        · exact hEq
        · exact absurd (h1 hgt) (by linarith)
    have hLow := hg_cmp_c gLow hgLow0 (lt_trans hgLH hgHighM)
    have hHigh := hg_cmp_c gHigh (lt_trans hgLow0 hgLH) hgHighM
    constructor
    · rw [hgt_equiv, hLow.1, hHigh.2.1]
    · have heq_k : gpeLoopGain M wG2G2 g = kCrit ↔ g = gLow ∨ g = gHigh := by
        unfold gpeLoopGain gainParabola
        have hM2 : M ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hM)
        have hkne : kCrit ≠ 0 := ne_of_gt hk_pos
        have hrne : r ≠ 0 := ne_of_gt (by linarith)
        have hquad : wG2G2 * (4 * g * (M - g) / M ^ 2) = kCrit ↔
            (2 * g - M) ^ 2 = (M * Real.sqrt (1 - 1 / r)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hrad0)]
          dsimp [r]
          field_simp [hM2, hkne]
          constructor <;> intro h <;> nlinarith
        rw [hquad, sq_eq_sq_iff_eq_or_eq_neg]
        dsimp [gLow, gHigh, adrCritLow, adrCritHigh]
        constructor
        · rintro (h | h)
          · right; linarith
          · left; linarith
        · rintro (h | h)
          · right; linarith
          · left; linarith
      rw [heq_k, hLow.2.2, hHigh.2.2]
      have hStr_ne : Str ≠ 0 := ne_of_gt hStr
      have hline : ∀ c₀ : ℝ, c2 = c₀ ↔ wXG2 = (S / Str) * wSG2 - c₀ / Str := by
        intro c₀
        dsimp [c2]
        constructor
        · intro h; field_simp [hStr_ne]; linarith
        · intro h
          have : wXG2 * Str = S * wSG2 - c₀ := by
            have := congr_arg (fun z => z * Str) h
            field_simp [hStr_ne] at this
            linarith
          linarith
      rw [hline cLow, hline cHigh]
  · intro ME BE MI BI cE cI wEI wIE₁ wIE₂ e₁ e₂ hBE hBEM hBI hBIM hwEI hwIE1 hw12 he₁ he₂
    have he_lt : e₂ < e₁ := by
      by_contra hge
      push Not at hge
      have hI12 : sigmoidF MI BI (cI + wEI * e₁) ≤ sigmoidF MI BI (cI + wEI * e₂) :=
        (sigmoidF_strictMono hBI hBIM).monotone (by nlinarith)
      have hI_pos : 0 < sigmoidF MI BI (cI + wEI * e₂) := sigmoidF_pos hBI hBIM _
      have hEin : cE - wIE₂ * sigmoidF MI BI (cI + wEI * e₂) <
          cE - wIE₁ * sigmoidF MI BI (cI + wEI * e₁) := by nlinarith
      have hE := sigmoidF_strictMono hBE hBEM hEin
      rw [he₁, he₂] at hE
      linarith
    exact ⟨he_lt, sigmoidF_strictMono hBI hBIM (by nlinarith)⟩
  · intro ME BE MI BI cE cI wIE wEI₁ wEI₂ e₁ e₂ hBE hBEM hBI hBIM hwIE hwEI1 hw12 he₁ he₂
    have he1_pos : 0 < e₁ := by rw [← he₁]; exact sigmoidF_pos hBE hBEM _
    have he2_pos : 0 < e₂ := by rw [← he₂]; exact sigmoidF_pos hBE hBEM _
    have he_lt : e₂ < e₁ := by
      by_contra hge
      push Not at hge
      have hIin : cI + wEI₁ * e₁ < cI + wEI₂ * e₂ := by nlinarith
      have hI : sigmoidF MI BI (cI + wEI₁ * e₁) < sigmoidF MI BI (cI + wEI₂ * e₂) :=
        sigmoidF_strictMono hBI hBIM hIin
      have hEin : cE - wIE * sigmoidF MI BI (cI + wEI₂ * e₂) <
          cE - wIE * sigmoidF MI BI (cI + wEI₁ * e₁) := by nlinarith
      have hE := sigmoidF_strictMono hBE hBEM hEin
      rw [he₁, he₂] at hE
      linarith
    have hI_lt : sigmoidF MI BI (cI + wEI₁ * e₁) < sigmoidF MI BI (cI + wEI₂ * e₂) := by
      by_contra hge
      push Not at hge
      have hEin : cE - wIE * sigmoidF MI BI (cI + wEI₁ * e₁) ≤
          cE - wIE * sigmoidF MI BI (cI + wEI₂ * e₂) := by nlinarith
      have hE := (sigmoidF_strictMono hBE hBEM).monotone hEin
      rw [he₁, he₂] at hE
      linarith
    exact ⟨he_lt, hI_lt⟩

/-! ### Theorem 5: Analytical Mechanism of Cortical ADR Unimodality (Abstract, Figs. 4, 6, 7) -/

/-- **Theorem 5 (Abstract, Figs. 4, 6, 7)**: Analytical proof of why the cortical excitatory
    average discharge rate first increases and then decreases as GPe-targeting weights
    `(w_G2G2, w_SG2, w_XG2)` increase:
    (1) Exact `HasDerivAt` of net pallidal drive `Φ_E(g2) = -w_G1E F_G1(-w_G2G1 g2 + c1) - w_G2E g2`.
    (2) Sharp pathway-competition dichotomy: if `w_G1E * w_G2G1 ≤ w_G2E`, then `Φ'_E(g2) ≤ 0`
        globally (direct GPe→E inhibition dominates everywhere; no peak exists); if
        `w_G1E * w_G2G1 > w_G2E` (verified at Table 2 with `ratio > 16`), then indirect
        GPe→GPi→E disinhibition (`Φ'_E > 0`) dominates precisely inside the open `G1` window
        `(adrCritLow M_G1 r, adrCritHigh M_G1 r)` and direct GPe→E inhibition (`Φ'_E < 0`)
        dominates outside.
    (3) Exact monotone response of `G2*` to all three GPe-targeting weights: `G2*` strictly
        decreases in `w_G2G2` and `w_XG2` and strictly increases in `w_SG2`. -/
theorem solution_cortical_adr_unimodality_mechanism (p : CortexPallidumParams) :
    -- (1) Exact derivative of net pallidal input Φ_E(g2)
    (∀ g2 : ℝ, HasDerivAt (pallidalInputE p) (pallidalInputEDeriv p g2) g2) ∧
    -- (2) Sharp pathway-competition dichotomy
    (p.wG1E * p.wG2G1 ≤ p.wG2E → ∀ g2 : ℝ, pallidalInputEDeriv p g2 ≤ 0) ∧
    (p.wG2E < p.wG1E * p.wG2G1 →
      let r := p.wG1E * p.wG2G1 / p.wG2E
      ∀ g2 : ℝ,
        let g1 := sigmoidF p.G1.M p.G1.B (inputG1 p g2)
        (0 < pallidalInputEDeriv p g2 ↔ adrCritLow p.G1.M r < g1 ∧ g1 < adrCritHigh p.G1.M r) ∧
        (pallidalInputEDeriv p g2 < 0 ↔ g1 < adrCritLow p.G1.M r ∨ adrCritHigh p.G1.M r < g1)) ∧
    -- (3) Exact monotone dependence of G2* on w_G2G2, w_SG2, w_XG2
    (∀ w₁ w₂ g₁ g₂ : ℝ, 0 < w₁ → w₁ < w₂ →
      sigmoidF p.G2.M p.G2.B (-w₁ * g₁ + extInputG2 p) = g₁ →
      sigmoidF p.G2.M p.G2.B (-w₂ * g₂ + extInputG2 p) = g₂ → g₂ < g₁) ∧
    (∀ wS₁ wS₂ g₁ g₂ : ℝ, wS₁ < wS₂ →
      sigmoidF p.G2.M p.G2.B (-p.wG2G2 * g₁ + (wS₁ * p.S - p.wXG2 * p.Str)) = g₁ →
      sigmoidF p.G2.M p.G2.B (-p.wG2G2 * g₂ + (wS₂ * p.S - p.wXG2 * p.Str)) = g₂ → g₁ < g₂) ∧
    (∀ wX₁ wX₂ g₁ g₂ : ℝ, wX₁ < wX₂ →
      sigmoidF p.G2.M p.G2.B (-p.wG2G2 * g₁ + (p.wSG2 * p.S - wX₁ * p.Str)) = g₁ →
      sigmoidF p.G2.M p.G2.B (-p.wG2G2 * g₂ + (p.wSG2 * p.S - wX₂ * p.Str)) = g₂ → g₂ < g₁) ∧
    -- (4) Concrete Table 2 verification: indirect-to-direct gain ratio exceeds 16
    (16 < witnessTable12.wG1E * witnessTable12.wG2G1 / witnessTable12.wG2E) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g2
    have hin : HasDerivAt (inputG1 p) (-p.wG2G1) g2 := by
      have h1 : HasDerivAt (fun x : ℝ => -p.wG2G1 * x) (-p.wG2G1 * 1) g2 :=
        (hasDerivAt_id g2).const_mul (-p.wG2G1)
      have h2 : HasDerivAt (fun x : ℝ => -p.wG2G1 * x + extInputG1 p) (-p.wG2G1 * 1 + 0) g2 :=
        h1.add (hasDerivAt_const g2 (extInputG1 p))
      have hval : -p.wG2G1 * 1 + 0 = -p.wG2G1 := by ring
      rw [hval] at h2
      exact h2
    have hcomp : HasDerivAt (fun x => sigmoidF p.G1.M p.G1.B (inputG1 p x))
        (sigmoidFDeriv p.G1.M p.G1.B (inputG1 p g2) * (-p.wG2G1)) g2 :=
      (sigmoidF_hasDerivAt p.G1.hB_pos p.G1.hB_lt_M (inputG1 p g2)).comp g2 hin
    have hterm1 : HasDerivAt (fun x => -p.wG1E * sigmoidF p.G1.M p.G1.B (inputG1 p x))
        (-p.wG1E * (sigmoidFDeriv p.G1.M p.G1.B (inputG1 p g2) * (-p.wG2G1))) g2 :=
      hcomp.const_mul (-p.wG1E)
    have hterm2 : HasDerivAt (fun x => p.wG2E * x) (p.wG2E * 1) g2 :=
      (hasDerivAt_id g2).const_mul p.wG2E
    have hsub : HasDerivAt (pallidalInputE p)
        (-p.wG1E * (sigmoidFDeriv p.G1.M p.G1.B (inputG1 p g2) * (-p.wG2G1)) - p.wG2E * 1) g2 :=
      hterm1.sub hterm2
    have hval : -p.wG1E * (sigmoidFDeriv p.G1.M p.G1.B (inputG1 p g2) * (-p.wG2G1)) - p.wG2E * 1 =
        pallidalInputEDeriv p g2 := by
      unfold pallidalInputEDeriv; ring
    rwa [hval] at hsub
  · intro hle g2
    unfold pallidalInputEDeriv
    have hfp : sigmoidFDeriv p.G1.M p.G1.B (inputG1 p g2) ≤ 1 :=
      (gainParabola_bounds p.G1.hM_pos
        (sigmoidF_pos p.G1.hB_pos p.G1.hB_lt_M _)
        (sigmoidF_lt_M p.G1.hB_pos p.G1.hB_lt_M _)).2
    have hprod_pos : 0 < p.wG1E * p.wG2G1 := mul_pos p.hwG1E p.hwG2G1
    nlinarith
  · intro hgt r g2 g1
    have hr1 : 1 < r := (one_lt_div p.hwG2E).mpr hgt
    have hr_pos : 0 < r := by linarith
    have hg1_pos : 0 < g1 := sigmoidF_pos p.G1.hB_pos p.G1.hB_lt_M _
    have hg1_lt : g1 < p.G1.M := sigmoidF_lt_M p.G1.hB_pos p.G1.hB_lt_M _
    have hrew : pallidalInputEDeriv p g2 = p.wG2E * (gpeLoopGain p.G1.M r g1 - 1) := by
      unfold pallidalInputEDeriv gpeLoopGain sigmoidFDeriv gainParabola
      dsimp [r, g1]
      field_simp [ne_of_gt p.hwG2E]
    constructor
    · rw [hrew, mul_pos_iff_of_pos_left p.hwG2E, sub_pos,
        gpeLoopGain_gt_iff_adr_window p.G1.hM_pos hr_pos hg1_pos hg1_lt]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hr1, h.1, h.2⟩⟩
    · rw [hrew, mul_neg_iff, sub_neg]
      have hpos_iff : (0 < p.wG2E ∧ gpeLoopGain p.G1.M r g1 < 1) ∨
          (p.wG2E < 0 ∧ 0 < gpeLoopGain p.G1.M r g1 - 1) ↔
          gpeLoopGain p.G1.M r g1 < 1 := by
        constructor
        · rintro (⟨_, h⟩ | ⟨hneg, _⟩)
          · exact h
          · linarith [p.hwG2E]
        · intro h; exact Or.inl ⟨p.hwG2E, h⟩
      rw [hpos_iff]
      -- Equivalent to g1 outside [adrCritLow, adrCritHigh]
      have hrad0 : 0 < 1 - 1 / r := by
        have : 1 / r < 1 := (div_lt_one hr_pos).mpr hr1
        linarith
      unfold gpeLoopGain gainParabola adrCritLow adrCritHigh
      have hM2 : 0 < p.G1.M ^ 2 := sq_pos_of_pos p.G1.hM_pos
      have hlt_sq : r * (4 * g1 * (p.G1.M - g1) / p.G1.M ^ 2) < 1 ↔
          (p.G1.M * Real.sqrt (1 - 1 / r)) ^ 2 < (2 * g1 - p.G1.M) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hrad0)]
        have h1 : r * (4 * g1 * (p.G1.M - g1) / p.G1.M ^ 2) =
            4 * r * g1 * (p.G1.M - g1) / p.G1.M ^ 2 := by ring
        rw [h1, div_lt_one hM2]
        have h2 : p.G1.M ^ 2 * (1 - 1 / r) = p.G1.M ^ 2 - p.G1.M ^ 2 / r := by ring
        rw [h2]
        constructor
        · intro h
          have hdiv : 4 * g1 * (p.G1.M - g1) < p.G1.M ^ 2 / r := by
            rw [lt_div_iff₀ hr_pos]; linarith
          linarith [show (2 * g1 - p.G1.M) ^ 2 = p.G1.M ^ 2 - 4 * g1 * (p.G1.M - g1) by ring]
        · intro h
          have hdiv : 4 * g1 * (p.G1.M - g1) < p.G1.M ^ 2 / r := by
            linarith [show (2 * g1 - p.G1.M) ^ 2 = p.G1.M ^ 2 - 4 * g1 * (p.G1.M - g1) by ring]
          rw [lt_div_iff₀ hr_pos] at hdiv
          linarith
      rw [hlt_sq]
      have hposR : 0 < p.G1.M * Real.sqrt (1 - 1 / r) := mul_pos p.G1.hM_pos (Real.sqrt_pos.mpr hrad0)
      have habs : (p.G1.M * Real.sqrt (1 - 1 / r)) ^ 2 < (2 * g1 - p.G1.M) ^ 2 ↔
          p.G1.M * Real.sqrt (1 - 1 / r) < |2 * g1 - p.G1.M| := by
        rw [← sq_abs (2 * g1 - p.G1.M)]
        constructor
        · intro h; nlinarith [abs_nonneg (2 * g1 - p.G1.M)]
        · intro h; nlinarith [abs_nonneg (2 * g1 - p.G1.M)]
      rw [habs, lt_abs]
      constructor
      · rintro (h | h)
        · right; linarith
        · left; linarith
      · rintro (h | h)
        · right; linarith
        · left; linarith
  · intro w₁ w₂ g₁ g₂ hw₁ hw12 hg₁ hg₂
    have hg1_pos : 0 < g₁ := by rw [← hg₁]; exact sigmoidF_pos p.G2.hB_pos p.G2.hB_lt_M _
    by_contra hge; push Not at hge
    have hin : -w₂ * g₂ + extInputG2 p < -w₁ * g₁ + extInputG2 p := by nlinarith
    have hF := sigmoidF_strictMono p.G2.hB_pos p.G2.hB_lt_M hin
    rw [hg₁, hg₂] at hF
    linarith
  · intro wS₁ wS₂ g₁ g₂ hwS hg₁ hg₂
    by_contra hge; push Not at hge
    have hin : -p.wG2G2 * g₁ + (wS₁ * p.S - p.wXG2 * p.Str) <
        -p.wG2G2 * g₂ + (wS₂ * p.S - p.wXG2 * p.Str) := by
      have : wS₁ * p.S < wS₂ * p.S := mul_lt_mul_of_pos_right hwS p.hS_pos
      nlinarith [p.hwG2G2]
    have hF := sigmoidF_strictMono p.G2.hB_pos p.G2.hB_lt_M hin
    rw [hg₁, hg₂] at hF
    linarith
  · intro wX₁ wX₂ g₁ g₂ hwX hg₁ hg₂
    by_contra hge; push Not at hge
    have hin : -p.wG2G2 * g₂ + (p.wSG2 * p.S - wX₂ * p.Str) <
        -p.wG2G2 * g₁ + (p.wSG2 * p.S - wX₁ * p.Str) := by
      have : wX₁ * p.Str < wX₂ * p.Str := mul_lt_mul_of_pos_right hwX p.hStr_pos
      nlinarith [p.hwG2G2]
    have hF := sigmoidF_strictMono p.G2.hB_pos p.G2.hB_lt_M hin
    rw [hg₁, hg₂] at hF
    linarith
  · unfold witnessTable12; norm_num

/-! ### Theorem 6: Refutation of Upper "Bidirectional Hopf Bifurcation" in `w_G2G2` (Erratum 1) -/

/-- **Theorem 6 (Erratum 1 — Substantive Refutation of Fig. 8B & Conclusion)**:
    Contrary to Xu et al. (2024)'s claim that increasing the GPe self-feedback weight `w_G2G2`
    causes a "bidirectional Hopf bifurcation" returning the system to equilibrium stability:
    For EVERY positive parameter choice `(0 < B < M, c2 : ℝ)`:
    (1) As `w_G2G2` increases (`0 < w₁ < w₂`), `G2*` strictly decreases (`g₂ < g₁`), YET the
        total self-inhibitory drive strictly increases (`w₁ g₁ < w₂ g₂`), AND the GPe loop gain
        `k1(w) = (4/M^2) w g (M - g)` is **strictly increasing on ALL of `(0, ∞)`**!
    (2) The exact implicit derivative `dk1/dw = (4 g(M-g)/M^2) · (M^2 + 4 g^2 w)/(M^2 + 4 w g(M-g))`
        is strictly positive at every `(w, g) ∈ (0, ∞) × (0, M)`.
    (3) `k1(w)` diverges to `+∞` as `w → +∞` (for every target `K`, there exists `w₀ > 0` such
        that `k1(w) > K` for all `w ≥ w₀`).
    (4) For EVERY fixed delay `T > 0` and `τ > 0`, GPe self-inhibition undergoes strictly
        **unidirectional** instability: once `T/τ > T_1(k1(w₁))` holds at `w₁`, it continues
        to hold for EVERY `w₂ > w₁`, and there ALWAYS exists `w₀ > 0` above which `k1(w) > 1`
        and `T/τ > T_1(k1(w))` hold permanently (NO second Hopf bifurcation ever occurs!). -/
theorem solution_refutation_wG2G2_bidirectional_hopf
    {M B : ℝ} (hB : 0 < B) (hBM : B < M) (c2 : ℝ) :
    -- (1) Global strict monotonicity of g (decreasing), w*g (increasing), and k1 (increasing)
    (∀ w₁ w₂ g₁ g₂ : ℝ, 0 < w₁ → w₁ < w₂ →
      sigmoidF M B (-w₁ * g₁ + c2) = g₁ →
      sigmoidF M B (-w₂ * g₂ + c2) = g₂ →
      0 < g₂ ∧ g₂ < g₁ ∧ g₁ < M ∧ w₁ * g₁ < w₂ * g₂ ∧
      gpeLoopGain M w₁ g₁ < gpeLoopGain M w₂ g₂) ∧
    -- (2) Exact implicit derivative formula is strictly positive everywhere
    (∀ w g : ℝ, 0 < w → 0 < g → g < M → 0 < gpeLoopGainImplicitDeriv M w g) ∧
    -- (3) Unbounded divergence k1(w) → +∞ as w → +∞
    (∀ K : ℝ, ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w g : ℝ, w₀ ≤ w →
      sigmoidF M B (-w * g + c2) = g → K < gpeLoopGain M w g) ∧
    -- (4) No upper re-stabilizing Hopf bifurcation: permanent instability above threshold
    (∀ T tau : ℝ, 0 < T → 0 < tau →
      (∀ w₁ w₂ g₁ g₂ : ℝ, 0 < w₁ → w₁ < w₂ →
        sigmoidF M B (-w₁ * g₁ + c2) = g₁ →
        sigmoidF M B (-w₂ * g₂ + c2) = g₂ →
        1 < gpeLoopGain M w₁ g₁ →
        hopfDelay1 (gpeLoopGain M w₁ g₁) < T / tau →
        1 < gpeLoopGain M w₂ g₂ ∧ hopfDelay1 (gpeLoopGain M w₂ g₂) < T / tau) ∧
      (∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w g : ℝ, w₀ ≤ w →
        sigmoidF M B (-w * g + c2) = g →
        1 < gpeLoopGain M w g ∧ hopfDelay1 (gpeLoopGain M w g) < T / tau)) := by
  have hM : 0 < M := lt_trans hB hBM
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  -- Core step (1) as reusable local lemma
  have hstep1 : ∀ w₁ w₂ g₁ g₂ : ℝ, 0 < w₁ → w₁ < w₂ →
      sigmoidF M B (-w₁ * g₁ + c2) = g₁ →
      sigmoidF M B (-w₂ * g₂ + c2) = g₂ →
      0 < g₂ ∧ g₂ < g₁ ∧ g₁ < M ∧ w₁ * g₁ < w₂ * g₂ ∧
      gpeLoopGain M w₁ g₁ < gpeLoopGain M w₂ g₂ := by
    intro w₁ w₂ g₁ g₂ hw₁ hw12 hg₁ hg₂
    have hg1_pos : 0 < g₁ := by rw [← hg₁]; exact sigmoidF_pos hB hBM _
    have hg1_lt : g₁ < M := by rw [← hg₁]; exact sigmoidF_lt_M hB hBM _
    have hg2_pos : 0 < g₂ := by rw [← hg₂]; exact sigmoidF_pos hB hBM _
    have hg21 : g₂ < g₁ := by
      by_contra hge; push Not at hge
      have hin : -w₂ * g₂ + c2 < -w₁ * g₁ + c2 := by nlinarith
      have hF := sigmoidF_strictMono hB hBM hin
      rw [hg₁, hg₂] at hF
      linarith
    have hwg : w₁ * g₁ < w₂ * g₂ := by
      by_contra hle; push Not at hle
      have hin : -w₁ * g₁ + c2 ≤ -w₂ * g₂ + c2 := by linarith
      have hF := (sigmoidF_strictMono hB hBM).monotone hin
      rw [hg₁, hg₂] at hF
      linarith
    have hMg : 0 < M - g₁ ∧ M - g₁ < M - g₂ := ⟨by linarith, by linarith⟩
    have hk12 : gpeLoopGain M w₁ g₁ < gpeLoopGain M w₂ g₂ := by
      unfold gpeLoopGain gainParabola
      have h1 : w₁ * (4 * g₁ * (M - g₁) / M ^ 2) = (4 / M ^ 2) * ((w₁ * g₁) * (M - g₁)) := by ring
      have h2 : w₂ * (4 * g₂ * (M - g₂) / M ^ 2) = (4 / M ^ 2) * ((w₂ * g₂) * (M - g₂)) := by ring
      rw [h1, h2]
      apply mul_lt_mul_of_pos_left _ (div_pos (by norm_num) hM2)
      have hprod : (w₁ * g₁) * (M - g₁) < (w₂ * g₂) * (M - g₂) :=
        mul_lt_mul'' hwg hMg.2 (le_of_lt (mul_pos hw₁ hg1_pos)) (le_of_lt hMg.1)
      exact hprod
    exact ⟨hg2_pos, hg21, hg1_lt, hwg, hk12⟩
  -- Core step (3) as reusable local lemma
  have hstep3 : ∀ K : ℝ, ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w g : ℝ, w₀ ≤ w →
      sigmoidF M B (-w * g + c2) = g → K < gpeLoopGain M w g := by
    intro K
    -- Choose u large enough that (i) 2*u/M > K and (ii) F(-u + c2) < M/2
    let uInf : ℝ := (M / 4) * Real.log ((M - B) / B)
    let u : ℝ := max (max 1 (M * (max K 0 + 1) / 2)) (c2 - uInf + 1)
    have hu_pos : 0 < u := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (le_max_left _ _))
    have hu_K : M * (max K 0 + 1) / 2 ≤ u := le_trans (le_max_right _ _) (le_max_left _ _)
    have hu_inf : c2 - uInf + 1 ≤ u := le_max_right _ _
    let g₀ : ℝ := sigmoidF M B (-u + c2)
    have hg₀_pos : 0 < g₀ := sigmoidF_pos hB hBM (-u + c2)
    have hg₀_lt_half : g₀ < M / 2 := by
      have hin : -u + c2 < uInf := by linarith
      have hF := sigmoidF_strictMono hB hBM hin
      rwa [sigmoidF_at_inflection hB hBM] at hF
    let w₀ : ℝ := u / g₀
    have hw₀_pos : 0 < w₀ := div_pos hu_pos hg₀_pos
    have hg₀_fp : sigmoidF M B (-w₀ * g₀ + c2) = g₀ := by
      have : -w₀ * g₀ + c2 = -u + c2 := by dsimp [w₀]; field_simp [ne_of_gt hg₀_pos]
      rw [this]
    have hk₀ : K < gpeLoopGain M w₀ g₀ := by
      unfold gpeLoopGain gainParabola
      have hwg0 : w₀ * g₀ = u := div_mul_cancel₀ u (ne_of_gt hg₀_pos)
      have hrew : w₀ * (4 * g₀ * (M - g₀) / M ^ 2) = 4 * u * (M - g₀) / M ^ 2 := by
        calc w₀ * (4 * g₀ * (M - g₀) / M ^ 2) = 4 * (w₀ * g₀) * (M - g₀) / M ^ 2 := by ring
          _ = 4 * u * (M - g₀) / M ^ 2 := by rw [hwg0]
      rw [hrew]
      have hhalf : M / 2 < M - g₀ := by linarith
      have hgt1 : 2 * u / M < 4 * u * (M - g₀) / M ^ 2 := by
        rw [div_lt_div_iff₀ hM hM2]
        have huM : 0 < u * M := mul_pos hu_pos hM
        nlinarith
      have hK_le : K < 2 * u / M := by
        have hMne : M ≠ 0 := ne_of_gt hM
        have : max K 0 + 1 ≤ 2 * u / M := by
          rw [le_div_iff₀ hM]; linarith
        linarith [le_max_left K 0]
      linarith
    refine ⟨w₀, hw₀_pos, ?_⟩
    intro w g hle hg
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rcases existsUnique_gpe_fixedPoint hB hBM hw₀_pos c2 with ⟨_, _, huniq⟩
      have heq : g = g₀ := (huniq g hg).trans (huniq g₀ hg₀_fp).symm
      rw [heq]
      exact hk₀
    · exact lt_trans hk₀ (hstep1 w₀ w g₀ g hw₀_pos hlt hg₀_fp hg).2.2.2.2
  refine ⟨hstep1, ?_, hstep3, ?_⟩
  · intro w g hw hg0 hgM
    unfold gpeLoopGainImplicitDeriv
    have h1 : 0 < 4 * g * (M - g) / M ^ 2 :=
      div_pos (mul_pos (mul_pos (by norm_num) hg0) (sub_pos.mpr hgM)) hM2
    have h2 : 0 < M ^ 2 + 4 * g ^ 2 * w := by positivity
    have h3 : 0 < M ^ 2 + 4 * w * g * (M - g) := by
      have : 0 < 4 * w * g * (M - g) := by
        exact mul_pos (mul_pos (mul_pos (by norm_num) hw) hg0) (sub_pos.mpr hgM)
      linarith
    exact mul_pos h1 (div_pos h2 h3)
  · intro T tau hT htau
    constructor
    · intro w₁ w₂ g₁ g₂ hw₁ hw12 hg₁ hg₂ hk₁ hT₁
      have hk12 := (hstep1 w₁ w₂ g₁ g₂ hw₁ hw12 hg₁ hg₂).2.2.2.2
      have hk₂ : 1 < gpeLoopGain M w₂ g₂ := lt_trans hk₁ hk12
      exact ⟨hk₂, lt_trans (hopfDelay1_strictAnti hk₁ hk12) hT₁⟩
    · -- Pick K = max 2 (1 + π * tau / T) so that π / √(K^2 - 1) < T / tau
      let K : ℝ := max 2 (1 + Real.pi * tau / T)
      rcases hstep3 K with ⟨w₀, hw₀, hw_bound⟩
      refine ⟨w₀, hw₀, ?_⟩
      intro w g hle hg
      have hkK : K < gpeLoopGain M w g := hw_bound w g hle hg
      have hk2 : 2 < gpeLoopGain M w g := lt_of_le_of_lt (le_max_left _ _) hkK
      have hk1 : 1 < gpeLoopGain M w g := by linarith
      have hkPi : 1 + Real.pi * tau / T < gpeLoopGain M w g :=
        lt_of_le_of_lt (le_max_right _ _) hkK
      have hsq_pos : 0 < Real.sqrt ((gpeLoopGain M w g) ^ 2 - 1) :=
        Real.sqrt_pos.mpr (by nlinarith)
      have hT1_ub : hopfDelay1 (gpeLoopGain M w g) <
          Real.pi / Real.sqrt ((gpeLoopGain M w g) ^ 2 - 1) := by
        unfold hopfDelay1
        have harccos_pos : 0 < Real.arccos (1 / gpeLoopGain M w g) := by
          have : Real.arccos 1 < Real.arccos (1 / gpeLoopGain M w g) :=
            Real.arccos_lt_arccos (by linarith [div_pos one_pos (by linarith : 0 < gpeLoopGain M w g)])
              ((div_lt_one (by linarith)).mpr hk1) (le_refl 1)
          rwa [Real.arccos_one] at this
        exact div_lt_div_of_pos_right (by linarith) hsq_pos
      have hratio : Real.pi * tau / T < Real.sqrt ((gpeLoopGain M w g) ^ 2 - 1) := by
        have hpos : 0 < Real.pi * tau / T := by positivity
        have hsq : (Real.pi * tau / T) ^ 2 < (gpeLoopGain M w g) ^ 2 - 1 := by
          nlinarith
        rw [← Real.sqrt_sq (le_of_lt hpos)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      have hlt : Real.pi / Real.sqrt ((gpeLoopGain M w g) ^ 2 - 1) < T / tau := by
        rw [div_lt_div_iff₀ hsq_pos htau]
        have h1 := (div_lt_iff₀ hT).mp hratio
        linarith
      exact ⟨hk1, lt_trans hT1_ub hlt⟩

/-! ### Theorem 7: Verbatim MathML Errata Audit & Heterogeneous Table 1 Spectral Error Bounds -/

private lemma hopfOmegaHet_spec {k2 tauE tauI : ℝ} (hk2 : 1 < k2) (hE : 0 < tauE) (hI : 0 < tauI) :
    0 < hopfOmegaHet k2 tauE tauI ∧
    (1 + tauE ^ 2 * (hopfOmegaHet k2 tauE tauI) ^ 2) *
      (1 + tauI ^ 2 * (hopfOmegaHet k2 tauE tauI) ^ 2) = k2 ^ 2 := by
  let a : ℝ := (tauE * tauI) ^ 2
  let b : ℝ := tauE ^ 2 + tauI ^ 2
  have ha : 0 < a := sq_pos_of_pos (mul_pos hE hI)
  have hb : 0 < b := add_pos (sq_pos_of_pos hE) (sq_pos_of_pos hI)
  have hdisc_gt : b ^ 2 < b ^ 2 + 4 * a * (k2 ^ 2 - 1) := by
    have hk2_sq : 0 < k2 ^ 2 - 1 := by nlinarith
    have : 0 < 4 * a * (k2 ^ 2 - 1) := mul_pos (mul_pos (by norm_num) ha) hk2_sq
    linarith
  have hsq_gt : b < Real.sqrt (b ^ 2 + 4 * a * (k2 ^ 2 - 1)) :=
    calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq (le_of_lt hb)).symm
      _ < Real.sqrt (b ^ 2 + 4 * a * (k2 ^ 2 - 1)) := Real.sqrt_lt_sqrt (sq_nonneg b) hdisc_gt
  have hw2_pos : 0 < (-b + Real.sqrt (b ^ 2 + 4 * a * (k2 ^ 2 - 1))) / (2 * a) :=
    div_pos (by linarith) (by linarith)
  have hw_pos : 0 < hopfOmegaHet k2 tauE tauI := Real.sqrt_pos.mpr hw2_pos
  have hw2 : (hopfOmegaHet k2 tauE tauI) ^ 2 =
      (-b + Real.sqrt (b ^ 2 + 4 * a * (k2 ^ 2 - 1))) / (2 * a) :=
    Real.sq_sqrt (le_of_lt hw2_pos)
  refine ⟨hw_pos, ?_⟩
  have hquad : a * ((hopfOmegaHet k2 tauE tauI) ^ 2) ^ 2 +
      b * (hopfOmegaHet k2 tauE tauI) ^ 2 = k2 ^ 2 - 1 := by
    rw [hw2]
    set D : ℝ := Real.sqrt (b ^ 2 + 4 * a * (k2 ^ 2 - 1))
    have hD2 : D ^ 2 = b ^ 2 + 4 * a * (k2 ^ 2 - 1) :=
      Real.sq_sqrt (by linarith [sq_nonneg b])
    have hane : a ≠ 0 := ne_of_gt ha
    calc a * ((-b + D) / (2 * a)) ^ 2 + b * ((-b + D) / (2 * a))
        = (D ^ 2 - b ^ 2) / (4 * a) := by field_simp [hane]; ring
      _ = (4 * a * (k2 ^ 2 - 1)) / (4 * a) := by rw [hD2]; ring_nf
      _ = k2 ^ 2 - 1 := by field_simp [hane]
  have hexpand : (1 + tauE ^ 2 * (hopfOmegaHet k2 tauE tauI) ^ 2) *
      (1 + tauI ^ 2 * (hopfOmegaHet k2 tauE tauI) ^ 2) =
      1 + b * (hopfOmegaHet k2 tauE tauI) ^ 2 + a * ((hopfOmegaHet k2 tauE tauI) ^ 2) ^ 2 := by
    dsimp [a, b]; ring
  rw [hexpand]
  linarith

/-- **Theorem 7 (Errata 2 & 3 — Verbatim MathML Audit of Eqs. 15-22, 47, 50-55 & Table 1
    Heterogeneous Time-Constant Spectral Bounds)**:
    (1) **Erratum 2a (Eqs. 15, 17, 19)**: For `f(t) = exp(-α t)` (`α > 0, α ≠ 1`), time-domain
        `f(0) = 1 ≠ 1/α = F(0)`, refuting Eq. (17)'s `s F(s) - F(0)`; and for any constant
        nonzero DDE history `c ≠ 0` on `[-T, 0]`, the Laplace shift remainder
        `c (1 - exp(-sT)) / s` is nonzero for every `s > 0, T > 0` (proving Eq. (19)'s point
        condition `X(0) = 0` is insufficient for Eq. (15)).
    (2) **Erratum 2b (Eqs. 20 & 47)**: For every `s ∈ ℂ`, `tau > 0`, `w_G2G1 > 0`, `fG1 > 0`,
        the matrix `sI + A_1 e^{-sT} + B` has nonzero `(0, 1)` entry and hence is NEVER `0`.
    (3) **Erratum 2c (Eq. 22 raw MathML `M130`)**: Misplacing `e^{-sT}` outside the `(3,3)-(3,4)`
        sub-row alters the cortical determinant factor by `(s + 1/τ)^2 (e^{-sT} - 1) ≠ 0`.
    (4) **Erratum 2d (Eqs. 50-53)**: `F'_X(0) ≤ 1 < B_X = F_X(0)` for all four Table 1 nuclei
        (refuting the missing derivative prime in Eqs. 50-53), and `F_G1(0) = 22.13 ≠ 19.61 = F_G2(0)`
        (refuting the shared `F_G` notation in Eqs. 50-51).
    (5) **Erratum 3 (Table 1 heterogeneous `τ_X` vs. homogeneous `τ = 0.0172 s`)**: Proves the
        exact heterogeneous cortical E-I frequency bracket
        `√(k2 - 1)/max(τ_E, τ_I) ≤ ω_het ≤ √(k2 - 1)/√(τ_E τ_I)` (strict `<` when `τ_E ≠ τ_I`),
        exact phase excess `arccos(1 - 2/k2) ≤ φ_het`, delay lower bound
        `√(τ_E τ_I) T_2(k2) ≤ T_het`, and proves that at Table 1 (`τ_E = 12.17 ms, τ_I = 14.68 ms`
        vs. `τ_hom = 17.2 ms`), `ω_het ≥ (430/367) ω_hom > 1.1716 ω_hom` for EVERY `k2 > 1`! -/
theorem solution_published_errata_audit_and_heterogeneous_tau_bounds :
    -- (1) Erratum 2a: Eq. (17) F(0) vs. f(0) and Eqs. (15)/(19) DDE history remainder
    (∀ α : ℝ, 0 < α → α ≠ 1 → (1 : ℝ) ≠ 1 / α) ∧
    (∀ c s T : ℝ, c ≠ 0 → 0 < s → 0 < T → c * (1 - Real.exp (-s * T)) / s ≠ 0) ∧
    -- (2) Erratum 2b: Eqs. (20) and (47) matrix-equals-zero equations have NO complex solution
    (∀ tau T fG1 fG2 fE fI wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI : ℝ,
      0 < tau → 0 < fG1 → 0 < wG2G1 → ∀ s : ℂ,
      charMatHom tau T fG1 fG2 fE fI wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI s ≠ 0) ∧
    -- (3) Erratum 2c: Eq. (22) verbatim MathML M130 determinant discrepancy
    (∀ tau T wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI : ℝ, ∀ s : ℂ,
      Matrix.det (charMatEq22Verbatim tau T wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI s) -
        delta1Hom tau T wG2G2 s * delta2Hom tau T (wEI * wIE) s =
        delta1Hom tau T wG2G2 s * ((s + (tau : ℂ)⁻¹) ^ 2 * (Complex.exp (-s * (T : ℂ)) - 1))) ∧
    -- (4) Erratum 2d: Eqs. (50)-(53) F'_X ≠ F_X for all Table 1 nuclei and F_G1 ≠ F_G2
    (sigmoidFDeriv witnessTable12.G1.M witnessTable12.G1.B 0 <
        sigmoidF witnessTable12.G1.M witnessTable12.G1.B 0 ∧
      sigmoidFDeriv witnessTable12.G2.M witnessTable12.G2.B 0 <
        sigmoidF witnessTable12.G2.M witnessTable12.G2.B 0 ∧
      sigmoidFDeriv witnessTable12.E.M witnessTable12.E.B 0 <
        sigmoidF witnessTable12.E.M witnessTable12.E.B 0 ∧
      sigmoidFDeriv witnessTable12.I.M witnessTable12.I.B 0 <
        sigmoidF witnessTable12.I.M witnessTable12.I.B 0 ∧
      sigmoidF witnessTable12.G1.M witnessTable12.G1.B 0 ≠
        sigmoidF witnessTable12.G2.M witnessTable12.G2.B 0) ∧
    -- (5) Erratum 3: Exact heterogeneous cortical E-I spectral bounds & Table 1 >17.16% shift
    (∀ k2 tauE tauI : ℝ, 1 < k2 → 0 < tauE → 0 < tauI →
      0 < hopfOmegaHet k2 tauE tauI ∧
      (1 + tauE ^ 2 * (hopfOmegaHet k2 tauE tauI) ^ 2) *
        (1 + tauI ^ 2 * (hopfOmegaHet k2 tauE tauI) ^ 2) = k2 ^ 2 ∧
      Real.sqrt (k2 - 1) / max tauE tauI ≤ hopfOmegaHet k2 tauE tauI ∧
      hopfOmegaHet k2 tauE tauI ≤ Real.sqrt (k2 - 1) / Real.sqrt (tauE * tauI) ∧
      (tauE ≠ tauI → hopfOmegaHet k2 tauE tauI < Real.sqrt (k2 - 1) / Real.sqrt (tauE * tauI)) ∧
      Real.arccos (1 - 2 / k2) ≤ hopfPhaseHet k2 tauE tauI ∧
      Real.sqrt (tauE * tauI) * hopfDelay2 k2 ≤ hopfDelayHet k2 tauE tauI) ∧
    (∀ k2 : ℝ, 1 < k2 →
      (430 / 367 : ℝ) * (hopfFreq2 k2 / witnessTable12.tauHom) ≤
        hopfOmegaHet k2 witnessTable12.E.tau witnessTable12.I.tau) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα hne hEq
    have : α = 1 := by
      have := congr_arg (fun z => z * α) hEq
      field_simp [ne_of_gt hα] at this
      linarith
    exact hne this
  · intro c s T hc hs hT
    have hexp_lt : Real.exp (-s * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact div_ne_zero (mul_ne_zero hc (by linarith)) (ne_of_gt hs)
  · intro tau T fG1 fG2 fE fI wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI htau hfG1 hw s hzero
    have h01 := congr_fun (congr_fun hzero (0 : Fin 4)) (1 : Fin 4)
    simp only [charMatHom, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.zero_apply, Fin.isValue] at h01
    have hne : ((fG1 * wG2G1 : ℝ) : ℂ) * ((tau : ℂ))⁻¹ * Complex.exp (-s * (T : ℂ)) ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos hfG1 hw)))
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt htau))))
        (Complex.exp_ne_zero _)
    exact hne h01
  · intro tau T wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI s
    unfold charMatEq22Verbatim delta1Hom delta2Hom
    rw [det_lower_block_tri4]
    have hexp : Complex.exp (-s * (T : ℂ)) * Complex.exp (-s * (T : ℂ)) =
        Complex.exp (-(2 : ℂ) * s * (T : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hinv : ((tau : ℂ))⁻¹ * ((tau : ℂ))⁻¹ = (((tau : ℂ)) ^ 2)⁻¹ := by
      rw [sq, mul_inv_rev]
    push_cast
    calc ((s + (tau : ℂ)⁻¹) * (s + (tau : ℂ)⁻¹ + (wG2G2 : ℂ) * (tau : ℂ)⁻¹ *
            Complex.exp (-s * (T : ℂ))) -
          (wG2G1 : ℂ) * (tau : ℂ)⁻¹ * Complex.exp (-s * (T : ℂ)) * 0) *
          ((s + (tau : ℂ)⁻¹) * Complex.exp (-s * (T : ℂ)) * (s + (tau : ℂ)⁻¹) -
            (wIE : ℂ) * (tau : ℂ)⁻¹ * Complex.exp (-s * (T : ℂ)) *
            -((wEI : ℂ) * (tau : ℂ)⁻¹ * Complex.exp (-s * (T : ℂ)))) -
          (s + (tau : ℂ)⁻¹) * (s + (tau : ℂ)⁻¹ + (wG2G2 : ℂ) * (tau : ℂ)⁻¹ *
            Complex.exp (-s * (T : ℂ))) *
          ((s + (tau : ℂ)⁻¹) ^ 2 + (wEI : ℂ) * (wIE : ℂ) * ((tau : ℂ) ^ 2)⁻¹ *
            Complex.exp (-(2 : ℂ) * s * (T : ℂ)))
        = (s + (tau : ℂ)⁻¹) * (s + (tau : ℂ)⁻¹ + (wG2G2 : ℂ) * (tau : ℂ)⁻¹ *
            Complex.exp (-s * (T : ℂ))) *
          ((s + (tau : ℂ)⁻¹) ^ 2 * (Complex.exp (-s * (T : ℂ)) - 1) +
            (wEI : ℂ) * (wIE : ℂ) *
              (((tau : ℂ))⁻¹ * ((tau : ℂ))⁻¹ *
                (Complex.exp (-s * (T : ℂ)) * Complex.exp (-s * (T : ℂ))) -
               ((tau : ℂ) ^ 2)⁻¹ * Complex.exp (-(2 : ℂ) * s * (T : ℂ)))) := by ring
      _ = _ := by rw [hexp, hinv]; ring
  · have hlt_of_B : ∀ n : NucleusParams, 1 < n.B →
        sigmoidFDeriv n.M n.B 0 < sigmoidF n.M n.B 0 := by
      intro n hB1
      have hle : sigmoidFDeriv n.M n.B 0 ≤ 1 :=
        (gainParabola_bounds n.hM_pos (sigmoidF_pos n.hB_pos n.hB_lt_M 0)
          (sigmoidF_lt_M n.hB_pos n.hB_lt_M 0)).2
      rw [sigmoidF_zero n.hB_pos n.hB_lt_M]
      linarith
    refine ⟨hlt_of_B witnessTable12.G1 (by unfold witnessTable12; norm_num),
      hlt_of_B witnessTable12.G2 (by unfold witnessTable12; norm_num),
      hlt_of_B witnessTable12.E (by unfold witnessTable12; norm_num),
      hlt_of_B witnessTable12.I (by unfold witnessTable12; norm_num), ?_⟩
    rw [sigmoidF_zero witnessTable12.G1.hB_pos witnessTable12.G1.hB_lt_M,
      sigmoidF_zero witnessTable12.G2.hB_pos witnessTable12.G2.hB_lt_M]
    unfold witnessTable12
    norm_num
  · intro k2 tauE tauI hk2 hE hI
    rcases hopfOmegaHet_spec hk2 hE hI with ⟨hw_pos, hprod_eq⟩
    set w := hopfOmegaHet k2 tauE tauI
    let a := tauE * w
    let b := tauI * w
    have ha_pos : 0 < a := mul_pos hE hw_pos
    have hb_pos : 0 < b := mul_pos hI hw_pos
    have hprod_ab : (1 + a ^ 2) * (1 + b ^ 2) = k2 ^ 2 := by
      dsimp [a, b]; rw [mul_pow, mul_pow]; exact hprod_eq
    have hmax_pos : 0 < max tauE tauI := lt_of_lt_of_le hE (le_max_left _ _)
    -- Lower bound on w
    have hw_lb : Real.sqrt (k2 - 1) / max tauE tauI ≤ w := by
      have ha_le : a ≤ max tauE tauI * w := mul_le_mul_of_nonneg_right (le_max_left _ _) hw_pos.le
      have hb_le : b ≤ max tauE tauI * w := mul_le_mul_of_nonneg_right (le_max_right _ _) hw_pos.le
      have hsq_le : k2 ^ 2 ≤ (1 + (max tauE tauI * w) ^ 2) ^ 2 := by
        rw [← hprod_ab, pow_two (1 + (max tauE tauI * w) ^ 2)]
        have h1 : 1 + a ^ 2 ≤ 1 + (max tauE tauI * w) ^ 2 := by nlinarith [ha_pos, ha_le]
        have h2 : 1 + b ^ 2 ≤ 1 + (max tauE tauI * w) ^ 2 := by nlinarith [hb_pos, hb_le]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hk_le : k2 ≤ 1 + (max tauE tauI * w) ^ 2 := by nlinarith
      have hmw : Real.sqrt (k2 - 1) ≤ max tauE tauI * w := by
        rw [← Real.sqrt_sq (mul_nonneg hmax_pos.le hw_pos.le)]
        exact Real.sqrt_le_sqrt (by linarith)
      exact (div_le_iff₀ hmax_pos).mpr (by linarith)
    -- Upper bound on w (and strict when tauE ≠ tauI)
    have hab_le : a * b ≤ k2 - 1 := by
      have hdiff : (1 + a * b) ^ 2 ≤ k2 ^ 2 := by
        rw [← hprod_ab]; nlinarith [sq_nonneg (a - b)]
      nlinarith
    have hgeom_pos : 0 < Real.sqrt (tauE * tauI) := Real.sqrt_pos.mpr (mul_pos hE hI)
    have hw_ub : w ≤ Real.sqrt (k2 - 1) / Real.sqrt (tauE * tauI) := by
      have h1 : (Real.sqrt (tauE * tauI) * w) ^ 2 ≤ k2 - 1 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt (mul_pos hE hI))]
        have : tauE * tauI * w ^ 2 = a * b := by dsimp [a, b]; ring
        linarith
      have h2 : Real.sqrt (tauE * tauI) * w ≤ Real.sqrt (k2 - 1) := by
        rw [← Real.sqrt_sq (mul_nonneg hgeom_pos.le hw_pos.le)]
        exact Real.sqrt_le_sqrt h1
      exact (le_div_iff₀ hgeom_pos).mpr (by linarith)
    have hw_ub_strict : tauE ≠ tauI → w < Real.sqrt (k2 - 1) / Real.sqrt (tauE * tauI) := by
      intro hne
      have hab_ne : a - b ≠ 0 := by
        dsimp [a, b]
        intro h0
        have : (tauE - tauI) * w = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · exact hne (sub_eq_zero.mp h1)
        · exact (ne_of_gt hw_pos) h2
      have hab_lt : a * b < k2 - 1 := by
        have hdiff : (1 + a * b) ^ 2 < k2 ^ 2 := by
          rw [← hprod_ab]; nlinarith [sq_pos_of_ne_zero hab_ne]
        nlinarith
      have h1 : (Real.sqrt (tauE * tauI) * w) ^ 2 < k2 - 1 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt (mul_pos hE hI))]
        have : tauE * tauI * w ^ 2 = a * b := by dsimp [a, b]; ring
        linarith
      have h2 : Real.sqrt (tauE * tauI) * w < Real.sqrt (k2 - 1) := by
        rw [← Real.sqrt_sq (mul_nonneg hgeom_pos.le hw_pos.le)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
      exact (lt_div_iff₀ hgeom_pos).mpr (by linarith)
    -- Phase lower bound via cos(phi_het) = (a*b - 1) / k2 ≤ 1 - 2/k2
    have hphi_lb : Real.arccos (1 - 2 / k2) ≤ hopfPhaseHet k2 tauE tauI := by
      have hφ_eq : hopfPhaseHet k2 tauE tauI = Real.pi - (Real.arctan a + Real.arctan b) := by
        unfold hopfPhaseHet; dsimp [a, b, w]; ring
      have hα0 : 0 < Real.arctan a := Real.arctan_pos.mpr ha_pos
      have hβ0 : 0 < Real.arctan b := Real.arctan_pos.mpr hb_pos
      have hα1 : Real.arctan a < Real.pi / 2 := Real.arctan_lt_pi_div_two a
      have hβ1 : Real.arctan b < Real.pi / 2 := Real.arctan_lt_pi_div_two b
      have hφ_in : hopfPhaseHet k2 tauE tauI ∈ Set.Icc (0 : ℝ) Real.pi := by
        rw [hφ_eq]; exact ⟨by linarith, by linarith⟩
      have hcos_φ : Real.cos (hopfPhaseHet k2 tauE tauI) = (a * b - 1) / k2 := by
        rw [hφ_eq, Real.cos_pi_sub, Real.cos_add, Real.cos_arctan, Real.cos_arctan,
          Real.sin_arctan, Real.sin_arctan]
        have hsq_prod : Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2) = k2 := by
          rw [← Real.sqrt_mul (by positivity), hprod_ab, Real.sqrt_sq (by linarith)]
        have hs1 : Real.sqrt (1 + a ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        have hs2 : Real.sqrt (1 + b ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        rw [← hsq_prod]
        field_simp [hs1, hs2]
        ring
      have hcos_le : Real.cos (hopfPhaseHet k2 tauE tauI) ≤ 1 - 2 / k2 := by
        rw [hcos_φ]
        have : 1 - 2 / k2 = (k2 - 2) / k2 := by field_simp [ne_of_gt (by linarith : 0 < k2)]
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      have := Real.arccos_le_arccos hcos_le
      rwa [Real.arccos_cos hφ_in.1 hφ_in.2] at this
    -- Delay lower bound T_het ≥ sqrt(tauE * tauI) * T_2(k2)
    have hT_lb : Real.sqrt (tauE * tauI) * hopfDelay2 k2 ≤ hopfDelayHet k2 tauE tauI := by
      unfold hopfDelayHet hopfDelay2
      have hsqk : 0 < Real.sqrt (k2 - 1) := Real.sqrt_pos.mpr (by linarith)
      have harc_nn : 0 ≤ Real.arccos (1 - 2 / k2) := Real.arccos_nonneg _
      have hrew : Real.sqrt (tauE * tauI) * (Real.arccos (1 - 2 / k2) / (2 * Real.sqrt (k2 - 1))) =
          Real.arccos (1 - 2 / k2) / (2 * (Real.sqrt (k2 - 1) / Real.sqrt (tauE * tauI))) := by
        field_simp [ne_of_gt hgeom_pos, ne_of_gt hsqk]
      rw [hrew]
      calc Real.arccos (1 - 2 / k2) / (2 * (Real.sqrt (k2 - 1) / Real.sqrt (tauE * tauI)))
          ≤ Real.arccos (1 - 2 / k2) / (2 * w) := by
            rcases eq_or_lt_of_le harc_nn with h0 | hpos
            · rw [← h0, zero_div, zero_div]
            · exact div_le_div_of_nonneg_left harc_nn (by linarith) (by linarith)
        _ ≤ hopfPhaseHet k2 tauE tauI / (2 * w) :=
            div_le_div_of_nonneg_right hphi_lb (by linarith)
    exact ⟨hw_pos, hprod_eq, hw_lb, hw_ub, hw_ub_strict, hphi_lb, hT_lb⟩
  · intro k2 hk2
    have hE := witnessTable12.E.htau_pos
    have hI := witnessTable12.I.htau_pos
    rcases hopfOmegaHet_spec hk2 hE hI with ⟨hw_pos, hprod_eq⟩
    have hmax : max witnessTable12.E.tau witnessTable12.I.tau = 1468 / 100000 := by
      unfold witnessTable12
      norm_num
    have hmax_pos : 0 < max witnessTable12.E.tau witnessTable12.I.tau := by rw [hmax]; norm_num
    have hlb : Real.sqrt (k2 - 1) / max witnessTable12.E.tau witnessTable12.I.tau ≤
        hopfOmegaHet k2 witnessTable12.E.tau witnessTable12.I.tau := by
      set w := hopfOmegaHet k2 witnessTable12.E.tau witnessTable12.I.tau
      have ha_le : witnessTable12.E.tau * w ≤ max witnessTable12.E.tau witnessTable12.I.tau * w :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hw_pos.le
      have hb_le : witnessTable12.I.tau * w ≤ max witnessTable12.E.tau witnessTable12.I.tau * w :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hw_pos.le
      have hsq_le : k2 ^ 2 ≤ (1 + (max witnessTable12.E.tau witnessTable12.I.tau * w) ^ 2) ^ 2 := by
        rw [← hprod_eq, pow_two (1 + (max witnessTable12.E.tau witnessTable12.I.tau * w) ^ 2)]
        have ha_pos : 0 < witnessTable12.E.tau * w := mul_pos hE hw_pos
        have hb_pos : 0 < witnessTable12.I.tau * w := mul_pos hI hw_pos
        have h1 : 1 + witnessTable12.E.tau ^ 2 * w ^ 2 ≤
            1 + (max witnessTable12.E.tau witnessTable12.I.tau * w) ^ 2 := by
          have : (witnessTable12.E.tau * w) ^ 2 ≤
              (max witnessTable12.E.tau witnessTable12.I.tau * w) ^ 2 := by nlinarith
          rw [mul_pow] at this
          linarith
        have h2 : 1 + witnessTable12.I.tau ^ 2 * w ^ 2 ≤
            1 + (max witnessTable12.E.tau witnessTable12.I.tau * w) ^ 2 := by
          have : (witnessTable12.I.tau * w) ^ 2 ≤
              (max witnessTable12.E.tau witnessTable12.I.tau * w) ^ 2 := by nlinarith
          rw [mul_pow] at this
          linarith
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hk_le : k2 ≤ 1 + (max witnessTable12.E.tau witnessTable12.I.tau * w) ^ 2 := by nlinarith
      have hmw : Real.sqrt (k2 - 1) ≤ max witnessTable12.E.tau witnessTable12.I.tau * w := by
        rw [← Real.sqrt_sq (mul_nonneg hmax_pos.le hw_pos.le)]
        exact Real.sqrt_le_sqrt (by linarith)
      exact (div_le_iff₀ hmax_pos).mpr (by linarith)
    have hcoeff : (430 / 367 : ℝ) * (hopfFreq2 k2 / witnessTable12.tauHom) =
        Real.sqrt (k2 - 1) / max witnessTable12.E.tau witnessTable12.I.tau := by
      rw [hmax]
      unfold hopfFreq2 witnessTable12
      ring
    rw [hcoeff]
    exact hlb

end

end BioProblems.ParkinsonCortexBasalGangliaBeta
