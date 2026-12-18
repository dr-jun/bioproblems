import BioProblems.Statements.SpinyStellateEpilepsyNeuralMass
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Formal Proofs for The Critical Modulatory Role of Spiny Stellate Cells in Seizure Onset

Machine-verified Lean 4.33.1 + Mathlib proofs for the 6-ODE extended thalamocortical neural
mass model with spiny stellate cells (excitatory interneurons, EI) from Tabatabaee, Bahrami
& Janahmadi (2021), *Frontiers in Neuroscience* 15:743720 (`DOI:10.3389/fnins.2021.743720`,
`PMC8739215`), Eqs. (1)–(9), Fig. 1, and Table 1.
-/

namespace BioProblems.SpinyStellateEpilepsyNeuralMass

noncomputable section

/-! ### Private helper lemmas for sigmoid, row expansions, integrating factors, and Gershgorin -/

private lemma sigmoid_eq_exp_inv {eps x : ℝ} (heps : 1 < eps) :
    sigmoid eps x = (1 + Real.exp (-(Real.log eps * x)))⁻¹ := by
  have hpos : 0 < eps := by linarith only [heps]
  unfold sigmoid
  rw [one_div, Real.rpow_def_of_pos hpos (-x)]
  ring_nf

private lemma sigmoid_pos_and_lt_one {eps x : ℝ} (heps : 1 < eps) :
    0 < sigmoid eps x ∧ sigmoid eps x < 1 := by
  rw [sigmoid_eq_exp_inv heps]
  have hexp : 0 < Real.exp (-(Real.log eps * x)) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (-(Real.log eps * x)) := by linarith only [hexp]
  refine ⟨inv_pos.mpr hden, ?_⟩
  rw [inv_lt_one_iff₀]
  right
  linarith only [hexp]

private lemma sigmoid_strictMono {eps : ℝ} (heps : 1 < eps) :
    StrictMono (sigmoid eps) := by
  intro x y hxy
  rw [sigmoid_eq_exp_inv heps, sigmoid_eq_exp_inv heps]
  have hlog : 0 < Real.log eps := Real.log_pos heps
  have harg : -(Real.log eps * y) < -(Real.log eps * x) := by nlinarith only [hlog, hxy]
  have hexp : Real.exp (-(Real.log eps * y)) < Real.exp (-(Real.log eps * x)) :=
    Real.exp_lt_exp.mpr harg
  have hden_y : 0 < 1 + Real.exp (-(Real.log eps * y)) := by
    linarith only [Real.exp_pos (-(Real.log eps * y))]
  exact inv_strictAnti₀ hden_y (by linarith only [hexp])

private lemma sigmoid_hasDerivAt {eps x : ℝ} (heps : 1 < eps) :
    HasDerivAt (sigmoid eps) (sigmoidDeriv eps x) x := by
  have hfn : sigmoid eps = fun y : ℝ => (1 + Real.exp (-(Real.log eps * y)))⁻¹ := by
    ext y
    exact sigmoid_eq_exp_inv heps
  rw [hfn]
  have hlin : HasDerivAt (fun y : ℝ => -(Real.log eps * y)) (-Real.log eps) x := by
    have h1 : HasDerivAt (fun y : ℝ => Real.log eps * y) (Real.log eps) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.log eps)
    exact h1.neg
  have hexp_d : HasDerivAt (fun y : ℝ => Real.exp (-(Real.log eps * y)))
      (Real.exp (-(Real.log eps * x)) * (-Real.log eps)) x :=
    hlin.exp
  have hden_d : HasDerivAt (fun y : ℝ => 1 + Real.exp (-(Real.log eps * y)))
      (0 + Real.exp (-(Real.log eps * x)) * (-Real.log eps)) x :=
    (hasDerivAt_const x (1 : ℝ)).add hexp_d
  have hden_ne : 1 + Real.exp (-(Real.log eps * x)) ≠ 0 := by
    linarith only [Real.exp_pos (-(Real.log eps * x))]
  have hinv := hden_d.inv hden_ne
  refine hinv.congr_deriv ?_
  unfold sigmoidDeriv
  rw [sigmoid_eq_exp_inv heps]
  field_simp [hden_ne]
  ring

private lemma sigmoidDeriv_bounds {eps x : ℝ} (heps : 1 < eps) :
    0 < sigmoidDeriv eps x ∧ sigmoidDeriv eps x ≤ Real.log eps / 4 := by
  have hlog : 0 < Real.log eps := Real.log_pos heps
  have hf := sigmoid_pos_and_lt_one (x := x) heps
  unfold sigmoidDeriv
  refine ⟨mul_pos (mul_pos hlog hf.1) (sub_pos.mpr hf.2), ?_⟩
  have hsq : 0 ≤ (sigmoid eps x - 1 / 2) ^ 2 := sq_nonneg _
  have hprod : sigmoid eps x * (1 - sigmoid eps x) ≤ 1 / 4 := by linarith only [hsq]
  nlinarith only [hlog, hprod]

private lemma sigmoid_abs_sub_le_on {eps a b M x y : ℝ} (heps : 1 < eps)
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b)
    (hM : ∀ z, a ≤ z → z ≤ b → sigmoidDeriv eps z ≤ M) :
    |sigmoid eps x - sigmoid eps y| ≤ M * |x - y| := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have hcont : ContinuousOn (sigmoid eps) (Set.Icc x y) := fun z _ =>
      (sigmoid_hasDerivAt heps).continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Set.Ioo x y, HasDerivAt (sigmoid eps) (sigmoidDeriv eps z) z :=
      fun z _ => sigmoid_hasDerivAt heps
    rcases exists_hasDerivAt_eq_slope (sigmoid eps) (sigmoidDeriv eps) hlt hcont hdiff with
      ⟨c, ⟨hxc, hcy⟩, hc⟩
    have hcz : a ≤ c ∧ c ≤ b := ⟨by linarith only [hx.1, hxc], by linarith only [hcy, hy.2]⟩
    have hc_pos : 0 < sigmoidDeriv eps c := (sigmoidDeriv_bounds heps).1
    have hc_le : sigmoidDeriv eps c ≤ M := hM c hcz.1 hcz.2
    have hyx : 0 < y - x := sub_pos.mpr hlt
    have hdiff_eq : sigmoid eps y - sigmoid eps x = sigmoidDeriv eps c * (y - x) := by
      have hne : y - x ≠ 0 := ne_of_gt hyx
      field_simp [hne] at hc
      linarith only [hc]
    have habs_f : |sigmoid eps x - sigmoid eps y| = sigmoidDeriv eps c * (y - x) := by
      rw [abs_sub_comm, hdiff_eq, abs_of_pos (mul_pos hc_pos hyx)]
    have habs_x : |x - y| = y - x := by rw [abs_sub_comm, abs_of_pos hyx]
    rw [habs_f, habs_x]
    nlinarith only [hc_le, hyx]
  · subst heq
    simp
  · have hcont : ContinuousOn (sigmoid eps) (Set.Icc y x) := fun z _ =>
      (sigmoid_hasDerivAt heps).continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Set.Ioo y x, HasDerivAt (sigmoid eps) (sigmoidDeriv eps z) z :=
      fun z _ => sigmoid_hasDerivAt heps
    rcases exists_hasDerivAt_eq_slope (sigmoid eps) (sigmoidDeriv eps) hgt hcont hdiff with
      ⟨c, ⟨hyc, hcx⟩, hc⟩
    have hcz : a ≤ c ∧ c ≤ b := ⟨by linarith only [hy.1, hyc], by linarith only [hcx, hx.2]⟩
    have hc_pos : 0 < sigmoidDeriv eps c := (sigmoidDeriv_bounds heps).1
    have hc_le : sigmoidDeriv eps c ≤ M := hM c hcz.1 hcz.2
    have hxy : 0 < x - y := sub_pos.mpr hgt
    have hdiff_eq : sigmoid eps x - sigmoid eps y = sigmoidDeriv eps c * (x - y) := by
      have hne : x - y ≠ 0 := ne_of_gt hxy
      field_simp [hne] at hc
      linarith only [hc]
    have habs_f : |sigmoid eps x - sigmoid eps y| = sigmoidDeriv eps c * (x - y) := by
      rw [hdiff_eq, abs_of_pos (mul_pos hc_pos hxy)]
    have habs_x : |x - y| = x - y := abs_of_pos hxy
    rw [habs_f, habs_x]
    nlinarith only [hc_le, hxy]

private lemma sigmoid_lipschitz_global {eps x y : ℝ} (heps : 1 < eps) :
    |sigmoid eps x - sigmoid eps y| ≤ (Real.log eps / 4) * |x - y| :=
  sigmoid_abs_sub_le_on (a := min x y) (b := max x y) heps
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    (fun _ _ _ => (sigmoidDeriv_bounds heps).2)

private lemma mul_sigmoid_bounds {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s ∧ s < 1) :
    0 ≤ c * s ∧ c * s ≤ c :=
  ⟨mul_nonneg hc (le_of_lt hs.1), mul_le_of_le_one_right hc (le_of_lt hs.2)⟩

private lemma fixedPointMap_0 (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) :
    fixedPointMap P x 0 = P.h_py + P.B_Npy / P.tau1 +
      P.c_py_py * sigmoid P.eps (x 0) - P.c_i1_py * sigmoid P.eps (x 1) -
      P.c_i2_py * sigmoid P.eps (x 2) + P.c_ei_py * sigmoid P.eps (x 3) +
      P.c_tc_py * sigmoid P.eps (x 4) := by
  simp [fixedPointMap, effBias, weightMatrix, Fin.sum_univ_six]; ring

private lemma fixedPointMap_1 (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) :
    fixedPointMap P x 1 = P.h_i1 +
      P.c_py_i1 * sigmoid P.eps (x 0) - P.c_i2_i1 * sigmoid P.eps (x 2) +
      P.c_ei_i1 * sigmoid P.eps (x 3) + P.c_tc_i1 * sigmoid P.eps (x 4) := by
  simp [fixedPointMap, effBias, weightMatrix, Fin.sum_univ_six]; ring

private lemma fixedPointMap_2 (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) :
    fixedPointMap P x 2 = P.h_i2 +
      P.c_py_i2 * sigmoid P.eps (x 0) - P.c_i1_i2 * sigmoid P.eps (x 1) +
      P.c_tc_i2 * sigmoid P.eps (x 4) := by
  simp [fixedPointMap, effBias, weightMatrix, Fin.sum_univ_six]; ring

private lemma fixedPointMap_3 (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) :
    fixedPointMap P x 3 = P.h_ei +
      P.c_py_ei * sigmoid P.eps (x 0) - P.c_i1_ei * sigmoid P.eps (x 1) +
      P.c_tc_ei * sigmoid P.eps (x 4) := by
  simp [fixedPointMap, effBias, weightMatrix, Fin.sum_univ_six]; ring

private lemma fixedPointMap_4 (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) :
    fixedPointMap P x 4 = P.h_tc + P.B_Ntc / P.tau5 +
      P.c_py_tc * sigmoid P.eps (x 0) - P.c_re_tc * sigmoid P.eps (x 5) := by
  simp [fixedPointMap, effBias, weightMatrix, Fin.sum_univ_six]; ring

private lemma fixedPointMap_5 (P : ThalamoCorticalParams) (x : Fin 6 → ℝ) :
    fixedPointMap P x 5 = P.h_re +
      P.c_py_re * sigmoid P.eps (x 0) + P.c_tc_re * sigmoid P.eps (x 4) -
      P.c_re_re * sigmoid P.eps (x 5) := by
  simp [fixedPointMap, effBias, weightMatrix, Fin.sum_univ_six]; ring

private lemma exp_lower_envelope {u : ℝ → ℝ} {τ L : ℝ}
    (hdiff : ∀ t ≥ 0, ∃ d, HasDerivAt u d t ∧ τ * (L - u t) ≤ d) :
    ∀ t ≥ 0, L + (u 0 - L) * Real.exp (-τ * t) ≤ u t := by
  let g : ℝ → ℝ := fun t => Real.exp (τ * t) * (u t - L)
  have hg_deriv : ∀ t ≥ 0, ∃ dg, HasDerivAt g dg t ∧ 0 ≤ dg := by
    intro t ht
    rcases hdiff t ht with ⟨d, hdu, hd_ge⟩
    have he : HasDerivAt (fun s : ℝ => Real.exp (τ * s)) (Real.exp (τ * t) * τ) t := by
      have hlin : HasDerivAt (fun s : ℝ => τ * s) τ t := by
        simpa using (hasDerivAt_id t).const_mul τ
      exact hlin.exp
    have hsub : HasDerivAt (fun s : ℝ => u s - L) d t := by
      refine (hdu.sub (hasDerivAt_const t L)).congr_deriv ?_
      ring
    refine ⟨Real.exp (τ * t) * τ * (u t - L) + Real.exp (τ * t) * d, he.mul hsub, ?_⟩
    have hexp : 0 < Real.exp (τ * t) := Real.exp_pos _
    have hfac : Real.exp (τ * t) * τ * (u t - L) + Real.exp (τ * t) * d =
        Real.exp (τ * t) * (d - τ * (L - u t)) := by ring
    rw [hfac]
    exact mul_nonneg (le_of_lt hexp) (by linarith only [hd_ge])
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      rcases hg_deriv t ht with ⟨_, hdg, _⟩
      exact hdg.continuousAt.continuousWithinAt
    · intro t ht
      rcases hg_deriv t (interior_subset ht) with ⟨_, hdg, _⟩
      exact hdg.differentiableAt.differentiableWithinAt
    · intro t ht
      rcases hg_deriv t (interior_subset ht) with ⟨dg, hdg, hdg0⟩
      rw [hdg.deriv]
      exact hdg0
  intro t ht
  have hle : g 0 ≤ g t := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hg0 : g 0 = u 0 - L := by simp [g]
  have hgt : g t = Real.exp (τ * t) * (u t - L) := rfl
  rw [hg0, hgt] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-τ * t)))
  have hcancel : Real.exp (-τ * t) * (Real.exp (τ * t) * (u t - L)) = u t - L := by
    rw [← mul_assoc, ← Real.exp_add]
    have hsum : -τ * t + τ * t = 0 := by ring
    rw [hsum, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  linarith only [hmul]

private lemma exp_upper_envelope {u : ℝ → ℝ} {τ U : ℝ}
    (hdiff : ∀ t ≥ 0, ∃ d, HasDerivAt u d t ∧ d ≤ τ * (U - u t)) :
    ∀ t ≥ 0, u t ≤ U + (u 0 - U) * Real.exp (-τ * t) := by
  have hneg : ∀ t ≥ 0, ∃ d, HasDerivAt (fun s => -u s) d t ∧ τ * (-U - (-u t)) ≤ d := by
    intro t ht
    rcases hdiff t ht with ⟨d, hdu, hd_le⟩
    exact ⟨-d, hdu.neg, by linarith only [hd_le]⟩
  intro t ht
  have h := exp_lower_envelope (u := fun s => -u s) (τ := τ) (L := -U) hneg t ht
  linarith only [h]

private lemma tauVec_pos {P : ThalamoCorticalParams} (hP : ValidParams P) (i : Fin 6) :
    0 < tauVec P i := by
  rcases hP with ⟨_, h1, h2, h3, h4, h5, h6, _⟩
  fin_cases i <;> simp [tauVec, h1, h2, h3, h4, h5, h6]

private lemma tauMin_le_tauVec (P : ThalamoCorticalParams) (i : Fin 6) :
    tauMin P ≤ tauVec P i := by
  unfold tauMin
  fin_cases i
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))

private lemma tauMin_pos {P : ThalamoCorticalParams} (hP : ValidParams P) :
    0 < tauMin P := by
  rcases hP with ⟨_, h1, h2, h3, h4, h5, h6, _⟩
  unfold tauMin
  exact lt_min h1 (lt_min h2 (lt_min h3 (lt_min h4 (lt_min h5 h6))))

/-- Gershgorin spectral bound for `jac6D P x`: if every row `i` satisfies
    `∑_j |W_{ij}| * f'(x_j) ≤ κ` with `κ < 1`, then every complex eigenvalue `λ` of
    `jac6D P x` satisfies `λ.re ≤ -(1 - κ) * tauMin P`. -/
private lemma gershgorin_re_le {P : ThalamoCorticalParams} (hP : ValidParams P)
    (x : Fin 6 → ℝ) {κ : ℝ} (hκ_lt : κ < 1)
    (hrow : ∀ i : Fin 6, ∑ j : Fin 6, |weightMatrix P i j| * sigmoidDeriv P.eps (x j) ≤ κ)
    {lam : ℂ} {v : Fin 6 → ℂ} (hv : v ≠ 0)
    (heig : Matrix.mulVec ((jac6D P x).map Complex.ofReal) v = lam • v) :
    lam.re ≤ -(1 - κ) * tauMin P := by
  have heps : 1 < P.eps := hP.1
  rcases Finset.exists_max_image Finset.univ (fun i : Fin 6 => ‖v i‖) Finset.univ_nonempty with
    ⟨i0, _, hi0_max⟩
  have hv0_pos : 0 < ‖v i0‖ := by
    by_contra hle
    have hle' : ‖v i0‖ ≤ 0 := le_of_not_gt hle
    apply hv
    ext j
    have hj0 : ‖v j‖ ≤ 0 := le_trans (hi0_max j (Finset.mem_univ j)) hle'
    have hjeq : ‖v j‖ = 0 := le_antisymm hj0 (norm_nonneg _)
    exact norm_eq_zero.mp hjeq
  have hcomp := congrFun heig i0
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hcomp
  have htau_pos : 0 < tauVec P i0 := tauVec_pos hP i0
  have hsplit : (lam + (tauVec P i0 : ℂ)) * v i0 =
      (tauVec P i0 : ℂ) * ∑ j : Fin 6,
        ((weightMatrix P i0 j * sigmoidDeriv P.eps (x j) : ℝ) : ℂ) * v j := by
    have hdiag : ∑ j : Fin 6,
        (((tauVec P i0 * ((if i0 = j then (-1 : ℝ) else 0) +
          weightMatrix P i0 j * sigmoidDeriv P.eps (x j))) : ℝ) : ℂ) * v j =
        -(tauVec P i0 : ℂ) * v i0 +
        (tauVec P i0 : ℂ) * ∑ j : Fin 6,
          ((weightMatrix P i0 j * sigmoidDeriv P.eps (x j) : ℝ) : ℂ) * v j := by
      rw [Finset.mul_sum]
      have hterm : ∀ j : Fin 6,
          (((tauVec P i0 * ((if i0 = j then (-1 : ℝ) else 0) +
            weightMatrix P i0 j * sigmoidDeriv P.eps (x j))) : ℝ) : ℂ) * v j =
          (if i0 = j then -(tauVec P i0 : ℂ) * v j else 0) +
          (tauVec P i0 : ℂ) * (((weightMatrix P i0 j * sigmoidDeriv P.eps (x j) : ℝ) : ℂ) * v j) := by
        intro j
        by_cases hij : i0 = j
        · subst hij
          simp only [↓reduceIte, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg,
            Complex.ofReal_one]
          ring
        · simp only [hij, ↓reduceIte, zero_add, Complex.ofReal_mul]
          ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsum_ite : ∑ j : Fin 6, (if i0 = j then -(tauVec P i0 : ℂ) * v j else 0) =
          -(tauVec P i0 : ℂ) * v i0 := by
        simp [Finset.sum_ite_eq]
      rw [hsum_ite]
    have heq' : lam * v i0 = -(tauVec P i0 : ℂ) * v i0 +
        (tauVec P i0 : ℂ) * ∑ j : Fin 6,
          ((weightMatrix P i0 j * sigmoidDeriv P.eps (x j) : ℝ) : ℂ) * v j := by
      rw [← hdiag]
      simpa [jac6D] using hcomp.symm
    linear_combination heq'
  have hnorm_eq : ‖(lam + (tauVec P i0 : ℂ)) * v i0‖ =
      ‖(tauVec P i0 : ℂ) * ∑ j : Fin 6,
        ((weightMatrix P i0 j * sigmoidDeriv P.eps (x j) : ℝ) : ℂ) * v j‖ :=
    congrArg norm hsplit
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt htau_pos)] at hnorm_eq
  have hsum_le :
      ‖∑ j : Fin 6, ((weightMatrix P i0 j * sigmoidDeriv P.eps (x j) : ℝ) : ℂ) * v j‖ ≤
      (∑ j : Fin 6, |weightMatrix P i0 j| * sigmoidDeriv P.eps (x j)) * ‖v i0‖ := by
    calc ‖∑ j : Fin 6, ((weightMatrix P i0 j * sigmoidDeriv P.eps (x j) : ℝ) : ℂ) * v j‖
        ≤ ∑ j : Fin 6, ‖((weightMatrix P i0 j * sigmoidDeriv P.eps (x j) : ℝ) : ℂ) * v j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin 6, (|weightMatrix P i0 j| * sigmoidDeriv P.eps (x j)) * ‖v i0‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hfp : 0 < sigmoidDeriv P.eps (x j) := (sigmoidDeriv_bounds heps).1
          rw [abs_of_pos hfp]
          exact mul_le_mul_of_nonneg_left (hi0_max j (Finset.mem_univ j))
            (mul_nonneg (abs_nonneg _) (le_of_lt hfp))
      _ = (∑ j : Fin 6, |weightMatrix P i0 j| * sigmoidDeriv P.eps (x j)) * ‖v i0‖ := by
          rw [Finset.sum_mul]
  have hbound_mul : ‖lam + (tauVec P i0 : ℂ)‖ * ‖v i0‖ ≤ tauVec P i0 * κ * ‖v i0‖ := by
    calc ‖lam + (tauVec P i0 : ℂ)‖ * ‖v i0‖
        = tauVec P i0 * ‖∑ j : Fin 6,
            ((weightMatrix P i0 j * sigmoidDeriv P.eps (x j) : ℝ) : ℂ) * v j‖ := hnorm_eq
      _ ≤ tauVec P i0 * ((∑ j : Fin 6, |weightMatrix P i0 j| * sigmoidDeriv P.eps (x j)) * ‖v i0‖) :=
          mul_le_mul_of_nonneg_left hsum_le (le_of_lt htau_pos)
      _ ≤ tauVec P i0 * (κ * ‖v i0‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hrow i0) (le_of_lt hv0_pos)) (le_of_lt htau_pos)
      _ = tauVec P i0 * κ * ‖v i0‖ := by ring
  have hnorm_le : ‖lam + (tauVec P i0 : ℂ)‖ ≤ tauVec P i0 * κ :=
    le_of_mul_le_mul_right hbound_mul hv0_pos
  have hre_le : lam.re + tauVec P i0 ≤ ‖lam + (tauVec P i0 : ℂ)‖ := by
    have h1 := Complex.re_le_norm (lam + (tauVec P i0 : ℂ))
    simpa using h1
  have hre_tau : lam.re ≤ -(1 - κ) * tauVec P i0 := by linarith only [hre_le, hnorm_le]
  have hmin_le : tauMin P ≤ tauVec P i0 := tauMin_le_tauVec P i0
  have h1k : 0 < 1 - κ := sub_pos.mpr hκ_lt
  nlinarith only [hre_tau, hmin_le, h1k]

/-! ### Solution Theorem 1: Sigmoid Transfer Function Analytic Properties -/

/-- **Theorem 1**: Exact analytic properties of the neural mass transfer function
    `f(x) = 1 / (1 + ε^{-x})` (`ε > 1`): exponential representation, open unit range `(0, 1)`,
    odd-center symmetry `f(-x) = 1 - f(x)` with `f(0) = 1/2`, strict monotonicity, analytic
    derivative `f'(x) = (log ε) f(x) (1 - f(x))`, sharp global slope bound `f'(x) ≤ (log ε)/4`
    (attained at `x = 0`), and global Lipschitz bound `|f(x) - f(y)| ≤ ((log ε)/4) |x - y|`. -/
theorem solution_sigmoid_analytic_properties {eps : ℝ} (heps : 1 < eps) :
    (∀ x, sigmoid eps x = (1 + Real.exp (-(Real.log eps * x)))⁻¹) ∧
    (∀ x, 0 < sigmoid eps x ∧ sigmoid eps x < 1) ∧
    (∀ x, sigmoid eps (-x) = 1 - sigmoid eps x) ∧
    sigmoid eps 0 = 1 / 2 ∧
    StrictMono (sigmoid eps) ∧
    (∀ x, HasDerivAt (sigmoid eps) (sigmoidDeriv eps x) x) ∧
    (∀ x, 0 < sigmoidDeriv eps x ∧ sigmoidDeriv eps x ≤ Real.log eps / 4) ∧
    sigmoidDeriv eps 0 = Real.log eps / 4 ∧
    (∀ x y, |sigmoid eps x - sigmoid eps y| ≤ (Real.log eps / 4) * |x - y|) := by
  refine ⟨fun x => sigmoid_eq_exp_inv heps, fun x => sigmoid_pos_and_lt_one heps, ?_, ?_,
    sigmoid_strictMono heps, fun x => sigmoid_hasDerivAt heps,
    fun x => sigmoidDeriv_bounds heps, ?_, fun x y => sigmoid_lipschitz_global heps⟩
  · intro x
    rw [sigmoid_eq_exp_inv heps, sigmoid_eq_exp_inv heps]
    have he1 : 0 < Real.exp (Real.log eps * x) := Real.exp_pos _
    have he2 : Real.exp (-(Real.log eps * x)) = (Real.exp (Real.log eps * x))⁻¹ := Real.exp_neg _
    have hden1 : 1 + Real.exp (Real.log eps * x) ≠ 0 := by linarith only [he1]
    have hden2 : 1 + (Real.exp (Real.log eps * x))⁻¹ ≠ 0 := by
      have : 0 < (Real.exp (Real.log eps * x))⁻¹ := inv_pos.mpr he1
      linarith only [this]
    have hne : Real.exp (Real.log eps * x) ≠ 0 := ne_of_gt he1
    have hneg : -(Real.log eps * -x) = Real.log eps * x := by ring
    rw [hneg, he2]
    field_simp [hden1, hden2, hne]
    ring
  · rw [sigmoid_eq_exp_inv heps]
    norm_num
  · unfold sigmoidDeriv
    rw [sigmoid_eq_exp_inv heps]
    norm_num
    ring

/-! ### Solution Theorem 2: Global Compact Trapping Hyper-Rectangle & Exponential Absorption -/

private lemma rhsForced_linear_bounds {P : ThalamoCorticalParams} (hP : ValidParams P)
    (x : Fin 6 → ℝ) (t : ℝ) (i : Fin 6) :
    tauVec P i * (boxLo P i - x i) ≤ rhsForced P x t i ∧
    rhsForced P x t i ≤ tauVec P i * (boxHi P i - x i) := by
  have heps : 1 < P.eps := hP.1
  rcases hP with ⟨_, ht1, ht2, ht3, ht4, ht5, ht6,
    hcpp, hcip, hctp, hci2p, hcep,
    hcpi1, hci2i1, hcti1, hcei1,
    hcpi2, hci1i2, hcti2,
    hcpei, hci1ei, hctei,
    hcptc, hcretc,
    hcpre, hcrere, hctcre,
    hapy, hatc⟩
  have hf0 := sigmoid_pos_and_lt_one (x := x 0) heps
  have hf1 := sigmoid_pos_and_lt_one (x := x 1) heps
  have hf2 := sigmoid_pos_and_lt_one (x := x 2) heps
  have hf3 := sigmoid_pos_and_lt_one (x := x 3) heps
  have hf4 := sigmoid_pos_and_lt_one (x := x 4) heps
  have hf5 := sigmoid_pos_and_lt_one (x := x 5) heps
  have hsin_py_lo : -1 ≤ Real.sin (2 * Real.pi * P.f_py * t) := Real.neg_one_le_sin _
  have hsin_py_hi : Real.sin (2 * Real.pi * P.f_py * t) ≤ 1 := Real.sin_le_one _
  have hsin_tc_lo : -1 ≤ Real.sin (2 * Real.pi * P.f_tc * t) := Real.neg_one_le_sin _
  have hsin_tc_hi : Real.sin (2 * Real.pi * P.f_tc * t) ≤ 1 := Real.sin_le_one _
  fin_cases i
  · -- PY
    change P.tau1 * (P.h_py - P.c_i1_py - P.c_i2_py + (P.B_Npy - P.a_py) / P.tau1 - x 0) ≤
        rhsPY P x t ∧
      rhsPY P x t ≤
        P.tau1 * (P.h_py + P.c_py_py + P.c_tc_py + P.c_ei_py + (P.B_Npy + P.a_py) / P.tau1 - x 0)
    simp only [rhsPY, Npy]
    have ht1ne : P.tau1 ≠ 0 := ne_of_gt ht1
    have ha_lo : -P.a_py ≤ P.a_py * Real.sin (2 * Real.pi * P.f_py * t) := by
      nlinarith only [hapy, hsin_py_lo]
    have ha_hi : P.a_py * Real.sin (2 * Real.pi * P.f_py * t) ≤ P.a_py := by
      nlinarith only [hapy, hsin_py_hi]
    have b0 := mul_sigmoid_bounds hcpp hf0
    have b1 := mul_sigmoid_bounds hcip hf1
    have b2 := mul_sigmoid_bounds hci2p hf2
    have b3 := mul_sigmoid_bounds hcep hf3
    have b4 := mul_sigmoid_bounds hctp hf4
    constructor
    · have h1 : P.tau1 * (P.h_py - P.c_i1_py - P.c_i2_py + (P.B_Npy - P.a_py) / P.tau1 - x 0) =
          P.tau1 * (P.h_py - x 0 - P.c_i1_py - P.c_i2_py) + (P.B_Npy - P.a_py) := by
        field_simp [ht1ne]; ring
      rw [h1]
      have hterm : P.h_py - x 0 - P.c_i1_py - P.c_i2_py ≤
          P.h_py - x 0 + P.c_py_py * sigmoid P.eps (x 0) - P.c_i1_py * sigmoid P.eps (x 1)
          + P.c_tc_py * sigmoid P.eps (x 4) - P.c_i2_py * sigmoid P.eps (x 2)
          + P.c_ei_py * sigmoid P.eps (x 3) := by
        linarith only [b0.1, b1.2, b2.2, b3.1, b4.1]
      have hmul := mul_le_mul_of_nonneg_left hterm (le_of_lt ht1)
      linarith only [hmul, ha_lo]
    · have h1 : P.tau1 * (P.h_py + P.c_py_py + P.c_tc_py + P.c_ei_py +
          (P.B_Npy + P.a_py) / P.tau1 - x 0) =
          P.tau1 * (P.h_py - x 0 + P.c_py_py + P.c_tc_py + P.c_ei_py) + (P.B_Npy + P.a_py) := by
        field_simp [ht1ne]; ring
      rw [h1]
      have hterm : P.h_py - x 0 + P.c_py_py * sigmoid P.eps (x 0) - P.c_i1_py * sigmoid P.eps (x 1)
          + P.c_tc_py * sigmoid P.eps (x 4) - P.c_i2_py * sigmoid P.eps (x 2)
          + P.c_ei_py * sigmoid P.eps (x 3) ≤
          P.h_py - x 0 + P.c_py_py + P.c_tc_py + P.c_ei_py := by
        linarith only [b0.2, b1.1, b2.1, b3.2, b4.2]
      have hmul := mul_le_mul_of_nonneg_left hterm (le_of_lt ht1)
      linarith only [hmul, ha_hi]
  · -- I1
    change P.tau2 * (P.h_i1 - P.c_i2_i1 - x 1) ≤ rhsI1 P x ∧
      rhsI1 P x ≤ P.tau2 * (P.h_i1 + P.c_py_i1 + P.c_tc_i1 + P.c_ei_i1 - x 1)
    unfold rhsI1
    have b0 := mul_sigmoid_bounds hcpi1 hf0
    have b2 := mul_sigmoid_bounds hci2i1 hf2
    have b3 := mul_sigmoid_bounds hcei1 hf3
    have b4 := mul_sigmoid_bounds hcti1 hf4
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [b0.1, b2.2, b3.1, b4.1]) (le_of_lt ht2),
      mul_le_mul_of_nonneg_left (by linarith only [b0.2, b2.1, b3.2, b4.2]) (le_of_lt ht2)⟩
  · -- I2
    change P.tau3 * (P.h_i2 - P.c_i1_i2 - x 2) ≤ rhsI2 P x ∧
      rhsI2 P x ≤ P.tau3 * (P.h_i2 + P.c_py_i2 + P.c_tc_i2 - x 2)
    unfold rhsI2
    have b0 := mul_sigmoid_bounds hcpi2 hf0
    have b1 := mul_sigmoid_bounds hci1i2 hf1
    have b4 := mul_sigmoid_bounds hcti2 hf4
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [b0.1, b1.2, b4.1]) (le_of_lt ht3),
      mul_le_mul_of_nonneg_left (by linarith only [b0.2, b1.1, b4.2]) (le_of_lt ht3)⟩
  · -- EI
    change P.tau4 * (P.h_ei - P.c_i1_ei - x 3) ≤ rhsEI P x ∧
      rhsEI P x ≤ P.tau4 * (P.h_ei + P.c_py_ei + P.c_tc_ei - x 3)
    unfold rhsEI
    have b0 := mul_sigmoid_bounds hcpei hf0
    have b1 := mul_sigmoid_bounds hci1ei hf1
    have b4 := mul_sigmoid_bounds hctei hf4
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [b0.1, b1.2, b4.1]) (le_of_lt ht4),
      mul_le_mul_of_nonneg_left (by linarith only [b0.2, b1.1, b4.2]) (le_of_lt ht4)⟩
  · -- TC
    change P.tau5 * (P.h_tc - P.c_re_tc + (P.B_Ntc - P.a_tc) / P.tau5 - x 4) ≤ rhsTC P x t ∧
      rhsTC P x t ≤ P.tau5 * (P.h_tc + P.c_py_tc + (P.B_Ntc + P.a_tc) / P.tau5 - x 4)
    simp only [rhsTC, Ntc]
    have ht5ne : P.tau5 ≠ 0 := ne_of_gt ht5
    have ha_lo : -P.a_tc ≤ P.a_tc * Real.sin (2 * Real.pi * P.f_tc * t) := by
      nlinarith only [hatc, hsin_tc_lo]
    have ha_hi : P.a_tc * Real.sin (2 * Real.pi * P.f_tc * t) ≤ P.a_tc := by
      nlinarith only [hatc, hsin_tc_hi]
    have b0 := mul_sigmoid_bounds hcptc hf0
    have b5 := mul_sigmoid_bounds hcretc hf5
    constructor
    · have h1 : P.tau5 * (P.h_tc - P.c_re_tc + (P.B_Ntc - P.a_tc) / P.tau5 - x 4) =
          P.tau5 * (P.h_tc - x 4 - P.c_re_tc) + (P.B_Ntc - P.a_tc) := by
        field_simp [ht5ne]; ring
      rw [h1]
      have hterm : P.h_tc - x 4 - P.c_re_tc ≤
          P.h_tc - x 4 + P.c_py_tc * sigmoid P.eps (x 0) - P.c_re_tc * sigmoid P.eps (x 5) := by
        linarith only [b0.1, b5.2]
      have hmul := mul_le_mul_of_nonneg_left hterm (le_of_lt ht5)
      linarith only [hmul, ha_lo]
    · have h1 : P.tau5 * (P.h_tc + P.c_py_tc + (P.B_Ntc + P.a_tc) / P.tau5 - x 4) =
          P.tau5 * (P.h_tc - x 4 + P.c_py_tc) + (P.B_Ntc + P.a_tc) := by
        field_simp [ht5ne]; ring
      rw [h1]
      have hterm : P.h_tc - x 4 + P.c_py_tc * sigmoid P.eps (x 0) - P.c_re_tc * sigmoid P.eps (x 5) ≤
          P.h_tc - x 4 + P.c_py_tc := by
        linarith only [b0.2, b5.1]
      have hmul := mul_le_mul_of_nonneg_left hterm (le_of_lt ht5)
      linarith only [hmul, ha_hi]
  · -- RE
    change P.tau6 * (P.h_re - P.c_re_re - x 5) ≤ rhsRE P x ∧
      rhsRE P x ≤ P.tau6 * (P.h_re + P.c_py_re + P.c_tc_re - x 5)
    unfold rhsRE
    have b0 := mul_sigmoid_bounds hcpre hf0
    have b4 := mul_sigmoid_bounds hctcre hf4
    have b5 := mul_sigmoid_bounds hcrere hf5
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [b0.1, b4.1, b5.2]) (le_of_lt ht6),
      mul_le_mul_of_nonneg_left (by linarith only [b0.2, b4.2, b5.1]) (le_of_lt ht6)⟩

/-- **Theorem 2**: Global exponential absorbing box and positive invariance for the full
    periodically forced 6D thalamocortical neural mass model (Eqs. 1–9). Every trajectory
    `x : ℝ → Fin 6 → ℝ` solving Eqs. (1)–(8) for `t ≥ 0` satisfies explicit exponential
    envelopes converging into `InTrappingBox P`, the trapping box is positively invariant,
    and the cortical model output `modelOutput (x t)` (Eq. 9) remains trapped in
    `[(L_0 + L_1 + L_2 + L_3) / 4, (U_0 + U_1 + U_2 + U_3) / 4]`. -/
theorem solution_global_trapping_box_and_exponential_absorption
    {P : ThalamoCorticalParams} (hP : ValidParams P)
    {x : ℝ → Fin 6 → ℝ}
    (hsol : ∀ t ≥ 0, ∀ i : Fin 6, HasDerivAt (fun s => x s i) (rhsForced P (x t) t i) t) :
    (∀ t ≥ 0, ∀ i : Fin 6,
      boxLo P i + (x 0 i - boxLo P i) * Real.exp (-tauVec P i * t) ≤ x t i ∧
      x t i ≤ boxHi P i + (x 0 i - boxHi P i) * Real.exp (-tauVec P i * t)) ∧
    (InTrappingBox P (x 0) → ∀ t ≥ 0, InTrappingBox P (x t)) ∧
    (InTrappingBox P (x 0) → ∀ t ≥ 0,
      (boxLo P 0 + boxLo P 1 + boxLo P 2 + boxLo P 3) / 4 ≤ modelOutput (x t) ∧
      modelOutput (x t) ≤ (boxHi P 0 + boxHi P 1 + boxHi P 2 + boxHi P 3) / 4) := by
  have henv : ∀ t ≥ 0, ∀ i : Fin 6,
      boxLo P i + (x 0 i - boxLo P i) * Real.exp (-tauVec P i * t) ≤ x t i ∧
      x t i ≤ boxHi P i + (x 0 i - boxHi P i) * Real.exp (-tauVec P i * t) := by
    intro t ht i
    refine ⟨?_, ?_⟩
    · exact exp_lower_envelope
        (fun s hs => ⟨rhsForced P (x s) s i, hsol s hs i, (rhsForced_linear_bounds hP (x s) s i).1⟩)
        t ht
    · exact exp_upper_envelope
        (fun s hs => ⟨rhsForced P (x s) s i, hsol s hs i, (rhsForced_linear_bounds hP (x s) s i).2⟩)
        t ht
  have hinv : InTrappingBox P (x 0) → ∀ t ≥ 0, InTrappingBox P (x t) := by
    intro h0 t ht i
    have he := henv t ht i
    have hexp_pos : 0 < Real.exp (-tauVec P i * t) := Real.exp_pos _
    have h0i := h0 i
    exact ⟨by nlinarith only [he.1, h0i.1, hexp_pos], by nlinarith only [he.2, h0i.2, hexp_pos]⟩
  refine ⟨henv, hinv, ?_⟩
  intro h0 t ht
  have hxt := hinv h0 t ht
  have h0b := hxt 0; have h1b := hxt 1; have h2b := hxt 2; have h3b := hxt 3
  unfold modelOutput
  exact ⟨by linarith only [h0b.1, h1b.1, h2b.1, h3b.1],
    by linarith only [h0b.2, h1b.2, h2b.2, h3b.2]⟩

/-! ### Solution Theorem 3: Spiny Stellate (`EI`) Coupling Reciprocity Iso-Manifold -/

/-- **Theorem 3 (Spiny Stellate Glutamatergic–GABAergic Equilibrium Reciprocity)**:
    Because the three EI-afferent synaptic weights `(c_{py_ei}, c_{i1_ei}, c_{tc_ei})` appear
    exclusively in Eq. (4) through the affine synaptic drive
    `S_ei = c_{py_ei} f(PY) - c_{i1_ei} f(I1) + c_{tc_ei} f(TC)`, two parameter sets `P` and
    `Q` differing only in `(c_{py_ei}, c_{i1_ei}, c_{tc_ei})` share any given autonomous
    equilibrium `x` if and only if they preserve `S_ei(x)`. In particular, decreasing
    glutamatergic excitation `c_{py_ei}` by `Δ_py` or thalamic drive `c_{tc_ei}` by `Δ_tc`
    shifts the equilibrium manifold identically to increasing GABAergic inhibition `c_{i1_ei}`
    by `Δ_py f(PY)/f(I1) + Δ_tc f(TC)/f(I1)`, rigorously explaining the reciprocal bifurcation
    diagrams of Figs. 2–4. -/
theorem solution_spiny_stellate_reciprocity_isomanifold
    {P Q : ThalamoCorticalParams} (hP : ValidParams P) (hQ : ValidParams Q)
    (hsame :
      Q.tau1 = P.tau1 ∧ Q.tau2 = P.tau2 ∧ Q.tau3 = P.tau3 ∧ Q.tau4 = P.tau4 ∧
      Q.tau5 = P.tau5 ∧ Q.tau6 = P.tau6 ∧
      Q.h_py = P.h_py ∧ Q.h_i1 = P.h_i1 ∧ Q.h_i2 = P.h_i2 ∧ Q.h_ei = P.h_ei ∧
      Q.h_tc = P.h_tc ∧ Q.h_re = P.h_re ∧
      Q.c_py_py = P.c_py_py ∧ Q.c_i1_py = P.c_i1_py ∧ Q.c_tc_py = P.c_tc_py ∧
      Q.c_i2_py = P.c_i2_py ∧ Q.c_ei_py = P.c_ei_py ∧
      Q.c_py_i1 = P.c_py_i1 ∧ Q.c_i2_i1 = P.c_i2_i1 ∧ Q.c_tc_i1 = P.c_tc_i1 ∧
      Q.c_ei_i1 = P.c_ei_i1 ∧
      Q.c_py_i2 = P.c_py_i2 ∧ Q.c_i1_i2 = P.c_i1_i2 ∧ Q.c_tc_i2 = P.c_tc_i2 ∧
      Q.c_py_tc = P.c_py_tc ∧ Q.c_re_tc = P.c_re_tc ∧
      Q.c_py_re = P.c_py_re ∧ Q.c_re_re = P.c_re_re ∧ Q.c_tc_re = P.c_tc_re ∧
      Q.eps = P.eps ∧ Q.B_Npy = P.B_Npy ∧ Q.B_Ntc = P.B_Ntc)
    {x : Fin 6 → ℝ} (hx : IsAutoEquilibrium P x) :
    (IsAutoEquilibrium Q x ↔
      Q.c_py_ei * sigmoid P.eps (x 0) - Q.c_i1_ei * sigmoid P.eps (x 1) +
        Q.c_tc_ei * sigmoid P.eps (x 4) =
      P.c_py_ei * sigmoid P.eps (x 0) - P.c_i1_ei * sigmoid P.eps (x 1) +
        P.c_tc_ei * sigmoid P.eps (x 4)) ∧
    (IsAutoEquilibrium Q x →
      Q.c_i1_ei - P.c_i1_ei =
        (Q.c_py_ei - P.c_py_ei) * (sigmoid P.eps (x 0) / sigmoid P.eps (x 1)) +
        (Q.c_tc_ei - P.c_tc_ei) * (sigmoid P.eps (x 4) / sigmoid P.eps (x 1))) := by
  rcases hsame with ⟨ht1, _, _, _, ht5, _,
    hhp, hhi1, hhi2, hhei, hhtc, hhre,
    hcpp, hcip, hctp, hci2p, hcep,
    hcpi1, hci2i1, hcti1, hcei1,
    hcpi2, hci1i2, hcti2,
    hcptc, hcretc,
    hcpre, hcrere, hctcre,
    heps_eq, hbpy, hbtc⟩
  have heq_fp : ∀ i : Fin 6, fixedPointMap P x i = x i := by
    intro i
    have h0 := hx i
    unfold rhsAuto at h0
    have hτ := ne_of_gt (tauVec_pos hP i)
    have hsub : fixedPointMap P x i - x i = 0 := (mul_eq_zero.mp h0).resolve_left hτ
    linarith only [hsub]
  have hQ_iff : IsAutoEquilibrium Q x ↔
      Q.c_py_ei * sigmoid P.eps (x 0) - Q.c_i1_ei * sigmoid P.eps (x 1) +
        Q.c_tc_ei * sigmoid P.eps (x 4) =
      P.c_py_ei * sigmoid P.eps (x 0) - P.c_i1_ei * sigmoid P.eps (x 1) +
        P.c_tc_ei * sigmoid P.eps (x 4) := by
    constructor
    · intro hQx
      have h3P := heq_fp 3
      have h3Q : fixedPointMap Q x 3 = x 3 := by
        have h0 := hQx 3
        unfold rhsAuto at h0
        have hτ := ne_of_gt (tauVec_pos hQ 3)
        have hsub : fixedPointMap Q x 3 - x 3 = 0 := (mul_eq_zero.mp h0).resolve_left hτ
        linarith only [hsub]
      rw [fixedPointMap_3] at h3P h3Q
      rw [hhei, heps_eq] at h3Q
      linarith only [h3P, h3Q]
    · intro hdrive i
      unfold rhsAuto
      have hsame_fp : fixedPointMap Q x i = fixedPointMap P x i := by
        fin_cases i
        · change fixedPointMap Q x 0 = fixedPointMap P x 0
          rw [fixedPointMap_0, fixedPointMap_0, hhp, hbpy, ht1, hcpp, hcip, hci2p, hcep, hctp, heps_eq]
        · change fixedPointMap Q x 1 = fixedPointMap P x 1
          rw [fixedPointMap_1, fixedPointMap_1, hhi1, hcpi1, hci2i1, hcei1, hcti1, heps_eq]
        · change fixedPointMap Q x 2 = fixedPointMap P x 2
          rw [fixedPointMap_2, fixedPointMap_2, hhi2, hcpi2, hci1i2, hcti2, heps_eq]
        · change fixedPointMap Q x 3 = fixedPointMap P x 3
          rw [fixedPointMap_3, fixedPointMap_3, hhei, heps_eq]
          linarith only [hdrive]
        · change fixedPointMap Q x 4 = fixedPointMap P x 4
          rw [fixedPointMap_4, fixedPointMap_4, hhtc, hbtc, ht5, hcptc, hcretc, heps_eq]
        · change fixedPointMap Q x 5 = fixedPointMap P x 5
          rw [fixedPointMap_5, fixedPointMap_5, hhre, hcpre, hctcre, hcrere, heps_eq]
      rw [hsame_fp, heq_fp i, sub_self, mul_zero]
  refine ⟨hQ_iff, ?_⟩
  intro hQx
  have hdrive := hQ_iff.mp hQx
  have hf1_ne : sigmoid P.eps (x 1) ≠ 0 := ne_of_gt (sigmoid_pos_and_lt_one (x := x 1) hP.1).1
  field_simp [hf1_ne]
  linarith only [hdrive]

/-! ### Solution Theorem 4: Exact 6×6 Jacobian Trace & Liu–Wang (2017) Decoupling Factorization -/

/-- Index permutation moving `3 = EI` to `0` and placing `nonEIIndex` in positions `1..5`. -/
private def eiFirstEquiv : Fin 6 ≃ Fin 6 where
  toFun
    | ⟨0, _⟩ => ⟨3, by decide⟩
    | ⟨1, _⟩ => ⟨0, by decide⟩
    | ⟨2, _⟩ => ⟨1, by decide⟩
    | ⟨3, _⟩ => ⟨2, by decide⟩
    | ⟨4, _⟩ => ⟨4, by decide⟩
    | ⟨5, _⟩ => ⟨5, by decide⟩
  invFun
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨2, by decide⟩
    | ⟨2, _⟩ => ⟨3, by decide⟩
    | ⟨3, _⟩ => ⟨0, by decide⟩
    | ⟨4, _⟩ => ⟨4, by decide⟩
    | ⟨5, _⟩ => ⟨5, by decide⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- **Theorem 4 (Jacobian Divergence Identity & Liu–Wang 2017 Decoupling Reduction)**:
    1. The exact phase-space divergence of Eqs. (1)–(6) is
       `tr(J(x)) = -(τ_1 + τ_2 + τ_3 + τ_4 + τ_5 + τ_6) + τ_1 c_{py_py} f'(PY) - τ_6 c_{re_re} f'(RE)`.
       Hence whenever `τ_1 c_{py_py} (log ε / 4) < ∑ τ_i`, the flow is strictly volume-contracting
       everywhere in `ℝ^6`.
    2. When spiny stellate efferents vanish (`c_{ei_py} = c_{ei_i1} = 0`), the 6×6 characteristic
       polynomial factors identically as
       `det(λ I_6 - J(x)) = (λ + τ_4) det(λ I_5 - J_5(x))`,
       recovering the exact 5D Liu–Wang (2017) thalamocortical spectrum together with a purely
       damped EI eigenvalue `-τ_4 < 0`. -/
theorem solution_jacobian_trace_and_liu_wang_decoupling
    {P : ThalamoCorticalParams} (hP : ValidParams P) (x : Fin 6 → ℝ) :
    Matrix.trace (jac6D P x) =
      -(P.tau1 + P.tau2 + P.tau3 + P.tau4 + P.tau5 + P.tau6) +
      P.tau1 * P.c_py_py * sigmoidDeriv P.eps (x 0) -
      P.tau6 * P.c_re_re * sigmoidDeriv P.eps (x 5) ∧
    (P.tau1 * P.c_py_py * (Real.log P.eps / 4) <
      P.tau1 + P.tau2 + P.tau3 + P.tau4 + P.tau5 + P.tau6 →
      Matrix.trace (jac6D P x) < 0) ∧
    (P.c_ei_py = 0 → P.c_ei_i1 = 0 → ∀ lam : ℝ,
      (lam • (1 : Matrix (Fin 6) (Fin 6) ℝ) - jac6D P x).det =
        (lam + P.tau4) * (lam • (1 : Matrix (Fin 5) (Fin 5) ℝ) - jac5D_LiuWang P x).det) := by
  have htr : Matrix.trace (jac6D P x) =
      -(P.tau1 + P.tau2 + P.tau3 + P.tau4 + P.tau5 + P.tau6) +
      P.tau1 * P.c_py_py * sigmoidDeriv P.eps (x 0) -
      P.tau6 * P.c_re_re * sigmoidDeriv P.eps (x 5) := by
    simp [Matrix.trace, Fin.sum_univ_six, jac6D, tauVec, weightMatrix]
    ring
  refine ⟨htr, ?_, ?_⟩
  · intro hlt
    rw [htr]
    have hpy_d := sigmoidDeriv_bounds (x := x 0) hP.1
    have hre_d := sigmoidDeriv_bounds (x := x 5) hP.1
    rcases hP with ⟨_, ht1, _, _, _, _, ht6, hcpp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcrere, _, _, _⟩
    have h1 : P.tau1 * P.c_py_py * sigmoidDeriv P.eps (x 0) ≤
        P.tau1 * P.c_py_py * (Real.log P.eps / 4) := by
      have hc0 : 0 ≤ P.tau1 * P.c_py_py := mul_nonneg (le_of_lt ht1) hcpp
      exact mul_le_mul_of_nonneg_left hpy_d.2 hc0
    have h2 : 0 ≤ P.tau6 * P.c_re_re * sigmoidDeriv P.eps (x 5) :=
      mul_nonneg (mul_nonneg (le_of_lt ht6) hcrere) (le_of_lt hre_d.1)
    linarith only [hlt, h1, h2]
  · intro hcep hcei1 lam
    let M : Matrix (Fin 6) (Fin 6) ℝ := lam • (1 : Matrix (Fin 6) (Fin 6) ℝ) - jac6D P x
    have hperm : M.det = (M.submatrix eiFirstEquiv eiFirstEquiv).det :=
      (Matrix.det_submatrix_equiv_self eiFirstEquiv M).symm
    rw [hperm]
    have hcol0 : ∀ i : Fin 5, (M.submatrix eiFirstEquiv eiFirstEquiv) i.succ 0 = 0 := by
      intro i
      fin_cases i <;>
        simp [M, eiFirstEquiv, jac6D, weightMatrix, hcep, hcei1]
    have hdet0 := Matrix.det_succ_column_zero (M.submatrix eiFirstEquiv eiFirstEquiv)
    rw [hdet0]
    have hsum0 : ∑ i : Fin 5,
        (-1 : ℝ) ^ (i.succ : ℕ) * (M.submatrix eiFirstEquiv eiFirstEquiv) i.succ 0 *
        ((M.submatrix eiFirstEquiv eiFirstEquiv).submatrix i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hcol0 i, mul_zero, zero_mul]
    rw [Fin.sum_univ_succ, hsum0, add_zero]
    have h00 : (M.submatrix eiFirstEquiv eiFirstEquiv) 0 0 = lam + P.tau4 := by
      simp [M, eiFirstEquiv, jac6D, tauVec, weightMatrix]
    have hsub : (M.submatrix eiFirstEquiv eiFirstEquiv).submatrix (0 : Fin 6).succAbove Fin.succ =
        lam • (1 : Matrix (Fin 5) (Fin 5) ℝ) - jac5D_LiuWang P x := by
      ext i j
      have hi : eiFirstEquiv ((0 : Fin 6).succAbove i) = nonEIIndex i := by
        fin_cases i <;> rfl
      have hj : eiFirstEquiv j.succ = nonEIIndex j := by
        fin_cases j <;> rfl
      have hinj : (nonEIIndex i = nonEIIndex j) ↔ (i = j) := by
        fin_cases i <;> fin_cases j <;> decide
      simp only [Matrix.submatrix_apply, hi, hj, M, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply, jac5D_LiuWang, Matrix.of_apply, hinj]
    rw [h00, hsub]
    simp

/-! ### Solution Theorem 5: Global Contraction, Unique Equilibrium & No-Seizure Spectral Criterion -/

/-- **Theorem 5 (Global Contraction, Unique Equilibrium & No-Seizure Spectral Bound)**:
    If the global row-gain satisfies `(log ε / 4) * ∑_j |W_{ij}| ≤ κ < 1` (`0 ≤ κ`) for all
    six populations `i`, then:
    1. `fixedPointMap P` is a global `κ`-contraction on `ℝ^6`, so the autonomous 6D model
       admits a **unique** global equilibrium `x*`, which lies inside `InTrappingBox P`;
    2. At **every** state `x ∈ ℝ^6`, every complex eigenvalue `λ` of the 6×6 Jacobian
       `jac6D P x` satisfies `λ.re ≤ -(1 - κ) * tauMin P < 0` (rigorously precluding all
       Hopf bifurcations, seizure limit-cycle onset, and multistability). -/
theorem solution_global_contraction_unique_equilibrium_and_no_seizures
    {P : ThalamoCorticalParams} (hP : ValidParams P)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hgain : ∀ i : Fin 6, (Real.log P.eps / 4) * rowAbsSum P i ≤ κ) :
    (∃! x : Fin 6 → ℝ, IsAutoEquilibrium P x) ∧
    (∀ x, IsAutoEquilibrium P x → InTrappingBox P x) ∧
    (∀ x : Fin 6 → ℝ, ∀ (lam : ℂ) (v : Fin 6 → ℂ), v ≠ 0 →
      Matrix.mulVec ((jac6D P x).map Complex.ofReal) v = lam • v →
      lam.re ≤ -(1 - κ) * tauMin P ∧ lam.re < 0) := by
  have heps : 1 < P.eps := hP.1
  let K : NNReal := ⟨κ, hκ0⟩
  have hKlt : K < 1 := NNReal.coe_lt_coe.mp hκ1
  have hcontr : ContractingWith K (fixedPointMap P) := by
    refine ⟨hKlt, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have hnonneg : 0 ≤ (K : ℝ) * dist x y := mul_nonneg hκ0 dist_nonneg
    rw [dist_pi_le_iff hnonneg]
    intro i
    rw [Real.dist_eq]
    have hdiff : fixedPointMap P x i - fixedPointMap P y i =
        ∑ j : Fin 6, weightMatrix P i j * (sigmoid P.eps (x j) - sigmoid P.eps (y j)) := by
      unfold fixedPointMap
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hdiff]
    calc |∑ j : Fin 6, weightMatrix P i j * (sigmoid P.eps (x j) - sigmoid P.eps (y j))|
        ≤ ∑ j : Fin 6, |weightMatrix P i j * (sigmoid P.eps (x j) - sigmoid P.eps (y j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 6, |weightMatrix P i j| * ((Real.log P.eps / 4) * dist x y) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hlip := sigmoid_lipschitz_global (x := x j) (y := y j) heps
          have hdj : |x j - y j| ≤ dist x y := by
            simpa [Real.dist_eq] using dist_le_pi_dist x y j
          have hlog0 : 0 ≤ Real.log P.eps / 4 := by linarith only [Real.log_pos heps]
          exact mul_le_mul_of_nonneg_left
            (le_trans hlip (mul_le_mul_of_nonneg_left hdj hlog0)) (abs_nonneg _)
      _ = ((Real.log P.eps / 4) * rowAbsSum P i) * dist x y := by
          rw [← Finset.sum_mul]
          unfold rowAbsSum
          ring
      _ ≤ (K : ℝ) * dist x y := mul_le_mul_of_nonneg_right (hgain i) dist_nonneg
  have heq_iff : ∀ x : Fin 6 → ℝ, IsAutoEquilibrium P x ↔ Function.IsFixedPt (fixedPointMap P) x := by
    intro x
    constructor
    · intro hx
      ext i
      have h0 := hx i
      unfold rhsAuto at h0
      have hsub := (mul_eq_zero.mp h0).resolve_left (ne_of_gt (tauVec_pos hP i))
      linarith only [hsub]
    · intro hfp i
      unfold rhsAuto
      have hi : fixedPointMap P x i = x i := congrFun hfp i
      rw [hi, sub_self, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rcases hcontr.exists_fixedPoint (0 : Fin 6 → ℝ) (edist_ne_top _ _) with
      ⟨xstar, hfp, _, _⟩
    refine ⟨xstar, (heq_iff xstar).mpr hfp, ?_⟩
    intro y hy
    have hyfp : fixedPointMap P y = y := (heq_iff y).mp hy
    have hd : dist y xstar ≤ κ * dist y xstar := by
      have h1 := hcontr.2.dist_le_mul y xstar
      rw [hyfp, hfp.eq] at h1
      exact h1
    have h0 : dist y xstar = 0 := by nlinarith only [hd, hκ1, dist_nonneg (x := y) (y := xstar)]
    exact dist_eq_zero.mp h0
  · intro x hx i
    have h0 := rhsForced_linear_bounds hP x 0 i
    have hauto_eq : rhsAuto P x i = rhsForced P x 0 i := by
      have hsin0 : Real.sin (2 * Real.pi * P.f_py * 0) = 0 := by simp
      have hsin1 : Real.sin (2 * Real.pi * P.f_tc * 0) = 0 := by simp
      fin_cases i
      · change P.tau1 * (fixedPointMap P x 0 - x 0) = rhsPY P x 0
        rw [fixedPointMap_0, rhsPY, Npy, hsin0, mul_zero, add_zero]
        have ht1 := ne_of_gt hP.2.1
        field_simp [ht1]
        ring
      · change P.tau2 * (fixedPointMap P x 1 - x 1) = rhsI1 P x
        rw [fixedPointMap_1, rhsI1]
        ring
      · change P.tau3 * (fixedPointMap P x 2 - x 2) = rhsI2 P x
        rw [fixedPointMap_2, rhsI2]
        ring
      · change P.tau4 * (fixedPointMap P x 3 - x 3) = rhsEI P x
        rw [fixedPointMap_3, rhsEI]
        ring
      · change P.tau5 * (fixedPointMap P x 4 - x 4) = rhsTC P x 0
        rw [fixedPointMap_4, rhsTC, Ntc, hsin1, mul_zero, add_zero]
        have ht5 := ne_of_gt hP.2.2.2.2.2.1
        field_simp [ht5]
        ring
      · change P.tau6 * (fixedPointMap P x 5 - x 5) = rhsRE P x
        rw [fixedPointMap_5, rhsRE]
        ring
    have hz : rhsForced P x 0 i = 0 := by rw [← hauto_eq]; exact hx i
    rw [hz] at h0
    have hτ := tauVec_pos hP i
    exact ⟨by nlinarith only [h0.1, hτ], by nlinarith only [h0.2, hτ]⟩
  · intro x lam v hv heig
    have hrow : ∀ i : Fin 6,
        ∑ j : Fin 6, |weightMatrix P i j| * sigmoidDeriv P.eps (x j) ≤ κ := by
      intro i
      calc ∑ j : Fin 6, |weightMatrix P i j| * sigmoidDeriv P.eps (x j)
          ≤ ∑ j : Fin 6, |weightMatrix P i j| * (Real.log P.eps / 4) := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (sigmoidDeriv_bounds heps).2 (abs_nonneg _)
        _ = (Real.log P.eps / 4) * rowAbsSum P i := by
            rw [← Finset.sum_mul]; unfold rowAbsSum; ring
        _ ≤ κ := hgain i
    have hle := gershgorin_re_le hP x hκ1 hrow hv heig
    have hneg : -(1 - κ) * tauMin P < 0 := by
      have h1k : 0 < 1 - κ := sub_pos.mpr hκ1
      have htm : 0 < tauMin P := tauMin_pos hP
      nlinarith only [h1k, htm]
    exact ⟨hle, lt_of_le_of_lt hle hneg⟩

/-! ### Solution Theorem 6: Certified Quiescent Down-State & Universal Multistability Across Figs. 2–5 -/

private def qDerivBound : Fin 6 → ℝ
  | ⟨0, _⟩ => 13 / 63
  | ⟨1, _⟩ => 13 / 250001
  | ⟨2, _⟩ => 13 / 250001
  | ⟨3, _⟩ => 13 / 501
  | ⟨4, _⟩ => 13 / 250001
  | ⟨5, _⟩ => 13 / 250001

private lemma log_250000_lt_13 : Real.log (250000 : ℝ) < 13 := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith only [h]
  have hp13 : (2.7 : ℝ) ^ (13 : ℕ) < Real.exp 13 := by
    have h1 : (2.7 : ℝ) ^ (13 : ℕ) < (Real.exp 1) ^ (13 : ℕ) :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h1
    simpa using h1
  have h250 : (250000 : ℝ) < Real.exp 13 := lt_trans (by norm_num) hp13
  calc Real.log (250000 : ℝ) < Real.log (Real.exp 13) :=
        Real.log_lt_log (by norm_num) h250
    _ = 13 := Real.log_exp 13

private lemma sigmoid_250000_neg_third_lt : sigmoid 250000 (-1 / 3) < 1 / 63 := by
  unfold sigmoid
  have hneg : -(-1 / 3 : ℝ) = 1 / 3 := by ring
  rw [hneg]
  have h62 : (62 : ℝ) < (250000 : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : ((62 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) < (250000 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    have h2 : ((62 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = 62 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 62)]
      norm_num
    linarith only [h1, h2]
  have hden : (63 : ℝ) < 1 + (250000 : ℝ) ^ (1 / 3 : ℝ) := by linarith only [h62]
  exact one_div_lt_one_div_of_lt (by norm_num) hden

private lemma sigmoid_250000_neg_half_eq : sigmoid 250000 (-1 / 2) = 1 / 501 := by
  unfold sigmoid
  have hneg : -(-1 / 2 : ℝ) = 1 / 2 := by ring
  rw [hneg]
  have h500 : (250000 : ℝ) ^ (1 / 2 : ℝ) = 500 := by
    have h1 : (250000 : ℝ) = (500 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 500)]
    norm_num
  rw [h500]
  norm_num

private lemma sigmoid_250000_neg_one_eq : sigmoid 250000 (-1) = 1 / 250001 := by
  unfold sigmoid
  norm_num

private lemma quiescent_sigmoid_bounds {x : Fin 6 → ℝ} (hx : InQuiescentBox x) :
    sigmoid 250000 (x 0) < 1 / 63 ∧
    sigmoid 250000 (x 1) < 1 / 250001 ∧
    sigmoid 250000 (x 2) < 1 / 250001 ∧
    sigmoid 250000 (x 3) < 1 / 501 ∧
    sigmoid 250000 (x 4) < 1 / 250001 ∧
    sigmoid 250000 (x 5) < 1 / 250001 := by
  have heps : (1 : ℝ) < 250000 := by norm_num
  have hmono : Monotone (sigmoid 250000) := (sigmoid_strictMono heps).monotone
  have hstrict := sigmoid_strictMono heps
  have h0 := (hx 0).2; have h1 := (hx 1).2; have h2 := (hx 2).2
  have h3 := (hx 3).2; have h4 := (hx 4).2; have h5 := (hx 5).2
  simp only [quiescentBoxHi] at h0 h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (hmono h0) sigmoid_250000_neg_third_lt
  · exact lt_of_lt_of_eq (hstrict (by linarith only [h1] : x 1 < -1)) sigmoid_250000_neg_one_eq
  · exact lt_of_lt_of_eq (hstrict (by linarith only [h2] : x 2 < -1)) sigmoid_250000_neg_one_eq
  · exact lt_of_lt_of_eq (hstrict (by linarith only [h3] : x 3 < -1 / 2)) sigmoid_250000_neg_half_eq
  · exact lt_of_lt_of_eq (hstrict (by linarith only [h4] : x 4 < -1)) sigmoid_250000_neg_one_eq
  · exact lt_of_lt_of_eq (hstrict (by linarith only [h5] : x 5 < -1)) sigmoid_250000_neg_one_eq

private lemma quiescent_deriv_bound_at {x : Fin 6 → ℝ} (hx : InQuiescentBox x) (j : Fin 6) :
    sigmoidDeriv 250000 (x j) < qDerivBound j := by
  have heps : (1 : ℝ) < 250000 := by norm_num
  have hlog_pos : 0 < Real.log (250000 : ℝ) := Real.log_pos heps
  have hlog_lt := log_250000_lt_13
  have hf := quiescent_sigmoid_bounds hx
  have aux : ∀ (z B : ℝ), sigmoid 250000 z < B → sigmoidDeriv 250000 z < 13 * B := by
    intro z B hB
    have hfz := sigmoid_pos_and_lt_one (x := z) heps
    unfold sigmoidDeriv
    have h1 : sigmoid 250000 z * (1 - sigmoid 250000 z) < sigmoid 250000 z := by
      nlinarith only [hfz.1]
    have h2 : sigmoid 250000 z * (1 - sigmoid 250000 z) < B := lt_trans h1 hB
    have h3 : 0 < sigmoid 250000 z * (1 - sigmoid 250000 z) := by nlinarith only [hfz.1, hfz.2]
    nlinarith only [hlog_pos, hlog_lt, h2, h3]
  fin_cases j
  · simpa [qDerivBound, div_eq_mul_inv] using aux (x 0) (1 / 63) hf.1
  · simpa [qDerivBound, div_eq_mul_inv] using aux (x 1) (1 / 250001) hf.2.1
  · simpa [qDerivBound, div_eq_mul_inv] using aux (x 2) (1 / 250001) hf.2.2.1
  · simpa [qDerivBound, div_eq_mul_inv] using aux (x 3) (1 / 501) hf.2.2.2.1
  · simpa [qDerivBound, div_eq_mul_inv] using aux (x 4) (1 / 250001) hf.2.2.2.2.1
  · simpa [qDerivBound, div_eq_mul_inv] using aux (x 5) (1 / 250001) hf.2.2.2.2.2

private lemma quiescent_strict_self_map {c_py_ei c_i1_ei c_tc_ei c_tc_re : ℝ}
    (h1 : 0 ≤ c_py_ei ∧ c_py_ei ≤ 1) (h2 : 0 ≤ c_i1_ei ∧ c_i1_ei ≤ 1)
    (h3 : 0 ≤ c_tc_ei ∧ c_tc_ei ≤ 5) (h4 : 0 ≤ c_tc_re ∧ c_tc_re ≤ 15)
    {x : Fin 6 → ℝ} (hx : InQuiescentBox x) (i : Fin 6) :
    quiescentBoxLo i < fixedPointMap (paperBaseParams c_py_ei c_i1_ei c_tc_ei c_tc_re 0 0) x i ∧
    fixedPointMap (paperBaseParams c_py_ei c_i1_ei c_tc_ei c_tc_re 0 0) x i < quiescentBoxHi i := by
  have heps : (1 : ℝ) < 250000 := by norm_num
  have hf := quiescent_sigmoid_bounds hx
  have hp0 := (sigmoid_pos_and_lt_one (x := x 0) heps).1
  have hp1 := (sigmoid_pos_and_lt_one (x := x 1) heps).1
  have hp2 := (sigmoid_pos_and_lt_one (x := x 2) heps).1
  have hp3 := (sigmoid_pos_and_lt_one (x := x 3) heps).1
  have hp4 := (sigmoid_pos_and_lt_one (x := x 4) heps).1
  have hp5 := (sigmoid_pos_and_lt_one (x := x 5) heps).1
  fin_cases i
  · change quiescentBoxLo 0 < fixedPointMap _ x 0 ∧ fixedPointMap _ x 0 < quiescentBoxHi 0
    rw [fixedPointMap_0]
    simp only [paperBaseParams, quiescentBoxLo, quiescentBoxHi]
    constructor <;> linarith only [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
      hp0, hp1, hp2, hp3, hp4]
  · change quiescentBoxLo 1 < fixedPointMap _ x 1 ∧ fixedPointMap _ x 1 < quiescentBoxHi 1
    rw [fixedPointMap_1]
    simp only [paperBaseParams, quiescentBoxLo, quiescentBoxHi]
    constructor <;> linarith only [hf.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hp0, hp2, hp3, hp4]
  · change quiescentBoxLo 2 < fixedPointMap _ x 2 ∧ fixedPointMap _ x 2 < quiescentBoxHi 2
    rw [fixedPointMap_2]
    simp only [paperBaseParams, quiescentBoxLo, quiescentBoxHi]
    constructor <;> linarith only [hf.1, hf.2.1, hf.2.2.2.2.1, hp0, hp1, hp4]
  · change quiescentBoxLo 3 < fixedPointMap _ x 3 ∧ fixedPointMap _ x 3 < quiescentBoxHi 3
    rw [fixedPointMap_3]
    simp only [paperBaseParams, quiescentBoxLo, quiescentBoxHi]
    have ha : 0 ≤ c_py_ei * sigmoid 250000 (x 0) := mul_nonneg h1.1 (le_of_lt hp0)
    have hb : c_py_ei * sigmoid 250000 (x 0) ≤ 1 / 63 := by nlinarith only [h1.1, h1.2, hp0, hf.1]
    have hc : 0 ≤ c_i1_ei * sigmoid 250000 (x 1) := mul_nonneg h2.1 (le_of_lt hp1)
    have hd : c_i1_ei * sigmoid 250000 (x 1) < 1 / 250001 := by nlinarith only [h2.1, h2.2, hp1, hf.2.1]
    have he : 0 ≤ c_tc_ei * sigmoid 250000 (x 4) := mul_nonneg h3.1 (le_of_lt hp4)
    have hf4b : c_tc_ei * sigmoid 250000 (x 4) < 5 / 250001 := by nlinarith only [h3.1, h3.2, hp4, hf.2.2.2.2.1]
    exact ⟨by linarith only [ha, hd, he], by linarith only [hb, hc, hf4b]⟩
  · change quiescentBoxLo 4 < fixedPointMap _ x 4 ∧ fixedPointMap _ x 4 < quiescentBoxHi 4
    rw [fixedPointMap_4]
    simp only [paperBaseParams, quiescentBoxLo, quiescentBoxHi]
    constructor <;> linarith only [hf.1, hf.2.2.2.2.2, hp0, hp5]
  · change quiescentBoxLo 5 < fixedPointMap _ x 5 ∧ fixedPointMap _ x 5 < quiescentBoxHi 5
    rw [fixedPointMap_5]
    simp only [paperBaseParams, quiescentBoxLo, quiescentBoxHi]
    have he : 0 ≤ c_tc_re * sigmoid 250000 (x 4) := mul_nonneg h4.1 (le_of_lt hp4)
    have hf4b : c_tc_re * sigmoid 250000 (x 4) < 15 / 250001 := by nlinarith only [h4.1, h4.2, hp4, hf.2.2.2.2.1]
    exact ⟨by linarith only [hp0, he, hf.2.2.2.2.2], by linarith only [hf.1, hf4b, hp5]⟩

private lemma quiescent_row_qBound_le {c_py_ei c_i1_ei c_tc_ei c_tc_re : ℝ}
    (h1 : 0 ≤ c_py_ei ∧ c_py_ei ≤ 1) (h2 : 0 ≤ c_i1_ei ∧ c_i1_ei ≤ 1)
    (h3 : 0 ≤ c_tc_ei ∧ c_tc_ei ≤ 5) (h4 : 0 ≤ c_tc_re ∧ c_tc_re ≤ 15) (i : Fin 6) :
    ∑ j : Fin 6,
      |weightMatrix (paperBaseParams c_py_ei c_i1_ei c_tc_ei c_tc_re 0 0) i j| *
      qDerivBound j ≤ 53 / 63 := by
  fin_cases i
  · simp [weightMatrix, paperBaseParams, qDerivBound, Fin.sum_univ_six]; norm_num
  · simp [weightMatrix, paperBaseParams, qDerivBound, Fin.sum_univ_six]; norm_num
  · simp [weightMatrix, paperBaseParams, qDerivBound, Fin.sum_univ_six]; norm_num
  · simp [weightMatrix, paperBaseParams, qDerivBound, Fin.sum_univ_six]
    rw [abs_of_nonneg h1.1, abs_of_nonneg h2.1, abs_of_nonneg h3.1]
    linarith only [h1.2, h2.2, h3.2]
  · simp [weightMatrix, paperBaseParams, qDerivBound, Fin.sum_univ_six]; norm_num
  · simp [weightMatrix, paperBaseParams, qDerivBound, Fin.sum_univ_six]
    rw [abs_of_nonneg h4.1]
    norm_num
    linarith only [h4.2]

private lemma quiescent_row_gain_le {c_py_ei c_i1_ei c_tc_ei c_tc_re : ℝ}
    (h1 : 0 ≤ c_py_ei ∧ c_py_ei ≤ 1) (h2 : 0 ≤ c_i1_ei ∧ c_i1_ei ≤ 1)
    (h3 : 0 ≤ c_tc_ei ∧ c_tc_ei ≤ 5) (h4 : 0 ≤ c_tc_re ∧ c_tc_re ≤ 15)
    {x : Fin 6 → ℝ} (hx : InQuiescentBox x) (i : Fin 6) :
    ∑ j : Fin 6,
      |weightMatrix (paperBaseParams c_py_ei c_i1_ei c_tc_ei c_tc_re 0 0) i j| *
      sigmoidDeriv 250000 (x j) ≤ 53 / 63 := by
  calc ∑ j : Fin 6,
        |weightMatrix (paperBaseParams c_py_ei c_i1_ei c_tc_ei c_tc_re 0 0) i j| *
        sigmoidDeriv 250000 (x j)
      ≤ ∑ j : Fin 6,
        |weightMatrix (paperBaseParams c_py_ei c_i1_ei c_tc_ei c_tc_re 0 0) i j| *
        qDerivBound j := by
        refine Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (le_of_lt (quiescent_deriv_bound_at hx j)) (abs_nonneg _)
    _ ≤ 53 / 63 := quiescent_row_qBound_le h1 h2 h3 h4 i

/-- **Theorem 6 (Certified Quiescent Down-State Existence & Universal Multistability Across Figs. 2–5)**:
    For the exact published Tabatabaee et al. (2021) parameters (`paperBaseParams`, `a_{py} = a_{tc} = 0`),
    **uniformly** across ALL parameter sweeps of Figs. 2, 3, 4, and 5
    (`c_{py_ei} ∈ [0, 1]`, `c_{i1_ei} ∈ [0, 1]`, `c_{tc_ei} ∈ [0, 5]`, `c_{tc_re} ∈ [0, 15]`):
    1. There exists a **unique** hyperpolarized quiescent equilibrium `x_Q* ∈ quiescentBox`;
    2. Every complex eigenvalue `λ` of the 6×6 Jacobian `jac6D P x_Q*` satisfies
       `λ.re ≤ -1/63 < 0` (strict local asymptotic stability);
    3. Every autonomous trajectory initialized in `quiescentBox` remains trapped in `quiescentBox`
       for all `t ≥ 0` (proving universal multistability between cortical silence and the active
       Hopf/seizure branch tracked in Figs. 2–5). -/
theorem solution_quiescent_downstate_existence_and_multistability
    {c_py_ei c_i1_ei c_tc_ei c_tc_re : ℝ}
    (h1 : 0 ≤ c_py_ei ∧ c_py_ei ≤ 1) (h2 : 0 ≤ c_i1_ei ∧ c_i1_ei ≤ 1)
    (h3 : 0 ≤ c_tc_ei ∧ c_tc_ei ≤ 5) (h4 : 0 ≤ c_tc_re ∧ c_tc_re ≤ 15) :
    let P := paperBaseParams c_py_ei c_i1_ei c_tc_ei c_tc_re 0 0
    (∃! x : Fin 6 → ℝ, InQuiescentBox x ∧ IsAutoEquilibrium P x) ∧
    (∀ x : Fin 6 → ℝ, InQuiescentBox x → ∀ (lam : ℂ) (v : Fin 6 → ℂ), v ≠ 0 →
      Matrix.mulVec ((jac6D P x).map Complex.ofReal) v = lam • v →
      lam.re ≤ -1 / 63) ∧
    (∀ x : ℝ → Fin 6 → ℝ,
      (∀ t ≥ 0, ∀ i : Fin 6, HasDerivAt (fun s => x s i) (rhsAuto P (x t) i) t) →
      InQuiescentBox (x 0) → ∀ t ≥ 0, InQuiescentBox (x t)) := by
  intro P
  have hP : ValidParams P := by
    unfold ValidParams P paperBaseParams
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, h1.1, h2.1, h3.1, by norm_num, by norm_num, by norm_num, by norm_num,
      h4.1, by norm_num, by norm_num⟩
  have htauMin : tauMin P = 1 / 10 := by
    unfold tauMin P paperBaseParams
    norm_num
  have hS_closed : IsClosed {x : Fin 6 → ℝ | InQuiescentBox x} := by
    have hset : {x : Fin 6 → ℝ | InQuiescentBox x} =
        ⋂ i : Fin 6, {x : Fin 6 → ℝ | quiescentBoxLo i ≤ x i ∧ x i ≤ quiescentBoxHi i} := by
      ext x
      simp [InQuiescentBox]
    rw [hset]
    refine isClosed_iInter fun i => ?_
    exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  have _ : CompleteSpace {x : Fin 6 → ℝ // InQuiescentBox x} := hS_closed.completeSpace_coe
  let Gsub : {x : Fin 6 → ℝ // InQuiescentBox x} → {x : Fin 6 → ℝ // InQuiescentBox x} :=
    fun x => ⟨fixedPointMap P x.1, fun i =>
      ⟨le_of_lt (quiescent_strict_self_map h1 h2 h3 h4 x.2 i).1,
       le_of_lt (quiescent_strict_self_map h1 h2 h3 h4 x.2 i).2⟩⟩
  let K : NNReal := ⟨53 / 63, by norm_num⟩
  have hKlt : K < 1 := NNReal.coe_lt_coe.mp (by show (53 / 63 : ℝ) < 1; norm_num)
  have hcontr : ContractingWith K Gsub := by
    refine ⟨hKlt, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have hdist_sub : dist (Gsub x) (Gsub y) = dist (fixedPointMap P x.1) (fixedPointMap P y.1) := rfl
    have hdist_xy : dist x y = dist x.1 y.1 := rfl
    rw [hdist_sub, hdist_xy]
    have hnonneg : 0 ≤ (K : ℝ) * dist x.1 y.1 := mul_nonneg K.coe_nonneg dist_nonneg
    rw [dist_pi_le_iff hnonneg]
    intro i
    rw [Real.dist_eq]
    have hdiff : fixedPointMap P x.1 i - fixedPointMap P y.1 i =
        ∑ j : Fin 6, weightMatrix P i j * (sigmoid 250000 (x.1 j) - sigmoid 250000 (y.1 j)) := by
      unfold fixedPointMap
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      change weightMatrix P i j * sigmoid 250000 (x.1 j) -
          weightMatrix P i j * sigmoid 250000 (y.1 j) = _
      ring
    rw [hdiff]
    have hMj : ∀ j : Fin 6,
        |sigmoid 250000 (x.1 j) - sigmoid 250000 (y.1 j)| ≤ qDerivBound j * dist x.1 y.1 := by
      intro j
      have hdj : |x.1 j - y.1 j| ≤ dist x.1 y.1 := by
        simpa [Real.dist_eq] using dist_le_pi_dist x.1 y.1 j
      have heps : (1 : ℝ) < 250000 := by norm_num
      have hlip_j : |sigmoid 250000 (x.1 j) - sigmoid 250000 (y.1 j)| ≤
          qDerivBound j * |x.1 j - y.1 j| := by
        refine sigmoid_abs_sub_le_on (a := quiescentBoxLo j) (b := quiescentBoxHi j) heps
          (x.2 j) (y.2 j) ?_
        intro z hlo hhi
        have hbox : InQuiescentBox (Function.update x.1 j z) := by
          intro k
          by_cases hk : k = j
          · subst hk; simp [hlo, hhi]
          · simp [hk, x.2 k]
        have hd := quiescent_deriv_bound_at hbox j
        simpa using le_of_lt hd
      have hB0 : 0 ≤ qDerivBound j := by fin_cases j <;> simp [qDerivBound] <;> norm_num
      exact le_trans hlip_j (mul_le_mul_of_nonneg_left hdj hB0)
    calc |∑ j : Fin 6, weightMatrix P i j * (sigmoid 250000 (x.1 j) - sigmoid 250000 (y.1 j))|
        ≤ ∑ j : Fin 6, |weightMatrix P i j * (sigmoid 250000 (x.1 j) - sigmoid 250000 (y.1 j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 6, |weightMatrix P i j| * (qDerivBound j * dist x.1 y.1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hMj j) (abs_nonneg _)
      _ = (∑ j : Fin 6, |weightMatrix P i j| * qDerivBound j) * dist x.1 y.1 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (K : ℝ) * dist x.1 y.1 :=
          mul_le_mul_of_nonneg_right (quiescent_row_qBound_le h1 h2 h3 h4 i) dist_nonneg
  have hQ0 : InQuiescentBox quiescentBoxLo := by
    intro i
    refine ⟨le_rfl, ?_⟩
    fin_cases i <;> simp [quiescentBoxLo, quiescentBoxHi] <;> norm_num
  have heq_iff : ∀ x : Fin 6 → ℝ, IsAutoEquilibrium P x ↔ fixedPointMap P x = x := by
    intro x
    constructor
    · intro hx
      ext i
      have h0 := hx i
      unfold rhsAuto at h0
      have hsub := (mul_eq_zero.mp h0).resolve_left (ne_of_gt (tauVec_pos hP i))
      linarith only [hsub]
    · intro hfp i
      unfold rhsAuto
      rw [congrFun hfp i, sub_self, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rcases hcontr.exists_fixedPoint ⟨quiescentBoxLo, hQ0⟩ (edist_ne_top _ _) with
      ⟨xstar, hfp, _, _⟩
    refine ⟨xstar.1, ⟨xstar.2, (heq_iff xstar.1).mpr (congrArg Subtype.val hfp)⟩, ?_⟩
    intro y ⟨hyQ, hyEq⟩
    have hyfp : Gsub ⟨y, hyQ⟩ = ⟨y, hyQ⟩ := Subtype.ext ((heq_iff y).mp hyEq)
    have hd : dist (⟨y, hyQ⟩ : {x : Fin 6 → ℝ // InQuiescentBox x}) xstar ≤
        (K : ℝ) * dist (⟨y, hyQ⟩ : {x : Fin 6 → ℝ // InQuiescentBox x}) xstar := by
      have h1 := hcontr.2.dist_le_mul ⟨y, hyQ⟩ xstar
      rwa [hyfp, hfp.eq] at h1
    have hK_lt : (K : ℝ) < 1 := by show (53 / 63 : ℝ) < 1; norm_num
    have h0 : dist (⟨y, hyQ⟩ : {x : Fin 6 → ℝ // InQuiescentBox x}) xstar = 0 := by
      nlinarith only [hd, hK_lt, dist_nonneg (x := (⟨y, hyQ⟩ : {x : Fin 6 → ℝ // InQuiescentBox x})) (y := xstar)]
    exact congrArg Subtype.val (dist_eq_zero.mp h0)
  · intro x hx lam v hv heig
    have hle := gershgorin_re_le hP x (κ := 53 / 63) (by norm_num)
      (fun i => quiescent_row_gain_le h1 h2 h3 h4 hx i) hv heig
    rw [htauMin] at hle
    linarith only [hle]
  · intro x hsol h0 t ht
    by_contra hnot
    let S : Set ℝ := {s | 0 ≤ s ∧ s ≤ t ∧ ¬ InQuiescentBox (x s)}
    have hS_ne : S.Nonempty := ⟨t, ht, le_rfl, hnot⟩
    have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1⟩
    let t0 : ℝ := sInf S
    have ht0_nonneg : 0 ≤ t0 := le_csInf hS_ne fun s hs => hs.1
    have ht0_le_t : t0 ≤ t := csInf_le hS_bdd ⟨ht, le_rfl, hnot⟩
    have ht0_in : InQuiescentBox (x t0) := by
      by_cases hzero : t0 = 0
      · rwa [hzero]
      · have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0_nonneg (Ne.symm hzero)
        intro i
        have hci : ContinuousAt (fun s => x s i) t0 := (hsol t0 ht0_nonneg i).continuousAt
        have hlo_t0 : quiescentBoxLo i ≤ x t0 i := by
          by_contra hlt
          have hlt' : x t0 i < quiescentBoxLo i := lt_of_not_ge hlt
          have hmem : {s | x s i < quiescentBoxLo i} ∈ nhds t0 :=
            hci.preimage_mem_nhds (Iio_mem_nhds hlt')
          rcases Metric.mem_nhds_iff.mp hmem with ⟨δ, hδ, hball⟩
          let s1 : ℝ := max 0 (t0 - δ / 2)
          have hs1_lt : s1 < t0 := max_lt ht0_pos (by linarith only [hδ])
          have hs1_ge : 0 ≤ s1 := le_max_left _ _
          have hs1_ball : s1 ∈ Metric.ball t0 δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith only [hδ, le_max_right (0 : ℝ) (t0 - δ / 2)],
              by linarith only [hs1_lt, hδ]⟩
          have hs1_out : x s1 i < quiescentBoxLo i := hball hs1_ball
          have hs1_S : s1 ∈ S := ⟨hs1_ge, le_of_lt (lt_of_lt_of_le hs1_lt ht0_le_t),
            fun hQ => not_le_of_gt hs1_out (hQ i).1⟩
          exact not_le_of_gt hs1_lt (csInf_le hS_bdd hs1_S)
        have hhi_t0 : x t0 i ≤ quiescentBoxHi i := by
          by_contra hgt
          have hgt' : quiescentBoxHi i < x t0 i := lt_of_not_ge hgt
          have hmem : {s | quiescentBoxHi i < x s i} ∈ nhds t0 :=
            hci.preimage_mem_nhds (Ioi_mem_nhds hgt')
          rcases Metric.mem_nhds_iff.mp hmem with ⟨δ, hδ, hball⟩
          let s1 : ℝ := max 0 (t0 - δ / 2)
          have hs1_lt : s1 < t0 := max_lt ht0_pos (by linarith only [hδ])
          have hs1_ge : 0 ≤ s1 := le_max_left _ _
          have hs1_ball : s1 ∈ Metric.ball t0 δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith only [hδ, le_max_right (0 : ℝ) (t0 - δ / 2)],
              by linarith only [hs1_lt, hδ]⟩
          have hs1_out : quiescentBoxHi i < x s1 i := hball hs1_ball
          have hs1_S : s1 ∈ S := ⟨hs1_ge, le_of_lt (lt_of_lt_of_le hs1_lt ht0_le_t),
            fun hQ => not_le_of_gt hs1_out (hQ i).2⟩
          exact not_le_of_gt hs1_lt (csInf_le hS_bdd hs1_S)
        exact ⟨hlo_t0, hhi_t0⟩
    have hstay_i : ∀ i : Fin 6, ∃ δ > 0, ∀ s, t0 ≤ s → s < t0 + δ →
        quiescentBoxLo i ≤ x s i ∧ x s i ≤ quiescentBoxHi i := by
      intro i
      have hderiv := hsol t0 ht0_nonneg i
      have hcont := hderiv.continuousAt
      have hbound := ht0_in i
      have hstr := quiescent_strict_self_map h1 h2 h3 h4 ht0_in i
      have htau := tauVec_pos hP i
      have hlo_stay : ∃ δ1 > 0, ∀ s, t0 ≤ s → s < t0 + δ1 → quiescentBoxLo i ≤ x s i := by
        by_cases hlt : quiescentBoxLo i < x t0 i
        · rcases Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds (Ioi_mem_nhds hlt)) with
            ⟨δ1, hδ1, hball⟩
          refine ⟨δ1, hδ1, fun s hs1 hs2 => le_of_lt (hball ?_)⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith only [hs1, hδ1], by linarith only [hs2]⟩
        · have heq : x t0 i = quiescentBoxLo i := le_antisymm (not_lt.mp hlt) hbound.1
          have hd_pos : 0 < rhsAuto P (x t0) i := by
            unfold rhsAuto
            rw [heq]
            exact mul_pos htau (sub_pos.mpr hstr.1)
          have hlim := hderiv.tendsto_slope_zero_right
          have hev : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
              0 < h⁻¹ * (x (t0 + h) i - x t0 i) :=
            hlim.eventually (Ioi_mem_nhds hd_pos)
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
          rcases hev with ⟨δ1, hδ1, hball⟩
          refine ⟨δ1, hδ1, fun s hs1 hs2 => ?_⟩
          by_cases hseq : s = t0
          · rw [hseq, heq]
          · have hpos : 0 < s - t0 := sub_pos.mpr (lt_of_le_of_ne hs1 (Ne.symm hseq))
            have hm : dist (s - t0) (0 : ℝ) < δ1 := by
              rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
              linarith only [hs2]
            have hq := hball hm hpos
            have hmul : 0 < x s i - x t0 i := by
              have h1' := mul_pos hpos hq
              have h2' : (s - t0) * ((s - t0)⁻¹ * (x (t0 + (s - t0)) i - x t0 i)) =
                  x s i - x t0 i := by
                rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
                ring_nf
              linarith only [h1', h2']
            linarith only [hmul, heq]
      have hhi_stay : ∃ δ2 > 0, ∀ s, t0 ≤ s → s < t0 + δ2 → x s i ≤ quiescentBoxHi i := by
        by_cases hlt : x t0 i < quiescentBoxHi i
        · rcases Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds (Iio_mem_nhds hlt)) with
            ⟨δ2, hδ2, hball⟩
          refine ⟨δ2, hδ2, fun s hs1 hs2 => le_of_lt (hball ?_)⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith only [hs1, hδ2], by linarith only [hs2]⟩
        · have heq : x t0 i = quiescentBoxHi i := le_antisymm hbound.2 (not_lt.mp hlt)
          have hd_neg : rhsAuto P (x t0) i < 0 := by
            unfold rhsAuto
            rw [heq]
            exact mul_neg_of_pos_of_neg htau (sub_neg.mpr hstr.2)
          have hlim := hderiv.tendsto_slope_zero_right
          have hev : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
              h⁻¹ * (x (t0 + h) i - x t0 i) < 0 :=
            hlim.eventually (Iio_mem_nhds hd_neg)
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
          rcases hev with ⟨δ2, hδ2, hball⟩
          refine ⟨δ2, hδ2, fun s hs1 hs2 => ?_⟩
          by_cases hseq : s = t0
          · rw [hseq, heq]
          · have hpos : 0 < s - t0 := sub_pos.mpr (lt_of_le_of_ne hs1 (Ne.symm hseq))
            have hm : dist (s - t0) (0 : ℝ) < δ2 := by
              rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
              linarith only [hs2]
            have hq := hball hm hpos
            have hmul : x s i - x t0 i < 0 := by
              have h1' := mul_neg_of_pos_of_neg hpos hq
              have h2' : (s - t0) * ((s - t0)⁻¹ * (x (t0 + (s - t0)) i - x t0 i)) =
                  x s i - x t0 i := by
                rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
                ring_nf
              linarith only [h1', h2']
            linarith only [hmul, heq]
      rcases hlo_stay with ⟨δ1, hδ1, hlo_s⟩
      rcases hhi_stay with ⟨δ2, hδ2, hhi_s⟩
      exact ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs1 hs2 =>
        ⟨hlo_s s hs1 (lt_of_lt_of_le hs2 (by linarith only [min_le_left δ1 δ2])),
         hhi_s s hs1 (lt_of_lt_of_le hs2 (by linarith only [min_le_right δ1 δ2]))⟩⟩
    choose δ hδ_pos hδ_stay using hstay_i
    let δmin : ℝ := min (δ 0) (min (δ 1) (min (δ 2) (min (δ 3) (min (δ 4) (δ 5)))))
    have hδmin_pos : 0 < δmin :=
      lt_min (hδ_pos 0) (lt_min (hδ_pos 1) (lt_min (hδ_pos 2)
        (lt_min (hδ_pos 3) (lt_min (hδ_pos 4) (hδ_pos 5)))))
    have hδmin_le : ∀ i : Fin 6, δmin ≤ δ i := by
      intro i
      fin_cases i
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_left _ _)))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    rcases (Real.lt_sInf_add_pos hS_ne hδmin_pos) with ⟨s_out, hs_out_S, hs_out_lt⟩
    have hs_ge_t0 : t0 ≤ s_out := csInf_le hS_bdd hs_out_S
    have hs_in : InQuiescentBox (x s_out) := fun i =>
      hδ_stay i s_out hs_ge_t0 (lt_of_lt_of_le hs_out_lt (by linarith only [hδmin_le i]))
    exact hs_out_S.2.2 hs_in

/-! ### Solution Theorem 7: Effective Bias Scaling (`+ N_py`, `+ N_tc` Placement Outside `τ`) -/

/-- **Theorem 7 (Effective Bias Scaling of External Cortical and Sensory Inputs)**:
    Because Eqs. (1) and (5) place `+ N_py` and `+ N_tc` outside `τ_1 (...)` and `τ_5 (...)`,
    the autonomous resting-threshold shifts are `B_{Npy} / τ_1` and `B_{Ntc} / τ_5`, which
    differ from an inside-`τ` reading (`B_{Npy}` and `B_{Ntc}`) by the exact multiplicative
    factors `τ_1` and `τ_5`. At the published Fig. 1 parameters (`τ_1 = 21.5, B_{Npy} = 0.7`;
    `τ_5 = 3.8, B_{Ntc} = 0.1`), this is an exact `21.5`-fold cortical bias factor and
    `3.8`-fold thalamic bias factor. -/
theorem solution_effective_bias_scaling_and_N_placement
    (P : ThalamoCorticalParams) (hτ1 : P.tau1 ≠ 0) (hτ5 : P.tau5 ≠ 0)
    (hBpy : P.B_Npy ≠ 0) (hBtc : P.B_Ntc ≠ 0) :
    (insideTauBias P 0 - P.h_py) / (effBias P 0 - P.h_py) = P.tau1 ∧
    (insideTauBias P 4 - P.h_tc) / (effBias P 4 - P.h_tc) = P.tau5 ∧
    (let P0 := paperBaseParams (4 / 5) (3 / 10) (9 / 2) 10 0 0;
      (insideTauBias P0 0 - P0.h_py) / (effBias P0 0 - P0.h_py) = 43 / 2 ∧
      (insideTauBias P0 4 - P0.h_tc) / (effBias P0 4 - P0.h_tc) = 19 / 5 ∧
      effBias P0 0 = -79 / 215 ∧ effBias P0 4 = -47 / 19) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [insideTauBias, effBias]
    field_simp [hτ1, hBpy]
    ring
  · simp only [insideTauBias, effBias]
    field_simp [hτ5, hBtc]
    ring
  · simp only [insideTauBias, effBias, paperBaseParams]
    norm_num

/-! ### Solution Theorem 8: Published Table 1, Fig. 4 & Results §1 Errata Audit -/

/-- **Theorem 8 (Audit of Published Classification & Forcing Errata in Tabatabaee et al. 2021)**:
    Formally proves four concrete inconsistencies in the published text:
    1. **Table 1 / Fig. 4 "Atypical absence seizure" empty-set contradiction**: printing
       `DF > 4 Hz and DF < 2 Hz` (logical conjunction instead of disjunction `or`) makes the
       class empty for every real frequency `DF`.
    2. **Table 1 non-disjointness (Typical Absence vs. Clonic overlap)**: `(DF = 3, minDiff = 1/10,
       maxDiff = 1/10)` simultaneously satisfies both `table1TypicalAbsence` and `table1Clonic`.
    3. **Table 1 vs. Fig. 4 contradiction on Slow Rhythmic activity**: `DF = 5, pmax1 = -1/2`
       satisfies Table 1's `DF < 15 Hz` rule while violating Fig. 4's `DF = 0 Hz` rule.
    4. **Results §1 missing factor `π` in periodic forcing**: at `B = 7/10, a = 1/50, f = 1 Hz,
       t = 1/4 s`, Eq. (7) yields `sin(π/2) = 1` (`N_py = 18/25`), whereas the Results §1
       formula `sin(2 f t)` yields `sin(1/2) < 1`, strictly under-predicting the peak amplitude. -/
theorem solution_published_classification_and_forcing_errata_audit :
    (∀ DF minDiff : ℝ, ¬ table1AtypicalAbsence DF minDiff) ∧
    (∃ DF minDiff maxDiff : ℝ,
      table1TypicalAbsence DF minDiff ∧ table1Clonic DF minDiff maxDiff) ∧
    (∃ DF pmax1 : ℝ, table1SlowRhythmic DF pmax1 ∧ ¬ fig4SlowRhythmic DF) ∧
    (let P := paperBaseParams (4 / 5) (3 / 10) (9 / 2) 10 (1 / 50) (1 / 50);
      Npy P (1 / 4) = 18 / 25 ∧
      publishedResultsForcingErr P.B_Npy P.a_py P.f_py (1 / 4) < Npy P (1 / 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro DF minDiff h
    unfold table1AtypicalAbsence at h
    linarith only [h.1.1, h.1.2]
  · refine ⟨3, 1 / 10, 1 / 10, ?_, ?_⟩
    · unfold table1TypicalAbsence; norm_num
    · unfold table1Clonic; norm_num
  · refine ⟨5, -1 / 2, ?_, ?_⟩
    · unfold table1SlowRhythmic; norm_num
    · unfold fig4SlowRhythmic; norm_num
  · dsimp only
    have hsin_pi2 : Real.sin (2 * Real.pi * 1 * (1 / 4)) = 1 := by
      have harg : 2 * Real.pi * 1 * (1 / 4 : ℝ) = Real.pi / 2 := by ring
      rw [harg, Real.sin_pi_div_two]
    have hNpy : Npy (paperBaseParams (4 / 5) (3 / 10) (9 / 2) 10 (1 / 50) (1 / 50)) (1 / 4) =
        18 / 25 := by
      unfold Npy paperBaseParams
      dsimp only
      rw [hsin_pi2]
      norm_num
    refine ⟨hNpy, ?_⟩
    rw [hNpy]
    unfold publishedResultsForcingErr paperBaseParams
    dsimp only
    have hsin_half : Real.sin (2 * 1 * (1 / 4 : ℝ)) < 1 := by
      have harg : (2 * 1 * (1 / 4 : ℝ)) = 1 / 2 := by ring
      rw [harg]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      calc Real.sin (1 / 2 : ℝ) < Real.sin (Real.pi / 2) :=
            Real.strictMonoOn_sin
              ⟨by linarith only [hpi], by linarith only [hpi]⟩
              ⟨by linarith only [hpi], le_rfl⟩
              (by linarith only [hpi])
        _ = 1 := Real.sin_pi_div_two
    linarith only [hsin_half]

end

end BioProblems.SpinyStellateEpilepsyNeuralMass
