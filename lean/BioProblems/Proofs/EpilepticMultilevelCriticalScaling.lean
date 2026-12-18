import BioProblems.Statements.EpilepticMultilevelCriticalScaling
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Formal Proofs for Spatial and Temporal Multilevel Dynamics and Critical Scaling in Epileptic Seizures

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites formalizing and auditing
Christian Meisel & Christian Kuehn (2011),
*On spatial and temporal multilevel dynamics and scaling effects in epileptic seizures*,
arXiv:1103.5934 (q-bio.NC, math.DS), `eeg_CM_CK8.tex` (Eqs. 1–14, Figs. 1–9, Appendix A):

1. `solution_fhn_critical_manifold_folds_and_erratum1`
2. `solution_fhn_equilibria_bifurcation_and_erratum2`
3. `solution_fhn_ou_variance_critical_scaling`
4. `solution_hopf_subcritical_basin_and_escape`
5. `solution_hopf_lyapunov_covariance_scaling_and_erratum3`
6. `solution_mlcc_cauchy_schwarz_and_erratum4`
7. `solution_wavelet_coherence_pli_mpc_and_errata5_6`
-/

namespace BioProblems.EpilepticMultilevelCriticalScaling

noncomputable section

/-! ### Helper Lemmas -/

/-- Every complex root of `z^2 + b z + c = 0` with `b > 0, c > 0` has `Re(z) < 0`. -/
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

/-- Characteristic determinant of a `2×2` matrix `!![a, b; c, d]` over `ℂ`. -/
private lemma char_det_fin2 (z a b c d : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![a, b; c, d]) =
      z ^ 2 + (-(a + d)) * z + (a * d - b * c) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, ↓reduceIte, mul_one,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, mul_zero]
  ring

/-- Helper: `Real.sqrt 3 ^ 2 = 3`. -/
private lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

/-- Helper: `0 < Real.sqrt 3`. -/
private lemma sqrt3_pos : (0 : ℝ) < Real.sqrt 3 :=
  Real.sqrt_pos.mpr (by norm_num)

/-- Helper: `xFoldMinus = -(1 / √3)` satisfies `3 * xFoldMinus ^ 2 = 1`. -/
private lemma three_mul_xFoldMinus_sq : 3 * xFoldMinus ^ 2 = 1 := by
  unfold xFoldMinus
  have hs : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  field_simp [hs]
  linarith [sq_sqrt3]

/-- Helper: `xFoldPlus = 1 / √3` satisfies `3 * xFoldPlus ^ 2 = 1`. -/
private lemma three_mul_xFoldPlus_sq : 3 * xFoldPlus ^ 2 = 1 := by
  unfold xFoldPlus
  have hs : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  field_simp [hs]
  linarith [sq_sqrt3]

/-- Real finite Cauchy-Schwarz in ratio form: if `A > 0, B > 0` and `(∑ u_t v_t)^2 ≤ A * B`,
    then `|(∑ u_t v_t) / √(A * B)| ≤ 1`. -/
private lemma abs_div_sqrt_le_one {S A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hcs : S ^ 2 ≤ A * B) :
    |S / Real.sqrt (A * B)| ≤ 1 := by
  have hAB : 0 < A * B := mul_pos hA hB
  have hsq : 0 < Real.sqrt (A * B) := Real.sqrt_pos.mpr hAB
  rw [abs_div, abs_of_pos hsq, div_le_one hsq]
  have hle : |S| ^ 2 ≤ Real.sqrt (A * B) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt hAB.le]
    exact hcs
  nlinarith [abs_nonneg S, hsq]

/-- Helper: sum of squares over a sub-range is bounded by the full range sum. -/
private lemma sum_sq_shift_le {N tau : ℕ} (htau : tau ≤ N) (F : ℕ → ℝ) :
    ∑ t ∈ Finset.range (N - tau), F (t + tau) ^ 2 ≤ ∑ t ∈ Finset.range N, F t ^ 2 := by
  have hinj : Set.InjOn (fun t : ℕ => t + tau) (Finset.range (N - tau) : Set ℕ) := by
    intro a _ b _ hab; dsimp only at hab; omega
  have hsub : (Finset.range (N - tau)).image (fun t => t + tau) ⊆ Finset.range N := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht ⊢
    omega
  calc
    ∑ t ∈ Finset.range (N - tau), F (t + tau) ^ 2
        = ∑ x ∈ (Finset.range (N - tau)).image (fun t => t + tau), F x ^ 2 := by
          symm
          exact Finset.sum_image (fun a ha b hb h => hinj ha hb h)
    _ ≤ ∑ x ∈ Finset.range N, F x ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

/-- Helper: prefix sum of squares is bounded by the full range sum. -/
private lemma sum_sq_prefix_le {N tau : ℕ} (G : ℕ → ℝ) :
    ∑ t ∈ Finset.range (N - tau), G t ^ 2 ≤ ∑ t ∈ Finset.range N, G t ^ 2 := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro _ _ _; exact sq_nonneg _

/-- Helper: counting unordered distinct pairs `i < j` in `Finset.range n` gives `Nat.choose n 2`. -/
private lemma sum_lt_one_eq_choose (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then (1 : ℝ) else 0) =
      (Nat.choose n 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hlast : ∑ j ∈ Finset.range (k + 1), (if k < j then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      have : ¬ k < j := by omega
      simp [this]
    rw [hlast, add_zero]
    have hsplit :
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (k + 1), (if i < j then (1 : ℝ) else 0) =
          (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, if i < j then (1 : ℝ) else 0) +
          ∑ i ∈ Finset.range k, (1 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_range_succ]
      rw [Finset.mem_range] at hi
      simp [hi]
    rw [hsplit, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hch : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch]
    push_cast
    ring

/-- Helper: `2 * (Nat.choose n 2 : ℝ) = n * (n - 1)` for `n ≥ 1`. -/
private lemma two_mul_choose_two (n : ℕ) :
    2 * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have hnat : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact Nat.even_mul_pred_self n |>.two_dvd
  cases n with
  | zero => simp
  | succ k =>
    have hcast : (2 * Nat.choose (k + 1) 2 : ℝ) = ((k + 1) * k : ℕ) := by
      exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith

/-! ### 1. Scale 1A: FHN Critical Manifold, Folds, Fast-Slow Stability & Erratum 1 -/

/-- **Theorem Suite 1 (Scale 1A — Single-Neuron FHN Critical Manifold, Folds & Erratum 1)**:
    Establishes the exact geometry and fast-slow stability decomposition of the FitzHugh-Nagumo
    critical manifold `C_0 = {y = x - x^3}` (Sec. 2, Eqs. 1–2, lines 117–142), proves exact
    global cubic factorization and bijectivity on the refractory branch `C_0^{a-}`, and formally
    audits **Published Erratum 1** (line 124 misprints fold points as
    `(± x^{-1/3}, c_0(± x^{-1/3}))` instead of `(± 3^{-1/2}, ± 2/(3√3))`). -/
theorem solution_fhn_critical_manifold_folds_and_erratum1 :
    (∀ x : ℝ, HasDerivAt c0 (fhnFastDeriv x) x ∧ HasDerivAt fhnFastDeriv (-6 * x) x) ∧
    (∀ x : ℝ, fhnFastDeriv x = 0 ↔ x = xFoldMinus ∨ x = xFoldPlus) ∧
    (c0 xFoldMinus = yFoldMinus ∧ c0 xFoldPlus = yFoldPlus ∧
      yFoldMinus < 0 ∧ 0 < yFoldPlus ∧
      -6 * xFoldMinus = 2 * Real.sqrt 3 ∧ -6 * xFoldPlus = -(2 * Real.sqrt 3)) ∧
    ((∀ x : ℝ, x < xFoldMinus ∨ xFoldPlus < x → fhnFastDeriv x < 0) ∧
     (∀ x : ℝ, xFoldMinus < x ∧ x < xFoldPlus → 0 < fhnFastDeriv x)) ∧
    (∀ δ : ℝ,
      c0 (xFoldMinus - δ) - yFoldMinus = δ ^ 2 * (Real.sqrt 3 + δ) ∧
      -(fhnFastDeriv (xFoldMinus - δ)) = δ * (2 * Real.sqrt 3 + 3 * δ)) ∧
    StrictAntiOn c0 (Set.Iic xFoldMinus) ∧
    (fhnFastDeriv 1 = -2 ∧
      fhnFastDeriv ((3 : ℝ) ^ (-(1 / 3 : ℝ))) = 1 - (3 : ℝ) ^ (1 / 3 : ℝ) ∧
      fhnFastDeriv ((3 : ℝ) ^ (-(1 / 3 : ℝ))) < 0 ∧
      fhnFastDeriv (-((3 : ℝ) ^ (-(1 / 3 : ℝ)))) < 0) := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := sqrt3_pos
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  have hfold_val : c0 xFoldMinus = yFoldMinus ∧ c0 xFoldPlus = yFoldPlus := by
    constructor
    · unfold c0 xFoldMinus yFoldMinus
      have hne : Real.sqrt 3 ≠ 0 := hs3.ne'
      field_simp [hne]
      nlinarith [hsq3]
    · unfold c0 xFoldPlus yFoldPlus
      have hne : Real.sqrt 3 ≠ 0 := hs3.ne'
      field_simp [hne]
      nlinarith [hsq3]
  have hcubic : ∀ δ : ℝ,
      c0 (xFoldMinus - δ) - yFoldMinus = δ ^ 2 * (Real.sqrt 3 + δ) ∧
      -(fhnFastDeriv (xFoldMinus - δ)) = δ * (2 * Real.sqrt 3 + 3 * δ) := by
    intro δ
    constructor
    · unfold c0 xFoldMinus yFoldMinus
      have hne : Real.sqrt 3 ≠ 0 := hs3.ne'
      field_simp [hne]
      ring_nf
      rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring,
          show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, hsq3]
      ring
    · unfold fhnFastDeriv xFoldMinus
      have hne : Real.sqrt 3 ≠ 0 := hs3.ne'
      field_simp [hne]
      ring_nf
      rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, hsq3]
      ring
  refine ⟨?_, ?_, ?_, ?_, hcubic, ?_, ?_⟩
  · -- (1) Exact first and second derivatives of c_0(x) = x - x^3
    intro x
    constructor
    · have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
        simpa using (hasDerivAt_pow 3 x)
      exact h1.fun_sub h2
    · have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
      have h2 : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (3 * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul 3
      have hsub : HasDerivAt fhnFastDeriv (0 - 3 * (2 * x)) x := h1.fun_sub h2
      simpa [show (0 : ℝ) - 3 * (2 * x) = -6 * x by ring] using hsub
  · -- (2) Exact fold characterization fhnFastDeriv x = 0 ↔ x = ± 1/√3
    intro x
    unfold fhnFastDeriv xFoldMinus xFoldPlus
    have hne : Real.sqrt 3 ≠ 0 := hs3.ne'
    constructor
    · intro h
      have hsq : x ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
        field_simp [hne]
        rw [hsq3]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · exact Or.inr hpos
      · exact Or.inl hneg
    · rintro (rfl | rfl)
      · field_simp [hne]; linarith [hsq3]
      · field_simp [hne]; linarith [hsq3]
  · -- (3) Fold coordinates, signs, and non-degenerate quadratic curvatures
    refine ⟨hfold_val.1, hfold_val.2, ?_, ?_, ?_, ?_⟩
    · unfold yFoldMinus; exact neg_lt_zero.mpr (by positivity)
    · unfold yFoldPlus; positivity
    · unfold xFoldMinus
      have hne : Real.sqrt 3 ≠ 0 := hs3.ne'
      field_simp [hne]
      linarith [hsq3]
    · unfold xFoldPlus
      have hne : Real.sqrt 3 ≠ 0 := hs3.ne'
      field_simp [hne]
      linarith [hsq3]
  · -- (4) Attracting (C_0^{a±}) vs repelling (C_0^r) branch stability
    constructor
    · intro x hx
      unfold fhnFastDeriv
      rcases hx with hlt | hgt
      · have hsq : xFoldMinus ^ 2 < x ^ 2 := by
          have hm : xFoldMinus < 0 := by unfold xFoldMinus; exact neg_lt_zero.mpr (by positivity)
          nlinarith
        linarith [three_mul_xFoldMinus_sq]
      · have hsq : xFoldPlus ^ 2 < x ^ 2 := by
          have hp : 0 < xFoldPlus := by unfold xFoldPlus; positivity
          nlinarith
        linarith [three_mul_xFoldPlus_sq]
    · intro x ⟨hgt, hlt⟩
      unfold fhnFastDeriv
      have hneg : xFoldMinus = -xFoldPlus := by unfold xFoldMinus xFoldPlus; ring
      have hsq : x ^ 2 < xFoldPlus ^ 2 := by
        rw [hneg] at hgt
        nlinarith
      linarith [three_mul_xFoldPlus_sq]
  · -- (6) Strict monotonicity (bijectivity y ↔ x) on C_0^{a-} = (-∞, x_-]
    intro x1 hx1 x2 hx2 hlt
    rw [Set.mem_Iic] at hx1 hx2
    set δ1 : ℝ := xFoldMinus - x1
    set δ2 : ℝ := xFoldMinus - x2
    have hδ1_nonneg : 0 ≤ δ1 := by linarith
    have hδ2_nonneg : 0 ≤ δ2 := by linarith
    have hδ_lt : δ2 < δ1 := by linarith
    have heq1 : c0 x1 = yFoldMinus + δ1 ^ 2 * (Real.sqrt 3 + δ1) := by
      have := (hcubic δ1).1
      have hx : xFoldMinus - δ1 = x1 := by simp [δ1]
      rw [hx] at this
      linarith
    have heq2 : c0 x2 = yFoldMinus + δ2 ^ 2 * (Real.sqrt 3 + δ2) := by
      have := (hcubic δ2).1
      have hx : xFoldMinus - δ2 = x2 := by simp [δ2]
      rw [hx] at this
      linarith
    rw [heq1, heq2]
    have hdiff :
        δ1 ^ 2 * (Real.sqrt 3 + δ1) - δ2 ^ 2 * (Real.sqrt 3 + δ2) =
          (δ1 - δ2) * (Real.sqrt 3 * (δ1 + δ2) + (δ1 ^ 2 + δ1 * δ2 + δ2 ^ 2)) := by ring
    have hpos : 0 < (δ1 - δ2) * (Real.sqrt 3 * (δ1 + δ2) + (δ1 ^ 2 + δ1 * δ2 + δ2 ^ 2)) := by
      have hsum_pos : 0 < δ1 + δ2 := by linarith
      have hquad_nonneg : 0 ≤ δ1 ^ 2 + δ1 * δ2 + δ2 ^ 2 := by nlinarith
      nlinarith [mul_pos hs3 hsum_pos]
    linarith
  · -- (7) Published Erratum 1 (line 124: x_± = ± x^{-1/3})
    have hrpow : 3 * ((3 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = (3 : ℝ) ^ (1 / 3 : ℝ) := by
      have h3pos : (0 : ℝ) < 3 := by norm_num
      rw [sq, ← Real.rpow_add h3pos, show (3 : ℝ) * (3 : ℝ) ^ (-(1 / 3 : ℝ) + -(1 / 3 : ℝ)) =
        (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (-(1 / 3 : ℝ) + -(1 / 3 : ℝ)) by rw [Real.rpow_one]]
      rw [← Real.rpow_add h3pos]
      congr 1
      norm_num
    have hgt1 : (1 : ℝ) < (3 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold fhnFastDeriv; norm_num
    · unfold fhnFastDeriv; rw [hrpow]
    · unfold fhnFastDeriv; rw [hrpow]; linarith
    · unfold fhnFastDeriv; rw [neg_sq, hrpow]; linarith

/-! ### 2. Scale 1B: FHN Equilibria, Bifurcation, Hurwitz Stability & Erratum 2 -/

/-- **Theorem Suite 2 (Scale 1B — FHN Equilibria, Hurwitz/Focus Regimes & Erratum 2)**:
    Proves exact equilibrium uniqueness and regime separation (`|b| < b_fold(γ)` relaxation
    oscillation vs. `|b| > b_fold(γ)` excitable) for `γ > 1`, exact `2×2` Jacobian Hurwitz
    stability, Fig. 1(a)–(b) bifurcation regimes (including rigorous stable-focus proof at
    `b = 0.8`), and **Published Erratum 2** (Fig. 2 caption line 161 swaps `(ε, γ) = (2, 0.005)`,
    forcing global negative divergence `div(F) ≤ -1/2 < 0` that rules out all periodic orbits,
    producing 3 equilibria at `b = 0` and a real node at `b = 0.8`, while panels (c)–(d)
    mislabel `b = 0` as the excitable regime). -/
theorem solution_fhn_equilibria_bifurcation_and_erratum2 :
    (∀ (p : FHNParams) (x y : ℝ),
      (fhnFast x y = 0 ∧ fhnSlow p x y = 0) ↔ (y = c0 x ∧ fhnEqPoly p x = 0)) ∧
    (∀ (p : FHNParams), 1 < p.gamma →
      StrictMono (fhnEqPoly p) ∧
      (∀ xStar : ℝ, fhnEqPoly p xStar = 0 →
        (xStar < xFoldMinus ↔ bFold p.gamma < p.b) ∧
        ((xFoldMinus < xStar ∧ xStar < xFoldPlus) ↔ |p.b| < bFold p.gamma) ∧
        (xFoldPlus < xStar ↔ p.b < -bFold p.gamma))) ∧
    ((∀ (p : FHNParams) (x : ℝ) (z : ℂ),
        Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - fhnJacobian p x) =
          z ^ 2 + (-(fhnJacTrace p x : ℂ)) * z + (fhnJacDet p x : ℂ)) ∧
     (∀ (p : FHNParams) (x : ℝ), 1 < p.gamma → 1 - p.eps < 3 * x ^ 2 →
        ∀ z : ℂ, Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - fhnJacobian p x) = 0 →
          z.re < 0)) ∧
    ((fhnEqPoly witnessFHNRelaxation 0 = 0 ∧
      xFoldMinus < 0 ∧ (0 : ℝ) < xFoldPlus ∧
      fhnJacTrace witnessFHNRelaxation 0 = 199 ∧
      fhnJacDet witnessFHNRelaxation 0 = 200) ∧
     (∃ xStar : ℝ,
      fhnEqPoly witnessFHNExcitable xStar = 0 ∧
      (-3 / 5 : ℝ) < xStar ∧ xStar < -59 / 100 ∧ xStar < xFoldMinus ∧
      fhnJacTrace witnessFHNExcitable xStar < 0 ∧
      0 < fhnJacDet witnessFHNExcitable xStar ∧
      fhnJacDisc witnessFHNExcitable xStar < 0)) ∧
    ((∀ x : ℝ,
        fhnJacTrace witnessFHNFig2Swapped x = -(1 + 3 * x ^ 2) / 2 ∧
        fhnJacTrace witnessFHNFig2Swapped x ≤ -(1 / 2)) ∧
     (fhnEqPoly witnessFHNFig2Swapped 0 = 0 ∧
      fhnEqPoly witnessFHNFig2Swapped (Real.sqrt (199 / 200)) = 0 ∧
      fhnEqPoly witnessFHNFig2Swapped (-Real.sqrt (199 / 200)) = 0 ∧
      fhnJacDet witnessFHNFig2Swapped 0 = -(199 / 400)) ∧
     (∃ xStar : ℝ,
      fhnEqPoly witnessFHNFig2SwappedB08 xStar = 0 ∧
      (-128 / 100 : ℝ) < xStar ∧ xStar < -126 / 100 ∧
      0 < fhnJacDisc witnessFHNFig2SwappedB08 xStar)) ∧
    (fhnEqPoly witnessFHNFig2a 0 = 0 ∧
     xFoldMinus < 0 ∧ (0 : ℝ) < xFoldPlus ∧
     fhnJacTrace witnessFHNFig2a 0 = 199) := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := sqrt3_pos
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  have hchar : ∀ (p : FHNParams) (x : ℝ) (z : ℂ),
      Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - fhnJacobian p x) =
        z ^ 2 + (-(fhnJacTrace p x : ℂ)) * z + (fhnJacDet p x : ℂ) := by
    intro p x z
    unfold fhnJacobian fhnJacTrace fhnJacDet
    rw [char_det_fin2]
    have heps : (p.eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.heps.ne'
    push_cast
    field_simp [heps]
    ring
  refine ⟨?_, ?_, ⟨hchar, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- (1) Equilibrium equivalence
    intro p x y
    unfold fhnFast fhnSlow c0 fhnEqPoly
    constructor
    · rintro ⟨hf, hs⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy, hg⟩
      exact ⟨by linarith, by linarith⟩
  · -- (2) Strict monotonicity and exact regime separation for γ > 1
    intro p hgam
    have hmono : StrictMono (fhnEqPoly p) := by
      intro x1 x2 hlt
      unfold fhnEqPoly
      have hdiff :
          (x2 ^ 3 + (p.gamma - 1) * x2 + p.b) - (x1 ^ 3 + (p.gamma - 1) * x1 + p.b) =
            (x2 - x1) * ((x2 ^ 2 + x2 * x1 + x1 ^ 2) + (p.gamma - 1)) := by ring
      have hquad : 0 ≤ x2 ^ 2 + x2 * x1 + x1 ^ 2 := by
        nlinarith [sq_nonneg (x2 + x1 / 2), sq_nonneg x1]
      have hpos : 0 < (x2 - x1) * ((x2 ^ 2 + x2 * x1 + x1 ^ 2) + (p.gamma - 1)) := by
        nlinarith
      linarith
    have heval_minus : fhnEqPoly p xFoldMinus = p.b - bFold p.gamma := by
      unfold fhnEqPoly xFoldMinus bFold
      have hne : Real.sqrt 3 ≠ 0 := hs3.ne'
      field_simp [hne]
      nlinarith [hsq3]
    have heval_plus : fhnEqPoly p xFoldPlus = p.b + bFold p.gamma := by
      unfold fhnEqPoly xFoldPlus bFold
      have hne : Real.sqrt 3 ≠ 0 := hs3.ne'
      field_simp [hne]
      nlinarith [hsq3]
    refine ⟨hmono, ?_⟩
    intro xStar hxStar
    have hlt_m : xStar < xFoldMinus ↔ bFold p.gamma < p.b := by
      rw [← hmono.lt_iff_lt, hxStar, heval_minus]
      constructor <;> intro h <;> linarith
    have hgt_m : xFoldMinus < xStar ↔ p.b < bFold p.gamma := by
      rw [← hmono.lt_iff_lt, hxStar, heval_minus]
      constructor <;> intro h <;> linarith
    have hlt_p : xStar < xFoldPlus ↔ -bFold p.gamma < p.b := by
      rw [← hmono.lt_iff_lt, hxStar, heval_plus]
      constructor <;> intro h <;> linarith
    have hgt_p : xFoldPlus < xStar ↔ p.b < -bFold p.gamma := by
      rw [← hmono.lt_iff_lt, hxStar, heval_plus]
      constructor <;> intro h <;> linarith
    refine ⟨hlt_m, ?_, hgt_p⟩
    rw [hgt_m, hlt_p, abs_lt]
    tauto
  · -- (3b) Complex Hurwitz stability when γ > 1 and 3 x^2 > 1 - ε
    intro p x hgam htr z hz
    rw [hchar] at hz
    have hb : 0 < -fhnJacTrace p x := by
      unfold fhnJacTrace
      have hnum : 0 < -(1 - 3 * x ^ 2 - p.eps) := by linarith
      rw [← neg_div]
      exact div_pos hnum p.heps
    have hc : 0 < fhnJacDet p x := by
      unfold fhnJacDet
      have hnum : 0 < p.gamma - 1 + 3 * x ^ 2 := by nlinarith [sq_nonneg x]
      exact div_pos hnum p.heps
    have hz' : z ^ 2 + ((-fhnJacTrace p x : ℝ) : ℂ) * z + (fhnJacDet p x : ℂ) = 0 := by
      simpa using hz
    exact complex_quadratic_hurwitz hb hc hz'
  · -- (4a) Fig. 1(a) witness at (0, 0) ∈ C_0^r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold fhnEqPoly witnessFHNRelaxation; norm_num
    · unfold xFoldMinus; exact neg_lt_zero.mpr (by positivity)
    · unfold xFoldPlus; positivity
    · unfold fhnJacTrace witnessFHNRelaxation; norm_num
    · unfold fhnJacDet witnessFHNRelaxation; norm_num
  · -- (4b) Fig. 1(b) witness at b = 4/5: unique equilibrium in (-3/5, -59/100) is a stable focus
    have hcont : ContinuousOn (fhnEqPoly witnessFHNExcitable) (Set.Icc (-3 / 5 : ℝ) (-59 / 100)) := by
      unfold fhnEqPoly
      fun_prop
    have ha : fhnEqPoly witnessFHNExcitable (-3 / 5) < 0 := by
      unfold fhnEqPoly witnessFHNExcitable; norm_num
    have hb : 0 < fhnEqPoly witnessFHNExcitable (-59 / 100) := by
      unfold fhnEqPoly witnessFHNExcitable; norm_num
    have hmem : (0 : ℝ) ∈ Set.Icc (fhnEqPoly witnessFHNExcitable (-3 / 5))
        (fhnEqPoly witnessFHNExcitable (-59 / 100)) := ⟨ha.le, hb.le⟩
    rcases intermediate_value_Icc (by norm_num : (-3 / 5 : ℝ) ≤ -59 / 100) hcont hmem with
      ⟨xStar, ⟨hxlo, hxhi⟩, hroot⟩
    have hxlo_lt : (-3 / 5 : ℝ) < xStar := lt_of_le_of_ne hxlo (by rintro rfl; linarith)
    have hxhi_lt : xStar < -59 / 100 := lt_of_le_of_ne hxhi (by rintro rfl; linarith)
    have hx_lt_fold : xStar < xFoldMinus := by
      unfold xFoldMinus
      have hneg59 : (-59 / 100 : ℝ) < -(1 / Real.sqrt 3) := by
        rw [show (-59 / 100 : ℝ) = -(59 / 100) by ring, neg_lt_neg_iff, div_lt_iff₀ hs3]
        have hsq : (1 : ℝ) ^ 2 < (59 / 100 * Real.sqrt 3) ^ 2 := by nlinarith [hsq3]
        nlinarith [sq_nonneg (59 / 100 * Real.sqrt 3 - 1)]
      linarith
    have hxsq_lo : (59 / 100 : ℝ) ^ 2 < xStar ^ 2 := by nlinarith
    have hxsq_hi : xStar ^ 2 < (3 / 5 : ℝ) ^ 2 := by nlinarith
    refine ⟨xStar, hroot, hxlo_lt, hxhi_lt, hx_lt_fold, ?_, ?_, ?_⟩
    · unfold fhnJacTrace witnessFHNExcitable; norm_num at hxsq_lo ⊢; linarith
    · unfold fhnJacDet witnessFHNExcitable; norm_num at hxsq_lo ⊢; linarith
    · unfold fhnJacDisc fhnJacTrace fhnJacDet witnessFHNExcitable
      norm_num at hxsq_lo hxsq_hi ⊢
      nlinarith
  · -- (5a) Erratum 2a: swapped (ε, γ) = (2, 0.005) has global negative divergence ≤ -1/2
    intro x
    unfold fhnJacTrace witnessFHNFig2Swapped
    constructor
    · ring
    · nlinarith [sq_nonneg x]
  · -- (5b) Erratum 2a: 3 distinct equilibria at b = 0, origin is a saddle (det = -199/400 < 0)
    have hsq199 : Real.sqrt (199 / 200) ^ 2 = 199 / 200 := Real.sq_sqrt (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold fhnEqPoly witnessFHNFig2Swapped; norm_num
    · unfold fhnEqPoly witnessFHNFig2Swapped
      have h3 : Real.sqrt (199 / 200) ^ 3 = Real.sqrt (199 / 200) ^ 2 * Real.sqrt (199 / 200) := by ring
      rw [h3, hsq199]; ring
    · unfold fhnEqPoly witnessFHNFig2Swapped
      have h3 : (-Real.sqrt (199 / 200)) ^ 3 =
          -(Real.sqrt (199 / 200) ^ 2 * Real.sqrt (199 / 200)) := by ring
      rw [h3, hsq199]; ring
    · unfold fhnJacDet witnessFHNFig2Swapped; norm_num
  · -- (5c) Erratum 2a: at b = 0.8, equilibrium in (-1.28, -1.26) is a REAL NODE (disc > 0), NOT a focus!
    have hcont : ContinuousOn (fhnEqPoly witnessFHNFig2SwappedB08)
        (Set.Icc (-128 / 100 : ℝ) (-126 / 100)) := by
      unfold fhnEqPoly
      fun_prop
    have ha : fhnEqPoly witnessFHNFig2SwappedB08 (-128 / 100) < 0 := by
      unfold fhnEqPoly witnessFHNFig2SwappedB08; norm_num
    have hb : 0 < fhnEqPoly witnessFHNFig2SwappedB08 (-126 / 100) := by
      unfold fhnEqPoly witnessFHNFig2SwappedB08; norm_num
    have hmem : (0 : ℝ) ∈ Set.Icc (fhnEqPoly witnessFHNFig2SwappedB08 (-128 / 100))
        (fhnEqPoly witnessFHNFig2SwappedB08 (-126 / 100)) := ⟨ha.le, hb.le⟩
    rcases intermediate_value_Icc (by norm_num : (-128 / 100 : ℝ) ≤ -126 / 100) hcont hmem with
      ⟨xStar, ⟨hxlo, hxhi⟩, hroot⟩
    have hxlo_lt : (-128 / 100 : ℝ) < xStar := lt_of_le_of_ne hxlo (by rintro rfl; linarith)
    have hxhi_lt : xStar < -126 / 100 := lt_of_le_of_ne hxhi (by rintro rfl; linarith)
    refine ⟨xStar, hroot, hxlo_lt, hxhi_lt, ?_⟩
    unfold fhnJacDisc fhnJacTrace fhnJacDet witnessFHNFig2SwappedB08
    have hxsq : (126 / 100 : ℝ) ^ 2 < xStar ^ 2 := by nlinarith
    norm_num at hxsq ⊢
    nlinarith
  · -- (6) Erratum 2b: Fig. 2(c)-(d) b = 0 with restored (ε, γ) = (0.005, 2) is unstable relaxation regime
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold fhnEqPoly witnessFHNFig2a; norm_num
    · unfold xFoldMinus; exact neg_lt_zero.mpr (by positivity)
    · unfold xFoldPlus; positivity
    · unfold fhnJacTrace witnessFHNFig2a; norm_num

/-! ### 3. Scale 1C: FHN Linearized OU Variance & Exact Eq. (4) Fold Scaling Law -/

/-- **Theorem Suite 3 (Scale 1C — Stochastic FHN Linearized OU Variance & Eq. (4) Scaling Law)**:
    Derives the exact Eq. (4) square-root critical variance scaling law
    `V_OU(x_- - δ) √(y - y_-) → A_FHN = σ^2 / (4 √(√3) ε)` as `δ → 0^+` (`y → y_-^+`), with
    explicit two-sided algebraic sandwich bounds, strict monotonicity and `+∞` blow-up at the fold,
    and exact `ε`-independence under the distinguished noise scaling `σ = σ_0 √ε`. -/
theorem solution_fhn_ou_variance_critical_scaling
    (eps sigma : ℝ) (heps : 0 < eps) (hsigma : 0 < sigma) :
    (∀ δ : ℝ, 0 < δ →
      0 < fhnOUVariance eps sigma (xFoldMinus - δ) ∧
      fhnOUVariance eps sigma (xFoldMinus - δ) * Real.sqrt (c0 (xFoldMinus - δ) - yFoldMinus) =
        sigma ^ 2 * Real.sqrt (Real.sqrt 3 + δ) / (2 * eps * (2 * Real.sqrt 3 + 3 * δ))) ∧
    (∀ δ : ℝ, 0 < δ →
      fhnVarPrefactor eps sigma / (1 + Real.sqrt 3 * δ / 2) <
        fhnOUVariance eps sigma (xFoldMinus - δ) * Real.sqrt (c0 (xFoldMinus - δ) - yFoldMinus) ∧
      fhnOUVariance eps sigma (xFoldMinus - δ) * Real.sqrt (c0 (xFoldMinus - δ) - yFoldMinus) <
        fhnVarPrefactor eps sigma) ∧
    Filter.Tendsto
      (fun δ : ℝ =>
        fhnOUVariance eps sigma (xFoldMinus - δ) * Real.sqrt (c0 (xFoldMinus - δ) - yFoldMinus))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fhnVarPrefactor eps sigma)) ∧
    ((∀ δ1 δ2 : ℝ, 0 < δ1 → δ1 < δ2 →
        fhnOUVariance eps sigma (xFoldMinus - δ2) < fhnOUVariance eps sigma (xFoldMinus - δ1)) ∧
     Filter.Tendsto
        (fun δ : ℝ => fhnOUVariance eps sigma (xFoldMinus - δ))
        (nhdsWithin 0 (Set.Ioi 0))
        Filter.atTop) ∧
    (∀ sigma0 x : ℝ,
      fhnOUVariance eps (sigma0 * Real.sqrt eps) x = sigma0 ^ 2 / (2 * (3 * x ^ 2 - 1))) := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := sqrt3_pos
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  have h4th_pos : (0 : ℝ) < Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.mpr hs3
  have h4th_sq : Real.sqrt (Real.sqrt 3) ^ 2 = Real.sqrt 3 := Real.sq_sqrt hs3.le
  have hcubic := (solution_fhn_critical_manifold_folds_and_erratum1).2.2.2.2.1
  have hprod : ∀ δ : ℝ, 0 < δ →
      0 < fhnOUVariance eps sigma (xFoldMinus - δ) ∧
      fhnOUVariance eps sigma (xFoldMinus - δ) * Real.sqrt (c0 (xFoldMinus - δ) - yFoldMinus) =
        sigma ^ 2 * Real.sqrt (Real.sqrt 3 + δ) / (2 * eps * (2 * Real.sqrt 3 + 3 * δ)) := by
    intro δ hδ
    have hfac := hcubic δ
    have hattr : 3 * (xFoldMinus - δ) ^ 2 - 1 = δ * (2 * Real.sqrt 3 + 3 * δ) := by
      have := hfac.2
      unfold fhnFastDeriv at this
      linarith
    have hden_pos : 0 < 2 * eps * (δ * (2 * Real.sqrt 3 + 3 * δ)) := by positivity
    constructor
    · unfold fhnOUVariance
      rw [hattr]
      exact div_pos (sq_pos_of_pos hsigma) hden_pos
    · unfold fhnOUVariance
      rw [hattr, hfac.1, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
      have hne_eps : eps ≠ 0 := heps.ne'
      have hne_d : δ ≠ 0 := hδ.ne'
      have hne_lin : 2 * Real.sqrt 3 + 3 * δ ≠ 0 := by positivity
      field_simp [hne_eps, hne_d, hne_lin]
  have hsand : ∀ δ : ℝ, 0 < δ →
      fhnVarPrefactor eps sigma / (1 + Real.sqrt 3 * δ / 2) <
        fhnOUVariance eps sigma (xFoldMinus - δ) * Real.sqrt (c0 (xFoldMinus - δ) - yFoldMinus) ∧
      fhnOUVariance eps sigma (xFoldMinus - δ) * Real.sqrt (c0 (xFoldMinus - δ) - yFoldMinus) <
        fhnVarPrefactor eps sigma := by
    intro δ hδ
    rw [(hprod δ hδ).2]
    have hden1 : 0 < 2 * eps * (2 * Real.sqrt 3 + 3 * δ) := by positivity
    have hden2 : 0 < 4 * Real.sqrt (Real.sqrt 3) * eps := by positivity
    have hden3 : 0 < 1 + Real.sqrt 3 * δ / 2 := by positivity
    constructor
    · -- Lower bound: A_FHN / (1 + √3 δ / 2) = σ^2 √(√3) / (2 ε (2 √3 + 3 δ))
      have heq : fhnVarPrefactor eps sigma / (1 + Real.sqrt 3 * δ / 2) =
          sigma ^ 2 * Real.sqrt (Real.sqrt 3) / (2 * eps * (2 * Real.sqrt 3 + 3 * δ)) := by
        unfold fhnVarPrefactor
        have hne1 : Real.sqrt (Real.sqrt 3) ≠ 0 := h4th_pos.ne'
        have hne2 : eps ≠ 0 := heps.ne'
        have hne3 : 1 + Real.sqrt 3 * δ / 2 ≠ 0 := hden3.ne'
        have hne4 : 2 * Real.sqrt 3 + 3 * δ ≠ 0 := by positivity
        field_simp [hne1, hne2, hne3, hne4]
        nlinarith [hsq3, h4th_sq]
      rw [heq]
      apply div_lt_div_of_pos_right _ hden1
      apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos hsigma)
      exact Real.sqrt_lt_sqrt hs3.le (by linarith)
    · -- Upper bound: √(√3 + δ) / (2 √3 + 3 δ) < 1 / (2 √(√3))
      unfold fhnVarPrefactor
      rw [div_lt_div_iff₀ hden1 hden2]
      have hlt_sq : (2 * Real.sqrt (Real.sqrt 3) * Real.sqrt (Real.sqrt 3 + δ)) ^ 2 <
          (2 * Real.sqrt 3 + 3 * δ) ^ 2 := by
        rw [mul_pow, mul_pow, h4th_sq, Real.sq_sqrt (by positivity)]
        nlinarith [hsq3]
      have hlt : 2 * Real.sqrt (Real.sqrt 3) * Real.sqrt (Real.sqrt 3 + δ) <
          2 * Real.sqrt 3 + 3 * δ := by
        have hposL : 0 < 2 * Real.sqrt (Real.sqrt 3) * Real.sqrt (Real.sqrt 3 + δ) := by positivity
        have hposR : 0 < 2 * Real.sqrt 3 + 3 * δ := by positivity
        nlinarith
      have hfac : 0 < 2 * eps * sigma ^ 2 := by positivity
      nlinarith
  refine ⟨hprod, hsand, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- (3) Exact Filter.Tendsto limit via two-sided squeeze
    have hlow_lim : Filter.Tendsto
        (fun δ : ℝ => fhnVarPrefactor eps sigma / (1 + Real.sqrt 3 * δ / 2))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fhnVarPrefactor eps sigma)) := by
      have hcont : ContinuousAt
          (fun δ : ℝ => fhnVarPrefactor eps sigma / (1 + Real.sqrt 3 * δ / 2)) 0 := by
        apply ContinuousAt.div continuousAt_const
        · fun_prop
        · norm_num
      have hval : fhnVarPrefactor eps sigma / (1 + Real.sqrt 3 * 0 / 2) =
          fhnVarPrefactor eps sigma := by norm_num
      simpa [hval] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hhi_lim : Filter.Tendsto
        (fun _ : ℝ => fhnVarPrefactor eps sigma)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fhnVarPrefactor eps sigma)) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhi_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (hsand δ hδ).1.le
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (hsand δ hδ).2.le
  · -- (4a) Strict monotonicity of OU variance approaching the fold
    intro δ1 δ2 hδ1 hlt
    have hδ2 : 0 < δ2 := lt_trans hδ1 hlt
    have hattr1 : 3 * (xFoldMinus - δ1) ^ 2 - 1 = δ1 * (2 * Real.sqrt 3 + 3 * δ1) := by
      have := (hcubic δ1).2; unfold fhnFastDeriv at this; linarith
    have hattr2 : 3 * (xFoldMinus - δ2) ^ 2 - 1 = δ2 * (2 * Real.sqrt 3 + 3 * δ2) := by
      have := (hcubic δ2).2; unfold fhnFastDeriv at this; linarith
    unfold fhnOUVariance
    rw [hattr1, hattr2]
    apply div_lt_div_of_pos_left (sq_pos_of_pos hsigma) (by positivity)
    apply mul_lt_mul_of_pos_left _ (by positivity)
    nlinarith
  · -- (4b) Blow-up of OU variance to +∞ as δ → 0^+
    rw [Filter.tendsto_atTop]
    intro M
    have haux : Filter.Tendsto
        (fun δ : ℝ => 2 * eps * (δ * (2 * Real.sqrt 3 + 3 * δ)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      have hcont : ContinuousAt (fun δ : ℝ => 2 * eps * (δ * (2 * Real.sqrt 3 + 3 * δ))) 0 := by
        fun_prop
      have h0 : 2 * eps * ((0 : ℝ) * (2 * Real.sqrt 3 + 3 * 0)) = 0 := by ring
      simpa [h0] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hM1 : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right M 1)
    have hpos_eps : 0 < sigma ^ 2 / max M 1 := div_pos (sq_pos_of_pos hsigma) hM1
    have hmem : Set.Iio (sigma ^ 2 / max M 1) ∈ nhds (0 : ℝ) := Iio_mem_nhds hpos_eps
    filter_upwards [self_mem_nhdsWithin, haux.eventually hmem] with δ hδ hsmall
    rw [Set.mem_Ioi] at hδ
    have hattr : 3 * (xFoldMinus - δ) ^ 2 - 1 = δ * (2 * Real.sqrt 3 + 3 * δ) := by
      have := (hcubic δ).2; unfold fhnFastDeriv at this; linarith
    unfold fhnOUVariance
    rw [hattr]
    have hden : 0 < 2 * eps * (δ * (2 * Real.sqrt 3 + 3 * δ)) := by positivity
    have h1 : max M 1 ≤ sigma ^ 2 / (2 * eps * (δ * (2 * Real.sqrt 3 + 3 * δ))) := by
      rw [le_div_iff₀ hden]
      have hlt' : 2 * eps * (δ * (2 * Real.sqrt 3 + 3 * δ)) < sigma ^ 2 / max M 1 := hsmall
      rw [lt_div_iff₀ hM1] at hlt'
      linarith
    exact le_trans (le_max_left M 1) h1
  · -- (5) Distinguished noise scaling invariance under σ = σ_0 √ε
    intro sigma0 x
    unfold fhnOUVariance
    rw [mul_pow, Real.sq_sqrt heps.le]
    have hne : eps ≠ 0 := heps.ne'
    by_cases h0 : 3 * x ^ 2 - 1 = 0
    · simp [h0]
    · field_simp [hne, h0]

/-! ### 4. Scale 2A: Subcritical Hopf Polar Reduction, Basin & Escape Barrier -/

/-- **Theorem Suite 4 (Scale 2A — Local-Cluster Subcritical Hopf Normal Form, Polar Reduction &
    Preictal/Proictal Escape Barrier)**:
    Formalizes the deterministic normal form of Eq. (6) (Sec. 3, lines 206–229): exact polar
    reduction `ε dR/dτ = 2 R (y + R), ε dθ/dτ = 1`, exact Hopf spectral transversality
    (`λ_± = y ± i`), subcritical unstable limit-cycle basin boundary `r_u(y) = √(-y)`, exact
    closed-form frozen-`y` Bernoulli solution (global attraction inside the basin vs. exact finite
    escape time `τ_esc` beyond the basin), and exact Kramers / Freidlin-Wentzell potential barrier
    `ΔU(y) = y^2 / 4`. -/
theorem solution_hopf_subcritical_basin_and_escape :
    (∀ y x1 x2 : ℝ,
      2 * (x1 * hopfDx1 y x1 x2 + x2 * hopfDx2 y x1 x2) = hopfRadSqRHS y (x1 ^ 2 + x2 ^ 2) ∧
      x1 * hopfDx2 y x1 x2 - x2 * hopfDx1 y x1 x2 = x1 ^ 2 + x2 ^ 2) ∧
    (∀ (y : ℝ) (z : ℂ),
      Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - hopfJacC y) =
        (z - ((y : ℂ) + Complex.I)) * (z - ((y : ℂ) - Complex.I))) ∧
    (∀ y : ℝ, y < 0 →
      hopfUnstableRadius y ^ 2 = -y ∧
      hopfRadSqRHS y (-y) = 0 ∧
      (∀ R : ℝ, 0 < R → R < -y → hopfRadSqRHS y R < 0) ∧
      (∀ R : ℝ, -y < R → 0 < hopfRadSqRHS y R)) ∧
    (∀ eps y : ℝ, 0 < eps → y < 0 →
      (∀ R0 : ℝ, 0 < R0 → R0 < -y →
        hopfRadSqSol eps y R0 0 = R0 ∧
        (∀ τ : ℝ, 0 ≤ τ →
          0 < hopfRadSqSol eps y R0 τ ∧
          hopfRadSqSol eps y R0 τ < -y ∧
          HasDerivAt (hopfRadSqSol eps y R0)
            (hopfRadSqRHS y (hopfRadSqSol eps y R0 τ) / eps) τ) ∧
        Filter.Tendsto (hopfRadSqSol eps y R0) Filter.atTop (nhds 0)) ∧
      (∀ τ : ℝ, hopfRadSqSol eps y (-y) τ = -y) ∧
      (∀ R0 : ℝ, -y < R0 →
        0 < hopfEscapeTime eps y R0 ∧
        ((-y) - R0) * Real.exp (-2 * y * hopfEscapeTime eps y R0 / eps) + R0 = 0)) ∧
    ((∀ y r : ℝ, HasDerivAt (hopfPotential y) (-(y * r + r ^ 3)) r) ∧
     (∀ y : ℝ, y < 0 →
      hopfPotential y (hopfUnstableRadius y) - hopfPotential y 0 = y ^ 2 / 4 ∧
      ∀ r : ℝ, hopfPotential y r ≤ hopfPotential y (hopfUnstableRadius y))) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · -- (1) Exact polar radial and angular identities
    intro y x1 x2
    unfold hopfDx1 hopfDx2 hopfRadSqRHS
    constructor <;> ring
  · -- (2) Exact Hopf eigenvalues y ± i
    intro y z
    unfold hopfJacC
    rw [char_det_fin2]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination hI2
  · -- (3) Unstable limit cycle basin boundary for y < 0
    intro y hy
    have hny : 0 < -y := by linarith
    refine ⟨Real.sq_sqrt hny.le, ?_, ?_, ?_⟩
    · unfold hopfRadSqRHS; ring
    · intro R hR0 hRlt; unfold hopfRadSqRHS; nlinarith
    · intro R hRgt; unfold hopfRadSqRHS; nlinarith
  · -- (4) Closed-form Bernoulli dynamics inside, on, and beyond the basin boundary
    intro eps y heps hy
    have hny : 0 < -y := by linarith
    refine ⟨?_, ?_, ?_⟩
    · -- Inside basin: 0 < R0 < -y
      intro R0 hR0 hRlt
      have hgap : 0 < (-y) - R0 := by linarith
      have hden_pos : ∀ τ : ℝ, 0 < ((-y) - R0) * Real.exp (-2 * y * τ / eps) + R0 := by
        intro τ
        have hexp : 0 < Real.exp (-2 * y * τ / eps) := Real.exp_pos _
        nlinarith
      refine ⟨?_, ?_, ?_⟩
      · unfold hopfRadSqSol
        simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
        have hny_ne : (-y) ≠ 0 := hny.ne'
        field_simp [hny_ne]
        ring
      · intro τ hτ
        have hden := hden_pos τ
        have hexp_ge : 1 ≤ Real.exp (-2 * y * τ / eps) := by
          rw [Real.one_le_exp_iff]
          have hnum : 0 ≤ -2 * y * τ := by nlinarith
          exact div_nonneg hnum heps.le
        refine ⟨?_, ?_, ?_⟩
        · unfold hopfRadSqSol
          exact div_pos (mul_pos hny hR0) hden
        · unfold hopfRadSqSol
          rw [div_lt_iff₀ hden]
          have hR0_lt : R0 < ((-y) - R0) * Real.exp (-2 * y * τ / eps) + R0 := by nlinarith
          exact mul_lt_mul_of_pos_left hR0_lt hny
        · -- Exact HasDerivAt verifying ε dR/dτ = 2 R (y + R)
          unfold hopfRadSqSol hopfRadSqRHS
          set a : ℝ := -2 * y / eps
          have hlin : HasDerivAt (fun t : ℝ => -2 * y * t / eps) a τ := by
            have h1 : HasDerivAt (fun t : ℝ => a * t) (a * 1) τ :=
              (hasDerivAt_id τ).const_mul a
            convert h1 using 1
            · funext t; simp [a]; ring
            · ring
          have hexp_d : HasDerivAt (fun t : ℝ => Real.exp (-2 * y * t / eps))
              (Real.exp (-2 * y * τ / eps) * a) τ := hlin.exp
          have hD : HasDerivAt
              (fun t : ℝ => ((-y) - R0) * Real.exp (-2 * y * t / eps) + R0)
              (((-y) - R0) * (Real.exp (-2 * y * τ / eps) * a)) τ := by
            have hmul : HasDerivAt
                (fun t : ℝ => ((-y) - R0) * Real.exp (-2 * y * t / eps))
                (((-y) - R0) * (Real.exp (-2 * y * τ / eps) * a)) τ :=
              hexp_d.const_mul ((-y) - R0)
            simpa using hmul.fun_add (hasDerivAt_const τ R0)
          have hquot : HasDerivAt
              (fun t : ℝ => (-y) * R0 / (((-y) - R0) * Real.exp (-2 * y * t / eps) + R0))
              ((0 * (((-y) - R0) * Real.exp (-2 * y * τ / eps) + R0) -
                (-y) * R0 * (((-y) - R0) * (Real.exp (-2 * y * τ / eps) * a))) /
                (((-y) - R0) * Real.exp (-2 * y * τ / eps) + R0) ^ 2) τ :=
            (hasDerivAt_const τ ((-y) * R0)).fun_div hD hden.ne'
          have hval :
              (0 * (((-y) - R0) * Real.exp (-2 * y * τ / eps) + R0) -
                (-y) * R0 * (((-y) - R0) * (Real.exp (-2 * y * τ / eps) * a))) /
                (((-y) - R0) * Real.exp (-2 * y * τ / eps) + R0) ^ 2 =
              2 * (-y * R0 / ((-y - R0) * Real.exp (-2 * y * τ / eps) + R0)) *
                (y + -y * R0 / ((-y - R0) * Real.exp (-2 * y * τ / eps) + R0)) / eps := by
            have hne_d : ((-y) - R0) * Real.exp (-2 * y * τ / eps) + R0 ≠ 0 := hden.ne'
            have hne_e : eps ≠ 0 := heps.ne'
            simp only [a]
            field_simp [hne_d, hne_e]
            ring
          rwa [hval] at hquot
      · -- Convergence R(τ) → 0 as τ → +∞
        unfold hopfRadSqSol
        have hexp_top : Filter.Tendsto (fun τ : ℝ => Real.exp (-2 * y * τ / eps))
            Filter.atTop Filter.atTop := by
          apply Filter.Tendsto.comp Real.tendsto_exp_atTop
          have hc : 0 < (-2 * y) / eps := div_pos (by linarith) heps
          have hmul : Filter.Tendsto (fun τ : ℝ => ((-2 * y) / eps) * τ)
              Filter.atTop Filter.atTop :=
            Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id
          convert hmul using 1
          funext τ; ring
        have hden_top : Filter.Tendsto
            (fun τ : ℝ => ((-y) - R0) * Real.exp (-2 * y * τ / eps) + R0)
            Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop hgap hexp_top)
            tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hden_top
    · -- On boundary: R0 = -y is invariant
      intro τ
      unfold hopfRadSqSol
      have hny_ne : (-y) ≠ 0 := hny.ne'
      simp only [sub_self, zero_mul, zero_add]
      field_simp [hny_ne]
    · -- Beyond boundary: R0 > -y has exact finite blow-up time τ_esc > 0
      intro R0 hRgt
      have hdiff_pos : 0 < R0 - (-y) := by linarith
      have hR0_pos : 0 < R0 := lt_trans hny hRgt
      have hratio_gt : 1 < R0 / (R0 - (-y)) := by
        rw [one_lt_div hdiff_pos]; linarith
      constructor
      · unfold hopfEscapeTime
        exact mul_pos (div_pos heps (by linarith)) (Real.log_pos hratio_gt)
      · unfold hopfEscapeTime
        have harg : -2 * y * (eps / (2 * -y) * Real.log (R0 / (R0 - -y))) / eps =
            Real.log (R0 / (R0 - -y)) := by
          have hne_e : eps ≠ 0 := heps.ne'
          have hy_ne : y ≠ 0 := hy.ne
          field_simp [hne_e, hy_ne]
        rw [harg, Real.exp_log (div_pos hR0_pos hdiff_pos)]
        have hne_d : R0 - -y ≠ 0 := hdiff_pos.ne'
        field_simp [hne_d]
        ring
  · -- (5a) Exact derivative of Kramers radial potential U(r; y)
    intro y r
    unfold hopfPotential
    have h1 : HasDerivAt (fun t : ℝ => -(y / 2) * t ^ 2) (-(y / 2) * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (-(y / 2))
    have h2 : HasDerivAt (fun t : ℝ => t ^ 4 / 4) (4 * r ^ 3 / 4) r := by
      simpa using (hasDerivAt_pow 4 r).div_const 4
    have hsub := h1.fun_sub h2
    have hval : -(y / 2) * (2 * r) - 4 * r ^ 3 / 4 = -(y * r + r ^ 3) := by ring
    rwa [hval] at hsub
  · -- (5b) Exact Kramers barrier height y^2 / 4 and global maximum at r_u = √(-y)
    intro y hy
    have hny : 0 < -y := by linarith
    have hru_sq : hopfUnstableRadius y ^ 2 = -y := Real.sq_sqrt hny.le
    have hU_top : hopfPotential y (hopfUnstableRadius y) = y ^ 2 / 4 := by
      unfold hopfPotential
      have h4 : hopfUnstableRadius y ^ 4 = (hopfUnstableRadius y ^ 2) ^ 2 := by ring
      rw [h4, hru_sq]
      ring
    constructor
    · rw [hU_top]; unfold hopfPotential; ring
    · intro r
      rw [hU_top]
      unfold hopfPotential
      have hgap : y ^ 2 / 4 - (-(y / 2) * r ^ 2 - r ^ 4 / 4) = (r ^ 2 + y) ^ 2 / 4 := by ring
      nlinarith [sq_nonneg (r ^ 2 + y)]

/-! ### 5. Scale 2B: 2D Hopf Lyapunov Covariance Matrix, Eq. (5) Scaling & Erratum 3 -/

/-- **Theorem Suite 5 (Scale 2B — Linearized 2D Hopf Lyapunov Covariance, Eq. (5) `1/(t_c - t)`
    Scaling, Anisotropic Oscillation Mode & Erratum 3)**:
    Solves the `2×2` continuous-time Lyapunov equation `J(y) Σ + Σ J(y)ᵀ = -(σ^2 / ε) A Aᵀ` in
    exact closed form, proves exact trace scaling and positive definiteness (even for rank-1
    noise), proves the exact Eq. (5) individual-coordinate `1/(t_c - t)` limit as `y → 0^-`,
    verifies Eq. (7)'s correlated noise witness (`V_22`) and anisotropic `2/ε` covariance
    oscillation spectrum, and formally audits **Published Erratum 3** (lines 225–226 singular
    slow-time `ε → 0^+` blow-up vs. distinguished `σ = σ_0 √ε` invariance). -/
theorem solution_hopf_lyapunov_covariance_scaling_and_erratum3 :
    (∀ (p : HopfParams) (y : ℝ), y < 0 →
      hopfJacR y * hopfCovMat p y + hopfCovMat p y * (hopfJacR y).transpose =
        -(p.sigma ^ 2 / p.eps) • hopfNoiseCov p) ∧
    (∀ (p : HopfParams) (y : ℝ), y < 0 →
      hopfV11 p y + hopfV22 p y =
        (p.sigma ^ 2 / p.eps) * (hopfD11 p + hopfD22 p) / (2 * (-y)) ∧
      Matrix.det (hopfCovMat p y) =
        (p.sigma ^ 2 / p.eps) ^ 2 *
          ((hopfD11 p + hopfD22 p) ^ 2 + 4 * y ^ 2 * (p.a11 * p.a22 - p.a12 * p.a21) ^ 2) /
          (16 * y ^ 2 * (y ^ 2 + 1)) ∧
      (0 < hopfD11 p + hopfD22 p → 0 < Matrix.det (hopfCovMat p y))) ∧
    (∀ (p : HopfParams),
      Filter.Tendsto (fun y : ℝ => (-y) * hopfV22 p y)
        (nhdsWithin 0 (Set.Iio 0))
        (nhds ((p.sigma ^ 2 / p.eps) * (hopfD11 p + hopfD22 p) / 4)) ∧
      Filter.Tendsto (fun y : ℝ => (-y) * hopfV11 p y)
        (nhdsWithin 0 (Set.Iio 0))
        (nhds ((p.sigma ^ 2 / p.eps) * (hopfD11 p + hopfD22 p) / 4))) ∧
    ((∀ y : ℝ, y < 0 →
        hopfV22 witnessHopf y =
          (1 / 1000000) * (13 / (25 * (-y)) + 1 / (5 * (y ^ 2 + 1)))) ∧
     (∀ (y : ℝ) (z : ℂ),
        Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - hopfShearJacC y) =
          (z - ((2 * y : ℂ) + 2 * Complex.I)) * (z - ((2 * y : ℂ) - 2 * Complex.I))) ∧
     (∀ (p : HopfParams) (y : ℝ), p.a11 = p.a22 → p.a12 = 0 → p.a21 = 0 →
        hopfV11 p y = hopfV22 p y ∧ hopfV12 p y = 0)) ∧
    ((∀ sigma y Dtr : ℝ, 0 < sigma → y < 0 → 0 < Dtr →
        Filter.Tendsto (fun eps : ℝ => (sigma ^ 2 / eps) * Dtr / (2 * (-y)))
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧
     (∀ sigma0 eps y Dtr : ℝ, 0 < eps →
        ((sigma0 * Real.sqrt eps) ^ 2 / eps) * Dtr / (2 * (-y)) =
          sigma0 ^ 2 * Dtr / (2 * (-y)))) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- (1) Exact 2×2 continuous-time Lyapunov equation
    intro p y hy
    have hny : (-y) ≠ 0 := by linarith
    have hy_ne : y ≠ 0 := hy.ne
    have hy2 : y ^ 2 + 1 ≠ 0 := by positivity
    have heps : p.eps ≠ 0 := p.heps.ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
        hopfJacR, hopfCovMat, hopfNoiseCov, hopfV11, hopfV22, hopfV12, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hny, hy_ne, hy2, heps]
      ring
  · -- (2) Exact trace scaling and positive-definiteness determinant identity
    intro p y hy
    have hny : (-y) ≠ 0 := by linarith
    have hy_ne : y ≠ 0 := hy.ne
    have hy2 : y ^ 2 + 1 ≠ 0 := by positivity
    have heps : p.eps ≠ 0 := p.heps.ne'
    have hdet : Matrix.det (hopfCovMat p y) =
        (p.sigma ^ 2 / p.eps) ^ 2 *
          ((hopfD11 p + hopfD22 p) ^ 2 + 4 * y ^ 2 * (p.a11 * p.a22 - p.a12 * p.a21) ^ 2) /
          (16 * y ^ 2 * (y ^ 2 + 1)) := by
      unfold hopfCovMat
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue]
      unfold hopfV11 hopfV22 hopfV12 hopfD11 hopfD22 hopfD12
      field_simp [hny, hy_ne, hy2, heps]
      ring
    refine ⟨?_, hdet, ?_⟩
    · unfold hopfV11 hopfV22
      field_simp [hny, hy2, heps]
      ring
    · intro hDpos
      rw [hdet]
      have hnum : 0 < (p.sigma ^ 2 / p.eps) ^ 2 *
          ((hopfD11 p + hopfD22 p) ^ 2 + 4 * y ^ 2 * (p.a11 * p.a22 - p.a12 * p.a21) ^ 2) := by
        have hsp : 0 < (p.sigma ^ 2 / p.eps) ^ 2 := sq_pos_of_pos (div_pos (sq_pos_of_pos p.hsigma) p.heps)
        have hbr : 0 < (hopfD11 p + hopfD22 p) ^ 2 +
            4 * y ^ 2 * (p.a11 * p.a22 - p.a12 * p.a21) ^ 2 := by
          nlinarith [sq_pos_of_pos hDpos, sq_nonneg (y * (p.a11 * p.a22 - p.a12 * p.a21))]
        exact mul_pos hsp hbr
      have hden : 0 < 16 * y ^ 2 * (y ^ 2 + 1) := by positivity
      exact div_pos hnum hden
  · -- (3) Exact Eq. (5) individual-coordinate 1/(t_c - t) limits as y → 0^-
    intro p
    constructor
    · have hcont : ContinuousAt
          (fun y : ℝ =>
            (p.sigma ^ 2 / (4 * p.eps)) *
              ((hopfD11 p + hopfD22 p) +
                (-y) * (y * (hopfD11 p - hopfD22 p) + 2 * hopfD12 p) / (y ^ 2 + 1))) 0 := by
        apply ContinuousAt.mul continuousAt_const
        apply ContinuousAt.add continuousAt_const
        apply ContinuousAt.div
        · fun_prop
        · fun_prop
        · norm_num
      have hval :
          (p.sigma ^ 2 / (4 * p.eps)) *
            ((hopfD11 p + hopfD22 p) +
              (-(0 : ℝ)) * (0 * (hopfD11 p - hopfD22 p) + 2 * hopfD12 p) / (0 ^ 2 + 1)) =
            (p.sigma ^ 2 / p.eps) * (hopfD11 p + hopfD22 p) / 4 := by ring
      have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
      rw [hval] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [Set.mem_Iio] at hy
      have hny : (-y) ≠ 0 := by linarith
      have hy_ne : y ≠ 0 := hy.ne
      have hy2 : y ^ 2 + 1 ≠ 0 := by positivity
      have heps : p.eps ≠ 0 := p.heps.ne'
      unfold hopfV22
      field_simp [hny, hy_ne, hy2, heps]
      ring
    · have hcont : ContinuousAt
          (fun y : ℝ =>
            (p.sigma ^ 2 / (4 * p.eps)) *
              ((hopfD11 p + hopfD22 p) -
                (-y) * (y * (hopfD11 p - hopfD22 p) + 2 * hopfD12 p) / (y ^ 2 + 1))) 0 := by
        apply ContinuousAt.mul continuousAt_const
        apply ContinuousAt.sub continuousAt_const
        apply ContinuousAt.div
        · fun_prop
        · fun_prop
        · norm_num
      have hval :
          (p.sigma ^ 2 / (4 * p.eps)) *
            ((hopfD11 p + hopfD22 p) -
              (-(0 : ℝ)) * (0 * (hopfD11 p - hopfD22 p) + 2 * hopfD12 p) / (0 ^ 2 + 1)) =
            (p.sigma ^ 2 / p.eps) * (hopfD11 p + hopfD22 p) / 4 := by ring
      have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
      rw [hval] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [Set.mem_Iio] at hy
      have hny : (-y) ≠ 0 := by linarith
      have hy_ne : y ≠ 0 := hy.ne
      have hy2 : y ^ 2 + 1 ≠ 0 := by positivity
      have heps : p.eps ≠ 0 := p.heps.ne'
      unfold hopfV11
      field_simp [hny, hy_ne, hy2, heps]
      ring
  · -- (4a) Exact Eq. (7) witness V_22(y) formula
    intro y hy
    have hny : (-y) ≠ 0 := by linarith
    have hy2 : y ^ 2 + 1 ≠ 0 := by positivity
    unfold hopfV22 hopfD11 hopfD22 hopfD12 witnessHopf
    simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2000 by norm_num)]
    field_simp [hny, hy2]
    ring
  · -- (4b) Anisotropic shear-mode Jacobian eigenvalues 2 y ± 2 i (oscillation frequency 2/ε)
    intro y z
    unfold hopfShearJacC
    rw [char_det_fin2]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination 4 * hI2
  · -- (4c) Isotropic noise leaves V_11 = V_22 and V_12 = 0 identically (no shear oscillation)
    intro p y ha11 ha12 ha21
    unfold hopfV11 hopfV22 hopfV12 hopfD11 hopfD22 hopfD12
    rw [ha11, ha12, ha21]
    constructor <;> ring
  · -- (5a) Erratum 3: fixed-σ slow-time ε → 0^+ blows up covariance trace to +∞
    intro sigma y Dtr hsigma hy hDtr
    have hc : 0 < sigma ^ 2 * Dtr / (2 * (-y)) :=
      div_pos (mul_pos (sq_pos_of_pos hsigma) hDtr) (by linarith)
    have hinv : Filter.Tendsto (fun eps : ℝ => eps⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero
    have hmul := Filter.Tendsto.const_mul_atTop hc hinv
    convert hmul using 1
    funext eps; ring
  · -- (5b) Erratum 3 repair: distinguished scaling σ = σ_0 √ε is ε-independent
    intro sigma0 eps y Dtr heps
    rw [mul_pow, Real.sq_sqrt heps.le]
    have hne : eps ≠ 0 := heps.ne'
    field_simp [hne]

/-! ### 6. Scale 3A: Inter-Cluster MLCC Cauchy-Schwarz Bounds & Erratum 4 -/

/-- **Theorem Suite 6 (Scale 3A — MLCC Cauchy-Schwarz Repairs & Published Erratum 4)**:
    Proves the zero-lag, biased `1/N`, and lag-matched windowed Cauchy-Schwarz unit bounds
    `|ρ| ≤ 1` for linear cross-correlation (Sec. 4.1, Eqs. 8–9), and rigorously audits
    **Published Erratum 4**: pairing Eq. (9)'s unbiased `1/(N - τ)` prefactor with Eq. (8)'s
    global `1/N` zero-lag energy yields the sharp attainable bound `N / (N - τ) > 1` for every
    `1 ≤ τ < N`, violated even by zero-mean bandpass-compatible signals (`4/3` at `N = 4, τ = 1`,
    `2` at `N = 4, τ = 2`, and `3/2` for identical zero-mean autocorrelation at `N = 6, τ = 4`). -/
theorem solution_mlcc_cauchy_schwarz_and_erratum4 :
    (∀ (F G : ℕ → ℝ) (N : ℕ), 0 < N →
      0 < ∑ t ∈ Finset.range N, F t ^ 2 →
      0 < ∑ t ∈ Finset.range N, G t ^ 2 →
      |mlccPubRatio F G N 0| ≤ 1) ∧
    (∀ (F G : ℕ → ℝ) (N tau : ℕ), tau < N →
      0 < ∑ t ∈ Finset.range N, F t ^ 2 →
      0 < ∑ t ∈ Finset.range N, G t ^ 2 →
      |mlccBiasedRatio F G N tau| ≤ 1) ∧
    (∀ (F G : ℕ → ℝ) (N tau : ℕ), tau < N →
      0 < ∑ t ∈ Finset.range (N - tau), F (t + tau) ^ 2 →
      0 < ∑ t ∈ Finset.range (N - tau), G t ^ 2 →
      |mlccWindowedRatio F G N tau| ≤ 1) ∧
    (∀ (F G : ℕ → ℝ) (N tau : ℕ), tau < N →
      0 < ∑ t ∈ Finset.range N, F t ^ 2 →
      0 < ∑ t ∈ Finset.range N, G t ^ 2 →
      |mlccPubRatio F G N tau| ≤ (N : ℝ) / ((N - tau : ℕ) : ℝ)) ∧
    (∀ (N tau : ℕ), 1 ≤ tau → tau < N →
      let F : ℕ → ℝ := fun t => if t = tau then 1 else 0
      let G : ℕ → ℝ := fun t => if t = 0 then 1 else 0
      mlccPubRatio F G N tau = (N : ℝ) / ((N - tau : ℕ) : ℝ) ∧
      1 < mlccPubRatio F G N tau) ∧
    (let F1 : ℕ → ℝ := fun t => match t with | 1 => 1 | 2 => -1 | _ => 0
     let G1 : ℕ → ℝ := fun t => match t with | 0 => 1 | 1 => -1 | _ => 0
     let F2 : ℕ → ℝ := fun t => match t with | 2 => 1 | 3 => -1 | _ => 0
     let F3 : ℕ → ℝ := fun t => match t with | 0 => 1 | 1 => -1 | 4 => 1 | 5 => -1 | _ => 0
     (∑ t ∈ Finset.range 4, F1 t = 0 ∧ ∑ t ∈ Finset.range 4, G1 t = 0 ∧
      mlccPubRatio F1 G1 4 1 = 4 / 3 ∧
      mlccBiasedRatio F1 G1 4 1 = 1 ∧
      mlccWindowedRatio F1 G1 4 1 = 1) ∧
     (∑ t ∈ Finset.range 4, F2 t = 0 ∧ mlccPubRatio F2 G1 4 2 = 2) ∧
     (∑ t ∈ Finset.range 6, F3 t = 0 ∧ mlccPubRatio F3 F3 6 4 = 3 / 2)) := by
  have hbias : ∀ (F G : ℕ → ℝ) (N tau : ℕ), tau < N →
      0 < ∑ t ∈ Finset.range N, F t ^ 2 →
      0 < ∑ t ∈ Finset.range N, G t ^ 2 →
      |mlccBiasedRatio F G N tau| ≤ 1 := by
    intro F G N tau htau hF hG
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcs :
        (∑ t ∈ Finset.range (N - tau), F (t + tau) * G t) ^ 2 ≤
          (∑ t ∈ Finset.range (N - tau), F (t + tau) ^ 2) *
          (∑ t ∈ Finset.range (N - tau), G t ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N - tau)) (fun t => F (t + tau)) G
    have hle1 : ∑ t ∈ Finset.range (N - tau), F (t + tau) ^ 2 ≤ ∑ t ∈ Finset.range N, F t ^ 2 :=
      sum_sq_shift_le htau.le F
    have hle2 : ∑ t ∈ Finset.range (N - tau), G t ^ 2 ≤ ∑ t ∈ Finset.range N, G t ^ 2 :=
      sum_sq_prefix_le G
    have hcs_full :
        (∑ t ∈ Finset.range (N - tau), F (t + tau) * G t) ^ 2 ≤
          (∑ t ∈ Finset.range N, F t ^ 2) * (∑ t ∈ Finset.range N, G t ^ 2) := by
      refine le_trans hcs ?_
      exact mul_le_mul hle1 hle2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hF.le
    have hratio_eq :
        mlccBiasedRatio F G N tau =
          (∑ t ∈ Finset.range (N - tau), F (t + tau) * G t) /
            Real.sqrt ((∑ t ∈ Finset.range N, F t ^ 2) * (∑ t ∈ Finset.range N, G t ^ 2)) := by
      unfold mlccBiasedRatio mlccBiased mlccUnbiased
      simp only [Nat.sub_zero, add_zero, ← sq]
      have hsq : Real.sqrt ((1 / (N : ℝ) * ∑ t ∈ Finset.range N, F t ^ 2) *
            (1 / (N : ℝ) * ∑ t ∈ Finset.range N, G t ^ 2)) =
          (1 / (N : ℝ)) *
            Real.sqrt ((∑ t ∈ Finset.range N, F t ^ 2) * (∑ t ∈ Finset.range N, G t ^ 2)) := by
        have hre : (1 / (N : ℝ) * ∑ t ∈ Finset.range N, F t ^ 2) *
              (1 / (N : ℝ) * ∑ t ∈ Finset.range N, G t ^ 2) =
            (1 / (N : ℝ)) ^ 2 *
              ((∑ t ∈ Finset.range N, F t ^ 2) * (∑ t ∈ Finset.range N, G t ^ 2)) := by ring
        rw [hre, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [hsq]
      have hne : (1 / (N : ℝ)) ≠ 0 := by positivity
      rw [mul_div_mul_left _ _ hne]
    rw [hratio_eq]
    exact abs_div_sqrt_le_one hF hG hcs_full
  have hrel : ∀ (F G : ℕ → ℝ) (N tau : ℕ), tau < N →
      mlccPubRatio F G N tau =
        ((N : ℝ) / ((N - tau : ℕ) : ℝ)) * mlccBiasedRatio F G N tau := by
    intro F G N tau htau
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNt : ((N - tau : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold mlccPubRatio mlccBiasedRatio mlccUnbiased mlccBiased
    field_simp [hN, hNt]
  refine ⟨?_, hbias, ?_, ?_, ?_, ?_⟩
  · -- (1) Zero-lag Cauchy-Schwarz bound |ρ(0)| ≤ 1
    intro F G N hN hF hG
    have h0 : mlccPubRatio F G N 0 = mlccBiasedRatio F G N 0 := by
      unfold mlccPubRatio mlccBiasedRatio mlccUnbiased mlccBiased
      simp
    rw [h0]
    exact hbias F G N 0 hN hF hG
  · -- (3) Repair 2: lag-matched windowed Cauchy-Schwarz bound ≤ 1
    intro F G N tau _ hFw hGw
    unfold mlccWindowedRatio
    have hcs :
        (∑ t ∈ Finset.range (N - tau), F (t + tau) * G t) ^ 2 ≤
          (∑ t ∈ Finset.range (N - tau), F (t + tau) ^ 2) *
          (∑ t ∈ Finset.range (N - tau), G t ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N - tau)) (fun t => F (t + tau)) G
    exact abs_div_sqrt_le_one hFw hGw hcs
  · -- (4) Published Erratum 4 sharp upper bound N / (N - τ)
    intro F G N tau htau hF hG
    rw [hrel F G N tau htau, abs_mul]
    have hfac : 0 < (N : ℝ) / ((N - tau : ℕ) : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    rw [abs_of_pos hfac]
    have hb := hbias F G N tau htau hF hG
    nlinarith
  · -- (5) Exact attainment of N / (N - τ) > 1 by shifted impulses for ALL 1 ≤ τ < N
    intro N tau htau1 htauN
    dsimp only
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNtpos : (0 : ℝ) < ((N - tau : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_fg :
        (∑ t ∈ Finset.range (N - tau),
          (if t + tau = tau then (1 : ℝ) else 0) * (if t = 0 then (1 : ℝ) else 0)) = 1 := by
      have h0mem : 0 ∈ Finset.range (N - tau) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · simp
      · intro t _ ht0; simp [ht0]
      · intro h; exact absurd h0mem h
    have hsum_ff :
        (∑ t ∈ Finset.range N,
          (if t = tau then (1 : ℝ) else 0) * (if t = tau then (1 : ℝ) else 0)) = 1 := by
      have hmem : tau ∈ Finset.range N := Finset.mem_range.mpr htauN
      rw [Finset.sum_eq_single tau]
      · simp
      · intro t _ hne; simp [hne]
      · intro h; exact absurd hmem h
    have hsum_gg :
        (∑ t ∈ Finset.range N,
          (if t = 0 then (1 : ℝ) else 0) * (if t = 0 then (1 : ℝ) else 0)) = 1 := by
      have hmem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · simp
      · intro t _ hne; simp [hne]
      · intro h; exact absurd hmem h
    have heq : mlccPubRatio (fun t => if t = tau then 1 else 0)
        (fun t => if t = 0 then 1 else 0) N tau = (N : ℝ) / ((N - tau : ℕ) : ℝ) := by
      unfold mlccPubRatio mlccUnbiased
      simp only [Nat.sub_zero, add_zero]
      rw [hsum_fg, hsum_ff, hsum_gg]
      simp only [mul_one]
      rw [← sq, Real.sqrt_sq (by positivity)]
      field_simp [hNpos.ne', hNtpos.ne']
    refine ⟨heq, ?_⟩
    rw [heq, one_lt_div hNtpos]
    exact_mod_cast (show N - tau < N by omega)
  · -- (6) Concrete zero-mean bandpass-compatible counterexamples: 4/3, 2, and 3/2 > 1
    dsimp only
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp [Finset.sum_range_succ]
    · simp [Finset.sum_range_succ]
    · unfold mlccPubRatio mlccUnbiased
      simp [Finset.sum_range_succ]
      norm_num
    · unfold mlccBiasedRatio mlccBiased mlccUnbiased
      simp [Finset.sum_range_succ]
    · unfold mlccWindowedRatio
      simp [Finset.sum_range_succ]
    · simp [Finset.sum_range_succ]
    · unfold mlccPubRatio mlccUnbiased
      simp [Finset.sum_range_succ]
      norm_num
    · simp [Finset.sum_range_succ]
    · unfold mlccPubRatio mlccUnbiased
      simp [Finset.sum_range_succ]
      rw [show (6 : ℝ)⁻¹ * (1 + 1 + 1 + 1) * (6⁻¹ * (1 + 1 + 1 + 1)) = (2 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num

/-! ### 7. Scale 3B: Wavelet Coherence, PLI, MPC & Published Errata 5 & 6 -/

/-- **Theorem Suite 7 (Scale 3B — Hilbert Wavelet Phase Coherence, PLI, MPC & Errata 5–6)**:
    Formalizes the wavelet-based synchronization measures of Sec. 4.2 (Eqs. 10–14, Figs. 7–9,
    Appendix A): unit modulus and Hermitian symmetry of Eq. (10), complex Cauchy-Schwarz unit-disk
    bound and attainment for Eq. (12), exact pairwise trigonometric identity, rotation invariance,
    and sharp PLI-vs-MPC structural comparison for Eq. (14), **Published Erratum 5** (Eq. 13's
    unrestricted `∑_{i, j}` breaks `[0, 1]` confinement against `C(n, 2)` by factors `2` and
    `2n/(n - 1)`), and **Published Erratum 6** (Fig. 8 caption line 334 conflates `1/t` inverse
    PLI growth with linear variance growth) plus exact dyadic wavelet frequency bands & windows. -/
theorem solution_wavelet_coherence_pli_mpc_and_errata5_6 :
    (∀ z w : ℂ, z ≠ 0 → w ≠ 0 →
      ‖instPhaseVec z w‖ = 1 ∧ instPhaseVec w z = starRingEnd ℂ (instPhaseVec z w)) ∧
    ((∀ (S : Finset ℕ) (z w : ℕ → ℂ),
        0 < ∑ m ∈ S, ‖z m‖ ^ 2 →
        0 < ∑ m ∈ S, ‖w m‖ ^ 2 →
        ‖meanPhaseVec S z w‖ ≤ 1) ∧
     (∀ (S : Finset ℕ) (z : ℕ → ℂ) (c : ℂ),
        c ≠ 0 → 0 < ∑ m ∈ S, ‖z m‖ ^ 2 →
        ‖meanPhaseVec S z (fun m => c * z m)‖ = 1)) ∧
    ((∀ (phi : ℕ → ℝ) (M : ℕ), 0 < M →
        mpc phi M ^ 2 =
          (1 / (M : ℝ) ^ 2) *
            ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, Real.cos (phi m - phi n) ∧
        1 - mpc phi M ^ 2 =
          (2 / (M : ℝ) ^ 2) *
            ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
              Real.sin ((phi m - phi n) / 2) ^ 2 ∧
        0 ≤ mpc phi M ∧ mpc phi M ≤ 1) ∧
     (∀ (phi : ℕ → ℝ) (M : ℕ) (α : ℝ), 0 < M →
        mpc (fun m => phi m + α) M = mpc phi M) ∧
     (∀ (φ0 : ℝ) (M : ℕ), 0 < M → mpc (fun _ => φ0) M = 1)) ∧
    ((∀ (phi : ℕ → ℝ) (M : ℕ), 0 < M →
        (1 + Real.sqrt 2 / 2) * ((pliCount phi M (Real.pi / 4) : ℝ) / (M : ℝ)) - 1 ≤
          mpc phi M) ∧
     (∀ M : ℕ, 0 < M →
        mpc (fun _ => Real.pi / 2) M = 1 ∧ pliCount (fun _ => Real.pi / 2) M (Real.pi / 4) = 0)) ∧
    ((∀ (n nSteps : ℕ) (pli : ℕ → ℕ → ℝ), 2 ≤ n → 0 < nSteps →
        (∀ i j : ℕ, 0 ≤ pli i j ∧ pli i j ≤ (nSteps : ℝ)) →
        0 ≤ pliAvgUnordered n nSteps pli ∧ pliAvgUnordered n nSteps pli ≤ 1) ∧
     (∀ (n nSteps : ℕ) (pli : ℕ → ℕ → ℝ), 2 ≤ n → 0 < nSteps →
        (∀ i j : ℕ, pli j i = pli i j) →
        pliAvgOrderedDistinct n nSteps pli = 2 * pliAvgUnordered n nSteps pli) ∧
     (∀ (n nSteps : ℕ), 2 ≤ n → 0 < nSteps →
        pliAvgOrderedDistinct n nSteps (fun _ _ => (nSteps : ℝ)) = 2 ∧
        pliAvgAllPairs n nSteps (fun _ _ => (nSteps : ℝ)) =
          2 * (n : ℝ) / ((n : ℝ) - 1) ∧
        pliAvgAllPairs n nSteps (fun i j => if i = j then (nSteps : ℝ) else 0) =
          2 / ((n : ℝ) - 1))) ∧
    ((∀ c tc t : ℝ, 0 < c → t < tc →
        HasDerivAt (fun s : ℝ => (c / (tc - s))⁻¹) (-(1 / c)) t ∧
        HasDerivAt (fun s : ℝ => c / (tc - s)) (c / (tc - t) ^ 2) t ∧
        HasDerivAt (fun s : ℝ => c / (tc - s) ^ 2) (2 * c / (tc - t) ^ 3) t ∧
        0 < 2 * c / (tc - t) ^ 3) ∧
     (waveletBandLow 256 3 = 16 ∧ waveletBandHigh 256 3 = 32 ∧
      waveletBandLow 256 4 = 8 ∧ waveletBandHigh 256 4 = 16 ∧
      waveletBandLow 256 5 = 4 ∧ waveletBandHigh 256 5 = 8 ∧
      waveletBandLow 200 3 = 25 / 2 ∧ waveletBandHigh 200 3 = 25 ∧
      waveletBandLow 200 4 = 25 / 4 ∧ waveletBandHigh 200 4 = 25 / 2 ∧
      waveletBandLow 200 5 = 25 / 8 ∧ waveletBandHigh 200 5 = 25 / 4 ∧
      waveletAvgWindow 3 = 64 ∧ waveletAvgWindow 4 = 128 ∧ waveletAvgWindow 5 = 256 ∧
      ∀ k : ℕ, waveletAvgWindow (k + 1) = 2 * waveletAvgWindow k)) := by
  have hmpc_core : ∀ (phi : ℕ → ℝ) (M : ℕ), 0 < M →
      mpc phi M ^ 2 =
        (1 / (M : ℝ) ^ 2) *
          ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, Real.cos (phi m - phi n) ∧
      1 - mpc phi M ^ 2 =
        (2 / (M : ℝ) ^ 2) *
          ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
            Real.sin ((phi m - phi n) / 2) ^ 2 ∧
      0 ≤ mpc phi M ∧ mpc phi M ≤ 1 := by
    intro phi M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
    have hsq_nonneg :
        0 ≤ ((∑ m ∈ Finset.range M, Real.cos (phi m)) / (M : ℝ)) ^ 2 +
          ((∑ m ∈ Finset.range M, Real.sin (phi m)) / (M : ℝ)) ^ 2 := by positivity
    have hR2 : mpc phi M ^ 2 =
        (1 / (M : ℝ) ^ 2) *
          ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, Real.cos (phi m - phi n) := by
      unfold mpc
      rw [Real.sq_sqrt hsq_nonneg, div_pow, div_pow, ← add_div]
      have hsum_sq :
          (∑ m ∈ Finset.range M, Real.cos (phi m)) ^ 2 +
            (∑ m ∈ Finset.range M, Real.sin (phi m)) ^ 2 =
          ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, Real.cos (phi m - phi n) := by
        rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n _
        rw [Real.cos_sub]
      rw [hsum_sq]
      ring
    have h1sub : 1 - mpc phi M ^ 2 =
        (2 / (M : ℝ) ^ 2) *
          ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
            Real.sin ((phi m - phi n) / 2) ^ 2 := by
      rw [hR2]
      have hcard :
          (1 : ℝ) = (1 / (M : ℝ) ^ 2) *
            ∑ _m ∈ Finset.range M, ∑ _n ∈ Finset.range M, (1 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        field_simp [hMne]
      nth_rw 1 [hcard]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have htrig :
          ∑ m ∈ Finset.range M,
              ((∑ _n ∈ Finset.range M, (1 : ℝ)) -
                ∑ n ∈ Finset.range M, Real.cos (phi m - phi n)) =
          ∑ m ∈ Finset.range M,
              ∑ n ∈ Finset.range M, (2 * Real.sin ((phi m - phi n) / 2) ^ 2) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro n _
        have hcos := Real.cos_two_mul ((phi m - phi n) / 2)
        have h2 : 2 * ((phi m - phi n) / 2) = phi m - phi n := by ring
        rw [h2] at hcos
        have hpy := Real.sin_sq_add_cos_sq ((phi m - phi n) / 2)
        linarith
      rw [htrig]
      have hpull :
          ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, (2 * Real.sin ((phi m - phi n) / 2) ^ 2) =
            2 * ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, Real.sin ((phi m - phi n) / 2) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.mul_sum]
      rw [hpull]
      ring
    have hnonneg : 0 ≤ mpc phi M := Real.sqrt_nonneg _
    have hle1 : mpc phi M ≤ 1 := by
      have hsin_nn :
          0 ≤ (2 / (M : ℝ) ^ 2) *
            ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
              Real.sin ((phi m - phi n) / 2) ^ 2 := by
        apply mul_nonneg (by positivity)
        exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have hsq_le : mpc phi M ^ 2 ≤ 1 ^ 2 := by linarith
      nlinarith
    exact ⟨hR2, h1sub, hnonneg, hle1⟩
  refine ⟨?_, ⟨?_, ?_⟩, ⟨hmpc_core, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- (1) Eq. (10) unit modulus and Hermitian symmetry
    intro z w hz hw
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    constructor
    · unfold instPhaseVec
      rw [norm_div, norm_mul, norm_mul, RCLike.norm_conj,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hzn.le, Real.norm_of_nonneg hwn.le]
      exact div_self (mul_pos hzn hwn).ne'
    · unfold instPhaseVec
      rw [map_div₀, map_mul, map_mul, starRingEnd_self_apply,
        Complex.conj_ofReal, Complex.conj_ofReal]
      ring
  · -- (2a) Eq. (12) complex Cauchy-Schwarz unit-disk bound ‖Cbar_{i,j}‖ ≤ 1
    intro S z w hz hw
    unfold meanPhaseVec
    have hden_pos : 0 < Real.sqrt ((∑ m ∈ S, ‖z m‖ ^ 2) * (∑ m ∈ S, ‖w m‖ ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos hz hw)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le, div_le_one hden_pos]
    have htri : ‖∑ m ∈ S, starRingEnd ℂ (z m) * w m‖ ≤ ∑ m ∈ S, ‖z m‖ * ‖w m‖ := by
      calc
        ‖∑ m ∈ S, starRingEnd ℂ (z m) * w m‖
            ≤ ∑ m ∈ S, ‖starRingEnd ℂ (z m) * w m‖ := norm_sum_le _ _
        _ = ∑ m ∈ S, ‖z m‖ * ‖w m‖ := by
            apply Finset.sum_congr rfl
            intro m _
            rw [norm_mul, RCLike.norm_conj]
    have hcs :
        (∑ m ∈ S, ‖z m‖ * ‖w m‖) ^ 2 ≤
          (∑ m ∈ S, ‖z m‖ ^ 2) * (∑ m ∈ S, ‖w m‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq S (fun m => ‖z m‖) (fun m => ‖w m‖)
    have hle_sqrt :
        ∑ m ∈ S, ‖z m‖ * ‖w m‖ ≤ Real.sqrt ((∑ m ∈ S, ‖z m‖ ^ 2) * (∑ m ∈ S, ‖w m‖ ^ 2)) := by
      have hnn : 0 ≤ ∑ m ∈ S, ‖z m‖ * ‖w m‖ :=
        Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hsq : (∑ m ∈ S, ‖z m‖ * ‖w m‖) ^ 2 ≤
          Real.sqrt ((∑ m ∈ S, ‖z m‖ ^ 2) * (∑ m ∈ S, ‖w m‖ ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (mul_pos hz hw).le]
        exact hcs
      nlinarith
    exact le_trans htri hle_sqrt
  · -- (2b) Eq. (12) attainment ‖Cbar‖ = 1 when w_m = c * z_m (c ≠ 0)
    intro S z c hc hz
    unfold meanPhaseVec
    have hnum :
        (∑ m ∈ S, starRingEnd ℂ (z m) * (c * z m)) = c * ((∑ m ∈ S, ‖z m‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      have hmul : starRingEnd ℂ (z m) * z m = ((‖z m‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        starRingEnd ℂ (z m) * (c * z m) = c * (starRingEnd ℂ (z m) * z m) := by ring
        _ = c * ((‖z m‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
    have hw_sum :
        (∑ m ∈ S, ‖c * z m‖ ^ 2) = ‖c‖ ^ 2 * (∑ m ∈ S, ‖z m‖ ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [norm_mul, mul_pow]
    rw [hnum, hw_sum]
    have hden_eq :
        Real.sqrt ((∑ m ∈ S, ‖z m‖ ^ 2) * (‖c‖ ^ 2 * ∑ m ∈ S, ‖z m‖ ^ 2)) =
          ‖c‖ * ∑ m ∈ S, ‖z m‖ ^ 2 := by
      have hre : (∑ m ∈ S, ‖z m‖ ^ 2) * (‖c‖ ^ 2 * ∑ m ∈ S, ‖z m‖ ^ 2) =
          (‖c‖ * ∑ m ∈ S, ‖z m‖ ^ 2) ^ 2 := by ring
      rw [hre, Real.sqrt_sq (mul_nonneg (norm_nonneg c) hz.le)]
    rw [hden_eq, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hz.le, Real.norm_of_nonneg (mul_nonneg (norm_nonneg c) hz.le)]
    exact div_self (mul_pos (norm_pos_iff.mpr hc) hz).ne'
  · -- (3b) MPC exact constant-lag rotation invariance
    intro phi M α hM
    have h1 := (hmpc_core (fun m => phi m + α) M hM)
    have h2 := (hmpc_core phi M hM)
    have hsq : mpc (fun m => phi m + α) M ^ 2 = mpc phi M ^ 2 := by
      rw [h1.1, h2.1]
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro n _
      ring_nf
    nlinarith [h1.2.2.1, h2.2.2.1]
  · -- (3c) Constant phase difference φ_m ≡ φ_0 achieves MPC = 1
    intro φ0 M hM
    have h := hmpc_core (fun _ => φ0) M hM
    have h1sub : 1 - mpc (fun _ => φ0) M ^ 2 = 0 := by
      rw [h.2.1]
      simp
    nlinarith [h.2.2.1]
  · -- (4a) Quantitative PLI-to-MPC lower bound: (1 + √2/2) * p - 1 ≤ MPC
    intro phi M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    set A : Finset ℕ := (Finset.range M).filter (fun m => |phi m| < Real.pi / 4)
    set B : Finset ℕ := (Finset.range M).filter (fun m => ¬ |phi m| < Real.pi / 4)
    have hsplit :
        ∑ m ∈ Finset.range M, Real.cos (phi m) =
          (∑ m ∈ A, Real.cos (phi m)) + ∑ m ∈ B, Real.cos (phi m) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun m => |phi m| < Real.pi / 4)
        (fun m => Real.cos (phi m))).symm
    have hcard : A.card + B.card = M := by
      have := Finset.card_filter_add_card_filter_not
        (s := Finset.range M) (p := fun m => |phi m| < Real.pi / 4)
      simpa [A, B] using this
    have hA_lo : (A.card : ℝ) * (Real.sqrt 2 / 2) ≤ ∑ m ∈ A, Real.cos (phi m) := by
      have hle : ∑ _m ∈ A, (Real.sqrt 2 / 2) ≤ ∑ m ∈ A, Real.cos (phi m) := by
        apply Finset.sum_le_sum
        intro m hm
        have hlt : |phi m| < Real.pi / 4 := (Finset.mem_filter.mp hm).2
        rw [← Real.cos_pi_div_four, ← Real.cos_abs (phi m)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          hlt.le
      simpa [Finset.sum_const, nsmul_eq_mul] using hle
    have hB_lo : -(B.card : ℝ) ≤ ∑ m ∈ B, Real.cos (phi m) := by
      have hle : ∑ _m ∈ B, (-1 : ℝ) ≤ ∑ m ∈ B, Real.cos (phi m) :=
        Finset.sum_le_sum (fun m _ => Real.neg_one_le_cos (phi m))
      simpa [Finset.sum_const, nsmul_eq_mul] using hle
    have hcos_le_mpc : (∑ m ∈ Finset.range M, Real.cos (phi m)) / (M : ℝ) ≤ mpc phi M := by
      unfold mpc
      have hle : ((∑ m ∈ Finset.range M, Real.cos (phi m)) / (M : ℝ)) ^ 2 ≤
          ((∑ m ∈ Finset.range M, Real.cos (phi m)) / (M : ℝ)) ^ 2 +
            ((∑ m ∈ Finset.range M, Real.sin (phi m)) / (M : ℝ)) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      exact le_trans (le_abs_self _) (by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hle)
    have hB_eq : (B.card : ℝ) = (M : ℝ) - (A.card : ℝ) := by
      have : (A.card : ℝ) + (B.card : ℝ) = (M : ℝ) := by exact_mod_cast hcard
      linarith
    have hsum_lo : (1 + Real.sqrt 2 / 2) * (A.card : ℝ) - (M : ℝ) ≤
        ∑ m ∈ Finset.range M, Real.cos (phi m) := by
      rw [hsplit]
      linarith
    have hdiv_lo : (1 + Real.sqrt 2 / 2) * ((A.card : ℝ) / (M : ℝ)) - 1 ≤
        (∑ m ∈ Finset.range M, Real.cos (phi m)) / (M : ℝ) := by
      rw [le_div_iff₀ hMpos]
      have heq : ((1 + Real.sqrt 2 / 2) * ((A.card : ℝ) / (M : ℝ)) - 1) * (M : ℝ) =
          (1 + Real.sqrt 2 / 2) * (A.card : ℝ) - (M : ℝ) := by
        field_simp [hMpos.ne']
      rw [heq]
      exact hsum_lo
    exact le_trans hdiv_lo hcos_le_mpc
  · -- (4b) Constant non-zero lag φ ≡ π/2: MPC = 1 while PLI = 0
    intro M hM
    constructor
    · have h := hmpc_core (fun _ => Real.pi / 2) M hM
      have h1sub : 1 - mpc (fun _ => Real.pi / 2) M ^ 2 = 0 := by
        rw [h.2.1]; simp
      nlinarith [h.2.2.1]
    · unfold pliCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m _
      rw [abs_of_pos (by linarith [Real.pi_pos])]
      linarith [Real.pi_pos]
  · -- (5a) Erratum 5 repair: unordered distinct pairs ∑_{i < j} confined to [0, 1]
    intro n nSteps pli hn hSteps hpli
    have hch_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by
      have hnat : 0 < Nat.choose n 2 := Nat.choose_pos hn
      exact Nat.cast_pos.mpr hnat
    have hS_pos : (0 : ℝ) < (nSteps : ℝ) := Nat.cast_pos.mpr hSteps
    have hden_pos : 0 < (Nat.choose n 2 : ℝ) * (nSteps : ℝ) := mul_pos hch_pos hS_pos
    unfold pliAvgUnordered
    constructor
    · apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      split_ifs
      · exact (hpli i j).1
      · exact le_rfl
    · rw [one_div, inv_mul_le_iff₀ hden_pos, mul_one]
      calc
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (if i < j then pli i j else 0)
            ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
                (if i < j then (nSteps : ℝ) else 0) := by
              apply Finset.sum_le_sum; intro i _
              apply Finset.sum_le_sum; intro j _
              split_ifs
              · exact (hpli i j).2
              · exact le_rfl
        _ = (nSteps : ℝ) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
                (if i < j then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _
              split_ifs <;> ring
        _ = (Nat.choose n 2 : ℝ) * (nSteps : ℝ) := by
              rw [sum_lt_one_eq_choose n]; ring
  · -- (5b) Erratum 5: ordered distinct i ≠ j doubles symmetric PLI
    intro n nSteps pli _ _ hsym
    unfold pliAvgOrderedDistinct pliAvgUnordered
    have hdouble :
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i ≠ j then pli i j else 0) =
          2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then pli i j else 0 := by
      have hsplit :
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i ≠ j then pli i j else 0) =
            (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then pli i j else 0) +
            (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if j < i then pli i j else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have hne : i ≠ j := hlt.ne
          have hnot : ¬ j < i := not_lt.mpr hlt.le
          simp [hne, hlt, hnot]
        · simp
        · have hne : i ≠ j := hgt.ne'
          have hnot : ¬ i < j := not_lt.mpr hgt.le
          simp [hne, hgt, hnot]
      have hswap :
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if j < i then pli i j else 0) =
            ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then pli i j else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        split_ifs
        · exact hsym i j
        · rfl
      rw [hsplit, hswap]
      ring
    rw [hdouble]
    ring
  · -- (5c) Erratum 5: exact violation factors 2, 2n/(n-1), and zero-sync floor 2/(n-1)
    intro n nSteps hn hSteps
    have hch_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hn)
    have hS_pos : (0 : ℝ) < (nSteps : ℝ) := Nat.cast_pos.mpr hSteps
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2ch := two_mul_choose_two n
    refine ⟨?_, ?_, ?_⟩
    · -- Ordered distinct full sync = 2
      have hord : pliAvgOrderedDistinct n nSteps (fun _ _ => (nSteps : ℝ)) =
          2 * pliAvgUnordered n nSteps (fun _ _ => (nSteps : ℝ)) := by
        unfold pliAvgOrderedDistinct pliAvgUnordered
        have hsplit :
            (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i ≠ j then (nSteps : ℝ) else 0) =
              2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then (nSteps : ℝ) else 0 := by
          have hs :
              (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i ≠ j then (nSteps : ℝ) else 0) =
                (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then (nSteps : ℝ) else 0) +
                (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if j < i then (nSteps : ℝ) else 0) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _
            rcases lt_trichotomy i j with hlt | rfl | hgt
            · simp [hlt.ne, hlt, not_lt.mpr hlt.le]
            · simp
            · simp [hgt.ne', hgt, not_lt.mpr hgt.le]
          rw [hs, Finset.sum_comm (s := Finset.range n) (t := Finset.range n)
            (f := fun i j => if j < i then (nSteps : ℝ) else 0)]
          ring
        rw [hsplit]; ring
      rw [hord]
      unfold pliAvgUnordered
      have hfull :
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then (nSteps : ℝ) else 0) =
            (Nat.choose n 2 : ℝ) * (nSteps : ℝ) := by
        have hpull :
            (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then (nSteps : ℝ) else 0) =
              (nSteps : ℝ) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
                if i < j then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          split_ifs <;> ring
        rw [hpull, sum_lt_one_eq_choose n]; ring
      rw [hfull]
      field_simp [hch_pos.ne', hS_pos.ne']
    · -- All n^2 pairs full sync = 2n / (n - 1)
      unfold pliAvgAllPairs
      have hall :
          (∑ _i ∈ Finset.range n, ∑ _j ∈ Finset.range n, (nSteps : ℝ)) =
            (n : ℝ) * (n : ℝ) * (nSteps : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hall]
      field_simp [hch_pos.ne', hS_pos.ne', hn1_pos.ne']
      nlinarith [h2ch]
    · -- All n^2 pairs zero inter-channel sync floor = 2 / (n - 1)
      unfold pliAvgAllPairs
      have hdiag :
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i = j then (nSteps : ℝ) else 0) =
            (n : ℝ) * (nSteps : ℝ) := by
        have hinner : ∀ i ∈ Finset.range n,
            (∑ j ∈ Finset.range n, if i = j then (nSteps : ℝ) else 0) = (nSteps : ℝ) := by
          intro i hi
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji.symm]
          · intro h; exact absurd hi h
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hdiag]
      field_simp [hch_pos.ne', hS_pos.ne', hn1_pos.ne']
      nlinarith [h2ch]
  · -- (6a) Erratum 6: hyperbolic V(t) = c/(tc - t) has linear inverse & strictly convex derivative
    intro c tc t hc ht
    have hdt : 0 < tc - t := by linarith
    have hdt_ne : tc - t ≠ 0 := hdt.ne'
    have hlin : HasDerivAt (fun s : ℝ => tc - s) (-1) t := by
      have hsub := (hasDerivAt_const t tc).fun_sub (hasDerivAt_id t)
      simpa using hsub
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hrec : HasDerivAt (fun s : ℝ => (tc - s) / c) (-(1 / c)) t := by
        have hd := hlin.div_const c
        have hval : (-1 : ℝ) / c = -(1 / c) := by ring
        rwa [hval] at hd
      have heq : (fun s : ℝ => (c / (tc - s))⁻¹) = (fun s : ℝ => (tc - s) / c) := by
        funext s; rw [inv_div]
      rw [heq]
      exact hrec
    · have hdiv := (hasDerivAt_const t c).fun_div hlin hdt_ne
      have hval : (0 * (tc - t) - c * -1) / (tc - t) ^ 2 = c / (tc - t) ^ 2 := by ring
      rwa [hval] at hdiv
    · have hpow : HasDerivAt (fun s : ℝ => (tc - s) ^ 2) (2 * (tc - t) * (-1)) t := by
        have hp := hlin.fun_pow 2
        have hval : (2 : ℕ) * (tc - t) ^ (2 - 1) * (-1) = 2 * (tc - t) * (-1) := by ring
        rwa [hval] at hp
      have hdiv := (hasDerivAt_const t c).fun_div hpow (pow_ne_zero 2 hdt_ne)
      have hval : (0 * (tc - t) ^ 2 - c * (2 * (tc - t) * (-1))) / ((tc - t) ^ 2) ^ 2 =
          2 * c / (tc - t) ^ 3 := by
        field_simp [hdt_ne]
        ring
      rwa [hval] at hdiv
    · exact div_pos (by positivity) (pow_pos hdt 3)
  · -- (6b) Exact dyadic wavelet frequency bands & averaging windows (k = 3, 4, 5)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold waveletBandLow; norm_num
    · unfold waveletBandHigh; norm_num
    · unfold waveletBandLow; norm_num
    · unfold waveletBandHigh; norm_num
    · unfold waveletBandLow; norm_num
    · unfold waveletBandHigh; norm_num
    · unfold waveletBandLow; norm_num
    · unfold waveletBandHigh; norm_num
    · unfold waveletBandLow; norm_num
    · unfold waveletBandHigh; norm_num
    · unfold waveletBandLow; norm_num
    · unfold waveletBandHigh; norm_num
    · unfold waveletAvgWindow; norm_num
    · unfold waveletAvgWindow; norm_num
    · unfold waveletAvgWindow; norm_num
    · intro k; unfold waveletAvgWindow; ring

end

end BioProblems.EpilepticMultilevelCriticalScaling
