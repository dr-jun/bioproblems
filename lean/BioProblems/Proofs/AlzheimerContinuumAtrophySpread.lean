import BioProblems.Statements.AlzheimerContinuumAtrophySpread
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Formal Proofs for the Continuum Bio-Chemo-Mechanical Alzheimer's Spreading & Atrophy Framework

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites auditing and analyzing
Vazquez-Palomo, Betegon, Weickenmeier & Martinez-Paneda (2026),
*A computational framework to predict the spreading of Alzheimer's disease*,
*Engineering with Computers* 42:25, PMC13043544, PMID:41940407,
DOI:10.1007/s00366-026-02313-5:

1. `solution_heterodimer_fkpp_reduction_and_table2_erratum`
2. `solution_4d_heterodimer_invariance_and_hurwitz_stability`
3. `solution_anisotropic_diffusion_amgm_and_piola_errata`
4. `solution_multiplicative_atrophy_hyperelasticity_and_table1`
5. `solution_atrophy_dissipation_errata_and_thermodynamics`
6. `solution_atrophy_ode_extinction_and_regularization`
7. `solution_fkpp_invariant_region_and_wave_speed_synergy`
-/

namespace BioProblems.AlzheimerContinuumAtrophySpread

noncomputable section

/-! ### Helper lemmas for complex Hurwitz stability, block determinants & 3D rank-1 tensors -/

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

/-- Characteristic determinant of a `2x2` matrix `!![a, b; c, d]` over `ℂ`. -/
private lemma char_det_fin2 (z a b c d : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![a, b; c, d]) =
      z ^ 2 + (-(a + d)) * z + (a * d - b * c) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, ↓reduceIte, mul_one,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, mul_zero]
  ring

/-- Determinant of a `4x4` lower block-triangular matrix factors into the product of its two
    `2x2` diagonal block determinants. -/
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

/-- Action of a rank-1 tensor perturbation `(a I + b (u ⊗ u)) v = a v + (b (u · v)) u`. -/
private lemma rank1_mulVec (a b : ℝ) (u v : Fin 3 → ℝ) :
    (a • (1 : Matrix (Fin 3) (Fin 3) ℝ) + b • outer3 u u).mulVec v =
      a • v + (b * dot3 u v) • u := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, outer3, dot3] <;>
    ring

/-- Quadratic form of a rank-1 tensor perturbation `v^T (a I + b (u ⊗ u)) v = a ||v||^2 + b (u · v)^2`. -/
private lemma rank1_quadForm (a b : ℝ) (u v : Fin 3 → ℝ) :
    quadForm3 (a • (1 : Matrix (Fin 3) (Fin 3) ℝ) + b • outer3 u u) v =
      a * normSq3 v + b * (dot3 u v) ^ 2 := by
  unfold quadForm3
  rw [rank1_mulVec]
  unfold normSq3 dot3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Product of two coaxial rank-1 tensor perturbations in `ℝ^{3x3}`. -/
private lemma rank1_mul_rank1 (a b c d : ℝ) (u : Fin 3 → ℝ) :
    (a • (1 : Matrix (Fin 3) (Fin 3) ℝ) + b • outer3 u u) *
      (c • (1 : Matrix (Fin 3) (Fin 3) ℝ) + d • outer3 u u) =
      (a * c) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (a * d + b * c + b * d * normSq3 u) • outer3 u u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, outer3, normSq3, dot3] <;>
    ring

/-- Universal 3x3 rank-1 determinant identity `det(a I + b (n ⊗ n)) = a^2 (a + b ||n||^2)`. -/
private lemma det_rank1_perturb3 (a b : ℝ) (n : Fin 3 → ℝ) :
    Matrix.det (a • (1 : Matrix (Fin 3) (Fin 3) ℝ) + b • outer3 n n) =
      a ^ 2 * (a + b * normSq3 n) := by
  rw [Matrix.det_fin_three]
  unfold outer3 normSq3 dot3
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul, Fin.isValue, ↓reduceIte, mul_one,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, mul_zero, zero_add]
  ring

/-- Positive cube root identity `(th^(1/3))^3 = th` for `th > 0`. -/
private lemma cbrtPos_cube {th : ℝ} (hth : 0 < th) : (cbrtPos th) ^ 3 = th := by
  unfold cbrtPos
  rw [← Real.rpow_natCast, ← Real.rpow_mul hth.le]
  norm_num

/-- Positivity of `cbrtPos th` for `th > 0`. -/
private lemma cbrtPos_pos {th : ℝ} (hth : 0 < th) : 0 < cbrtPos th :=
  Real.rpow_pos_of_pos hth _

/-- Elementary strict neo-Hookean stretch inequality `0 ≤ s^2 - 1 - 2 log s`, with equality iff `s = 1`. -/
private lemma stretch_energy_nonneg {s : ℝ} (hs : 0 < s) :
    0 ≤ s ^ 2 - 1 - 2 * Real.log s := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hlog : Real.log (s ^ 2) ≤ s ^ 2 - 1 := Real.log_le_sub_one_of_pos hs2
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma stretch_energy_pos_of_ne_one {s : ℝ} (hs : 0 < s) (hne : s ≠ 1) :
    0 < s ^ 2 - 1 - 2 * Real.log s := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hs2ne : s ^ 2 ≠ 1 := by
    intro h
    have hfac : (s - 1) * (s + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hne (by linarith)
    · linarith
  have hlog : Real.log (s ^ 2) < s ^ 2 - 1 := Real.log_lt_sub_one_of_pos hs2 hs2ne
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Sigmoid bounds `0 < sigmoid x < 1` for all `x : ℝ`. -/
private lemma sigmoid_bounds (x : ℝ) : 0 < sigmoid x ∧ sigmoid x < 1 := by
  unfold sigmoid
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]
    linarith

/-- Strict monotonicity of the logistic sigmoid. -/
private lemma sigmoid_strictMono {x y : ℝ} (hxy : x < y) : sigmoid x < sigmoid y := by
  unfold sigmoid
  have hexp : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  have hden_y : 0 < 1 + Real.exp (-y) := by linarith [Real.exp_pos (-y)]
  have hden_x : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
  rw [div_lt_div_iff₀ hden_x hden_y]
  linarith

/-! ### Theorem Suite 1: Heterodimer-to-FKPP Reduction, Eq. (39) Paradox & Table 2 Audit -/

/-- **Suite 1 (Eqs. 24–30, 35–39, Table 2)**:
    1. Exact QSSA vs. Taylor Eq. (25) remainder is strictly positive for all `cA > 0`, making
       the FKPP reaction rate strictly underestimate the exact QSSA heterodimer growth rate.
    2. Threshold equivalence: `alpha_A > 0 ↔ c_A^lim > 0 ↔ c_A^het > 0 ↔ R0_A > 1`, and whenever
       `R0_A > 1`, `c_A^lim / c_A^het = 1 / R0_A < 1` (strict carrying-capacity underestimation).
    3. Eq. (38) equals `(k0Tilde / k1Tilde) * K_eff(cBarA * c_A^lim) - k1`, is strictly increasing
       in `cBarA` whenever `R0_A > 1`, and triggers an amyloid-catalyzed tau switch (`alphaTauDirect > 0`)
       for isolated sub-threshold tau iff `cA > cACritTauSwitch`.
    4. **Eq. (39) Taylor-Truncation Non-Monotonicity Paradox**: For all `cA ≥ 0`,
       `c_tau^lim(cA) ≤ k0Tilde / (4 k1)` (exact square-completion bound attaining equality at
       `K_eff = 2 k1 k1Tilde / k0Tilde`); for `K_eff(cA1) ≥ 2 k1 k1Tilde / k0Tilde` and `cA1 < cA2`,
       `c_tau^lim(cA2) < c_tau^lim(cA1)` strictly decreases while true heterodimer equilibrium
       `c_tau^het(cA1) < c_tau^het(cA2)` strictly increases toward `k0Tilde / k1 = 4 * peak`.
    5. **Published Erratum 6 (Table 2)**: At exact Table 2 kinetic rates, `alpha_A = 21/100`
       (vs. printed `0.2`), `c_A^lim = 21/104`, `c_A^lim / c_A^het = 83/104`,
       `c_tau^lim(c_A^lim) = 401401/1598700 < 1309/4800 = c_tau^lim(0)` while
       `c_tau^het(c_A^lim) = 2807/4015 > 119/220 = c_tau^het(0)` (`> 2.78x` larger than `c_tau^lim`),
       and Table 2's printed `alpha_tau = 1.09(0.4 cBar_tau + 1) - 0.55` misprints `cBar_tau`
       for `cBar_Abeta`, severing amyloid-to-tau coupling and underestimating saturated-amyloid
       linear tau growth (`2807/2860`) by more than `44.9%` at `cBar_tau = 0`. -/
theorem solution_heterodimer_fkpp_reduction_and_table2_erratum (p : KineticParams) :
    -- (1) Exact QSSA-vs-Taylor remainder & strict reaction underestimation
    (∀ cA : ℝ, 0 < cA →
      cTildeAQSSA p cA - cTildeATaylor p cA =
        p.a0Tilde * p.a12Tilde ^ 2 * cA ^ 2 / (p.a1Tilde ^ 2 * (p.a1Tilde + p.a12Tilde * cA)) ∧
      0 < cTildeAQSSA p cA - cTildeATaylor p cA ∧
      (1 < R0A p → rateAFK p cA < rateAQSSA p cA)) ∧
    -- (2) Basic reproduction threshold equivalence & carrying-capacity ratio 1 / R0_A
    ((0 < alphaAbeta p ↔ 1 < R0A p) ∧
     (0 < cAbetaLim p ↔ 1 < R0A p) ∧
     (0 < cAbetaHetEq p ↔ 1 < R0A p) ∧
     (1 < R0A p → cAbetaLim p / cAbetaHetEq p = 1 / R0A p ∧ cAbetaLim p < cAbetaHetEq p)) ∧
    -- (3) Eq. (38) exact algebraic identity, monotonicity & amyloid-catalyzed tau switch
    ((∀ cBarA : ℝ, alphaTau p cBarA = alphaTauDirect p (cBarA * cAbetaLim p)) ∧
     (1 < R0A p → ∀ c1 c2 : ℝ, c1 < c2 → alphaTau p c1 < alphaTau p c2) ∧
     (∀ cA : ℝ, 0 < alphaTauDirect p cA ↔ cACritTauSwitch p < cA)) ∧
    -- (4) Eq. (39) global ceiling k0Tilde/(4 k1) & opposite monotonicity vs. true heterodimer eq
    ((∀ cA : ℝ, 0 ≤ cA →
        p.k0Tilde / (4 * p.k1) - cTauLim p cA =
          p.k1 * (kEffTau p cA * (p.k0Tilde / (2 * p.k1)) - p.k1Tilde) ^ 2 /
            (p.k0Tilde * kEffTau p cA ^ 2) ∧
        cTauLim p cA ≤ p.k0Tilde / (4 * p.k1)) ∧
     (∀ c1 c2 : ℝ, 0 ≤ c1 → c1 < c2 →
        cTauHetEq p c1 < cTauHetEq p c2 ∧
        (kEffPeak p ≤ kEffTau p c1 → cTauLim p c2 < cTauLim p c1))) ∧
    -- (5) Table 2 exact rational audit & Published Erratum 6 refutation
    (alphaAbeta witnessKinetic = 21 / 100 ∧
     cAbetaLim witnessKinetic / cAbetaHetEq witnessKinetic = 83 / 104 ∧
     cTauLim witnessKinetic (cAbetaLim witnessKinetic) = 401401 / 1598700 ∧
     cTauLim witnessKinetic (cAbetaLim witnessKinetic) < cTauLim witnessKinetic 0 ∧
     cTauHetEq witnessKinetic (cAbetaLim witnessKinetic) = 2807 / 4015 ∧
     (278 / 100 : ℝ) * cTauLim witnessKinetic (cAbetaLim witnessKinetic) <
       cTauHetEq witnessKinetic (cAbetaLim witnessKinetic) ∧
     (∀ cBarA : ℝ, alphaTau witnessKinetic cBarA = (63 / 143 : ℝ) * cBarA + 119 / 220) ∧
     alphaTauTable2Misprint 0 = 54 / 100 ∧
     alphaTauTable2Misprint 0 < (551 / 1000 : ℝ) * alphaTau witnessKinetic 1) := by
  have ha0 := p.ha0Tilde
  have ha1t := p.ha1Tilde
  have ha12 := p.ha12Tilde
  have ha1 := p.ha1
  have hk0 := p.hk0Tilde
  have hk1t := p.hk1Tilde
  have hk12 := p.hk12Tilde
  have hk1 := p.hk1
  have hk3 := p.hk3Tilde
  have hR0_iff : 1 < R0A p ↔ p.a1Tilde * p.a1 < p.a12Tilde * p.a0Tilde := by
    unfold R0A
    rw [one_lt_div (by positivity)]
  have halpha_iff : 0 < alphaAbeta p ↔ 1 < R0A p := by
    rw [hR0_iff]
    unfold alphaAbeta
    constructor <;> intro h
    · have h1 : p.a1 < p.a12Tilde * p.a0Tilde / p.a1Tilde := by linarith
      rw [lt_div_iff₀ ha1t] at h1
      linarith
    · have h1 : p.a1 < p.a12Tilde * p.a0Tilde / p.a1Tilde := (lt_div_iff₀ ha1t).2 (by linarith)
      linarith
  have hclim_iff : 0 < cAbetaLim p ↔ 1 < R0A p := by
    rw [hR0_iff]
    unfold cAbetaLim
    have hpos : 0 < p.a1Tilde / p.a12Tilde := div_pos ha1t ha12
    constructor <;> intro h
    · have h1 : 0 < 1 - p.a1Tilde * p.a1 / (p.a12Tilde * p.a0Tilde) := pos_of_mul_pos_right h hpos.le
      have h2 : p.a1Tilde * p.a1 / (p.a12Tilde * p.a0Tilde) < 1 := by linarith
      exact (div_lt_one (by positivity)).1 h2
    · apply mul_pos hpos
      have h2 : p.a1Tilde * p.a1 / (p.a12Tilde * p.a0Tilde) < 1 := (div_lt_one (by positivity)).2 h
      linarith
  have hchet_iff : 0 < cAbetaHetEq p ↔ 1 < R0A p := by
    rw [hR0_iff]
    unfold cAbetaHetEq
    constructor <;> intro h
    · have h1 : p.a1Tilde / p.a12Tilde < p.a0Tilde / p.a1 := by linarith
      rw [div_lt_div_iff₀ ha12 ha1] at h1
      linarith
    · have h1 : p.a1Tilde / p.a12Tilde < p.a0Tilde / p.a1 := (div_lt_div_iff₀ ha12 ha1).2 (by linarith)
      linarith
  refine ⟨?_, ⟨halpha_iff, hclim_iff, hchet_iff, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- (1) QSSA vs Taylor remainder
    intro cA hcA
    have hden : 0 < p.a1Tilde + p.a12Tilde * cA := by positivity
    have hrem : cTildeAQSSA p cA - cTildeATaylor p cA =
        p.a0Tilde * p.a12Tilde ^ 2 * cA ^ 2 / (p.a1Tilde ^ 2 * (p.a1Tilde + p.a12Tilde * cA)) := by
      unfold cTildeAQSSA cTildeATaylor
      field_simp [ha1t.ne', hden.ne']
      ring
    have hrem_pos : 0 < cTildeAQSSA p cA - cTildeATaylor p cA := by
      rw [hrem]
      positivity
    refine ⟨hrem, hrem_pos, ?_⟩
    intro hR0
    have hclim_pos : 0 < cAbetaLim p := hclim_iff.2 hR0
    have hfk_eq : rateAFK p cA = fToxicA p (cTildeATaylor p cA) cA := by
      unfold rateAFK fToxicA cTildeATaylor alphaAbeta cAbetaLim
      have hsub : p.a12Tilde * p.a0Tilde - p.a1Tilde * p.a1 ≠ 0 := by
        linarith [hR0_iff.1 hR0]
      have hclim_ne : (p.a1Tilde / p.a12Tilde) * (1 - p.a1Tilde * p.a1 / (p.a12Tilde * p.a0Tilde)) ≠ 0 :=
        hclim_pos.ne'
      field_simp [ha1t.ne', ha12.ne', ha0.ne', hclim_ne, hsub]
      ring
    rw [hfk_eq]
    unfold rateAQSSA fToxicA
    have hdiff : (-p.a1 * cA + p.a12Tilde * cA * cTildeAQSSA p cA) -
        (-p.a1 * cA + p.a12Tilde * cA * cTildeATaylor p cA) =
        p.a12Tilde * cA * (cTildeAQSSA p cA - cTildeATaylor p cA) := by ring
    have hpos : 0 < p.a12Tilde * cA * (cTildeAQSSA p cA - cTildeATaylor p cA) := by positivity
    linarith
  · -- (2) Carrying capacity ratio 1 / R0_A
    intro hR0
    have hhet_pos : 0 < cAbetaHetEq p := hchet_iff.2 hR0
    have hrat : cAbetaLim p / cAbetaHetEq p = 1 / R0A p := by
      unfold cAbetaLim cAbetaHetEq R0A
      have hsub : p.a12Tilde * p.a0Tilde - p.a1Tilde * p.a1 ≠ 0 := by
        linarith [hR0_iff.1 hR0]
      have hhet_ne : p.a0Tilde / p.a1 - p.a1Tilde / p.a12Tilde ≠ 0 := hhet_pos.ne'
      field_simp [ha0.ne', ha1t.ne', ha12.ne', ha1.ne', hhet_ne, hsub]
    refine ⟨hrat, ?_⟩
    have hlt1 : cAbetaLim p / cAbetaHetEq p < 1 := by
      rw [hrat, div_lt_one (by linarith)]
      exact hR0
    exact (div_lt_one hhet_pos).1 hlt1
  · -- (3a) Eq. (38) identity
    intro cBarA
    unfold alphaTau alphaTauDirect kEffTau cAbetaLim
    ring
  · -- (3b) Strict monotonicity of alphaTau in cBarA
    intro hR0 c1 c2 hc
    have hclim : 0 < cAbetaLim p := hclim_iff.2 hR0
    have h1 : alphaTau p c1 = alphaTauDirect p (c1 * cAbetaLim p) := by
      unfold alphaTau alphaTauDirect kEffTau cAbetaLim; ring
    have h2 : alphaTau p c2 = alphaTauDirect p (c2 * cAbetaLim p) := by
      unfold alphaTau alphaTauDirect kEffTau cAbetaLim; ring
    rw [h1, h2]
    unfold alphaTauDirect kEffTau
    have hdiff : ((p.k0Tilde / p.k1Tilde) * (p.k12Tilde + p.k3Tilde * (c2 * cAbetaLim p)) - p.k1) -
        ((p.k0Tilde / p.k1Tilde) * (p.k12Tilde + p.k3Tilde * (c1 * cAbetaLim p)) - p.k1) =
        (p.k0Tilde / p.k1Tilde) * p.k3Tilde * cAbetaLim p * (c2 - c1) := by ring
    have hpos : 0 < (p.k0Tilde / p.k1Tilde) * p.k3Tilde * cAbetaLim p * (c2 - c1) := by
      have : 0 < c2 - c1 := by linarith
      positivity
    linarith
  · -- (3c) Amyloid-triggered tau switch threshold
    intro cA
    unfold alphaTauDirect kEffTau cACritTauSwitch
    constructor <;> intro h
    · rw [div_lt_iff₀ hk3]
      have h1 : p.k1 < (p.k0Tilde / p.k1Tilde) * (p.k12Tilde + p.k3Tilde * cA) := by linarith
      have h2 : p.k1 * p.k1Tilde < p.k0Tilde * (p.k12Tilde + p.k3Tilde * cA) := by
        have := mul_lt_mul_of_pos_right h1 hk1t
        field_simp [hk1t.ne'] at this
        linarith
      have h3 : p.k1 * p.k1Tilde / p.k0Tilde < p.k12Tilde + p.k3Tilde * cA :=
        (div_lt_iff₀ hk0).2 (by linarith)
      linarith
    · rw [div_lt_iff₀ hk3] at h
      have h1 : p.k1 * p.k1Tilde / p.k0Tilde < p.k12Tilde + p.k3Tilde * cA := by linarith
      have h2 : p.k1 * p.k1Tilde < p.k0Tilde * (p.k12Tilde + p.k3Tilde * cA) := by
        have := (div_lt_iff₀ hk0).1 h1
        linarith
      have h3 : p.k1 < (p.k0Tilde / p.k1Tilde) * (p.k12Tilde + p.k3Tilde * cA) := by
        have := (lt_div_iff₀ hk1t).2 (by linarith : p.k1 * p.k1Tilde < p.k0Tilde * (p.k12Tilde + p.k3Tilde * cA))
        have heq : p.k0Tilde * (p.k12Tilde + p.k3Tilde * cA) / p.k1Tilde =
            (p.k0Tilde / p.k1Tilde) * (p.k12Tilde + p.k3Tilde * cA) := by ring
        linarith
      linarith
  · -- (4a) Eq. (39) global ceiling via exact square completion
    intro cA hcA
    have hK : 0 < kEffTau p cA := by unfold kEffTau; positivity
    have hid : p.k0Tilde / (4 * p.k1) - cTauLim p cA =
        p.k1 * (kEffTau p cA * (p.k0Tilde / (2 * p.k1)) - p.k1Tilde) ^ 2 /
          (p.k0Tilde * kEffTau p cA ^ 2) := by
      unfold cTauLim
      field_simp [hk0.ne', hk1.ne', hK.ne']
      ring
    refine ⟨hid, ?_⟩
    have hnn : 0 ≤ p.k1 * (kEffTau p cA * (p.k0Tilde / (2 * p.k1)) - p.k1Tilde) ^ 2 /
        (p.k0Tilde * kEffTau p cA ^ 2) := by positivity
    linarith
  · -- (4b) Opposite monotonicity of cTauHetEq vs. cTauLim past K*
    intro c1 c2 hc1 hlt
    have hK1 : 0 < kEffTau p c1 := by unfold kEffTau; positivity
    have hKlt : kEffTau p c1 < kEffTau p c2 := by
      unfold kEffTau
      linarith [mul_lt_mul_of_pos_left hlt hk3]
    have hK2 : 0 < kEffTau p c2 := lt_trans hK1 hKlt
    constructor
    · unfold cTauHetEq
      have hdiv : p.k1Tilde / kEffTau p c2 < p.k1Tilde / kEffTau p c1 :=
        div_lt_div_of_pos_left hk1t hK1 hKlt
      linarith
    · intro hpeak
      have hpeak_eq : 2 * p.k1 * p.k1Tilde ≤ p.k0Tilde * kEffTau p c1 := by
        unfold kEffPeak at hpeak
        have := (div_le_iff₀ hk0).1 hpeak
        linarith
      have hdiff : cTauLim p c1 - cTauLim p c2 =
          p.k1Tilde * (kEffTau p c2 - kEffTau p c1) *
            (p.k0Tilde * kEffTau p c1 * kEffTau p c2 -
              p.k1 * p.k1Tilde * (kEffTau p c1 + kEffTau p c2)) /
            (p.k0Tilde * kEffTau p c1 ^ 2 * kEffTau p c2 ^ 2) := by
        unfold cTauLim
        field_simp [hk0.ne', hK1.ne', hK2.ne']
        ring
      have hnum : 0 < p.k0Tilde * kEffTau p c1 * kEffTau p c2 -
          p.k1 * p.k1Tilde * (kEffTau p c1 + kEffTau p c2) := by
        have hA : p.k0Tilde * kEffTau p c1 * kEffTau p c2 -
            p.k1 * p.k1Tilde * (kEffTau p c1 + kEffTau p c2) =
            (p.k0Tilde * kEffTau p c1 - 2 * p.k1 * p.k1Tilde) * kEffTau p c2 +
            p.k1 * p.k1Tilde * (kEffTau p c2 - kEffTau p c1) := by ring
        have h1 : 0 ≤ (p.k0Tilde * kEffTau p c1 - 2 * p.k1 * p.k1Tilde) * kEffTau p c2 :=
          mul_nonneg (by linarith) hK2.le
        have h2 : 0 < p.k1 * p.k1Tilde * (kEffTau p c2 - kEffTau p c1) := by
          have : 0 < kEffTau p c2 - kEffTau p c1 := by linarith
          positivity
        linarith
      have hpos : 0 < cTauLim p c1 - cTauLim p c2 := by
        rw [hdiff]
        have : 0 < kEffTau p c2 - kEffTau p c1 := by linarith
        positivity
      linarith
  · -- (5) Exact Table 2 witness audit & Erratum 6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold alphaAbeta witnessKinetic; norm_num
    · unfold cAbetaLim cAbetaHetEq witnessKinetic; norm_num
    · unfold cTauLim kEffTau cAbetaLim witnessKinetic; norm_num
    · unfold cTauLim kEffTau cAbetaLim witnessKinetic; norm_num
    · unfold cTauHetEq kEffTau cAbetaLim witnessKinetic; norm_num
    · unfold cTauLim cTauHetEq kEffTau cAbetaLim witnessKinetic; norm_num
    · intro cBarA; unfold alphaTau witnessKinetic; ring
    · unfold alphaTauTable2Misprint; norm_num
    · unfold alphaTauTable2Misprint alphaTau witnessKinetic; norm_num

/-! ### Theorem Suite 2: Full 4D Coupled Heterodimer Positivity, Mass Bounds & 4x4 Hurwitz Stability -/

/-- **Suite 2 (Eqs. 24, 26, 35, 36)**:
    1. Boundary positivity of the 4D coupled heterodimer vector field on all four faces of `ℝ_{\ge 0}^4`.
    2. Exact linear mass dissipation for total amyloid `M_A = cTildeA + cA` and total tau
       `M_T = cTildeT + cT`, plus exact decoupled linear tau conservation `dM_T/dt = k0Tilde - k1 M_T`
       whenever `k1Tilde = k1` (satisfied by Table 2: `k1Tilde = k1 = 0.55 yr^-1`).
    3. Exact `4x4` lower block-triangular characteristic factorization `det(z I - J_4D) = det(z I - J_A) * det(z I - J_T)`
       for all states and all `z ∈ ℂ`.
    4. Exact complex eigenvalue classification at disease-free `E_00`: every eigenvalue has `Re(z) < 0`
       iff `R0_A < 1 ∧ R0_tau(0) < 1`.
    5. **Unconditional `4x4` Hurwitz Stability of Co-Pathology `E_11`**: Whenever `R0_A > 1` and
       `R0_tau(c_A^het) > 1`, `E_11` is a strictly positive equilibrium of Eqs. (24), (26), (35), (36)
       and EVERY complex eigenvalue `z ∈ ℂ` of the full `4x4` Jacobian `jac4D` at `E_11` satisfies
       `Re(z) < 0` unconditionally (realized concretely at Table 2's `witnessKinetic`). -/
theorem solution_4d_heterodimer_invariance_and_hurwitz_stability (p : KineticParams) :
    -- (1) Boundary positivity on ℝ_{>=0}^4
    ((∀ cA : ℝ, 0 < fHealthyA p 0 cA) ∧
     (∀ cTildeA : ℝ, fToxicA p cTildeA 0 = 0) ∧
     (∀ cA cT : ℝ, 0 < fHealthyT p cA 0 cT) ∧
     (∀ cA cTildeT : ℝ, fToxicT p cA cTildeT 0 = 0)) ∧
    -- (2) Total protein mass dissipation & exact decoupled Table-2 tau mass law
    ((∀ cTildeA cA : ℝ, 0 ≤ cTildeA → 0 ≤ cA →
        fHealthyA p cTildeA cA + fToxicA p cTildeA cA ≤
          p.a0Tilde - min p.a1Tilde p.a1 * totalMassA cTildeA cA) ∧
     (∀ cA cTildeT cT : ℝ, 0 ≤ cTildeT → 0 ≤ cT →
        fHealthyT p cA cTildeT cT + fToxicT p cA cTildeT cT ≤
          p.k0Tilde - min p.k1Tilde p.k1 * totalMassT cTildeT cT) ∧
     (p.k1Tilde = p.k1 → ∀ cA cTildeT cT : ℝ,
        fHealthyT p cA cTildeT cT + fToxicT p cA cTildeT cT =
          p.k0Tilde - p.k1 * totalMassT cTildeT cT)) ∧
    -- (3) Exact 4x4 block-triangular characteristic polynomial factorization
    (∀ cTildeA cA cTildeT cT : ℝ, ∀ z : ℂ,
      Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - jac4D p cTildeA cA cTildeT cT) =
        Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jacA p cTildeA cA) *
        Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jacT p cA cTildeT cT)) ∧
    -- (4) Complete Hurwitz stability classification at disease-free E_00
    ((∀ z : ℂ, Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        jac4D p (p.a0Tilde / p.a1Tilde) 0 (p.k0Tilde / p.k1Tilde) 0) = 0 → z.re < 0) ↔
      (R0A p < 1 ∧ R0Tau p 0 < 1)) ∧
    -- (5) Unconditional 4x4 complex Hurwitz stability of co-pathology E_11 + Table 2 check
    ((1 < R0A p → 1 < R0Tau p (cAbetaHetEq p) →
        let cAstar := cAbetaHetEq p
        let cTildeAstar := p.a1 / p.a12Tilde
        let cTstar := cTauHetEq p cAstar
        let cTildeTstar := p.k1 / kEffTau p cAstar
        0 < cTildeAstar ∧ 0 < cAstar ∧ 0 < cTildeTstar ∧ 0 < cTstar ∧
        fHealthyA p cTildeAstar cAstar = 0 ∧
        fToxicA p cTildeAstar cAstar = 0 ∧
        fHealthyT p cAstar cTildeTstar cTstar = 0 ∧
        fToxicT p cAstar cTildeTstar cTstar = 0 ∧
        ∀ z : ℂ, Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          jac4D p cTildeAstar cAstar cTildeTstar cTstar) = 0 → z.re < 0) ∧
     (1 < R0A witnessKinetic ∧ 1 < R0Tau witnessKinetic (cAbetaHetEq witnessKinetic))) := by
  have ha0 := p.ha0Tilde
  have ha1t := p.ha1Tilde
  have ha12 := p.ha12Tilde
  have ha1 := p.ha1
  have hk0 := p.hk0Tilde
  have hk1t := p.hk1Tilde
  have hk12 := p.hk12Tilde
  have hk1 := p.hk1
  have hk3 := p.hk3Tilde
  have hfac4 : ∀ cTildeA cA cTildeT cT : ℝ, ∀ z : ℂ,
      Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - jac4D p cTildeA cA cTildeT cT) =
        Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jacA p cTildeA cA) *
        Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jacT p cA cTildeT cT) := by
    intro cTildeA cA cTildeT cT z
    have hmat : z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - jac4D p cTildeA cA cTildeT cT =
        !![z - (-(p.a1Tilde + p.a12Tilde * cA) : ℂ), -(-(p.a12Tilde * cTildeA) : ℂ), 0, 0;
           -((p.a12Tilde * cA) : ℂ), z - ((p.a12Tilde * cTildeA - p.a1) : ℂ), 0, 0;
           0, -(-(p.k3Tilde * cT * cTildeT) : ℂ), z - (-(p.k1Tilde + kEffTau p cA * cT) : ℂ),
             -(-(kEffTau p cA * cTildeT) : ℂ);
           0, -((p.k3Tilde * cT * cTildeT) : ℂ), -((kEffTau p cA * cT) : ℂ),
             z - ((kEffTau p cA * cTildeT - p.k1) : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [jac4D]
    rw [hmat, det_lower_block_tri4]
    unfold jacA jacT
    rw [char_det_fin2, char_det_fin2]
    ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, hfac4, ?_, ⟨?_, ?_⟩⟩
  · intro cA; unfold fHealthyA; linarith
  · intro cTildeA; unfold fToxicA; ring
  · intro cA cT; unfold fHealthyT; linarith
  · intro cA cTildeT; unfold fToxicT; ring
  · intro cTildeA cA h1 h2
    unfold fHealthyA fToxicA totalMassA
    have hm1 : min p.a1Tilde p.a1 * cTildeA ≤ p.a1Tilde * cTildeA :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) h1
    have hm2 : min p.a1Tilde p.a1 * cA ≤ p.a1 * cA :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) h2
    linarith
  · intro cA cTildeT cT h1 h2
    unfold fHealthyT fToxicT totalMassT
    have hm1 : min p.k1Tilde p.k1 * cTildeT ≤ p.k1Tilde * cTildeT :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) h1
    have hm2 : min p.k1Tilde p.k1 * cT ≤ p.k1 * cT :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) h2
    linarith
  · intro heq cA cTildeT cT
    unfold fHealthyT fToxicT totalMassT
    rw [heq]; ring
  · -- (4) Stability classification at disease-free E_00
    have hdet00 : ∀ z : ℂ,
        Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          jac4D p (p.a0Tilde / p.a1Tilde) 0 (p.k0Tilde / p.k1Tilde) 0) =
        (z + (p.a1Tilde : ℂ)) * (z - ((alphaAbeta p : ℝ) : ℂ)) *
        (z + (p.k1Tilde : ℂ)) * (z - ((alphaTauDirect p 0 : ℝ) : ℂ)) := by
      intro z
      rw [hfac4]
      unfold jacA jacT
      rw [char_det_fin2, char_det_fin2]
      unfold alphaAbeta alphaTauDirect kEffTau
      push_cast
      ring
    constructor
    · intro hstab
      have hA_neg : alphaAbeta p < 0 := by
        have hz := hstab ((alphaAbeta p : ℝ) : ℂ) (by rw [hdet00]; simp)
        simpa using hz
      have hT_neg : alphaTauDirect p 0 < 0 := by
        have hz := hstab ((alphaTauDirect p 0 : ℝ) : ℂ) (by rw [hdet00]; simp)
        simpa using hz
      constructor
      · unfold R0A
        rw [div_lt_one (by positivity)]
        unfold alphaAbeta at hA_neg
        have h1 : p.a12Tilde * p.a0Tilde / p.a1Tilde < p.a1 := by linarith
        have := (div_lt_iff₀ ha1t).1 h1
        linarith
      · unfold R0Tau
        rw [div_lt_one (by positivity)]
        unfold alphaTauDirect at hT_neg
        have h1 : (p.k0Tilde / p.k1Tilde) * kEffTau p 0 < p.k1 := by linarith
        have h2 : p.k0Tilde * kEffTau p 0 / p.k1Tilde < p.k1 := by
          linarith [show p.k0Tilde * kEffTau p 0 / p.k1Tilde = (p.k0Tilde / p.k1Tilde) * kEffTau p 0 by ring]
        have := (div_lt_iff₀ hk1t).1 h2
        linarith
    · rintro ⟨hR0A, hR0T⟩ z hz
      rw [hdet00] at hz
      have hA_neg : alphaAbeta p < 0 := by
        unfold R0A at hR0A
        have h1 : p.a12Tilde * p.a0Tilde < p.a1Tilde * p.a1 := (div_lt_one (by positivity)).1 hR0A
        unfold alphaAbeta
        have h2 : p.a12Tilde * p.a0Tilde / p.a1Tilde < p.a1 := (div_lt_iff₀ ha1t).2 (by linarith)
        linarith
      have hT_neg : alphaTauDirect p 0 < 0 := by
        unfold R0Tau at hR0T
        have h1 : p.k0Tilde * kEffTau p 0 < p.k1Tilde * p.k1 := (div_lt_one (by positivity)).1 hR0T
        unfold alphaTauDirect
        have h2 : p.k0Tilde * kEffTau p 0 / p.k1Tilde < p.k1 := (div_lt_iff₀ hk1t).2 (by linarith)
        have heq : (p.k0Tilde / p.k1Tilde) * kEffTau p 0 = p.k0Tilde * kEffTau p 0 / p.k1Tilde := by ring
        linarith
      simp only [mul_eq_zero] at hz
      rcases hz with (((h1 | h2) | h3) | h4)
      · have : z = -(p.a1Tilde : ℂ) := by linear_combination h1
        rw [this]; simp; linarith
      · have : z = (alphaAbeta p : ℂ) := by linear_combination h2
        rw [this]; simpa
      · have : z = -(p.k1Tilde : ℂ) := by linear_combination h3
        rw [this]; simp; linarith
      · have : z = (alphaTauDirect p 0 : ℂ) := by linear_combination h4
        rw [this]; simpa
  · -- (5a) Unconditional 4x4 Hurwitz stability of co-pathology E_11
    intro hR0A hR0T
    dsimp only
    have hA_ineq : p.a1Tilde * p.a1 < p.a12Tilde * p.a0Tilde := by
      unfold R0A at hR0A; exact (one_lt_div (by positivity)).1 hR0A
    have hcA_pos : 0 < cAbetaHetEq p := by
      unfold cAbetaHetEq
      have h1 : p.a1Tilde / p.a12Tilde < p.a0Tilde / p.a1 := (div_lt_div_iff₀ ha12 ha1).2 (by linarith)
      linarith
    have hK_pos : 0 < kEffTau p (cAbetaHetEq p) := by unfold kEffTau; positivity
    have hT_ineq : p.k1Tilde * p.k1 < p.k0Tilde * kEffTau p (cAbetaHetEq p) := by
      unfold R0Tau at hR0T; exact (one_lt_div (by positivity)).1 hR0T
    have hcT_pos : 0 < cTauHetEq p (cAbetaHetEq p) := by
      unfold cTauHetEq
      have h1 : p.k1Tilde / kEffTau p (cAbetaHetEq p) < p.k0Tilde / p.k1 :=
        (div_lt_div_iff₀ hK_pos hk1).2 (by linarith)
      linarith
    refine ⟨by positivity, hcA_pos, by positivity, hcT_pos, ?_, ?_, ?_, ?_, ?_⟩
    · unfold fHealthyA cAbetaHetEq; field_simp [ha1.ne', ha12.ne']; ring
    · unfold fToxicA cAbetaHetEq; field_simp [ha12.ne']; ring
    · unfold fHealthyT cTauHetEq kEffTau
      have hK_ne : p.k12Tilde + p.k3Tilde * cAbetaHetEq p ≠ 0 := hK_pos.ne'
      field_simp [hk1.ne', hK_ne]; ring
    · unfold fToxicT cTauHetEq kEffTau
      have hK_ne : p.k12Tilde + p.k3Tilde * cAbetaHetEq p ≠ 0 := hK_pos.ne'
      field_simp [hK_ne]; ring
    · intro z hz
      rw [hfac4] at hz
      rcases mul_eq_zero.mp hz with hA0 | hT0
      · -- Abeta 2x2 block Hurwitz stability
        unfold jacA at hA0
        rw [char_det_fin2] at hA0
        have hbA : 0 < p.a1Tilde + p.a12Tilde * cAbetaHetEq p := by positivity
        have hcA_det : 0 < p.a1 * p.a12Tilde * cAbetaHetEq p := by positivity
        have hpoly : z ^ 2 + ((p.a1Tilde + p.a12Tilde * cAbetaHetEq p : ℝ) : ℂ) * z +
            ((p.a1 * p.a12Tilde * cAbetaHetEq p : ℝ) : ℂ) = 0 := by
          have ha12c : (p.a12Tilde : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha12.ne'
          push_cast at hA0 ⊢
          linear_combination hA0 + (z - (-(p.a1Tilde + p.a12Tilde * cAbetaHetEq p) : ℂ) -
            (p.a12Tilde * cAbetaHetEq p : ℂ)) * (by
              field_simp [ha12c]; ring :
              (p.a12Tilde : ℂ) * ((p.a1 : ℂ) / (p.a12Tilde : ℂ)) - (p.a1 : ℂ) = 0)
        exact complex_quadratic_hurwitz hbA hcA_det hpoly
      · -- Tau 2x2 block Hurwitz stability
        unfold jacT at hT0
        rw [char_det_fin2] at hT0
        have hbT : 0 < p.k1Tilde + kEffTau p (cAbetaHetEq p) * cTauHetEq p (cAbetaHetEq p) := by
          positivity
        have hcT_det : 0 < p.k1 * kEffTau p (cAbetaHetEq p) * cTauHetEq p (cAbetaHetEq p) := by
          positivity
        have hpoly : z ^ 2 +
            ((p.k1Tilde + kEffTau p (cAbetaHetEq p) * cTauHetEq p (cAbetaHetEq p) : ℝ) : ℂ) * z +
            ((p.k1 * kEffTau p (cAbetaHetEq p) * cTauHetEq p (cAbetaHetEq p) : ℝ) : ℂ) = 0 := by
          have hKc : (kEffTau p (cAbetaHetEq p) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr hK_pos.ne'
          push_cast at hT0 ⊢
          linear_combination hT0 + (z - (-(p.k1Tilde + kEffTau p (cAbetaHetEq p) *
              cTauHetEq p (cAbetaHetEq p)) : ℂ) -
            (kEffTau p (cAbetaHetEq p) * cTauHetEq p (cAbetaHetEq p) : ℂ)) * (by
              field_simp [hKc]; ring :
              (kEffTau p (cAbetaHetEq p) : ℂ) *
                ((p.k1 : ℂ) / (kEffTau p (cAbetaHetEq p) : ℂ)) - (p.k1 : ℂ) = 0)
        exact complex_quadratic_hurwitz hbT hcT_det hpoly
  · -- (5b) Table 2 witness lies in co-pathology E_11 regime
    constructor
    · unfold R0A witnessKinetic; norm_num
    · unfold R0Tau kEffTau cAbetaHetEq witnessKinetic; norm_num

/-! ### Theorem Suite 3: Anisotropic Axonal Diffusion, Fig. 14 Volume Constraint & Piola/Normalization Errata -/

/-- **Suite 3 (Eqs. 6–8, 22–23, 32–34, 40, 46–47, 50)**:
    1. Exact `3x3` spectral structure of `d_tau = d^ext I + d^axn (n ⊗ n)` for any unit `n ∈ S^2`:
       symmetry, exact eigenvalues `d^ext + d^axn` along `n` and `d^ext` on `n^⊥`, uniform
       ellipticity `d^ext ||v||^2 ≤ v^T d_tau v ≤ (d^ext + d^axn) ||v||^2`, exact trace equality
       `tr(d_tau) = tr(d_iso) = 3 d^ext + d^axn` (Eq. 50), and exact `3x3` determinant
       `det(d_tau) = (d^ext)^2 (d^ext + d^axn)`.
    2. **Analytical Proof of Fig. 14 Anisotropic Spreading Constraint**: Exact AM-GM determinant gap
       `det(d_iso) - det(d_tau) = d^axn^2 (9 d^ext + d^axn) / 27 > 0` for all `d^axn > 0`; at
       Table 2 (`d^ext = 8, d^axn = 80`), `det(d_tau) / det(d_iso) = 297 / 2197`, proving the 3D
       anisotropic Fisher-KPP front volume is `< 37%` of the trace-matched isotropic volume
       (`sqrt(297/2197) < 37/100`).
    3. **Published Erratum 1 (Eq. 8 Piola Divergence Placement)**: `eq8PiolaResidual = grad J · q`,
       strictly nonzero on spatially heterogeneous atrophy (`grad J ≠ 0`, concrete witness).
    4. **Published Erratum 2 (Contradictory Push-Forward Factors `J^-1`, `J`, `1`)**:
       `pushForwardTauInline = J^2 • pushForwardPiola` and `pushForwardEq33 = J • pushForwardPiola`;
       at 30% AD atrophy (`J = 7/10`), all three differ pairwise, with inline/Piola ratio `49/100 < 1/2`.
    5. **Published Erratum 5 (Eq. 40 -> Eq. 47 Non-Constant Normalization Omission)**:
       Under `c_tau = L * cBar_tau` with `L = c_tau^lim(c_Abeta)`, the omitted residual equals
       `-(Ldot/L) cBar + (2/L)(d gradL · gradCBar) + (div(d gradL)/L) cBar`, which vanishes when
       `L` is constant (`Ldot = 0, gradL = 0, divDL = 0`) but is strictly nonzero even in the
       spatially homogeneous ODE whenever `cBar > 0` and `Ldot ≠ 0`. -/
theorem solution_anisotropic_diffusion_amgm_and_piola_errata
    (dp : DiffusionParams) (n : Fin 3 → ℝ) (hn : normSq3 n = 1) :
    -- (1) Exact 3x3 spectral structure, ellipticity, trace equality & determinant
    ((diffTensorAniso dp n).transpose = diffTensorAniso dp n ∧
     (diffTensorAniso dp n).mulVec n = (dp.dExt + dp.dAxn) • n ∧
     (∀ w : Fin 3 → ℝ, dot3 n w = 0 → (diffTensorAniso dp n).mulVec w = dp.dExt • w) ∧
     (∀ v : Fin 3 → ℝ,
        quadForm3 (diffTensorAniso dp n) v = dp.dExt * normSq3 v + dp.dAxn * (dot3 n v) ^ 2 ∧
        dp.dExt * normSq3 v ≤ quadForm3 (diffTensorAniso dp n) v ∧
        quadForm3 (diffTensorAniso dp n) v ≤ (dp.dExt + dp.dAxn) * normSq3 v) ∧
     Matrix.trace (diffTensorAniso dp n) = Matrix.trace (diffTensorIso dp) ∧
     Matrix.det (diffTensorAniso dp n) = dp.dExt ^ 2 * (dp.dExt + dp.dAxn)) ∧
    -- (2) Exact AM-GM determinant gap & Table 2 Fig. 14 volume-ratio theorem
    (Matrix.det (diffTensorIso dp) - Matrix.det (diffTensorAniso dp n) =
        dp.dAxn ^ 2 * (9 * dp.dExt + dp.dAxn) / 27 ∧
     (0 < dp.dAxn → Matrix.det (diffTensorAniso dp n) < Matrix.det (diffTensorIso dp)) ∧
     Matrix.det (diffTensorAniso witnessDiffusion n) / Matrix.det (diffTensorIso witnessDiffusion) =
        297 / 2197 ∧
     Real.sqrt (Matrix.det (diffTensorAniso witnessDiffusion n) /
        Matrix.det (diffTensorIso witnessDiffusion)) < 37 / 100) ∧
    -- (3) Published Erratum 1: Eq. (8) div_x(J q) vs. J div_x(q)
    ((∀ divq J : ℝ, ∀ gradJ q : Fin 3 → ℝ, eq8PiolaResidual divq J gradJ q = dot3 gradJ q) ∧
     eq8PiolaResidual 0 (7 / 10) ![-(1 / 10), 0, 0] ![1, 0, 0] = -(1 / 10)) ∧
    -- (4) Published Erratum 2: three contradictory push-forward factors of J
    ((∀ J : ℝ, J ≠ 0 → ∀ F D : Matrix (Fin 3) (Fin 3) ℝ,
        pushForwardTauInline J F D = (J ^ 2) • pushForwardPiola J F D ∧
        pushForwardEq33 F D = J • pushForwardPiola J F D) ∧
     (let J : ℝ := 7 / 10
      let F : Matrix (Fin 3) (Fin 3) ℝ := FaGrey J
      let D : Matrix (Fin 3) (Fin 3) ℝ := (1 : Matrix (Fin 3) (Fin 3) ℝ)
      pushForwardTauInline J F D ≠ pushForwardPiola J F D ∧
      pushForwardEq33 F D ≠ pushForwardPiola J F D ∧
      pushForwardTauInline J F D ≠ pushForwardEq33 F D)) ∧
    -- (5) Published Erratum 5: Eq. (40) -> Eq. (47) omitted quotient-rule terms
    ((∀ L cBar : ℝ, ∀ gradCBar : Fin 3 → ℝ,
        eq47NormalizationResidual L 0 0 cBar (fun _ => 0) gradCBar = 0) ∧
     (∀ L Ldot cBar : ℝ, 0 < L → Ldot ≠ 0 → 0 < cBar →
        eq47NormalizationResidual L Ldot 0 cBar (fun _ => 0) (fun _ => 0) ≠ 0)) := by
  have hdExt := dp.hdExt
  have hdAxn := dp.hdAxn
  have hn_expand : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    unfold normSq3 dot3 at hn; exact hn
  have hdet_aniso : Matrix.det (diffTensorAniso dp n) = dp.dExt ^ 2 * (dp.dExt + dp.dAxn) := by
    unfold diffTensorAniso
    rw [det_rank1_perturb3, hn, mul_one]
  have hdet_iso : Matrix.det (diffTensorIso dp) = (dp.dExt + dp.dAxn / 3) ^ 3 := by
    unfold diffTensorIso
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hdet_aniso⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- Symmetry
    ext i j
    unfold diffTensorAniso outer3
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, eq_comm, mul_comm]
  · -- Eigenvector n
    unfold diffTensorAniso
    rw [rank1_mulVec]
    have hdot : dot3 n n = 1 := hn
    rw [hdot, mul_one, add_smul]
  · -- Orthogonal eigenvectors w ⊥ n
    intro w hw
    unfold diffTensorAniso
    rw [rank1_mulVec, hw, mul_zero, zero_smul, add_zero]
  · -- Quadratic form & uniform ellipticity (Cauchy-Schwarz)
    intro v
    have hq : quadForm3 (diffTensorAniso dp n) v =
        dp.dExt * normSq3 v + dp.dAxn * (dot3 n v) ^ 2 := by
      unfold diffTensorAniso
      exact rank1_quadForm dp.dExt dp.dAxn n v
    have hcs : (dot3 n v) ^ 2 ≤ normSq3 v := by
      have hlag : normSq3 n * normSq3 v - (dot3 n v) ^ 2 =
          (n 0 * v 1 - n 1 * v 0) ^ 2 + (n 0 * v 2 - n 2 * v 0) ^ 2 +
          (n 1 * v 2 - n 2 * v 1) ^ 2 := by
        unfold normSq3 dot3; ring
      rw [hn, one_mul] at hlag
      nlinarith [sq_nonneg (n 0 * v 1 - n 1 * v 0), sq_nonneg (n 0 * v 2 - n 2 * v 0),
        sq_nonneg (n 1 * v 2 - n 2 * v 1)]
    refine ⟨hq, ?_, ?_⟩
    · rw [hq]; nlinarith [sq_nonneg (dot3 n v)]
    · rw [hq]; nlinarith
  · -- Exact trace conservation Eq. (50)
    unfold diffTensorAniso diffTensorIso outer3
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte, mul_one]
    linear_combination dp.dAxn * hn_expand
  · -- AM-GM determinant gap
    rw [hdet_iso, hdet_aniso]
    ring
  · intro hdAxn_pos
    have hgap : Matrix.det (diffTensorIso dp) - Matrix.det (diffTensorAniso dp n) =
        dp.dAxn ^ 2 * (9 * dp.dExt + dp.dAxn) / 27 := by
      rw [hdet_iso, hdet_aniso]; ring
    have hpos : 0 < dp.dAxn ^ 2 * (9 * dp.dExt + dp.dAxn) / 27 := by positivity
    linarith
  · -- Table 2 exact determinant ratio 297 / 2197
    have h1 : Matrix.det (diffTensorAniso witnessDiffusion n) =
        witnessDiffusion.dExt ^ 2 * (witnessDiffusion.dExt + witnessDiffusion.dAxn) := by
      unfold diffTensorAniso; rw [det_rank1_perturb3, hn, mul_one]
    have h2 : Matrix.det (diffTensorIso witnessDiffusion) =
        (witnessDiffusion.dExt + witnessDiffusion.dAxn / 3) ^ 3 := by
      unfold diffTensorIso; rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    rw [h1, h2]
    unfold witnessDiffusion
    norm_num
  · -- sqrt(297 / 2197) < 37 / 100
    have hrat : Matrix.det (diffTensorAniso witnessDiffusion n) /
        Matrix.det (diffTensorIso witnessDiffusion) = 297 / 2197 := by
      have h1 : Matrix.det (diffTensorAniso witnessDiffusion n) =
          witnessDiffusion.dExt ^ 2 * (witnessDiffusion.dExt + witnessDiffusion.dAxn) := by
        unfold diffTensorAniso; rw [det_rank1_perturb3, hn, mul_one]
      have h2 : Matrix.det (diffTensorIso witnessDiffusion) =
          (witnessDiffusion.dExt + witnessDiffusion.dAxn / 3) ^ 3 := by
        unfold diffTensorIso; rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
      rw [h1, h2]; unfold witnessDiffusion; norm_num
    rw [hrat, Real.sqrt_lt' (by norm_num)]
    norm_num
  · -- Erratum 1: Eq. (8) Piola divergence residual
    intro divq J gradJ q; unfold eq8PiolaResidual; ring
  · unfold eq8PiolaResidual dot3; simp
  · -- Erratum 2: push-forward scalings
    intro J hJ F D
    unfold pushForwardTauInline pushForwardPiola pushForwardEq33
    constructor
    · rw [smul_smul]; congr 1; field_simp [hJ]
    · rw [smul_smul, mul_inv_cancel₀ hJ, one_smul]
  · -- Concrete 30% atrophy witness (J = 7/10) where all 3 push-forwards differ
    dsimp only
    have hc : 0 < cbrtPos (7 / 10) := cbrtPos_pos (by norm_num)
    have hsq_pos : 0 < (cbrtPos (7 / 10)) ^ 2 := sq_pos_of_pos hc
    have h00_piola : pushForwardPiola (7 / 10) (FaGrey (7 / 10)) 1 0 0 =
        (7 / 10 : ℝ)⁻¹ * (cbrtPos (7 / 10)) ^ 2 := by
      unfold pushForwardPiola FaGrey
      simp [Matrix.transpose_smul, smul_smul, sq]
    have h00_inline : pushForwardTauInline (7 / 10) (FaGrey (7 / 10)) 1 0 0 =
        (7 / 10 : ℝ) * (cbrtPos (7 / 10)) ^ 2 := by
      unfold pushForwardTauInline FaGrey
      simp [Matrix.transpose_smul, smul_smul, sq]
    have h00_eq33 : pushForwardEq33 (FaGrey (7 / 10)) 1 0 0 = (cbrtPos (7 / 10)) ^ 2 := by
      unfold pushForwardEq33 FaGrey
      simp [Matrix.transpose_smul, sq]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h00 := congr_fun (congr_fun h 0) 0
      rw [h00_inline, h00_piola] at h00
      nlinarith
    · intro h
      have h00 := congr_fun (congr_fun h 0) 0
      rw [h00_eq33, h00_piola] at h00
      nlinarith
    · intro h
      have h00 := congr_fun (congr_fun h 0) 0
      rw [h00_inline, h00_eq33] at h00
      nlinarith
  · -- Erratum 5: Eq. (40) -> Eq. (47) quotient-rule residual
    intro L cBar gradCBar
    unfold eq47NormalizationResidual dot3
    simp
  · intro L Ldot cBar hL hLdot hcBar
    unfold eq47NormalizationResidual dot3
    simp only [mul_zero, add_zero, zero_div, zero_mul]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hLdot hL.ne')) hcBar.ne'

/-! ### Theorem Suite 4: Multiplicative Atrophy Kinematics, Neo-Hookean Hyperelasticity & Table 1 / Eq. (49) -/

/-- **Suite 4 (Eqs. 1, 12, 15, 16, 41, 42, 49, Table 1)**:
    1. Exact `3x3` multiplicative atrophy kinematics: `det(F^a_GM) = th` (Eq. 41) AND
       `det(F^a_WM) = th` (Eq. 42) for EVERY `th > 0` and unit axonal direction `a ∈ S^2`;
       axons preserve length `F^a_WM a = a` while `F^a_WM * (F^a_WM)^-1 = I`.
    2. Strict positivity & unique stress-free state of Eq. (12) compressible neo-Hookean energy:
       `psi^e(th, s1, s2, s3) ≥ 0`, with `psi^e = 0 ↔ s1 = 1 ∧ s2 = 1 ∧ s3 = 1`.
    3. **Exact Eq. (16) Cauchy Stress Atrophy-Cancellation Identity**: Because `J = J^e * th`,
       `cauchyPrincipalEq16 ep th Je sk = cauchyPrincipalUndegraded ep Je sk` identically for
       all `th ≠ 0`, proving Eq. (16) preserves undegraded spatial Cauchy moduli `(G, lam)`.
    4. **Clamped Skull-Constrained Tension & White-vs-Grey Energy Excess**: For any `th ∈ (0, 1)`,
       clamped grey-matter hydrostatic Cauchy stress is strictly tensile (`> 0`), clamped
       white-matter transverse tension strictly exceeds axial tension by the exact linear gap
       `G * (1 - th) > 0`, and clamped white-matter strain energy strictly exceeds grey-matter
       strain energy by `(G / 2) * (th^(1/3) - 1)^2 * (th^(1/3) + 2) > 0`.
    5. **Published Erratum 7 (Eq. 49 Body-Force Pullback & Table 1 CSF Anomaly)**:
       Eq. (49)'s `B` disagrees with Eq. (5)'s `b = B / J` whenever `B ≠ 0, J ≠ 1`; Table 1
       gives `nu_GM ∈ (0.484, 0.486)`, `nu_WM ∈ (0.484, 0.486)`, `nu_Vent = 83/216`, whereas
       CSF (`lam = 7.22, G = 14.43 kPa`) has `nu_CSF = 361/2165 < 167/1000` and shear modulus
       `G_CSF > 14 * G_GM`, `> 7 * G_WM`, and `> 28 * G_Vent`. -/
theorem solution_multiplicative_atrophy_hyperelasticity_and_table1
    (ep : ElasticParams) (a : Fin 3 → ℝ) (ha : normSq3 a = 1) :
    -- (1) Exact 3x3 atrophy kinematics for grey & white matter (Eqs. 41-42)
    (∀ th : ℝ, 0 < th →
      Matrix.det (FaGrey th) = th ∧
      Matrix.det (FaWhite th a) = th ∧
      (FaWhite th a).mulVec a = a ∧
      FaWhite th a * FaWhiteInv th a = 1) ∧
    -- (2) Compressible neo-Hookean energy positivity & unique stress-free equilibrium (Eq. 12)
    (∀ th s1 s2 s3 : ℝ, 0 < th → 0 < s1 → 0 < s2 → 0 < s3 →
      0 ≤ psiElastic ep th s1 s2 s3 ∧
      (psiElastic ep th s1 s2 s3 = 0 ↔ s1 = 1 ∧ s2 = 1 ∧ s3 = 1)) ∧
    -- (3) Exact Eq. (16) Cauchy stress atrophy-cancellation identity
    (∀ th Je sk : ℝ, th ≠ 0 → Je ≠ 0 →
      cauchyPrincipalEq16 ep th Je sk = cauchyPrincipalUndegraded ep Je sk) ∧
    -- (4) Clamped skull-constrained tensile stress & white-vs-grey energy excess
    (∀ th : ℝ, 0 < th → th < 1 →
      0 < clampedStressGrey ep th ∧
      0 ≤ clampedStressWhiteAxial ep th ∧
      clampedStressWhiteTrans ep th - clampedStressWhiteAxial ep th = ep.G * (1 - th) ∧
      clampedStressWhiteAxial ep th < clampedStressWhiteTrans ep th ∧
      psiElastic ep th 1 (Real.sqrt th)⁻¹ (Real.sqrt th)⁻¹ -
        psiElastic ep th (cbrtPos th)⁻¹ (cbrtPos th)⁻¹ (cbrtPos th)⁻¹ =
        (ep.G / 2) * (cbrtPos th - 1) ^ 2 * (cbrtPos th + 2) ∧
      psiElastic ep th (cbrtPos th)⁻¹ (cbrtPos th)⁻¹ (cbrtPos th)⁻¹ <
        psiElastic ep th 1 (Real.sqrt th)⁻¹ (Real.sqrt th)⁻¹) ∧
    -- (5) Published Erratum 7: Eq. (49) body-force pullback & Table 1 CSF mechanical anomaly
    ((∀ B J : ℝ, B ≠ 0 → 0 < J → J ≠ 1 → B - B / J ≠ 0) ∧
     poissonRatio witnessElasticGM.lam witnessElasticGM.G = 3233 / 6666 ∧
     poissonRatio witnessElasticWM.lam witnessElasticWM.G = 6467 / 13334 ∧
     poissonRatio (166 / 100) (50 / 100) = 83 / 216 ∧
     poissonRatio (722 / 100) (1443 / 100) = 361 / 2165 ∧
     poissonRatio (722 / 100) (1443 / 100) < 167 / 1000 ∧
     (14 : ℝ) * witnessElasticGM.G < 1443 / 100 ∧
     (7 : ℝ) * witnessElasticWM.G < 1443 / 100 ∧
     (28 : ℝ) * (50 / 100) < (1443 / 100 : ℝ)) := by
  have hG := ep.hG
  have hlam := ep.hlam
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Exact 3x3 atrophy kinematics
    intro th hth
    have hsq : Real.sqrt th ^ 2 = th := Real.sq_sqrt hth.le
    have hsqrt_pos : 0 < Real.sqrt th := Real.sqrt_pos.mpr hth
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold FaGrey
      rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
      exact cbrtPos_cube hth
    · unfold FaWhite
      rw [det_rank1_perturb3, ha, mul_one, hsq]
      ring
    · unfold FaWhite
      rw [rank1_mulVec]
      have hdot : dot3 a a = 1 := ha
      rw [hdot, mul_one, ← add_smul]
      simp
    · unfold FaWhite FaWhiteInv
      rw [rank1_mul_rank1, ha, mul_one]
      have hinv : Real.sqrt th * (Real.sqrt th)⁻¹ = 1 := mul_inv_cancel₀ hsqrt_pos.ne'
      have hcoeff2 : Real.sqrt th * (1 - (Real.sqrt th)⁻¹) + (1 - Real.sqrt th) * (Real.sqrt th)⁻¹ +
          (1 - Real.sqrt th) * (1 - (Real.sqrt th)⁻¹) = 1 - Real.sqrt th * (Real.sqrt th)⁻¹ := by
        ring
      rw [hinv, hcoeff2, hinv, sub_self, one_smul, zero_smul, add_zero]
  · -- (2) Neo-Hookean energy positivity & unique stress-free state
    intro th s1 s2 s3 hth hs1 hs2 hs3
    have hlog_prod : Real.log (s1 * s2 * s3) = Real.log s1 + Real.log s2 + Real.log s3 := by
      rw [Real.log_mul (mul_pos hs1 hs2).ne' hs3.ne', Real.log_mul hs1.ne' hs2.ne']
    have hdecomp : psiElastic0 ep s1 s2 s3 =
        (ep.G / 2) * ((s1 ^ 2 - 1 - 2 * Real.log s1) + (s2 ^ 2 - 1 - 2 * Real.log s2) +
          (s3 ^ 2 - 1 - 2 * Real.log s3)) +
        (ep.lam / 2) * (Real.log (s1 * s2 * s3)) ^ 2 := by
      unfold psiElastic0; rw [hlog_prod]; ring
    have he1 := stretch_energy_nonneg hs1
    have he2 := stretch_energy_nonneg hs2
    have he3 := stretch_energy_nonneg hs3
    have h0_nn : 0 ≤ psiElastic0 ep s1 s2 s3 := by
      rw [hdecomp]
      have hsq : 0 ≤ (Real.log (s1 * s2 * s3)) ^ 2 := sq_nonneg _
      nlinarith
    refine ⟨mul_nonneg hth.le h0_nn, ?_⟩
    constructor
    · intro hzero
      unfold psiElastic at hzero
      have hpsi0 : psiElastic0 ep s1 s2 s3 = 0 := (mul_eq_zero.mp hzero).resolve_left hth.ne'
      rw [hdecomp] at hpsi0
      have hsq : 0 ≤ (ep.lam / 2) * (Real.log (s1 * s2 * s3)) ^ 2 := by positivity
      have hsum0 : (s1 ^ 2 - 1 - 2 * Real.log s1) + (s2 ^ 2 - 1 - 2 * Real.log s2) +
          (s3 ^ 2 - 1 - 2 * Real.log s3) = 0 := by nlinarith
      refine ⟨?_, ?_, ?_⟩
      · by_contra hne; linarith [stretch_energy_pos_of_ne_one hs1 hne]
      · by_contra hne; linarith [stretch_energy_pos_of_ne_one hs2 hne]
      · by_contra hne; linarith [stretch_energy_pos_of_ne_one hs3 hne]
    · rintro ⟨rfl, rfl, rfl⟩
      unfold psiElastic psiElastic0
      norm_num
  · -- (3) Exact Eq. (16) atrophy-cancellation identity
    intro th Je sk hth hJe
    unfold cauchyPrincipalEq16 cauchyPrincipalUndegraded
    field_simp [hth, hJe]
  · -- (4) Clamped skull-constrained tensile stress & white-vs-grey energy excess
    intro th hth hth1
    have hu_pos : 0 < cbrtPos th := cbrtPos_pos hth
    have hu_cube : (cbrtPos th) ^ 3 = th := cbrtPos_cube hth
    have hu_lt1 : cbrtPos th < 1 := by
      by_contra hge; push Not at hge
      have : 1 ≤ (cbrtPos th) ^ 3 := one_le_pow₀ hge
      linarith
    have hlog_pos : 0 < Real.log th⁻¹ := by
      rw [Real.log_inv]
      linarith [Real.log_neg hth hth1]
    have hsq : Real.sqrt th ^ 2 = th := Real.sq_sqrt hth.le
    have hgm_pos : 0 < clampedStressGrey ep th := by
      unfold clampedStressGrey cauchyPrincipalUndegraded
      have hinv_gt1 : 1 < (cbrtPos th)⁻¹ := one_lt_inv₀ hu_pos |>.mpr hu_lt1
      have hsq_gt1 : 1 < ((cbrtPos th)⁻¹) ^ 2 := by nlinarith
      have hnum : 0 < ep.G * (((cbrtPos th)⁻¹) ^ 2 - 1) + ep.lam * Real.log th⁻¹ := by nlinarith
      exact div_pos hnum (inv_pos.mpr hth)
    have hwm_ax_nn : 0 ≤ clampedStressWhiteAxial ep th := by
      unfold clampedStressWhiteAxial cauchyPrincipalUndegraded
      have hnum : 0 ≤ ep.G * ((1 : ℝ) ^ 2 - 1) + ep.lam * Real.log th⁻¹ := by nlinarith
      exact div_nonneg hnum (inv_pos.mpr hth).le
    have hwm_gap : clampedStressWhiteTrans ep th - clampedStressWhiteAxial ep th = ep.G * (1 - th) := by
      unfold clampedStressWhiteTrans clampedStressWhiteAxial cauchyPrincipalUndegraded
      have hinvsq : ((Real.sqrt th)⁻¹) ^ 2 = th⁻¹ := by
        rw [inv_pow, hsq]
      rw [hinvsq]
      field_simp [hth.ne']
      ring
    have hprod_gm : (cbrtPos th)⁻¹ * (cbrtPos th)⁻¹ * (cbrtPos th)⁻¹ = th⁻¹ := by
      have : (cbrtPos th)⁻¹ * (cbrtPos th)⁻¹ * (cbrtPos th)⁻¹ = ((cbrtPos th) ^ 3)⁻¹ := by ring
      rw [this, hu_cube]
    have hprod_wm : (1 : ℝ) * (Real.sqrt th)⁻¹ * (Real.sqrt th)⁻¹ = th⁻¹ := by
      have : (1 : ℝ) * (Real.sqrt th)⁻¹ * (Real.sqrt th)⁻¹ = (Real.sqrt th ^ 2)⁻¹ := by ring
      rw [this, hsq]
    have henergy_diff :
        psiElastic ep th 1 (Real.sqrt th)⁻¹ (Real.sqrt th)⁻¹ -
          psiElastic ep th (cbrtPos th)⁻¹ (cbrtPos th)⁻¹ (cbrtPos th)⁻¹ =
        (ep.G / 2) * (cbrtPos th - 1) ^ 2 * (cbrtPos th + 2) := by
      unfold psiElastic psiElastic0
      rw [hprod_gm, hprod_wm]
      have hinvsq_wm : ((Real.sqrt th)⁻¹) ^ 2 = th⁻¹ := by rw [inv_pow, hsq]
      rw [hinvsq_wm]
      set u := cbrtPos th
      have hth_eq : th = u ^ 3 := hu_cube.symm
      rw [hth_eq]
      field_simp [hu_pos.ne']
      ring
    have henergy_pos : 0 < (ep.G / 2) * (cbrtPos th - 1) ^ 2 * (cbrtPos th + 2) := by
      have hne : cbrtPos th - 1 ≠ 0 := by linarith
      have hsq_pos : 0 < (cbrtPos th - 1) ^ 2 := sq_pos_of_ne_zero hne
      have hadd_pos : 0 < cbrtPos th + 2 := by linarith
      positivity
    refine ⟨hgm_pos, hwm_ax_nn, hwm_gap, by linarith [mul_pos hG (by linarith : 0 < 1 - th)],
      henergy_diff, by linarith⟩
  · -- (5) Erratum 7: Eq. (49) pullback & Table 1 CSF anomaly
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro B J hB hJ hJ1
      have hfac : B - B / J = B * (J - 1) / J := by field_simp [hJ.ne']
      rw [hfac]
      exact div_ne_zero (mul_ne_zero hB (sub_ne_zero.mpr hJ1)) hJ.ne'
    · unfold poissonRatio witnessElasticGM; norm_num
    · unfold poissonRatio witnessElasticWM; norm_num
    · unfold poissonRatio; norm_num
    · unfold poissonRatio; norm_num
    · unfold poissonRatio; norm_num
    · unfold witnessElasticGM; norm_num
    · unfold witnessElasticWM; norm_num
    · norm_num

/-! ### Theorem Suite 5: Atrophy Dissipation Potential Errata (3 & 4) & Coleman–Noll Thermodynamics -/

/-- **Suite 5 (Eqs. 9–14, 17–21, 43–44)**:
    1. **Published Erratum 3 (Eq. 43 Parenthesis & Brain-Swelling Refutation + Repair)**:
       The Euler-Lagrange stationarity of published `phiAtrophyPub` yields
       `thDot = 1 + gamma G0 - (kTh/etaTh)(th - 1)`, differing from Eq. (44) by `1 - G0 > 1`
       for `G0 < 0` and predicting catastrophic `+1/yr` swelling in healthy grey matter
       (`gamma = 0, kTh = 0, G0 = -6e-3`), whereas parenthesis-repaired `phiAtrophyRep`
       reproduces Eq. (44) identically.
    2. **Published Erratum 4 (Refutation of Post-Eq. 44 Non-Negative Dissipation Claim + Repair)**:
       Even for convex non-negative `phiAtrophyRep`, `phiAtrophyRep(0) = (etaTh/2) g^2 > 0`
       for `g = (1 + gamma) G0 < 0`, so `dPhi_a^rep/dthDot * thDot = etaTh (thDot - g) thDot < 0`
       for EVERY `thDot ∈ (g, 0)` (minimum `-(etaTh/4) g^2 < 0` at `thDot = g/2`). Moreover,
       along EVERY atrophying state of Eq. (44) with `kTh > 0, etaTh > 0` and
       `1 + (etaTh/kTh) g < th < 1`, `dPhi_a^rep/dthDot * thDot = kTh (1 - th) thDot < 0`
       strictly (and `= 0` identically when `kTh = 0`). The open-system passive potential
       `phiAtrophyPassive(thDot) = (etaTh/2) thDot^2` with active power supply `P_bio = etaTh g thDot`
       satisfies `P_bio - dpsi^a/dt = etaTh thDot^2 ≥ 0` unconditionally.
    3. **Exact Chemical Thermodynamics (Eqs. 10, 13, 17–21)**: `HasDerivAt` recovers Eq. (17)
       chemical potential and strict convexity `d^2 psi^c / dc^2 = RgT / c > 0`, Onsager mobility
       yields Fickian chemical dissipation `D_chem ≥ (RgT/c) d^ext ||grad c||^2 ≥ 0` (Eq. 21),
       and logistic reaction dissipation `-R mu ≥ 0` on `0 < c < cLim` holds iff
       `c ≤ cLim * exp(-mu0 / RgT)`. -/
theorem solution_atrophy_dissipation_errata_and_thermodynamics :
    -- (1) Erratum 3: Published Eq. (43) force balance vs. Eq. (44) & healthy brain swelling
    ((∀ etaTh gamma G0 kTh th thDot : ℝ, 0 < etaTh →
        HasDerivAt (phiAtrophyPub etaTh gamma G0) (etaTh * (thDot - (1 + gamma * G0))) thDot ∧
        HasDerivAt (psiAtrophy kTh) (kTh * (th - 1)) th ∧
        (etaTh * (thDot - (1 + gamma * G0)) + kTh * (th - 1) = 0 ↔
          thDot = 1 + gamma * G0 - (kTh / etaTh) * (th - 1)) ∧
        (1 + gamma * G0 - (kTh / etaTh) * (th - 1)) - atrophyODEReg gamma G0 kTh etaTh th = 1 - G0) ∧
     (∀ etaTh : ℝ, 0 < etaTh →
        etaTh * ((1 : ℝ) - (1 + 0 * (-(6 / 1000)))) + 0 * (1 - 1) = 0 ∧
        atrophyODEReg 0 (-(6 / 1000)) 0 etaTh 1 = -(6 / 1000)) ∧
     (∀ etaTh gamma G0 kTh th thDot : ℝ, 0 < etaTh →
        HasDerivAt (phiAtrophyRep etaTh gamma G0) (etaTh * (thDot - (1 + gamma) * G0)) thDot ∧
        (etaTh * (thDot - (1 + gamma) * G0) + kTh * (th - 1) = 0 ↔
          thDot = atrophyODEReg gamma G0 kTh etaTh th))) ∧
    -- (2) Erratum 4: Refutation of convex Phi_a >= 0 => dPhi_a/dthDot * thDot >= 0 + open-system repair
    ((∀ etaTh gamma G0 : ℝ, 0 < etaTh → atrophyDrift gamma G0 < 0 →
        let g := atrophyDrift gamma G0
        0 < phiAtrophyRep etaTh gamma G0 0 ∧
        (∀ thDot : ℝ, g < thDot → thDot < 0 → etaTh * (thDot - g) * thDot < 0) ∧
        etaTh * (g / 2 - g) * (g / 2) = -(etaTh / 4) * g ^ 2 ∧
        (∀ kTh th : ℝ, 0 < kTh → 1 + (etaTh / kTh) * g < th → th < 1 →
          let thDot := atrophyODEReg gamma G0 kTh etaTh th
          g < thDot ∧ thDot < 0 ∧
          etaTh * (thDot - g) * thDot = kTh * (1 - th) * thDot ∧
          etaTh * (thDot - g) * thDot < 0) ∧
        etaTh * (atrophyODEReg gamma G0 0 etaTh 1 - g) * atrophyODEReg gamma G0 0 etaTh 1 = 0) ∧
     (∀ etaTh g kTh th : ℝ, 0 < etaTh →
        let thDot := g - (kTh / etaTh) * (th - 1)
        HasDerivAt (phiAtrophyPassive etaTh) (etaTh * thDot) thDot ∧
        etaTh * g * thDot - kTh * (th - 1) * thDot = etaTh * thDot ^ 2 ∧
        0 ≤ etaTh * thDot ^ 2)) ∧
    -- (3) Exact chemical potential, strict convexity, chemical dissipation (Eq. 21) & reaction sign
    ((∀ mu0 RgT cLim c : ℝ, 0 < RgT → 0 < cLim → 0 < c →
        HasDerivAt (psiChem mu0 RgT cLim) (chemPotential mu0 RgT cLim c) c ∧
        HasDerivAt (chemPotential mu0 RgT cLim) (RgT / c) c ∧
        0 < RgT / c) ∧
     (∀ (dp : DiffusionParams) (n gradC : Fin 3 → ℝ), normSq3 n = 1 →
        ∀ RgT c : ℝ, 0 < RgT → 0 < c →
        (RgT / c) * dp.dExt * normSq3 gradC ≤ chemDissipation RgT c (diffTensorAniso dp n) gradC ∧
        0 ≤ chemDissipation RgT c (diffTensorAniso dp n) gradC) ∧
     (∀ mu0 RgT alpha cLim c : ℝ, 0 < RgT → 0 < alpha → 0 < cLim → 0 < c → c < cLim →
        (0 ≤ -(alpha * c * (1 - c / cLim)) * chemPotential mu0 RgT cLim c ↔
          c ≤ cLim * Real.exp (-(mu0 / RgT))))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · -- (1a) Erratum 3: published Eq. (43) derivative & discrepancy 1 - G0
    intro etaTh gamma G0 kTh th thDot heta
    have hd1 : HasDerivAt (phiAtrophyPub etaTh gamma G0) (etaTh * (thDot - (1 + gamma * G0))) thDot := by
      show HasDerivAt (fun x : ℝ => (etaTh / 2) * (x - (1 + gamma * G0)) ^ 2) _ thDot
      have hlin : HasDerivAt (fun x : ℝ => x - (1 + gamma * G0)) 1 thDot :=
        (hasDerivAt_id thDot).sub_const _
      have hsq : HasDerivAt (fun x : ℝ => (x - (1 + gamma * G0)) ^ 2)
          (2 * (thDot - (1 + gamma * G0)) ^ 1 * 1) thDot := hlin.pow 2
      have hmul := hsq.const_mul (etaTh / 2)
      have heq : (etaTh / 2) * (2 * (thDot - (1 + gamma * G0)) ^ 1 * 1) =
          etaTh * (thDot - (1 + gamma * G0)) := by ring
      rwa [heq] at hmul
    have hd2 : HasDerivAt (psiAtrophy kTh) (kTh * (th - 1)) th := by
      show HasDerivAt (fun x : ℝ => (kTh / 2) * (x - 1) ^ 2) _ th
      have hlin : HasDerivAt (fun x : ℝ => x - 1) 1 th := (hasDerivAt_id th).sub_const _
      have hsq : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (th - 1) ^ 1 * 1) th := hlin.pow 2
      have hmul := hsq.const_mul (kTh / 2)
      have heq : (kTh / 2) * (2 * (th - 1) ^ 1 * 1) = kTh * (th - 1) := by ring
      rwa [heq] at hmul
    refine ⟨hd1, hd2, ?_, ?_⟩
    · constructor <;> intro h
      · field_simp [heta.ne']; linarith
      · rw [h]; field_simp [heta.ne']; ring
    · unfold atrophyODEReg; ring
  · -- (1b) Healthy grey matter witness (+1 vs -0.006)
    intro etaTh _; norm_num [atrophyODEReg]
  · -- (1c) Parenthesis-repaired Eq. (43) reproduces Eq. (44)
    intro etaTh gamma G0 kTh th thDot heta
    have hd : HasDerivAt (phiAtrophyRep etaTh gamma G0) (etaTh * (thDot - (1 + gamma) * G0)) thDot := by
      show HasDerivAt (fun x : ℝ => (etaTh / 2) * (x - (1 + gamma) * G0) ^ 2) _ thDot
      have hlin : HasDerivAt (fun x : ℝ => x - (1 + gamma) * G0) 1 thDot :=
        (hasDerivAt_id thDot).sub_const _
      have hsq : HasDerivAt (fun x : ℝ => (x - (1 + gamma) * G0) ^ 2)
          (2 * (thDot - (1 + gamma) * G0) ^ 1 * 1) thDot := hlin.pow 2
      have hmul := hsq.const_mul (etaTh / 2)
      have heq : (etaTh / 2) * (2 * (thDot - (1 + gamma) * G0) ^ 1 * 1) =
          etaTh * (thDot - (1 + gamma) * G0) := by ring
      rwa [heq] at hmul
    refine ⟨hd, ?_⟩
    unfold atrophyODEReg
    constructor <;> intro h
    · field_simp [heta.ne']; linarith
    · rw [h]; field_simp [heta.ne']; ring
  · -- (2a) Erratum 4 refutation on (g, 0) & along Eq. (44) trajectory
    intro etaTh gamma G0 heta hg
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold phiAtrophyRep
      unfold atrophyDrift at hg
      have hg_ne : (1 + gamma) * G0 ≠ 0 := hg.ne
      have hsq : 0 < (0 - (1 + gamma) * G0) ^ 2 := by
        rw [zero_sub, neg_sq]; exact sq_pos_of_ne_zero hg_ne
      positivity
    · intro thDot hgt hlt
      exact mul_neg_of_pos_of_neg (mul_pos heta (by linarith)) hlt
    · ring
    · intro kTh th hk hlow hhigh
      have hdot_eq : atrophyODEReg gamma G0 kTh etaTh th =
          atrophyDrift gamma G0 - (kTh / etaTh) * (th - 1) := by
        unfold atrophyODEReg atrophyDrift; ring
      have hgt : atrophyDrift gamma G0 < atrophyODEReg gamma G0 kTh etaTh th := by
        rw [hdot_eq]
        have : (kTh / etaTh) * (th - 1) < 0 := mul_neg_of_pos_of_neg (div_pos hk heta) (by linarith)
        linarith
      have hlt0 : atrophyODEReg gamma G0 kTh etaTh th < 0 := by
        rw [hdot_eq]
        have h1 : (etaTh / kTh) * atrophyDrift gamma G0 < th - 1 := by linarith
        have h2 := mul_lt_mul_of_pos_left h1 (div_pos hk heta)
        have hsimp : (kTh / etaTh) * ((etaTh / kTh) * atrophyDrift gamma G0) =
            atrophyDrift gamma G0 := by field_simp [hk.ne', heta.ne']
        linarith
      have hid : etaTh * (atrophyODEReg gamma G0 kTh etaTh th - atrophyDrift gamma G0) *
          atrophyODEReg gamma G0 kTh etaTh th =
          kTh * (1 - th) * atrophyODEReg gamma G0 kTh etaTh th := by
        rw [hdot_eq]; field_simp [heta.ne']; ring
      refine ⟨hgt, hlt0, hid, ?_⟩
      rw [hid]
      exact mul_neg_of_pos_of_neg (mul_pos hk (by linarith)) hlt0
    · unfold atrophyODEReg atrophyDrift; ring
  · -- (2b) Open-system passive dissipation repair
    intro etaTh g kTh th heta
    set v := g - (kTh / etaTh) * (th - 1)
    have hd : HasDerivAt (phiAtrophyPassive etaTh) (etaTh * v) v := by
      show HasDerivAt (fun x : ℝ => (etaTh / 2) * x ^ 2) _ v
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * v ^ 1) v := hasDerivAt_pow 2 v
      have hmul := hsq.const_mul (etaTh / 2)
      have heq : (etaTh / 2) * (2 * v ^ 1) = etaTh * v := by ring
      rwa [heq] at hmul
    refine ⟨hd, ?_, by positivity⟩
    show etaTh * g * v - kTh * (th - 1) * v = etaTh * v ^ 2
    rw [show v = g - (kTh / etaTh) * (th - 1) from rfl]
    field_simp [heta.ne']
  · -- (3a) Chemical potential HasDerivAt & strict convexity
    intro mu0 RgT cLim c hRgT hcLim hc
    have hd_log : HasDerivAt (fun x : ℝ => Real.log (x / cLim)) (1 / c) c := by
      have hdiv : HasDerivAt (fun x : ℝ => x / cLim) (1 / cLim) c :=
        (hasDerivAt_id c).div_const cLim
      have hlog := hdiv.log (div_pos hc hcLim).ne'
      have heq : (1 / cLim) / (c / cLim) = 1 / c := by field_simp [hc.ne', hcLim.ne']
      rwa [heq] at hlog
    have hd_psi : HasDerivAt (psiChem mu0 RgT cLim) (chemPotential mu0 RgT cLim c) c := by
      show HasDerivAt (fun x : ℝ => mu0 * x + RgT * (x * Real.log (x / cLim) - x))
        (mu0 + RgT * Real.log (c / cLim)) c
      have h1 : HasDerivAt (fun x : ℝ => mu0 * x) (mu0 * 1) c :=
        (hasDerivAt_id c).const_mul mu0
      have h2 : HasDerivAt (fun x : ℝ => x * Real.log (x / cLim))
          (1 * Real.log (c / cLim) + c * (1 / c)) c :=
        (hasDerivAt_id c).mul hd_log
      have h3 := (h2.sub (hasDerivAt_id c)).const_mul RgT
      have hsum := h1.add h3
      have heq : mu0 * 1 + RgT * (1 * Real.log (c / cLim) + c * (1 / c) - 1) =
          mu0 + RgT * Real.log (c / cLim) := by
        field_simp [hc.ne']
        ring
      rwa [heq] at hsum
    have hd_mu : HasDerivAt (chemPotential mu0 RgT cLim) (RgT / c) c := by
      show HasDerivAt (fun x : ℝ => mu0 + RgT * Real.log (x / cLim)) (RgT / c) c
      have h := (hd_log.const_mul RgT).const_add mu0
      have heq : RgT * (1 / c) = RgT / c := by ring
      rwa [heq] at h
    exact ⟨hd_psi, hd_mu, div_pos hRgT hc⟩
  · -- (3b) Chemical dissipation positivity (Eq. 21)
    intro dp n gradC _ RgT c hRgT hc
    have hq : dp.dExt * normSq3 gradC ≤ quadForm3 (diffTensorAniso dp n) gradC := by
      unfold diffTensorAniso
      rw [rank1_quadForm]
      nlinarith [dp.hdAxn, sq_nonneg (dot3 n gradC)]
    unfold chemDissipation
    have hfac : 0 < RgT / c := div_pos hRgT hc
    have hnorm : 0 ≤ normSq3 gradC := by
      unfold normSq3 dot3
      nlinarith [sq_nonneg (gradC 0), sq_nonneg (gradC 1), sq_nonneg (gradC 2)]
    constructor
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hq hfac.le
    · have h1 : 0 ≤ (RgT / c) * (dp.dExt * normSq3 gradC) := by
        have := dp.hdExt; positivity
      exact le_trans h1 (mul_le_mul_of_nonneg_left hq hfac.le)
  · -- (3c) Logistic reaction dissipation sign criterion in Eq. (10)
    intro mu0 RgT alpha cLim c hRgT halpha hcLim hc hclt
    have hR : 0 < alpha * c * (1 - c / cLim) := by
      have : 0 < 1 - c / cLim := by linarith [(div_lt_one hcLim).2 hclt]
      positivity
    unfold chemPotential
    constructor <;> intro h
    · have hmu : mu0 + RgT * Real.log (c / cLim) ≤ 0 := by
        by_contra hpos; push Not at hpos
        nlinarith
      have hlog : Real.log (c / cLim) ≤ -(mu0 / RgT) := by
        have h1 : RgT * Real.log (c / cLim) ≤ -mu0 := by linarith
        have h2 : Real.log (c / cLim) ≤ -mu0 / RgT := (le_div_iff₀' hRgT).2 h1
        linarith [show -mu0 / RgT = -(mu0 / RgT) by ring]
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (div_pos hc hcLim)] at hexp
      exact (div_le_iff₀ hcLim).1 hexp |>.trans_eq (mul_comm _ _)
    · have hdiv : c / cLim ≤ Real.exp (-(mu0 / RgT)) :=
        (div_le_iff₀ hcLim).2 (by linarith)
      have hlog : Real.log (c / cLim) ≤ -(mu0 / RgT) := by
        have := Real.log_le_log (div_pos hc hcLim) hdiv
        rwa [Real.log_exp] at this
      have hmu : mu0 + RgT * Real.log (c / cLim) ≤ 0 := by
        have h1 := mul_le_mul_of_nonneg_left hlog hRgT.le
        have h2 : RgT * -(mu0 / RgT) = -mu0 := by field_simp [hRgT.ne']
        linarith
      nlinarith

/-! ### Theorem Suite 6: Smooth Sigmoid Atrophy, Finite-Time Collapse (Eq. 48) & Regularization Threshold (Eq. 44) -/

/-- **Suite 6 (Eqs. 44–45, 48, Table 1)**:
    1. Smooth degradation function `gamma(cBar_tau)` (Eq. 45) is strictly increasing, bounded in
       `(0, Gc / G0)`, equals `Gc / (2 G0)` at `cBar_tau^crit`, and satisfies strict drift bounds
       `G0 + Gc < atrophyRateEq48 ap cBarTau < G0 < 0`.
    2. Table 1 regional ordering: Entorhinal cortex `<` Grey matter `<` White matter `< 0`, with
       exact 20-year healthy fractions `43/50` (EC), `22/25` (GM), `89/100` (WM).
    3. **Finite-Time Singularity of Unregularized Eq. (48)**: `thetaUnregSol` solves Eq. (48) via
       `HasDerivAt`, hits `vartheta = 0` (singular `F^a`) at the exact finite extinction time
       `T_ext ∈ (-(1 / (G0 + Gc)), -(1 / G0))`, and turns strictly negative for all `t > T_ext`
       (at Table 1 entorhinal cortex with `cBar_tau = cCrit`, `T_ext = 2000/21 < 96 yr`).
    4. **Regularized Eq. (44) Exact Solution & Sharp Global Positivity Criterion**: For `kTh > 0, etaTh > 0`,
       `thetaRegSol` solves Eq. (44) via `HasDerivAt`, stays strictly decreasing in `(1 + (etaTh/kTh) g, 1]`,
       and guarantees uniform strict positivity `0 < 1 + (etaTh/kTh)(G0 + Gc) < thetaRegSol`
       for ALL `t ≥ 0` and ALL `cBar_tau` iff `kTh / etaTh > -(G0 + Gc) = |G0 + Gc|`. -/
theorem solution_atrophy_ode_extinction_and_regularization (ap : AtrophyParams) :
    -- (1) Sigmoid degradation bounds, midpoint & strict monotonicity (Eq. 45)
    ((∀ cBarTau : ℝ,
        0 < gammaAtrophy ap cBarTau ∧
        gammaAtrophy ap cBarTau < ap.Gc / ap.G0 ∧
        ap.G0 + ap.Gc < atrophyRateEq48 ap cBarTau ∧
        atrophyRateEq48 ap cBarTau < ap.G0) ∧
     gammaAtrophy ap ap.cCrit = ap.Gc / (2 * ap.G0) ∧
     (∀ c1 c2 : ℝ, c1 < c2 →
        gammaAtrophy ap c1 < gammaAtrophy ap c2 ∧
        atrophyRateEq48 ap c2 < atrophyRateEq48 ap c1)) ∧
    -- (2) Table 1 regional ordering & exact 20-year healthy atrophy benchmarks
    (witnessAtrophyEC.G0 < witnessAtrophyGM.G0 ∧
     witnessAtrophyGM.G0 < witnessAtrophyWM.G0 ∧
     1 + witnessAtrophyEC.G0 * 20 = 43 / 50 ∧
     1 + witnessAtrophyGM.G0 * 20 = 22 / 25 ∧
     1 + witnessAtrophyWM.G0 * 20 = 89 / 100) ∧
    -- (3) Unregularized Eq. (48) exact solution & finite-time collapse (domain breakdown)
    ((∀ cBarTau t : ℝ,
        HasDerivAt (thetaUnregSol ap cBarTau) (atrophyRateEq48 ap cBarTau) t ∧
        thetaUnregSol ap cBarTau 0 = 1 ∧
        thetaUnregSol ap cBarTau (extinctionTimeEq48 ap cBarTau) = 0 ∧
        -(1 / (ap.G0 + ap.Gc)) < extinctionTimeEq48 ap cBarTau ∧
        extinctionTimeEq48 ap cBarTau < -(1 / ap.G0) ∧
        (extinctionTimeEq48 ap cBarTau < t → thetaUnregSol ap cBarTau t < 0)) ∧
     extinctionTimeEq48 witnessAtrophyEC witnessAtrophyEC.cCrit = 2000 / 21) ∧
    -- (4) Regularized Eq. (44) closed-form solution & sharp global positivity threshold
    (∀ kTh etaTh : ℝ, 0 < kTh → 0 < etaTh →
      (∀ cBarTau t : ℝ,
        let g := atrophyRateEq48 ap cBarTau
        HasDerivAt (thetaRegSol g kTh etaTh)
          (g - (kTh / etaTh) * (thetaRegSol g kTh etaTh t - 1)) t ∧
        thetaRegSol g kTh etaTh 0 = 1 ∧
        (0 ≤ t → 1 + (etaTh / kTh) * g < thetaRegSol g kTh etaTh t ∧
          thetaRegSol g kTh etaTh t ≤ 1)) ∧
      ((0 < 1 + (etaTh / kTh) * (ap.G0 + ap.Gc) ↔ -(ap.G0 + ap.Gc) < kTh / etaTh) ∧
       (-(ap.G0 + ap.Gc) < kTh / etaTh → ∀ cBarTau t : ℝ, 0 ≤ t →
          0 < thetaRegSol (atrophyRateEq48 ap cBarTau) kTh etaTh t))) := by
  have hG0 := ap.hG0
  have hGc := ap.hGc
  have hkap := ap.hkappa
  have hratio_pos : 0 < ap.Gc / ap.G0 := div_pos_of_neg_of_neg hGc hG0
  have hrate_eq : ∀ cBarTau : ℝ,
      atrophyRateEq48 ap cBarTau = ap.G0 + ap.Gc * sigmoid (ap.kappa * (cBarTau - ap.cCrit)) := by
    intro cBarTau
    unfold atrophyRateEq48 gammaAtrophy
    field_simp [hG0.ne]
  have hrate_bounds : ∀ cBarTau : ℝ,
      ap.G0 + ap.Gc < atrophyRateEq48 ap cBarTau ∧ atrophyRateEq48 ap cBarTau < ap.G0 := by
    intro cBarTau
    rw [hrate_eq]
    rcases sigmoid_bounds (ap.kappa * (cBarTau - ap.cCrit)) with ⟨hs0, hs1⟩
    constructor <;> nlinarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro cBarTau
    rcases sigmoid_bounds (ap.kappa * (cBarTau - ap.cCrit)) with ⟨hs0, hs1⟩
    rcases hrate_bounds cBarTau with ⟨hr1, hr2⟩
    refine ⟨mul_pos hratio_pos hs0, ?_, hr1, hr2⟩
    unfold gammaAtrophy
    nlinarith
  · unfold gammaAtrophy sigmoid
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
    ring
  · intro c1 c2 hc
    have hs : sigmoid (ap.kappa * (c1 - ap.cCrit)) < sigmoid (ap.kappa * (c2 - ap.cCrit)) :=
      sigmoid_strictMono (by nlinarith)
    constructor
    · unfold gammaAtrophy; exact mul_lt_mul_of_pos_left hs hratio_pos
    · rw [hrate_eq, hrate_eq]; nlinarith
  · unfold witnessAtrophyEC witnessAtrophyGM witnessAtrophyWM; norm_num
  · -- (3a) Unregularized Eq. (48) exact solution & finite-time collapse
    intro cBarTau t
    rcases hrate_bounds cBarTau with ⟨hr_low, hr_high⟩
    have hr_neg : atrophyRateEq48 ap cBarTau < 0 := lt_trans hr_high hG0
    have hd : HasDerivAt (thetaUnregSol ap cBarTau) (atrophyRateEq48 ap cBarTau) t := by
      show HasDerivAt (fun s : ℝ => 1 + atrophyRateEq48 ap cBarTau * s) _ t
      have h := ((hasDerivAt_id t).const_mul (atrophyRateEq48 ap cBarTau)).const_add 1
      simpa using h
    refine ⟨hd, by unfold thetaUnregSol; ring, ?_, ?_, ?_, ?_⟩
    · unfold thetaUnregSol extinctionTimeEq48
      field_simp [hr_neg.ne]; ring
    · unfold extinctionTimeEq48
      have hpos2 : 0 < -atrophyRateEq48 ap cBarTau := by linarith
      have hlt : -atrophyRateEq48 ap cBarTau < -(ap.G0 + ap.Gc) := by linarith
      have hinv := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1) hpos2 hlt
      have heq1 : -(1 / (ap.G0 + ap.Gc)) = 1 / -(ap.G0 + ap.Gc) := by rw [div_neg]
      have heq2 : -(1 / atrophyRateEq48 ap cBarTau) = 1 / -atrophyRateEq48 ap cBarTau := by rw [div_neg]
      linarith
    · unfold extinctionTimeEq48
      have hpos1 : 0 < -ap.G0 := by linarith
      have hlt : -ap.G0 < -atrophyRateEq48 ap cBarTau := by linarith
      have hinv := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1) hpos1 hlt
      have heq1 : -(1 / ap.G0) = 1 / -ap.G0 := by rw [div_neg]
      have heq2 : -(1 / atrophyRateEq48 ap cBarTau) = 1 / -atrophyRateEq48 ap cBarTau := by rw [div_neg]
      linarith
    · intro hgt
      unfold extinctionTimeEq48 at hgt
      unfold thetaUnregSol
      have h1 : atrophyRateEq48 ap cBarTau * t <
          atrophyRateEq48 ap cBarTau * -(1 / atrophyRateEq48 ap cBarTau) :=
        mul_lt_mul_of_neg_left hgt hr_neg
      have h2 : atrophyRateEq48 ap cBarTau * -(1 / atrophyRateEq48 ap cBarTau) = -1 := by
        field_simp [hr_neg.ne]
      linarith
  · -- (3b) Table 1 EC finite collapse time at cCrit
    unfold extinctionTimeEq48 atrophyRateEq48 gammaAtrophy sigmoid witnessAtrophyEC
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
    norm_num
  · -- (4) Regularized Eq. (44) closed-form solution & sharp global positivity criterion
    intro kTh etaTh hk heta
    refine ⟨?_, ?_, ?_⟩
    · intro cBarTau t
      set g := atrophyRateEq48 ap cBarTau
      have hg_neg : g < 0 := lt_trans (hrate_bounds cBarTau).2 hG0
      have hd : HasDerivAt (thetaRegSol g kTh etaTh)
          (g - (kTh / etaTh) * (thetaRegSol g kTh etaTh t - 1)) t := by
        show HasDerivAt (fun s : ℝ => 1 + (etaTh / kTh) * g * (1 - Real.exp (-(kTh / etaTh) * s))) _ t
        have hlin : HasDerivAt (fun s : ℝ => -(kTh / etaTh) * s) (-(kTh / etaTh) * 1) t :=
          (hasDerivAt_id t).const_mul (-(kTh / etaTh))
        have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(kTh / etaTh) * s))
            (Real.exp (-(kTh / etaTh) * t) * (-(kTh / etaTh) * 1)) t := hlin.exp
        have hsub : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(kTh / etaTh) * s))
            (-(Real.exp (-(kTh / etaTh) * t) * (-(kTh / etaTh) * 1))) t := hexp.const_sub 1
        have hmul := (hsub.const_mul ((etaTh / kTh) * g)).const_add 1
        have heq : (etaTh / kTh) * g * -(Real.exp (-(kTh / etaTh) * t) * (-(kTh / etaTh) * 1)) =
            g - (kTh / etaTh) * (thetaRegSol g kTh etaTh t - 1) := by
          unfold thetaRegSol
          field_simp [hk.ne', heta.ne']
          ring
        rwa [heq] at hmul
      refine ⟨hd, by unfold thetaRegSol; simp, ?_⟩
      intro ht
      unfold thetaRegSol
      have hexp_pos : 0 < Real.exp (-(kTh / etaTh) * t) := Real.exp_pos _
      have hexp_le1 : Real.exp (-(kTh / etaTh) * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (kTh / etaTh) * t := mul_nonneg (div_pos hk heta).le ht
        linarith
      have hfac_neg : (etaTh / kTh) * g < 0 := mul_neg_of_pos_of_neg (div_pos heta hk) hg_neg
      constructor <;> nlinarith
    · -- Sharp threshold iff
      have hpos : 0 < kTh / etaTh := div_pos hk heta
      constructor <;> intro h
      · have h1 : -(ap.G0 + ap.Gc) * (etaTh / kTh) < 1 := by linarith
        have h2 := mul_lt_mul_of_pos_right h1 hpos
        have hsimp : -(ap.G0 + ap.Gc) * (etaTh / kTh) * (kTh / etaTh) = -(ap.G0 + ap.Gc) := by
          field_simp [hk.ne', heta.ne']
        linarith
      · have h1 := mul_lt_mul_of_pos_right h (div_pos heta hk)
        have hsimp : kTh / etaTh * (etaTh / kTh) = 1 := by field_simp [hk.ne', heta.ne']
        linarith
    · -- Strict global positivity under sharp criterion
      intro hcrit cBarTau t _
      have hr_low : ap.G0 + ap.Gc < atrophyRateEq48 ap cBarTau := (hrate_bounds cBarTau).1
      have hpos_floor : 0 < 1 + (etaTh / kTh) * (ap.G0 + ap.Gc) := by
        have h1 := mul_lt_mul_of_pos_right hcrit (div_pos heta hk)
        have hsimp : kTh / etaTh * (etaTh / kTh) = 1 := by field_simp [hk.ne', heta.ne']
        linarith
      have hexp_pos : 0 < Real.exp (-(kTh / etaTh) * t) := Real.exp_pos _
      have hfac_neg : (etaTh / kTh) * atrophyRateEq48 ap cBarTau < 0 :=
        mul_neg_of_pos_of_neg (div_pos heta hk) (lt_trans (hrate_bounds cBarTau).2 hG0)
      unfold thetaRegSol
      have hmono : 1 + (etaTh / kTh) * (ap.G0 + ap.Gc) <
          1 + (etaTh / kTh) * atrophyRateEq48 ap cBarTau := by
        nlinarith [div_pos heta hk]
      nlinarith

/-! ### Theorem Suite 7: Normalized Coupled FKPP Invariance, Co-Pathology Stability & Wave-Speed Synergy -/

/-- **Suite 7 (Eqs. 46–47, 50, Table 2)**:
    1. Exact unit-square `[0, 1]^2` invariance of the normalized FKPP reaction system (Eqs. 46–47):
       zero flux on all four edges (`cBarA ∈ {0, 1}` or `cBarT ∈ {0, 1}`), strictly positive drift
       on `(0, 1)^2` whenever `R0_A > 1` and `alpha_tau(0) > 0`.
    2. Exact closed-form logistic Abeta trajectory `logisticSolA` solving homogeneous Eq. (46)
       via `HasDerivAt`, remaining strictly inside `(0, 1)` and strictly increasing in `t` for
       every `c0 ∈ (0, 1)` and `alpha > 0`.
    3. Exact `2x2` Hurwitz stability of the normalized co-pathology equilibrium `(1, 1)`
       (every complex eigenvalue `z ∈ ℂ` of `jacFKPPAtOne p` satisfies `Re(z) < 0` whenever
       `alpha_A > 0` and `alpha_tau(1) > 0`).
    4. **Amyloid-Accelerated Anisotropic Tau Wave-Speed Synergy**:
       For any unit axonal vector `n` and unit orthogonal vector `w ⊥ n`,
       - `v_tau^2(e, cBarA)` is strictly increasing in `cBarA` whenever `R0_A > 1`;
       - Exact squared directional anisotropy ratio `v_tau^2(n) / v_tau^2(w) = 1 + d^axn / d^ext`
         (`= 11` at Table 2, i.e., `sqrt(11) > 3.31x` faster along white-matter tracts!);
       - Exact Table 2 squared amyloid-acceleration ratio `v_tau^2(e, 1) / v_tau^2(e, 0) = 401 / 221 > 1.814`
         (minimal wave speed boost `> 1.346x`);
       - Exact Table 2 squared axonal-tau vs. extracellular-Abeta speed ratio
         `v_tau^2(n, 1) / v_Abeta^2(n) = 2005 / 39 > 51.4` (wave speed `> 7.1x` faster!). -/
theorem solution_fkpp_invariant_region_and_wave_speed_synergy
    (p : KineticParams) (dp : DiffusionParams) (n w : Fin 3 → ℝ)
    (hn : normSq3 n = 1) (hw : normSq3 w = 1) (hnw : dot3 n w = 0) :
    -- (1) Exact [0, 1]^2 boundary invariance & strict interior growth
    ((fkppA p 0 = 0 ∧ fkppA p 1 = 0) ∧
     (∀ cBarA : ℝ, fkppT p cBarA 0 = 0 ∧ fkppT p cBarA 1 = 0) ∧
     (1 < R0A p → 0 < alphaTau p 0 →
        ∀ cBarA cBarT : ℝ, 0 < cBarA → cBarA < 1 → 0 < cBarT → cBarT < 1 →
          0 < fkppA p cBarA ∧ 0 < fkppT p cBarA cBarT)) ∧
    -- (2) Closed-form logistic Abeta trajectory (homogeneous Eq. 46)
    (∀ alpha c0 : ℝ, 0 < alpha → 0 < c0 → c0 < 1 →
      logisticSolA alpha c0 0 = c0 ∧
      (∀ t : ℝ,
        0 < logisticSolA alpha c0 t ∧
        logisticSolA alpha c0 t < 1 ∧
        HasDerivAt (logisticSolA alpha c0)
          (alpha * logisticSolA alpha c0 t * (1 - logisticSolA alpha c0 t)) t) ∧
      (∀ t1 t2 : ℝ, t1 < t2 → logisticSolA alpha c0 t1 < logisticSolA alpha c0 t2)) ∧
    -- (3) Exact 2x2 complex Hurwitz stability of co-pathology (1, 1)
    (0 < alphaAbeta p → 0 < alphaTau p 1 →
      ∀ z : ℂ, Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jacFKPPAtOne p) = 0 → z.re < 0) ∧
    -- (4) Exact directional anisotropy & Table 2 amyloid wave-speed acceleration
    ((1 < R0A p → ∀ c1 c2 : ℝ, c1 < c2 →
        fkppWaveSpeedSq (alphaTau p c1) (diffTensorAniso dp n) n <
          fkppWaveSpeedSq (alphaTau p c2) (diffTensorAniso dp n) n) ∧
     (∀ alpha : ℝ, 0 < alpha →
        fkppWaveSpeedSq alpha (diffTensorAniso dp n) n /
          fkppWaveSpeedSq alpha (diffTensorAniso dp n) w = 1 + dp.dAxn / dp.dExt) ∧
     fkppWaveSpeedSq (alphaTau witnessKinetic 1) (diffTensorAniso witnessDiffusion n) n /
       fkppWaveSpeedSq (alphaTau witnessKinetic 0) (diffTensorAniso witnessDiffusion n) n =
       401 / 221 ∧
     fkppWaveSpeedSq (alphaTau witnessKinetic 1) (diffTensorAniso witnessDiffusion n) n /
       fkppWaveSpeedSq (alphaTau witnessKinetic 1) (diffTensorAniso witnessDiffusion n) w = 11 ∧
     fkppWaveSpeedSq (alphaTau witnessKinetic 1) (diffTensorAniso witnessDiffusion n) n /
       fkppWaveSpeedSq (alphaAbeta witnessKinetic)
         (witnessDiffusion.dExt • (1 : Matrix (Fin 3) (Fin 3) ℝ)) n = 2005 / 39) := by
  have hdExt := dp.hdExt
  have hqn : ∀ (d : DiffusionParams),
      quadForm3 (diffTensorAniso d n) n = d.dExt + d.dAxn := by
    intro d
    unfold diffTensorAniso
    rw [rank1_quadForm]
    have hdot : dot3 n n = 1 := hn
    rw [hn, hdot]
    ring
  have hqw : ∀ (d : DiffusionParams),
      quadForm3 (diffTensorAniso d n) w = d.dExt := by
    intro d
    unfold diffTensorAniso
    rw [rank1_quadForm, hw, hnw]
    ring
  have hqiso : quadForm3 (witnessDiffusion.dExt • (1 : Matrix (Fin 3) (Fin 3) ℝ)) n =
      witnessDiffusion.dExt := by
    have h := rank1_quadForm witnessDiffusion.dExt 0 n n
    simp only [zero_smul, add_zero, zero_mul] at h
    rw [h, hn, mul_one]
  refine ⟨⟨⟨by unfold fkppA; ring, by unfold fkppA; ring⟩,
      fun cBarA => ⟨by unfold fkppT; ring, by unfold fkppT; ring⟩, ?_⟩,
    ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · -- (1) Strict interior growth on (0, 1)^2
    intro hR0 hT0 cBarA cBarT hA0 hA1 hT0c hT1c
    have h1 := solution_heterodimer_fkpp_reduction_and_table2_erratum p
    have halphaA : 0 < alphaAbeta p := h1.2.1.1.2 hR0
    have halphaT : 0 < alphaTau p cBarA := lt_trans hT0 (h1.2.2.1.2.1 hR0 0 cBarA hA0)
    unfold fkppA fkppT
    constructor <;> nlinarith [mul_pos halphaA hA0, mul_pos halphaT hT0c]
  · -- (2) Closed-form logistic Abeta trajectory
    intro alpha c0 halpha hc0 hc01
    refine ⟨by unfold logisticSolA; simp, ?_, ?_⟩
    · intro t
      have hexp : 0 < Real.exp (-alpha * t) := Real.exp_pos _
      have hden : 0 < c0 + (1 - c0) * Real.exp (-alpha * t) := by
        have : 0 < (1 - c0) * Real.exp (-alpha * t) := mul_pos (by linarith) hexp
        linarith
      have hpos : 0 < logisticSolA alpha c0 t := div_pos hc0 hden
      have hlt1 : logisticSolA alpha c0 t < 1 := by
        unfold logisticSolA
        rw [div_lt_one hden]
        have : 0 < (1 - c0) * Real.exp (-alpha * t) := mul_pos (by linarith) hexp
        linarith
      have hd : HasDerivAt (logisticSolA alpha c0)
          (alpha * logisticSolA alpha c0 t * (1 - logisticSolA alpha c0 t)) t := by
        show HasDerivAt (fun s : ℝ => c0 / (c0 + (1 - c0) * Real.exp (-alpha * s))) _ t
        have hlin : HasDerivAt (fun s : ℝ => -alpha * s) (-alpha * 1) t :=
          (hasDerivAt_id t).const_mul (-alpha)
        have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (-alpha * s))
            (Real.exp (-alpha * t) * (-alpha * 1)) t := hlin.exp
        have hden_d : HasDerivAt (fun s : ℝ => c0 + (1 - c0) * Real.exp (-alpha * s))
            ((1 - c0) * (Real.exp (-alpha * t) * (-alpha * 1))) t :=
          (hexp_d.const_mul (1 - c0)).const_add c0
        have hquot := (hasDerivAt_const t c0).div hden_d hden.ne'
        have heq : (0 * (c0 + (1 - c0) * Real.exp (-alpha * t)) -
            c0 * ((1 - c0) * (Real.exp (-alpha * t) * (-alpha * 1)))) /
            (c0 + (1 - c0) * Real.exp (-alpha * t)) ^ 2 =
            alpha * logisticSolA alpha c0 t * (1 - logisticSolA alpha c0 t) := by
          unfold logisticSolA
          set D := c0 + (1 - c0) * Real.exp (-alpha * t)
          have hD : D ≠ 0 := hden.ne'
          have hD_def : D - c0 = (1 - c0) * Real.exp (-alpha * t) := by
            simp only [D]; ring
          field_simp [hD]
          rw [hD_def, neg_mul]
          ring
        rwa [heq] at hquot
      exact ⟨hpos, hlt1, hd⟩
    · intro t1 t2 ht
      unfold logisticSolA
      have hexp_lt : Real.exp (-alpha * t2) < Real.exp (-alpha * t1) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      have hden2 : 0 < c0 + (1 - c0) * Real.exp (-alpha * t2) := by
        have := mul_pos (by linarith : 0 < 1 - c0) (Real.exp_pos (-alpha * t2))
        linarith
      have hden1 : 0 < c0 + (1 - c0) * Real.exp (-alpha * t1) := by
        have := mul_pos (by linarith : 0 < 1 - c0) (Real.exp_pos (-alpha * t1))
        linarith
      rw [div_lt_div_iff₀ hden1 hden2]
      have h1 : (1 - c0) * Real.exp (-alpha * t2) < (1 - c0) * Real.exp (-alpha * t1) :=
        mul_lt_mul_of_pos_left hexp_lt (by linarith)
      nlinarith
  · -- (3) 2x2 Hurwitz stability of (1, 1)
    intro hA hT z hz
    unfold jacFKPPAtOne at hz
    rw [char_det_fin2] at hz
    have hfac : (z + (alphaAbeta p : ℂ)) * (z + (alphaTau p 1 : ℂ)) = 0 := by
      linear_combination hz
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have : z = -(alphaAbeta p : ℂ) := by linear_combination h1
      rw [this]; simp; linarith
    · have : z = -(alphaTau p 1 : ℂ) := by linear_combination h2
      rw [this]; simp; linarith
  · -- (4a) Strict wave-speed acceleration in cBarA
    intro hR0 c1 c2 hc
    have hmono := (solution_heterodimer_fkpp_reduction_and_table2_erratum p).2.2.1.2.1 hR0 c1 c2 hc
    unfold fkppWaveSpeedSq
    rw [hqn dp]
    have hdiff : 0 < dp.dExt + dp.dAxn := by linarith [dp.hdAxn]
    nlinarith
  · -- (4b) Exact squared directional anisotropy ratio 1 + d^axn / d^ext
    intro alpha halpha
    unfold fkppWaveSpeedSq
    rw [hqn dp, hqw dp]
    field_simp [halpha.ne', hdExt.ne']
  · -- (4c) Table 2 exact squared amyloid boost 401 / 221
    unfold fkppWaveSpeedSq
    rw [hqn witnessDiffusion]
    unfold alphaTau witnessKinetic witnessDiffusion
    norm_num
  · -- (4d) Table 2 exact squared axonal anisotropy ratio 11
    unfold fkppWaveSpeedSq
    rw [hqn witnessDiffusion, hqw witnessDiffusion]
    unfold alphaTau witnessKinetic witnessDiffusion
    norm_num
  · -- (4e) Table 2 exact squared tau-axonal vs. Abeta-extracellular wave speed ratio 2005 / 39
    unfold fkppWaveSpeedSq
    rw [hqn witnessDiffusion, hqiso]
    unfold alphaTau alphaAbeta witnessKinetic witnessDiffusion
    norm_num

end

end BioProblems.AlzheimerContinuumAtrophySpread
