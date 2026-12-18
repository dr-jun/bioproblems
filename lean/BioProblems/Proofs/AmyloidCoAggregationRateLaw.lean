import BioProblems.Statements.AmyloidCoAggregationRateLaw

/-!
# Formal Proofs for General Integrated Rate Law & Amyloid-beta Co-Aggregation Kinetics

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites for:
A. J. Dear, G. Meisl, E. Axell, X. Yang, R. Cukalevski, T. C. T. Michaels, S. Linse &
L. Mahadevan (2025),
*General integrated rate law for complex self-assembly reactions reveals the mechanism of
amyloid-beta co-aggregation*, *Phys. Chem. Chem. Phys.* (2025), DOI:10.1039/D5CP01288K,
arXiv:2309.15932v3.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.AmyloidCoAggregationRateLaw

noncomputable section

open Filter Topology

/-! ### Auxiliary Analytical Helpers -/

private lemma exp_add_exp_neg_sub_two_eq (x : ℝ) :
    Real.exp x + Real.exp (-x) - 2 = (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := by
  have h1 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [sq (Real.exp (x / 2) - Real.exp (-(x / 2)))]

private lemma exp_add_exp_neg_sub_two_pos {x : ℝ} (hx : x ≠ 0) :
    0 < Real.exp x + Real.exp (-x) - 2 := by
  rw [exp_add_exp_neg_sub_two_eq]
  have hne : Real.exp (x / 2) ≠ Real.exp (-(x / 2)) := by
    intro h
    have hlin : x / 2 = -(x / 2) := Real.exp_injective h
    exact hx (by linarith)
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)

private lemma exp_add_exp_neg_sub_two_nonneg (x : ℝ) :
    0 ≤ Real.exp x + Real.exp (-x) - 2 := by
  rw [exp_add_exp_neg_sub_two_eq]
  exact sq_nonneg _

private lemma arccosh_exp_sum {X : ℝ} (hX : 1 < X) :
    let u := Real.log (X + Real.sqrt (X ^ 2 - 1))
    0 < u ∧ Real.exp u + Real.exp (-u) = 2 * X := by
  intro u
  have hX2 : 0 < X ^ 2 - 1 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (X ^ 2 - 1) := Real.sqrt_pos.mpr hX2
  have harg_gt : 1 < X + Real.sqrt (X ^ 2 - 1) := by linarith
  have harg_pos : 0 < X + Real.sqrt (X ^ 2 - 1) := by linarith
  have hu_pos : 0 < u := Real.log_pos harg_gt
  have hprod : (X + Real.sqrt (X ^ 2 - 1)) * (X - Real.sqrt (X ^ 2 - 1)) = 1 := by
    have hsq : Real.sqrt (X ^ 2 - 1) ^ 2 = X ^ 2 - 1 := Real.sq_sqrt (le_of_lt hX2)
    nlinarith
  have hinv : (X + Real.sqrt (X ^ 2 - 1))⁻¹ = X - Real.sqrt (X ^ 2 - 1) := by
    field_simp [ne_of_gt harg_pos]
    linarith
  have hexp_u : Real.exp u = X + Real.sqrt (X ^ 2 - 1) := Real.exp_log harg_pos
  have hexp_neg_u : Real.exp (-u) = X - Real.sqrt (X ^ 2 - 1) := by
    rw [Real.exp_neg, hexp_u, hinv]
  exact ⟨hu_pos, by linarith⟩

private lemma five_eighths_lt_log_two : (5 : ℝ) / 8 < Real.log 2 := by
  have h1 : (27 : ℝ) / 32 ≤ Real.exp (-(5 : ℝ) / 32) := by
    have h := Real.add_one_le_exp (-(5 : ℝ) / 32)
    linarith
  have h2 : Real.exp ((5 : ℝ) / 32) ≤ 32 / 27 := by
    have hpos : 0 < Real.exp ((5 : ℝ) / 32) := Real.exp_pos _
    have hmul : ((27 : ℝ) / 32) * Real.exp ((5 : ℝ) / 32) ≤ 1 := by
      calc
        ((27 : ℝ) / 32) * Real.exp ((5 : ℝ) / 32)
            ≤ Real.exp (-(5 : ℝ) / 32) * Real.exp ((5 : ℝ) / 32) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
        _ = Real.exp (-(5 : ℝ) / 32 + 5 / 32) := (Real.exp_add _ _).symm
        _ = 1 := by
          have hz : -(5 : ℝ) / 32 + 5 / 32 = 0 := by norm_num
          rw [hz, Real.exp_zero]
    linarith
  have h3 : Real.exp ((5 : ℝ) / 8) < 2 := by
    have hpow : Real.exp ((5 : ℝ) / 8) = (Real.exp ((5 : ℝ) / 32)) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hle : (Real.exp ((5 : ℝ) / 32)) ^ 4 ≤ ((32 : ℝ) / 27) ^ 4 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h2 4
    have hlt : ((32 : ℝ) / 27) ^ 4 < 2 := by norm_num
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) h3
  rwa [Real.log_exp] at hlog

private lemma quadRadicand_hasDerivAt {n2 μ : ℝ} (hn2 : 0 < n2) (hμ : 0 < μ) :
    HasDerivAt (quadRadicand n2) (-2 * μ ^ (n2 - 1) * (1 - μ)) μ := by
  have hn2_ne : n2 ≠ 0 := ne_of_gt hn2
  have hn2p1_ne : n2 + 1 ≠ 0 := ne_of_gt (by linarith)
  have hd1 : HasDerivAt (fun x : ℝ => x ^ n2) (n2 * μ ^ (n2 - 1)) μ :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hμ))
  have hd2 : HasDerivAt (fun x : ℝ => x ^ (n2 + 1)) ((n2 + 1) * μ ^ (n2 + 1 - 1)) μ :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hμ))
  have hcomb :
      HasDerivAt (fun x : ℝ => 2 * (1 - x ^ n2) / n2 - 2 * (1 - x ^ (n2 + 1)) / (n2 + 1))
        (2 * (0 - n2 * μ ^ (n2 - 1)) / n2 - 2 * (0 - (n2 + 1) * μ ^ (n2 + 1 - 1)) / (n2 + 1)) μ :=
    (((hasDerivAt_const μ (1 : ℝ)).sub hd1).const_mul 2 |>.div_const n2).sub
      (((hasDerivAt_const μ (1 : ℝ)).sub hd2).const_mul 2 |>.div_const (n2 + 1))
  have hpow_eq : μ ^ (n2 + 1 - 1) = μ ^ (n2 - 1) * μ := by
    rw [show n2 + 1 - 1 = (n2 - 1) + 1 by ring, Real.rpow_add hμ, Real.rpow_one]
  exact hcomb.congr_deriv (by rw [hpow_eq]; field_simp [hn2_ne, hn2p1_ne]; ring)

private lemma quadRadicand_nonneg {n2 μ : ℝ} (hn2 : 0 < n2) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    0 ≤ quadRadicand n2 μ := by
  by_cases h0 : μ = 0
  · subst h0
    unfold quadRadicand
    rw [Real.zero_rpow (ne_of_gt hn2), Real.zero_rpow (ne_of_gt (by linarith))]
    have hnum : 2 / n2 - 2 / (n2 + 1) = 2 / (n2 * (n2 + 1)) := by
      field_simp [ne_of_gt hn2, ne_of_gt (show 0 < n2 + 1 by linarith)]
      ring
    linarith [show (0 : ℝ) < 2 / (n2 * (n2 + 1)) by positivity]
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm h0)
    have hcont : ContinuousOn (quadRadicand n2) (Set.Icc μ 1) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hμ_pos hx.1
      exact (quadRadicand_hasDerivAt hn2 hx_pos).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (quadRadicand n2) (interior (Set.Icc μ 1)) := by
      intro x hx
      rw [interior_Icc] at hx
      exact (quadRadicand_hasDerivAt hn2 (lt_trans hμ_pos hx.1)).differentiableAt.differentiableWithinAt
    have hanti : AntitoneOn (quadRadicand n2) (Set.Icc μ 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc μ 1) hcont hdiff
      intro x hx
      rw [interior_Icc] at hx
      rw [(quadRadicand_hasDerivAt hn2 (lt_trans hμ_pos hx.1)).deriv]
      have hxp : 0 < x ^ (n2 - 1) := Real.rpow_pos_of_pos (lt_trans hμ_pos hx.1) _
      nlinarith [hx.2]
    have h1 : quadRadicand n2 1 = 0 := by
      unfold quadRadicand
      simp
    have hge := hanti ⟨le_refl μ, hμ1⟩ ⟨hμ1, le_refl 1⟩ hμ1
    linarith

private lemma quadRadicand_le_sq_of_ge_one {n2 μ : ℝ} (hn2 : 1 ≤ n2) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    quadRadicand n2 μ ≤ (1 - μ) ^ 2 := by
  have hn2_pos : 0 < n2 := by linarith
  by_cases h0 : μ = 0
  · subst h0
    unfold quadRadicand
    rw [Real.zero_rpow (ne_of_gt hn2_pos), Real.zero_rpow (ne_of_gt (by linarith))]
    have hnum : 2 * (1 - 0) / n2 - 2 * (1 - 0) / (n2 + 1) = 2 / (n2 * (n2 + 1)) := by
      field_simp [ne_of_gt hn2_pos, ne_of_gt (show 0 < n2 + 1 by linarith)]
      ring
    rw [hnum]
    have hden : (2 : ℝ) ≤ n2 * (n2 + 1) := by nlinarith
    have hdiv : 2 / (n2 * (n2 + 1)) ≤ 1 := (div_le_one (by positivity)).mpr hden
    linarith
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm h0)
    let φ : ℝ → ℝ := fun x => (1 - x) ^ 2 - quadRadicand n2 x
    have hφ_deriv : ∀ x, 0 < x → HasDerivAt φ (-2 * (1 - x) * (1 - x ^ (n2 - 1))) x := by
      intro x hx
      have hd_sq : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (-2 * (1 - x)) x :=
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2).congr_deriv (by simp)
      exact (hd_sq.sub (quadRadicand_hasDerivAt hn2_pos hx)).congr_deriv (by ring)
    have hcont : ContinuousOn φ (Set.Icc μ 1) := by
      intro x hx
      exact (hφ_deriv x (lt_of_lt_of_le hμ_pos hx.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (interior (Set.Icc μ 1)) := by
      intro x hx
      rw [interior_Icc] at hx
      exact (hφ_deriv x (lt_trans hμ_pos hx.1)).differentiableAt.differentiableWithinAt
    have hanti : AntitoneOn φ (Set.Icc μ 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc μ 1) hcont hdiff
      intro x hx
      rw [interior_Icc] at hx
      rw [(hφ_deriv x (lt_trans hμ_pos hx.1)).deriv]
      have hpow_le : x ^ (n2 - 1) ≤ 1 :=
        Real.rpow_le_one (le_of_lt (lt_trans hμ_pos hx.1)) (le_of_lt hx.2) (by linarith)
      nlinarith [hx.2]
    have hφ1 : φ 1 = 0 := by
      dsimp only [φ, quadRadicand]
      simp
    have hge := hanti ⟨le_refl μ, hμ1⟩ ⟨hμ1, le_refl 1⟩ hμ1
    dsimp only [φ] at hge hφ1
    linarith

private lemma quadRadicand_gt_sq_of_lt_one {n2 : ℝ} (hn2_pos : 0 < n2) (hn2_lt : n2 < 1) :
    ((1 : ℝ) / 2) ^ 2 < quadRadicand n2 (1 / 2) := by
  let ψ : ℝ → ℝ := fun x => quadRadicand n2 x - (1 - x) ^ 2
  have hψ_deriv : ∀ x, 0 < x → HasDerivAt ψ (-2 * (1 - x) * (x ^ (n2 - 1) - 1)) x := by
    intro x hx
    have hd_sq : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (-2 * (1 - x)) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2).congr_deriv (by simp)
    exact ((quadRadicand_hasDerivAt hn2_pos hx).sub hd_sq).congr_deriv (by ring)
  have hcont : ContinuousOn ψ (Set.Icc ((1 : ℝ) / 2) 1) := by
    intro x hx
    exact (hψ_deriv x (lt_of_lt_of_le (by norm_num) hx.1)).continuousAt.continuousWithinAt
  have hstrict : StrictAntiOn ψ (Set.Icc ((1 : ℝ) / 2) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ((1 : ℝ) / 2) 1) hcont
    intro x hx
    rw [interior_Icc] at hx
    have hx_pos : 0 < x := lt_trans (by norm_num) hx.1
    rw [(hψ_deriv x hx_pos).deriv]
    have hpow_gt : 1 < x ^ (n2 - 1) := by
      have h1 : x ^ (1 - n2) < 1 := Real.rpow_lt_one (le_of_lt hx_pos) hx.2 (by linarith)
      have hpos : 0 < x ^ (1 - n2) := Real.rpow_pos_of_pos hx_pos _
      have hinv : x ^ (n2 - 1) = (x ^ (1 - n2))⁻¹ := by
        rw [show n2 - 1 = -(1 - n2) by ring, Real.rpow_neg (le_of_lt hx_pos)]
      rw [hinv]
      exact (one_lt_inv₀ hpos).mpr h1
    nlinarith [hx.2]
  have hψ1 : ψ 1 = 0 := by
    dsimp only [ψ, quadRadicand]
    simp
  have hgt := hstrict (by norm_num : (1 : ℝ) / 2 ∈ Set.Icc ((1 : ℝ) / 2) 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc ((1 : ℝ) / 2) 1) (by norm_num)
  dsimp only [ψ] at hgt hψ1
  linarith

/-! ### Suite 1: General Self-Assembly Moment ODEs, Conservation & Nondimensionalization -/

/-- **Suite 1 (Eqs. 1, 10, 11, Sec. 2.1, Sec. 4.1-4.2 & Erratum 3 Part B2)**:
    Proves strict positivity of `kappa` and `epsParam` (refuting line 329's typo `eps << 0`),
    exact monomer-fibril mass conservation, positivity/strict monotonicity of fibril ends and mass,
    exact chain-rule nondimensionalization to Eqs. (11a-b), and the factor-of-2 inconsistency in
    `Pi = 2 k_+ P / kappa` under the fibril-end elongation convention `alpha_e = k_+ m`. -/
theorem solution_moment_odes_conservation_and_nondim
    (mod : SelfAssemblyModel) :
    (0 < kappa mod ∧ kappa mod ^ 2 = mod.αe mod.mTot * mod.α2 mod.mTot ∧ 0 < epsParam mod) ∧
    (∀ (P M m : ℝ → ℝ) (t : ℝ),
      (∀ s, M s + m s = mod.mTot) →
      HasDerivAt M (momentRHS_M mod (m t) (P t)) t →
      HasDerivAt m (-(mod.αe (m t) * P t)) t ∧ HasDerivAt (fun s => M s + m s) 0 t) ∧
    (∀ (t m Mass P : ℝ),
      0 < mod.α1 t m → 0 < mod.α2 m → 0 < mod.αe m → 0 ≤ Mass → 0 < P →
      0 < momentRHS_P mod t m Mass ∧ 0 < momentRHS_M mod m P) ∧
    (∀ (P M m : ℝ → ℝ) (τ : ℝ),
      (∀ s, M s + m s = mod.mTot) →
      HasDerivAt P (momentRHS_P mod (τ / kappa mod) (m (τ / kappa mod)) (M (τ / kappa mod)))
        (τ / kappa mod) →
      HasDerivAt M (momentRHS_M mod (m (τ / kappa mod)) (P (τ / kappa mod))) (τ / kappa mod) →
      let μ : ℝ → ℝ := fun u => m (u / kappa mod) / mod.mTot
      let Pi : ℝ → ℝ := fun u => mod.αe mod.mTot * P (u / kappa mod) / (mod.mTot * kappa mod)
      HasDerivAt Pi (nondimRHS_Pi mod τ (μ τ)) τ ∧
      HasDerivAt μ (nondimRHS_mu mod (μ τ) (Pi τ)) τ) ∧
    (∀ (kPlus κ mTot μ P : ℝ),
      0 < kPlus → 0 < κ → 0 < mTot → 0 < μ → 0 < P →
      piEndPrintedEq8 kPlus κ P = 2 * piEndExact kPlus κ P ∧
      -(kPlus * (mTot * μ) * P) / (mTot * κ) = -(μ * piEndExact kPlus κ P) ∧
      -(kPlus * (mTot * μ) * P) / (mTot * κ) = -((1 / 2) * (μ * piEndPrintedEq8 kPlus κ P)) ∧
      -(kPlus * (mTot * μ) * P) / (mTot * κ) ≠ -(μ * piEndPrintedEq8 kPlus κ P)) := by
  have hprod_pos : 0 < mod.αe mod.mTot * mod.α2 mod.mTot :=
    mul_pos mod.αe_tot_pos mod.α2_tot_pos
  have hκ_pos : 0 < kappa mod := Real.sqrt_pos.mpr hprod_pos
  have hκ_sq : kappa mod ^ 2 = mod.αe mod.mTot * mod.α2 mod.mTot :=
    Real.sq_sqrt (le_of_lt hprod_pos)
  have hε_pos : 0 < epsParam mod := by
    unfold epsParam
    exact div_pos mod.α1_zero_pos (mul_pos (mul_pos (by norm_num) mod.mTot_pos) mod.α2_tot_pos)
  refine ⟨⟨hκ_pos, hκ_sq, hε_pos⟩, ?_, ?_, ?_, ?_⟩
  · intro P M m t hcons hM
    have hm_eq : m = fun s => mod.mTot - M s := by
      funext s
      linarith [hcons s]
    have hm_deriv : HasDerivAt m (-(mod.αe (m t) * P t)) t := by
      have hmt : m t = mod.mTot - M t := by linarith [hcons t]
      rw [hm_eq]
      exact ((hasDerivAt_const t mod.mTot).sub hM).congr_deriv
        (by unfold momentRHS_M; rw [hmt]; ring)
    have hsum_deriv : HasDerivAt (fun s => M s + m s) 0 t :=
      (hM.add hm_deriv).congr_deriv (by unfold momentRHS_M; ring)
    exact ⟨hm_deriv, hsum_deriv⟩
  · intro t m Mass P h1 h2 he hMass hP
    unfold momentRHS_P momentRHS_M
    exact ⟨by nlinarith, mul_pos he hP⟩
  · intro P M m τ hcons hP hM μ Pi
    have hκ_ne : kappa mod ≠ 0 := ne_of_gt hκ_pos
    have hmTot_ne : mod.mTot ≠ 0 := ne_of_gt mod.mTot_pos
    have hα1_ne : mod.α1 0 mod.mTot ≠ 0 := ne_of_gt mod.α1_zero_pos
    have hα2_ne : mod.α2 mod.mTot ≠ 0 := ne_of_gt mod.α2_tot_pos
    have hαe_ne : mod.αe mod.mTot ≠ 0 := ne_of_gt mod.αe_tot_pos
    have hlin : HasDerivAt (fun u : ℝ => u / kappa mod) (1 / kappa mod) τ := by
      simpa using (hasDerivAt_id τ).div_const (kappa mod)
    have hP_comp : HasDerivAt (fun u => P (u / kappa mod))
        (momentRHS_P mod (τ / kappa mod) (m (τ / kappa mod)) (M (τ / kappa mod)) *
          (1 / kappa mod)) τ := hP.comp τ hlin
    have hPi_deriv : HasDerivAt Pi (nondimRHS_Pi mod τ (μ τ)) τ := by
      refine ((hP_comp.const_mul (mod.αe mod.mTot)).div_const (mod.mTot * kappa mod)).congr_deriv ?_
      unfold nondimRHS_Pi epsParam momentRHS_P
      dsimp only [μ]
      have hm_eq : mod.mTot * (m (τ / kappa mod) / mod.mTot) = m (τ / kappa mod) :=
        mul_div_cancel₀ _ hmTot_ne
      have hM_eq : M (τ / kappa mod) = mod.mTot * (1 - m (τ / kappa mod) / mod.mTot) := by
        have h := hcons (τ / kappa mod)
        field_simp [hmTot_ne]
        linarith
      rw [hm_eq, hM_eq]
      field_simp [hκ_ne, hmTot_ne, hα1_ne, hα2_ne, hαe_ne]
      rw [hκ_sq]
      ring
    have hm_at : HasDerivAt m (-(mod.αe (m (τ / kappa mod)) * P (τ / kappa mod)))
        (τ / kappa mod) := by
      have hm_eq : m = fun s => mod.mTot - M s := by
        funext s
        linarith [hcons s]
      have hmt : m (τ / kappa mod) = mod.mTot - M (τ / kappa mod) := by
        linarith [hcons (τ / kappa mod)]
      rw [hm_eq]
      exact ((hasDerivAt_const (τ / kappa mod) mod.mTot).sub hM).congr_deriv
        (by unfold momentRHS_M; rw [hmt]; ring)
    have hμ_deriv : HasDerivAt μ (nondimRHS_mu mod (μ τ) (Pi τ)) τ := by
      refine ((hm_at.comp τ hlin).div_const mod.mTot).congr_deriv ?_
      unfold nondimRHS_mu
      dsimp only [μ, Pi]
      have hm_eq : mod.mTot * (m (τ / kappa mod) / mod.mTot) = m (τ / kappa mod) :=
        mul_div_cancel₀ _ hmTot_ne
      rw [hm_eq]
      field_simp [hκ_ne, hmTot_ne, hαe_ne]
    exact ⟨hPi_deriv, hμ_deriv⟩
  · intro kPlus κ mTot μ P hkPlus hκ hmTot hμ hP
    unfold piEndExact piEndPrintedEq8
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ
    have hmTot_ne : mTot ≠ 0 := ne_of_gt hmTot
    have h1 : 2 * kPlus * P / κ = 2 * (kPlus * P / κ) := by ring
    have h2 : -(kPlus * (mTot * μ) * P) / (mTot * κ) = -(μ * (kPlus * P / κ)) := by
      field_simp [hκ_ne, hmTot_ne]
    have h3 : -(kPlus * (mTot * μ) * P) / (mTot * κ) = -((1 / 2) * (μ * (2 * kPlus * P / κ))) := by
      field_simp [hκ_ne, hmTot_ne]
    have h4 : -(kPlus * (mTot * μ) * P) / (mTot * κ) ≠ -(μ * (2 * kPlus * P / κ)) := by
      rw [h2, h1]
      have hpos : 0 < μ * (kPlus * P / κ) := by positivity
      linarith
    exact ⟨h1, h2, h3, h4⟩

/-! ### Suite 2: Exact First Integral, Quadrature Hill Dichotomy & Verbatim Errata 2 and 5 -/

/-- **Suite 2 (SI Eqs. S8-S22 & Verbatim Errata 2 and 5)**:
    Proves exact Hamiltonian conservation along Eqs. (S8), exact repaired first integral (Eq. S10),
    Verbatim Erratum 2 (omitting `-mu^{n_c}` in printed SI Eq. S10 violates both the initial
    condition and ODE Eq. S9), the sharp quadrature hill dichotomy `f_{n_2}(mu) <= 1/4 iff n_2 >= 1`
    refuting SI line 804's unqualified `<= 1/4` bound for fragmentation `n_2 = 0` and `0 < n_2 < 1`
    (Verbatim Erratum 5), and the exact `< 6%` matching-exponent comparison (SI line 821). -/
theorem solution_first_integral_quadrature_and_errata2_5 :
    (∀ (ε nc n2 : ℝ) (μ Pi : ℝ → ℝ) (τ : ℝ),
      0 < nc → 0 < n2 → 0 < μ τ →
      HasDerivAt Pi (elemRHS_Pi ε nc n2 (μ τ)) τ →
      HasDerivAt μ (elemRHS_mu (μ τ) (Pi τ)) τ →
      HasDerivAt (fun s => elemHamiltonian ε nc n2 (μ s) (Pi s)) 0 τ) ∧
    (∀ (ε nc n2 δ p μ : ℝ),
      0 < nc → 0 < n2 → 0 < μ →
      firstIntSqExact ε nc n2 δ p (1 - δ) = p ^ 2 ∧
      HasDerivAt (firstIntSqExact ε nc n2 δ p)
        (2 * (-2 * ε * μ ^ (nc - 1) - μ ^ (n2 - 1) * (1 - μ))) μ ∧
      firstIntSqExact 0 nc n2 0 0 0 = 2 / (n2 * (n2 + 1))) ∧
    (∀ (ε nc n2 δ p μ : ℝ),
      0 < ε → 0 < nc → 0 < n2 → δ < 1 → 0 < μ →
      firstIntSqPrintedS10 ε nc n2 δ p (1 - δ) - p ^ 2 = (4 * ε / nc) * (1 - δ) ^ nc ∧
      0 < firstIntSqPrintedS10 ε nc n2 δ p (1 - δ) - p ^ 2 ∧
      HasDerivAt (firstIntSqPrintedS10 ε nc n2 δ p) (-2 * μ ^ (n2 - 1) * (1 - μ)) μ ∧
      (-2 * μ ^ (n2 - 1) * (1 - μ)) -
        2 * (-2 * ε * μ ^ (nc - 1) - μ ^ (n2 - 1) * (1 - μ)) = 4 * ε * μ ^ (nc - 1) ∧
      0 < 4 * ε * μ ^ (nc - 1)) ∧
    (∀ (n2 μ : ℝ), 1 ≤ n2 → 0 ≤ μ → μ ≤ 1 →
      (quadHill 1 μ = μ * (1 - μ) ∧ quadHill 1 (1 / 2) = 1 / 4) ∧
      0 ≤ quadRadicand n2 μ ∧ quadHill n2 μ ≤ μ * (1 - μ) ∧ quadHill n2 μ ≤ 1 / 4) ∧
    (1 / 4 < quadHillFrag (1 / 2) ∧
      ∀ (n2 : ℝ), 0 < n2 → n2 < 1 → 1 / 4 < quadHill n2 (1 / 2)) ∧
    ((c1MatchZero 1 = c1MatchOne 1 ∧ c1MatchOne 1 = 1) ∧
      ∀ (n2 : ℝ), 1 < n2 →
        c1MatchZero n2 < c1MatchOne n2 ∧
        2 * Real.sqrt 2 / 3 < c1MatchZero n2 / c1MatchOne n2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε nc n2 μ Pi τ hnc hn2 hμ_pos hPi hμ
    have hnc_ne : nc ≠ 0 := ne_of_gt hnc
    have hn2_ne : n2 ≠ 0 := ne_of_gt hn2
    have hn2p1_ne : n2 + 1 ≠ 0 := ne_of_gt (by linarith)
    have hPi2 : HasDerivAt (fun s => Pi s ^ 2) (2 * Pi τ * elemRHS_Pi ε nc n2 (μ τ)) τ :=
      (hPi.pow 2).congr_deriv (by ring)
    have hμ_nc : HasDerivAt (fun s => (μ s) ^ nc)
        (nc * (μ τ) ^ (nc - 1) * elemRHS_mu (μ τ) (Pi τ)) τ :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hμ_pos))).comp τ hμ
    have hμ_n2 : HasDerivAt (fun s => (μ s) ^ n2)
        (n2 * (μ τ) ^ (n2 - 1) * elemRHS_mu (μ τ) (Pi τ)) τ :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hμ_pos))).comp τ hμ
    have hμ_n2p1 : HasDerivAt (fun s => (μ s) ^ (n2 + 1))
        ((n2 + 1) * (μ τ) ^ (n2 + 1 - 1) * elemRHS_mu (μ τ) (Pi τ)) τ :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hμ_pos))).comp τ hμ
    have hH := ((hPi2.add (hμ_nc.const_mul (4 * ε / nc))).add
      (hμ_n2.const_mul (2 / n2))).sub (hμ_n2p1.const_mul (2 / (n2 + 1)))
    refine hH.congr_deriv ?_
    unfold elemRHS_Pi elemRHS_mu
    have hp1 : (μ τ) ^ (nc - 1) * μ τ = (μ τ) ^ nc := by
      rw [← Real.rpow_add_one (ne_of_gt hμ_pos)]
      congr 1; ring
    have hp2 : (μ τ) ^ (n2 - 1) * μ τ = (μ τ) ^ n2 := by
      rw [← Real.rpow_add_one (ne_of_gt hμ_pos)]
      congr 1; ring
    have hp3 : (μ τ) ^ (n2 + 1 - 1) = (μ τ) ^ n2 := by
      congr 1; ring
    rw [hp3, ← hp1, ← hp2]
    field_simp [hnc_ne, hn2_ne, hn2p1_ne]
    ring
  · intro ε nc n2 δ p μ hnc hn2 hμ
    have hnc_ne : nc ≠ 0 := ne_of_gt hnc
    have hn2_ne : n2 ≠ 0 := ne_of_gt hn2
    have hn2p1_ne : n2 + 1 ≠ 0 := ne_of_gt (by linarith)
    have hIC : firstIntSqExact ε nc n2 δ p (1 - δ) = p ^ 2 := by
      unfold firstIntSqExact
      ring
    have hd_nc : HasDerivAt (fun x : ℝ => x ^ nc) (nc * μ ^ (nc - 1)) μ :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hμ))
    have hd_n2 : HasDerivAt (fun x : ℝ => x ^ n2) (n2 * μ ^ (n2 - 1)) μ :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hμ))
    have hd_n2p1 : HasDerivAt (fun x : ℝ => x ^ (n2 + 1)) ((n2 + 1) * μ ^ (n2 + 1 - 1)) μ :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hμ))
    have hderiv : HasDerivAt (firstIntSqExact ε nc n2 δ p)
        (2 * (-2 * ε * μ ^ (nc - 1) - μ ^ (n2 - 1) * (1 - μ))) μ := by
      have h : HasDerivAt (firstIntSqExact ε nc n2 δ p)
          (0 + (4 * ε / nc) * (0 - nc * μ ^ (nc - 1)) +
            2 * (0 - n2 * μ ^ (n2 - 1)) / n2 -
            2 * (0 - (n2 + 1) * μ ^ (n2 + 1 - 1)) / (n2 + 1)) μ :=
        (((hasDerivAt_const μ (p ^ 2)).add
          (((hasDerivAt_const μ ((1 - δ) ^ nc)).sub hd_nc).const_mul (4 * ε / nc))).add
          ((((hasDerivAt_const μ ((1 - δ) ^ n2)).sub hd_n2).const_mul 2).div_const n2)).sub
          ((((hasDerivAt_const μ ((1 - δ) ^ (n2 + 1))).sub hd_n2p1).const_mul 2).div_const (n2 + 1))
      refine h.congr_deriv ?_
      have hpow : μ ^ (n2 + 1 - 1) = μ ^ (n2 - 1) * μ := by
        rw [show n2 + 1 - 1 = (n2 - 1) + 1 by ring, Real.rpow_add hμ, Real.rpow_one]
      rw [hpow]
      field_simp [hnc_ne, hn2_ne, hn2p1_ne]
      ring
    have hlim : firstIntSqExact 0 nc n2 0 0 0 = 2 / (n2 * (n2 + 1)) := by
      unfold firstIntSqExact
      rw [sub_zero, Real.one_rpow, Real.one_rpow, Real.one_rpow,
        Real.zero_rpow hnc_ne, Real.zero_rpow hn2_ne, Real.zero_rpow hn2p1_ne]
      field_simp [hn2_ne, hn2p1_ne]
      ring
    exact ⟨hIC, hderiv, hlim⟩
  · intro ε nc n2 δ p μ hε hnc hn2 hδ hμ
    have hn2_ne : n2 ≠ 0 := ne_of_gt hn2
    have hn2p1_ne : n2 + 1 ≠ 0 := ne_of_gt (by linarith)
    have hIC_diff : firstIntSqPrintedS10 ε nc n2 δ p (1 - δ) - p ^ 2 =
        (4 * ε / nc) * (1 - δ) ^ nc := by
      unfold firstIntSqPrintedS10
      ring
    have hIC_pos : 0 < firstIntSqPrintedS10 ε nc n2 δ p (1 - δ) - p ^ 2 := by
      rw [hIC_diff]
      have h1d : 0 < 1 - δ := by linarith
      exact mul_pos (div_pos (by linarith) hnc) (Real.rpow_pos_of_pos h1d nc)
    have hd_n2 : HasDerivAt (fun x : ℝ => x ^ n2) (n2 * μ ^ (n2 - 1)) μ :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hμ))
    have hd_n2p1 : HasDerivAt (fun x : ℝ => x ^ (n2 + 1)) ((n2 + 1) * μ ^ (n2 + 1 - 1)) μ :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hμ))
    have hderiv_err : HasDerivAt (firstIntSqPrintedS10 ε nc n2 δ p)
        (-2 * μ ^ (n2 - 1) * (1 - μ)) μ := by
      have h : HasDerivAt (firstIntSqPrintedS10 ε nc n2 δ p)
          (0 + 0 + 2 * (0 - n2 * μ ^ (n2 - 1)) / n2 -
            2 * (0 - (n2 + 1) * μ ^ (n2 + 1 - 1)) / (n2 + 1)) μ :=
        (((hasDerivAt_const μ (p ^ 2)).add
          (hasDerivAt_const μ ((4 * ε / nc) * (1 - δ) ^ nc))).add
          ((((hasDerivAt_const μ ((1 - δ) ^ n2)).sub hd_n2).const_mul 2).div_const n2)).sub
          ((((hasDerivAt_const μ ((1 - δ) ^ (n2 + 1))).sub hd_n2p1).const_mul 2).div_const (n2 + 1))
      refine h.congr_deriv ?_
      have hpow : μ ^ (n2 + 1 - 1) = μ ^ (n2 - 1) * μ := by
        rw [show n2 + 1 - 1 = (n2 - 1) + 1 by ring, Real.rpow_add hμ, Real.rpow_one]
      rw [hpow]
      field_simp [hn2_ne, hn2p1_ne]
      ring
    have hgap : (-2 * μ ^ (n2 - 1) * (1 - μ)) -
        2 * (-2 * ε * μ ^ (nc - 1) - μ ^ (n2 - 1) * (1 - μ)) = 4 * ε * μ ^ (nc - 1) := by
      ring
    have hgap_pos : 0 < 4 * ε * μ ^ (nc - 1) :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos hμ _)
    exact ⟨hIC_diff, hIC_pos, hderiv_err, hgap, hgap_pos⟩
  · intro n2 μ hn2 hμ0 hμ1
    have hrad1 : ∀ x, 0 ≤ x → x ≤ 1 → quadHill 1 x = x * (1 - x) := by
      intro x hx0 hx1
      unfold quadHill quadRadicand
      have hrad : 2 * (1 - x ^ (1 : ℝ)) / 1 - 2 * (1 - x ^ ((1 : ℝ) + 1)) / (1 + 1) =
          (1 - x) ^ 2 := by
        rw [Real.rpow_one, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
        ring
      rw [hrad, Real.sqrt_sq (by linarith)]
    have hhill1 : quadHill 1 μ = μ * (1 - μ) := hrad1 μ hμ0 hμ1
    have hhill1_half : quadHill 1 (1 / 2) = 1 / 4 := by
      rw [hrad1 (1 / 2) (by norm_num) (by norm_num)]
      norm_num
    have hnn : 0 ≤ quadRadicand n2 μ := quadRadicand_nonneg (by linarith) hμ0 hμ1
    have hle_sq : quadRadicand n2 μ ≤ (1 - μ) ^ 2 := quadRadicand_le_sq_of_ge_one hn2 hμ0 hμ1
    have hsqrt_le : Real.sqrt (quadRadicand n2 μ) ≤ 1 - μ := by
      calc
        Real.sqrt (quadRadicand n2 μ) ≤ Real.sqrt ((1 - μ) ^ 2) := Real.sqrt_le_sqrt hle_sq
        _ = 1 - μ := Real.sqrt_sq (by linarith)
    have hhill_le : quadHill n2 μ ≤ μ * (1 - μ) := by
      unfold quadHill
      exact mul_le_mul_of_nonneg_left hsqrt_le hμ0
    have hq_le : quadHill n2 μ ≤ 1 / 4 := by
      nlinarith [sq_nonneg (μ - 1 / 2)]
    exact ⟨⟨hhill1, hhill1_half⟩, hnn, hhill_le, hq_le⟩
  · constructor
    · unfold quadHillFrag quadRadicandFrag
      have hlog_inv : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      rw [hlog_inv]
      have hgt : (1 : ℝ) / 4 < -2 * -Real.log 2 - 2 * (1 - 1 / 2) := by
        linarith [five_eighths_lt_log_two]
      have hsqrt_gt : (1 : ℝ) / 2 < Real.sqrt (-2 * -Real.log 2 - 2 * (1 - 1 / 2)) := by
        calc
          (1 : ℝ) / 2 = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ < Real.sqrt (-2 * -Real.log 2 - 2 * (1 - 1 / 2)) :=
            Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      linarith
    · intro n2 hn2_pos hn2_lt
      unfold quadHill
      have hgt := quadRadicand_gt_sq_of_lt_one hn2_pos hn2_lt
      have hsqrt_gt : (1 : ℝ) / 2 < Real.sqrt (quadRadicand n2 (1 / 2)) := by
        calc
          (1 : ℝ) / 2 = Real.sqrt (((1 : ℝ) / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ < Real.sqrt (quadRadicand n2 (1 / 2)) := Real.sqrt_lt_sqrt (by norm_num) hgt
      linarith
  · constructor
    · unfold c1MatchZero c1MatchOne
      norm_num
    · intro n2 hn2
      unfold c1MatchZero c1MatchOne
      have hden_pos : 0 < 2 * n2 + 1 := by linarith
      have hprod_pos : 0 < n2 * (n2 + 1) := by positivity
      have hsq_lt : 2 / (n2 * (n2 + 1)) < (3 / (2 * n2 + 1)) ^ 2 := by
        rw [div_pow, div_lt_div_iff₀ hprod_pos (sq_pos_of_pos hden_pos)]
        nlinarith
      have hlt : Real.sqrt (2 / (n2 * (n2 + 1))) < 3 / (2 * n2 + 1) := by
        calc
          Real.sqrt (2 / (n2 * (n2 + 1))) < Real.sqrt ((3 / (2 * n2 + 1)) ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) hsq_lt
          _ = 3 / (2 * n2 + 1) := Real.sqrt_sq (by positivity)
      have hratio_gt : 2 * Real.sqrt 2 / 3 <
          Real.sqrt (2 / (n2 * (n2 + 1))) / (3 / (2 * n2 + 1)) := by
        have hLHS_pos : 0 ≤ 2 * Real.sqrt 2 / 3 := by positivity
        have hRHS_pos : 0 ≤ Real.sqrt (2 / (n2 * (n2 + 1))) / (3 / (2 * n2 + 1)) := by positivity
        have hsq_gt : (2 * Real.sqrt 2 / 3) ^ 2 <
            (Real.sqrt (2 / (n2 * (n2 + 1))) / (3 / (2 * n2 + 1))) ^ 2 := by
          rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            Real.sq_sqrt (by positivity : 0 ≤ 2 / (n2 * (n2 + 1)))]
          have hsimp : (2 / (n2 * (n2 + 1))) / (3 / (2 * n2 + 1)) ^ 2 =
              2 * (2 * n2 + 1) ^ 2 / (9 * (n2 * (n2 + 1))) := by
            field_simp [ne_of_gt hprod_pos, ne_of_gt hden_pos]
            norm_num
          rw [hsimp]
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        nlinarith [sq_nonneg (2 * Real.sqrt 2 / 3 -
          Real.sqrt (2 / (n2 * (n2 + 1))) / (3 / (2 * n2 + 1)))]
      exact ⟨hlt, hratio_gt⟩

/-! ### Suite 3: Perturbation Series, Asymptotic Lie Symmetry & 2nd-Order Matching -/

/-- **Suite 3 (Eqs. 12-17, SI Eqs. S14, S27-S41 & Verbatim Erratum 1b)**:
    Proves exact 1st-order linearized ODE satisfaction and strict monomer depletion, exact
    infinitesimal annihilation and finite-flow invariance under the asymptotic Lie symmetry
    generator `X`, exact 2nd-order leading particular integral `mu^(2)_lead`, exact 2nd-order
    Taylor coefficients of the special reference solution, exact algebraic equivalence yielding
    `c_1 = 3 / (2 n_2' + 1)`, and Verbatim Erratum 1b (sign flip in printed SI Eq. S36). -/
theorem solution_perturbation_and_asymptotic_lie_symmetry :
    (∀ (ε δ p τ : ℝ),
      HasDerivAt (piPert1 ε δ p) (2 * ε - muPert1 ε δ p τ) τ ∧
      HasDerivAt (muPert1 ε δ p) (-piPert1 ε δ p τ) τ ∧
      muPert1 ε δ p 0 = -δ ∧ piPert1 ε δ p 0 = p ∧
      (0 ≤ ε → 0 ≤ δ → 0 ≤ p → 0 < ε + δ + p → 0 < τ →
        muPert1 ε δ p τ < 0 ∧ 0 < piPert1 ε δ p τ)) ∧
    (∀ (s τ ε δ r : ℝ),
      HasDerivAt (fun ε' => muLinAsy s τ ε' δ) (-s * (Real.exp τ + Real.exp (-τ) - 2)) ε ∧
      HasDerivAt (fun δ' => muLinAsy s τ ε δ') (-s * Real.exp τ) δ ∧
      Real.exp τ * (-s * (Real.exp τ + Real.exp (-τ) - 2)) -
        (Real.exp τ + Real.exp (-τ) - 2) * (-s * Real.exp τ) = 0 ∧
      muLinAsy s τ (ε + r * Real.exp τ) (δ - r * (Real.exp τ + Real.exp (-τ) - 2)) =
        muLinAsy s τ ε δ ∧
      muLinAsy s τ 0 (ε * (Real.exp τ + Real.exp (-τ) - 2) / Real.exp τ) = muLinAsy s τ ε 0) ∧
    (∀ (q dα2 dαe τ : ℝ),
      HasDerivAt (muPert2Lead q dα2 dαe)
        ((2 * q ^ 2 / 3) * (dα2 + 2 * dαe) * Real.exp (2 * τ)) τ ∧
      HasDerivAt (fun u => (2 * q ^ 2 / 3) * (dα2 + 2 * dαe) * Real.exp (2 * u))
        (muPert2Lead q dα2 dαe τ + q ^ 2 * (dα2 + 2 * dαe) * Real.exp (2 * τ)) τ) ∧
    (∀ (c1 deltaT τ : ℝ), c1 ≠ 0 →
      let f : ℝ → ℝ := fun s => (1 + s * (deltaT * Real.exp τ / c1)) ^ (-c1)
      let f' : ℝ → ℝ := fun s => -(deltaT * Real.exp τ) * (1 + s * (deltaT * Real.exp τ / c1)) ^ (-c1 - 1)
      f 0 = 1 ∧
      HasDerivAt f (-(deltaT * Real.exp τ)) 0 ∧
      HasDerivAt f' (2 * ((c1 + 1) / (2 * c1)) * deltaT ^ 2 * Real.exp (2 * τ)) 0) ∧
    (∀ (c1 dα2 dαe : ℝ), c1 ≠ 0 → 2 * (dα2 + 2 * dαe - 2) + 1 ≠ 0 →
      ((c1 + 1) / (2 * c1) = (dα2 + 2 * dαe) / 3 ↔
        c1 = c1MatchOne (dα2 + 2 * dαe - 2))) ∧
    (∀ (s c1 u1 : ℝ),
      muAsy2PrintedS36 s c1 u1 - muAsy2Exact s c1 u1 = -2 * s * u1 ∧
      (0 < s → u1 < 0 → muAsy2Exact s c1 u1 < muAsy2PrintedS36 s c1 u1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε δ p τ
    have hd_exp : HasDerivAt Real.exp (Real.exp τ) τ := Real.hasDerivAt_exp τ
    have hd_nexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-τ)) τ :=
      ((Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)).congr_deriv (by ring)
    have hd_pi : HasDerivAt (piPert1 ε δ p) (2 * ε - muPert1 ε δ p τ) τ :=
      ((((hd_exp.sub hd_nexp).const_mul ε).add
        ((hd_exp.sub hd_nexp).const_mul (δ / 2))).add
        ((hd_exp.add hd_nexp).const_mul (p / 2))).congr_deriv (by unfold muPert1; ring)
    have hd_mu : HasDerivAt (muPert1 ε δ p) (-piPert1 ε δ p τ) τ :=
      (((((hd_exp.add hd_nexp).sub (hasDerivAt_const τ (2 : ℝ))).const_mul ε).add
        ((hd_exp.add hd_nexp).const_mul (δ / 2))).add
        ((hd_exp.sub hd_nexp).const_mul (p / 2))).neg.congr_deriv (by unfold piPert1; ring)
    have hmu0 : muPert1 ε δ p 0 = -δ := by
      unfold muPert1; simp; ring
    have hpi0 : piPert1 ε δ p 0 = p := by
      unfold piPert1; simp; ring
    refine ⟨hd_pi, hd_mu, hmu0, hpi0, ?_⟩
    intro hε hδ hp hsum hτ
    have he1 : 1 < Real.exp τ := Real.one_lt_exp_iff.mpr hτ
    have he2 : Real.exp (-τ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpos_e : 0 < Real.exp τ := Real.exp_pos τ
    have hpos_ne : 0 < Real.exp (-τ) := Real.exp_pos (-τ)
    have hcosh_sub : 0 < Real.exp τ + Real.exp (-τ) - 2 :=
      exp_add_exp_neg_sub_two_pos (ne_of_gt hτ)
    have hsinh : 0 < Real.exp τ - Real.exp (-τ) := by linarith
    have hcosh : 0 < Real.exp τ + Real.exp (-τ) := by linarith
    unfold muPert1 piPert1
    constructor
    · by_cases hεp : 0 < ε
      · nlinarith
      · by_cases hδp : 0 < δ
        · nlinarith
        · have hpp : 0 < p := by linarith
          nlinarith
    · by_cases hεp : 0 < ε
      · nlinarith
      · by_cases hδp : 0 < δ
        · nlinarith
        · have hpp : 0 < p := by linarith
          nlinarith
  · intro s τ ε δ r
    have hdε : HasDerivAt (fun ε' => muLinAsy s τ ε' δ)
        (-s * (Real.exp τ + Real.exp (-τ) - 2)) ε :=
      ((hasDerivAt_const ε (1 : ℝ)).sub
        ((((hasDerivAt_id ε).mul_const (Real.exp τ + Real.exp (-τ) - 2)).add
          (hasDerivAt_const ε (δ * Real.exp τ))).const_mul s)).congr_deriv (by ring)
    have hdδ : HasDerivAt (fun δ' => muLinAsy s τ ε δ') (-s * Real.exp τ) δ :=
      ((hasDerivAt_const δ (1 : ℝ)).sub
        (((hasDerivAt_const δ (ε * (Real.exp τ + Real.exp (-τ) - 2))).add
          ((hasDerivAt_id δ).mul_const (Real.exp τ))).const_mul s)).congr_deriv (by ring)
    have hann : Real.exp τ * (-s * (Real.exp τ + Real.exp (-τ) - 2)) -
        (Real.exp τ + Real.exp (-τ) - 2) * (-s * Real.exp τ) = 0 := by ring
    have hflow : muLinAsy s τ (ε + r * Real.exp τ)
        (δ - r * (Real.exp τ + Real.exp (-τ) - 2)) = muLinAsy s τ ε δ := by
      unfold muLinAsy; ring
    have hmap : muLinAsy s τ 0 (ε * (Real.exp τ + Real.exp (-τ) - 2) / Real.exp τ) =
        muLinAsy s τ ε 0 := by
      unfold muLinAsy
      have hexp_ne : Real.exp τ ≠ 0 := ne_of_gt (Real.exp_pos τ)
      field_simp [hexp_ne]
      ring
    exact ⟨hdε, hdδ, hann, hflow, hmap⟩
  · intro q dα2 dαe τ
    have hd_e2 : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (2 * Real.exp (2 * τ)) τ :=
      ((Real.hasDerivAt_exp (2 * τ)).comp τ ((hasDerivAt_id τ).const_mul 2)).congr_deriv (by ring)
    have hd1 : HasDerivAt (muPert2Lead q dα2 dαe)
        ((2 * q ^ 2 / 3) * (dα2 + 2 * dαe) * Real.exp (2 * τ)) τ :=
      (hd_e2.const_mul ((q ^ 2 / 3) * (dα2 + 2 * dαe))).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun u => (2 * q ^ 2 / 3) * (dα2 + 2 * dαe) * Real.exp (2 * u))
        (muPert2Lead q dα2 dαe τ + q ^ 2 * (dα2 + 2 * dαe) * Real.exp (2 * τ)) τ :=
      (hd_e2.const_mul ((2 * q ^ 2 / 3) * (dα2 + 2 * dαe))).congr_deriv
        (by unfold muPert2Lead; ring)
    exact ⟨hd1, hd2⟩
  · intro c1 deltaT τ hc1 f f'
    have hf0 : f 0 = 1 := by
      dsimp only [f]; simp
    have hlin : HasDerivAt (fun s : ℝ => 1 + s * (deltaT * Real.exp τ / c1))
        (deltaT * Real.exp τ / c1) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (deltaT * Real.exp τ / c1))).congr_deriv (by ring)
    have hval0 : (1 : ℝ) + 0 * (deltaT * Real.exp τ / c1) = 1 := by ring
    have hd_f : HasDerivAt f (-(deltaT * Real.exp τ)) 0 := by
      have hr : HasDerivAt (fun x : ℝ => x ^ (-c1))
          ((-c1) * (1 : ℝ) ^ (-c1 - 1)) (1 + 0 * (deltaT * Real.exp τ / c1)) := by
        rw [hval0]
        exact Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
      refine (hr.comp 0 hlin).congr_deriv ?_
      rw [Real.one_rpow]
      field_simp [hc1]
    have hd_f' : HasDerivAt f' (2 * ((c1 + 1) / (2 * c1)) * deltaT ^ 2 * Real.exp (2 * τ)) 0 := by
      have hr : HasDerivAt (fun x : ℝ => x ^ (-c1 - 1))
          ((-c1 - 1) * (1 : ℝ) ^ (-c1 - 1 - 1)) (1 + 0 * (deltaT * Real.exp τ / c1)) := by
        rw [hval0]
        exact Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
      refine ((hr.comp 0 hlin).const_mul (-(deltaT * Real.exp τ))).congr_deriv ?_
      rw [Real.one_rpow, show Real.exp (2 * τ) = Real.exp τ * Real.exp τ by
        rw [← Real.exp_add]; ring_nf]
      field_simp [hc1]
      ring
    exact ⟨hf0, hd_f, hd_f'⟩
  · intro c1 dα2 dαe hc1 hden
    unfold c1MatchOne
    constructor
    · intro h
      have h1 : 3 * (c1 + 1) = 2 * c1 * (dα2 + 2 * dαe) := by
        have h' := congr_arg (fun z => z * (6 * c1)) h
        field_simp [hc1] at h' ⊢
        linarith
      field_simp [hden]
      linarith
    · intro h
      rw [h]
      field_simp [hden]
      ring
  · intro s c1 u1
    unfold muAsy2PrintedS36 muAsy2Exact
    refine ⟨by ring, ?_⟩
    intro hs hu1
    nlinarith

/-! ### Suite 4: General Integrated Rate Law, Half-Time, Inflection Point & Verbatim Erratum 1a -/

/-- **Suite 4 (Eqs. 4, 15, 21, S20-S21, S55a & Verbatim Erratum 1a)**:
    Proves the exact nonlinear ODE of the special reference solution, global range `(0, 1)`,
    zero initial slope, strict monotonicity and asymptotic saturation `-> 1` of `fibrilMassFrac`,
    exact closed-form half-time `t_{1/2}` with strict `kappa`/`eps` monotonicity and logarithmic
    lower bound, exact asymmetric sigmoid inflection height `< 1 - e^{-1}`, and Verbatim Erratum 1a
    (the printed minus sign in SI Eq. S55a produces strictly negative fibril mass on `(0, t_*)`
    and finite-time explosion to `-infinity` as `t -> t_*^-`). -/
theorem solution_general_integrated_rate_law_and_erratum1 :
    (∀ (c1 B τ : ℝ), 0 < c1 → 0 < B →
      HasDerivAt (muRefSoln c1 B) (-approxHill c1 (muRefSoln c1 B τ)) τ ∧
      ∀ (δ : ℝ), 0 < δ → δ < 1 →
        0 < (1 - δ) ^ (-1 / c1) - 1 ∧ muRefSoln c1 ((1 - δ) ^ (-1 / c1) - 1) 0 = 1 - δ) ∧
    (∀ (ε c1 κ : ℝ), 0 < ε → 0 < c1 → 0 < κ →
      fibrilMassFrac ε c1 κ 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt (fibrilMassFrac ε c1 κ)
        (κ * ε * (Real.exp (κ * t) - Real.exp (-(κ * t))) *
          (1 + (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2)) ^ (-c1 - 1)) t) ∧
      (∀ t : ℝ, 0 < t → 0 < fibrilMassFrac ε c1 κ t ∧ fibrilMassFrac ε c1 κ t < 1) ∧
      StrictMonoOn (fibrilMassFrac ε c1 κ) (Set.Ici 0) ∧
      Tendsto (fibrilMassFrac ε c1 κ) atTop (nhds 1)) ∧
    (∀ (ε c1 κ : ℝ), 0 < ε → 0 < c1 → 0 < κ →
      0 < halfTime ε c1 κ ∧
      fibrilMassFrac ε c1 κ (halfTime ε c1 κ) = 1 / 2 ∧
      (1 / κ) * Real.log (c1 * ((2 : ℝ) ^ (1 / c1) - 1) / ε) < halfTime ε c1 κ ∧
      (∀ κ2 : ℝ, κ < κ2 → halfTime ε c1 κ2 < halfTime ε c1 κ) ∧
      (∀ ε2 : ℝ, ε < ε2 → halfTime ε2 c1 κ < halfTime ε c1 κ)) ∧
    (∀ (ε c1 κ : ℝ), 0 < ε → 0 < c1 → 0 < κ →
      let tInf := inflectionTimeAsy ε κ
      let g' : ℝ → ℝ := fun t => κ * ε * Real.exp (κ * t) *
        (1 + (ε / c1) * Real.exp (κ * t)) ^ (-c1 - 1)
      (∀ t : ℝ, HasDerivAt (fibrilMassFracAsy ε c1 κ) (g' t) t) ∧
      HasDerivAt g' 0 tInf ∧
      fibrilMassFracAsy ε c1 κ tInf = 1 - (1 + 1 / c1) ^ (-c1) ∧
      fibrilMassFracAsy ε 1 κ tInf = 1 / 2 ∧
      fibrilMassFracAsy ε 3 κ tInf = 37 / 64 ∧
      fibrilMassFracAsy ε c1 κ tInf < 1 - Real.exp (-1)) ∧
    (∀ (ε c1 κ : ℝ), 0 < ε → 0 < c1 → 0 < κ →
      let tStar := blowupTimePrintedS55a ε c1 κ
      0 < tStar ∧
      1 - (ε / c1) * (Real.exp (κ * tStar) + Real.exp (-(κ * tStar)) - 2) = 0 ∧
      (∀ t ∈ Set.Ioo 0 tStar, fibrilMassFracPrintedS55a ε c1 κ t < 0) ∧
      Tendsto (fibrilMassFracPrintedS55a ε c1 κ) (nhdsWithin tStar (Set.Iio tStar)) atBot) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c1 B τ hc1 hB
    have hbase_pos : 0 < 1 + B * Real.exp τ := by positivity
    have hbase_ne : 1 + B * Real.exp τ ≠ 0 := ne_of_gt hbase_pos
    have hlin : HasDerivAt (fun u : ℝ => 1 + B * Real.exp u) (B * Real.exp τ) τ :=
      ((hasDerivAt_const τ (1 : ℝ)).add ((Real.hasDerivAt_exp τ).const_mul B)).congr_deriv (by ring)
    have hd_ref : HasDerivAt (muRefSoln c1 B) (-approxHill c1 (muRefSoln c1 B τ)) τ := by
      have hr : HasDerivAt (fun x : ℝ => x ^ (-c1))
          ((-c1) * (1 + B * Real.exp τ) ^ (-c1 - 1)) (1 + B * Real.exp τ) :=
        Real.hasDerivAt_rpow_const (Or.inl hbase_ne)
      refine (hr.comp τ hlin).congr_deriv ?_
      unfold muRefSoln approxHill
      have h1 : ((1 + B * Real.exp τ) ^ (-c1)) ^ (1 / c1) = (1 + B * Real.exp τ) ^ (-1 : ℝ) := by
        rw [← Real.rpow_mul (le_of_lt hbase_pos)]
        congr 1
        field_simp [ne_of_gt hc1]
      rw [h1, Real.rpow_neg_one]
      have h2 : (1 + B * Real.exp τ) ^ (-c1 - 1) =
          (1 + B * Real.exp τ) ^ (-c1) * (1 + B * Real.exp τ)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hbase_pos, Real.rpow_neg_one]
      rw [h2]
      field_simp [hbase_ne]
      ring
    refine ⟨hd_ref, ?_⟩
    intro δ hδ0 hδ1
    have h1d_pos : 0 < 1 - δ := by linarith
    have h1d_lt : 1 - δ < 1 := by linarith
    have hpow_gt : 1 < (1 - δ) ^ (-1 / c1) := by
      have h1 : (1 - δ) ^ (1 / c1) < 1 := Real.rpow_lt_one (le_of_lt h1d_pos) h1d_lt (by positivity)
      have hpos : 0 < (1 - δ) ^ (1 / c1) := Real.rpow_pos_of_pos h1d_pos _
      rw [show (-1 : ℝ) / c1 = -(1 / c1) by ring, Real.rpow_neg (le_of_lt h1d_pos)]
      exact (one_lt_inv₀ hpos).mpr h1
    refine ⟨by linarith, ?_⟩
    unfold muRefSoln
    rw [Real.exp_zero, mul_one, add_sub_cancel]
    rw [← Real.rpow_mul (le_of_lt h1d_pos)]
    have hexp : (-1 / c1) * -c1 = 1 := by field_simp [ne_of_gt hc1]
    rw [hexp, Real.rpow_one]
  · intro ε c1 κ hε hc1 hκ
    have h0 : fibrilMassFrac ε c1 κ 0 = 0 := by
      unfold fibrilMassFrac
      simp only [mul_zero, neg_zero, Real.exp_zero]
      norm_num
    have hbase_ge : ∀ t : ℝ, 1 ≤ 1 + (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2) := by
      intro t
      have hnn := exp_add_exp_neg_sub_two_nonneg (κ * t)
      have hcoef : 0 ≤ ε / c1 := by positivity
      linarith [mul_nonneg hcoef hnn]
    have hderiv : ∀ t : ℝ, HasDerivAt (fibrilMassFrac ε c1 κ)
        (κ * ε * (Real.exp (κ * t) - Real.exp (-(κ * t))) *
          (1 + (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2)) ^ (-c1 - 1)) t := by
      intro t
      have hb_pos : 0 < 1 + (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2) :=
        lt_of_lt_of_le zero_lt_one (hbase_ge t)
      have hd1 : HasDerivAt (fun s : ℝ => Real.exp (κ * s)) (κ * Real.exp (κ * t)) t :=
        ((Real.hasDerivAt_exp (κ * t)).comp t ((hasDerivAt_id t).const_mul κ)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s : ℝ => Real.exp (-(κ * s))) (-κ * Real.exp (-(κ * t))) t := by
        have hneg : HasDerivAt (fun s : ℝ => -(κ * s)) (-κ) t :=
          (((hasDerivAt_id t).const_mul (-κ)).congr_of_eventuallyEq
            (Eventually.of_forall fun s => by simp)).congr_deriv (by ring)
        exact hneg.exp.congr_deriv (by ring)
      have hd_base : HasDerivAt
          (fun s : ℝ => 1 + (ε / c1) * (Real.exp (κ * s) + Real.exp (-(κ * s)) - 2))
          ((ε / c1) * (κ * Real.exp (κ * t) - κ * Real.exp (-(κ * t)))) t :=
        ((hasDerivAt_const t (1 : ℝ)).add
          (((hd1.add hd2).sub (hasDerivAt_const t (2 : ℝ))).const_mul (ε / c1))).congr_deriv (by ring)
      have hr : HasDerivAt (fun x : ℝ => x ^ (-c1))
          ((-c1) * (1 + (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2)) ^ (-c1 - 1))
          (1 + (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2)) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hb_pos))
      refine ((hasDerivAt_const t (1 : ℝ)).sub (hr.comp t hd_base)).congr_deriv ?_
      field_simp [ne_of_gt hc1]
      ring
    have hrange : ∀ t : ℝ, 0 < t → 0 < fibrilMassFrac ε c1 κ t ∧ fibrilMassFrac ε c1 κ t < 1 := by
      intro t ht
      unfold fibrilMassFrac
      have hpos_c : 0 < Real.exp (κ * t) + Real.exp (-(κ * t)) - 2 :=
        exp_add_exp_neg_sub_two_pos (ne_of_gt (mul_pos hκ ht))
      have hb_gt : 1 < 1 + (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2) := by
        have hmul : 0 < (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2) :=
          mul_pos (div_pos hε hc1) hpos_c
        linarith
      have hpow_pos : 0 < (1 + (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2)) ^ (-c1) :=
        Real.rpow_pos_of_pos (by linarith) (-c1)
      have hpow_lt : (1 + (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2)) ^ (-c1) < 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hb_gt hc1)
      exact ⟨by linarith, by linarith⟩
    have hmono : StrictMonoOn (fibrilMassFrac ε c1 κ) (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · intro t _
        exact (hderiv t).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ici, Set.mem_Ioi] at ht
        rw [(hderiv t).deriv]
        have he_gt : Real.exp (-(κ * t)) < Real.exp (κ * t) :=
          Real.exp_lt_exp.mpr (by nlinarith)
        have hb_pos : 0 < 1 + (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2) :=
          lt_of_lt_of_le zero_lt_one (hbase_ge t)
        exact mul_pos (mul_pos (mul_pos hκ hε) (by linarith)) (Real.rpow_pos_of_pos hb_pos _)
    have htend : Tendsto (fibrilMassFrac ε c1 κ) atTop (nhds 1) := by
      have hkt : Tendsto (fun t : ℝ => κ * t) atTop atTop :=
        Tendsto.const_mul_atTop hκ tendsto_id
      have hexp : Tendsto (fun t : ℝ => Real.exp (κ * t)) atTop atTop :=
        Real.tendsto_exp_atTop.comp hkt
      have hbase_top : Tendsto
          (fun t : ℝ => 1 + (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2))
          atTop atTop := by
        apply tendsto_atTop_mono (f := fun t => 1 + (ε / c1) * (Real.exp (κ * t) - 2))
        · intro t
          have hpos : 0 < Real.exp (-(κ * t)) := Real.exp_pos _
          have hcoef : 0 ≤ ε / c1 := by positivity
          nlinarith
        · exact tendsto_atTop_add_const_left atTop 1
            (Tendsto.const_mul_atTop (div_pos hε hc1) (tendsto_atTop_add_const_right atTop (-2) hexp))
      have hpow_zero : Tendsto
          (fun t : ℝ => (1 + (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2)) ^ (-c1))
          atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hc1).comp hbase_top
      have hsub : Tendsto
          (fun t : ℝ => 1 - (1 + (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2)) ^ (-c1))
          atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hpow_zero
      rw [sub_zero] at hsub
      exact hsub
    exact ⟨h0, hderiv, hrange, hmono, htend⟩
  · intro ε c1 κ hε hc1 hκ
    have h2pow_gt : 1 < (2 : ℝ) ^ (1 / c1) := Real.one_lt_rpow (by norm_num) (by positivity)
    have hX_gt : 1 < halfTimeParamX ε c1 := by
      unfold halfTimeParamX
      have hpos : 0 < c1 * ((2 : ℝ) ^ (1 / c1) - 1) / (2 * ε) :=
        div_pos (mul_pos hc1 (by linarith)) (by linarith)
      linarith
    obtain ⟨hu_pos, hu_sum⟩ := arccosh_exp_sum hX_gt
    have ht_pos : 0 < halfTime ε c1 κ := by
      unfold halfTime
      exact mul_pos (div_pos one_pos hκ) hu_pos
    have hhalf_eq : fibrilMassFrac ε c1 κ (halfTime ε c1 κ) = 1 / 2 := by
      unfold fibrilMassFrac halfTime
      have hκu : κ * ((1 / κ) * Real.log (halfTimeParamX ε c1 +
          Real.sqrt (halfTimeParamX ε c1 ^ 2 - 1))) =
          Real.log (halfTimeParamX ε c1 + Real.sqrt (halfTimeParamX ε c1 ^ 2 - 1)) := by
        field_simp [ne_of_gt hκ]
      rw [hκu, hu_sum]
      have hbase_eq : 1 + (ε / c1) * (2 * halfTimeParamX ε c1 - 2) = (2 : ℝ) ^ (1 / c1) := by
        unfold halfTimeParamX
        field_simp [ne_of_gt hε, ne_of_gt hc1]
        ring
      rw [hbase_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : (1 / c1) * -c1 = -1 := by field_simp [ne_of_gt hc1]
      rw [hexp, Real.rpow_neg_one]
      norm_num
    have hlog_lb : (1 / κ) * Real.log (c1 * ((2 : ℝ) ^ (1 / c1) - 1) / ε) < halfTime ε c1 κ := by
      unfold halfTime
      apply mul_lt_mul_of_pos_left _ (div_pos one_pos hκ)
      apply Real.log_lt_log (div_pos (mul_pos hc1 (by linarith)) hε)
      have hX_def : halfTimeParamX ε c1 = 1 + c1 * ((2 : ℝ) ^ (1 / c1) - 1) / (2 * ε) := rfl
      have hsq_gt : halfTimeParamX ε c1 - 1 < Real.sqrt (halfTimeParamX ε c1 ^ 2 - 1) := by
        have hsub_pos : 0 < halfTimeParamX ε c1 - 1 := by linarith
        calc
          halfTimeParamX ε c1 - 1 = Real.sqrt ((halfTimeParamX ε c1 - 1) ^ 2) :=
            (Real.sqrt_sq (le_of_lt hsub_pos)).symm
          _ < Real.sqrt (halfTimeParamX ε c1 ^ 2 - 1) := by
            apply Real.sqrt_lt_sqrt (sq_nonneg _)
            nlinarith
      have h2X : c1 * ((2 : ℝ) ^ (1 / c1) - 1) / ε = 2 * (halfTimeParamX ε c1 - 1) := by
        rw [hX_def]; ring
      linarith
    have hmono_κ : ∀ κ2 : ℝ, κ < κ2 → halfTime ε c1 κ2 < halfTime ε c1 κ := by
      intro κ2 hκ2
      unfold halfTime
      have hinv : 1 / κ2 < 1 / κ := one_div_lt_one_div_of_lt hκ hκ2
      exact mul_lt_mul_of_pos_right hinv hu_pos
    have hmono_ε : ∀ ε2 : ℝ, ε < ε2 → halfTime ε2 c1 κ < halfTime ε c1 κ := by
      intro ε2 hε2
      unfold halfTime
      apply mul_lt_mul_of_pos_left _ (div_pos one_pos hκ)
      have hnum_pos : 0 < c1 * ((2 : ℝ) ^ (1 / c1) - 1) := mul_pos hc1 (by linarith)
      have hX2_gt : 1 < halfTimeParamX ε2 c1 := by
        unfold halfTimeParamX
        have hpos : 0 < c1 * ((2 : ℝ) ^ (1 / c1) - 1) / (2 * ε2) := div_pos hnum_pos (by linarith)
        linarith
      have hX_lt : halfTimeParamX ε2 c1 < halfTimeParamX ε c1 := by
        unfold halfTimeParamX
        have hdiv_lt : c1 * ((2 : ℝ) ^ (1 / c1) - 1) / (2 * ε2) <
            c1 * ((2 : ℝ) ^ (1 / c1) - 1) / (2 * ε) :=
          div_lt_div_of_pos_left hnum_pos (by linarith) (by linarith)
        linarith
      have hsq_lt : Real.sqrt (halfTimeParamX ε2 c1 ^ 2 - 1) <
          Real.sqrt (halfTimeParamX ε c1 ^ 2 - 1) := by
        apply Real.sqrt_lt_sqrt (by nlinarith)
        nlinarith
      apply Real.log_lt_log (by linarith [Real.sqrt_nonneg (halfTimeParamX ε2 c1 ^ 2 - 1)])
      linarith
    exact ⟨ht_pos, hhalf_eq, hlog_lb, hmono_κ, hmono_ε⟩
  · intro ε c1 κ hε hc1 hκ tInf g'
    have hderiv1 : ∀ t : ℝ, HasDerivAt (fibrilMassFracAsy ε c1 κ) (g' t) t := by
      intro t
      have hb_pos : 0 < 1 + (ε / c1) * Real.exp (κ * t) := by positivity
      have hd_e : HasDerivAt (fun s : ℝ => Real.exp (κ * s)) (κ * Real.exp (κ * t)) t :=
        ((Real.hasDerivAt_exp (κ * t)).comp t ((hasDerivAt_id t).const_mul κ)).congr_deriv (by ring)
      have hd_b : HasDerivAt (fun s : ℝ => 1 + (ε / c1) * Real.exp (κ * s))
          ((ε / c1) * (κ * Real.exp (κ * t))) t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hd_e.const_mul (ε / c1))).congr_deriv (by ring)
      have hr : HasDerivAt (fun x : ℝ => x ^ (-c1))
          ((-c1) * (1 + (ε / c1) * Real.exp (κ * t)) ^ (-c1 - 1))
          (1 + (ε / c1) * Real.exp (κ * t)) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hb_pos))
      refine ((hasDerivAt_const t (1 : ℝ)).sub (hr.comp t hd_b)).congr_deriv ?_
      dsimp only [g']
      field_simp [ne_of_gt hc1]
      ring
    have hkt_inf : Real.exp (κ * tInf) = 1 / ε := by
      dsimp only [tInf, inflectionTimeAsy]
      have h1 : κ * ((1 / κ) * Real.log (1 / ε)) = Real.log (1 / ε) := by
        field_simp [ne_of_gt hκ]
      rw [h1, Real.exp_log (div_pos one_pos hε)]
    have hderiv2 : HasDerivAt g' 0 tInf := by
      have hb_pos : 0 < 1 + (ε / c1) * Real.exp (κ * tInf) := by positivity
      have hd_e : HasDerivAt (fun s : ℝ => Real.exp (κ * s)) (κ * Real.exp (κ * tInf)) tInf :=
        ((Real.hasDerivAt_exp (κ * tInf)).comp tInf ((hasDerivAt_id tInf).const_mul κ)).congr_deriv
          (by ring)
      have hd_b : HasDerivAt (fun s : ℝ => 1 + (ε / c1) * Real.exp (κ * s))
          ((ε / c1) * (κ * Real.exp (κ * tInf))) tInf :=
        ((hasDerivAt_const tInf (1 : ℝ)).add (hd_e.const_mul (ε / c1))).congr_deriv (by ring)
      have hr : HasDerivAt (fun x : ℝ => x ^ (-c1 - 1))
          ((-c1 - 1) * (1 + (ε / c1) * Real.exp (κ * tInf)) ^ (-c1 - 1 - 1))
          (1 + (ε / c1) * Real.exp (κ * tInf)) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hb_pos))
      refine ((hd_e.const_mul (κ * ε)).mul (hr.comp tInf hd_b)).congr_deriv ?_
      have hbase_eq : 1 + (ε / c1) * Real.exp (κ * tInf) = 1 + 1 / c1 := by
        rw [hkt_inf]; field_simp [ne_of_gt hε]
      have hpow_split : (1 + (ε / c1) * Real.exp (κ * tInf)) ^ (-c1 - 1) =
          (1 + (ε / c1) * Real.exp (κ * tInf)) ^ (-c1 - 1 - 1) *
            (1 + (ε / c1) * Real.exp (κ * tInf)) := by
        rw [← Real.rpow_add_one (ne_of_gt hb_pos)]; congr 1; ring
      dsimp only [Function.comp_apply]
      rw [hpow_split, hbase_eq, hkt_inf]
      field_simp [ne_of_gt hε, ne_of_gt hc1]
      ring
    have hheight : fibrilMassFracAsy ε c1 κ tInf = 1 - (1 + 1 / c1) ^ (-c1) := by
      unfold fibrilMassFracAsy
      rw [hkt_inf]
      congr 2
      field_simp [ne_of_gt hε]
    have hheight1 : fibrilMassFracAsy ε 1 κ tInf = 1 / 2 := by
      unfold fibrilMassFracAsy
      rw [hkt_inf]
      have h1 : 1 + (ε / 1) * (1 / ε) = 2 := by field_simp [ne_of_gt hε]; ring
      rw [h1, Real.rpow_neg_one]
      norm_num
    have hheight3 : fibrilMassFracAsy ε 3 κ tInf = 37 / 64 := by
      unfold fibrilMassFracAsy
      rw [hkt_inf]
      have h1 : 1 + (ε / 3) * (1 / ε) = 4 / 3 := by field_simp [ne_of_gt hε]; ring
      rw [h1, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    have hceil : fibrilMassFracAsy ε c1 κ tInf < 1 - Real.exp (-1) := by
      rw [hheight]
      have hlt_exp : 1 + 1 / c1 < Real.exp (1 / c1) := by
        have h := Real.add_one_lt_exp (ne_of_gt (div_pos one_pos hc1))
        linarith
      have hpow_lt : (1 + 1 / c1) ^ c1 < Real.exp 1 := by
        calc
          (1 + 1 / c1) ^ c1 < (Real.exp (1 / c1)) ^ c1 :=
            Real.rpow_lt_rpow (by positivity) hlt_exp hc1
          _ = Real.exp ((1 / c1) * c1) := (Real.exp_mul (1 / c1) c1).symm
          _ = Real.exp 1 := by congr 1; field_simp [ne_of_gt hc1]
      have hinv : Real.exp (-1) < (1 + 1 / c1) ^ (-c1) := by
        rw [Real.exp_neg, Real.rpow_neg (by positivity)]
        exact inv_strictAnti₀ (by positivity) hpow_lt
      linarith
    exact ⟨hderiv1, hderiv2, hheight, hheight1, hheight3, hceil⟩
  · intro ε c1 κ hε hc1 hκ tStar
    have hX_gt : 1 < blowupParamX ε c1 := by
      unfold blowupParamX
      have hpos : 0 < c1 / (2 * ε) := by positivity
      linarith
    obtain ⟨hu_pos, hu_sum⟩ := arccosh_exp_sum hX_gt
    have htStar_pos : 0 < tStar := by
      dsimp only [tStar, blowupTimePrintedS55a]
      exact mul_pos (div_pos one_pos hκ) hu_pos
    have hzero : 1 - (ε / c1) * (Real.exp (κ * tStar) + Real.exp (-(κ * tStar)) - 2) = 0 := by
      dsimp only [tStar, blowupTimePrintedS55a]
      have hκu : κ * ((1 / κ) * Real.log (blowupParamX ε c1 +
          Real.sqrt (blowupParamX ε c1 ^ 2 - 1))) =
          Real.log (blowupParamX ε c1 + Real.sqrt (blowupParamX ε c1 ^ 2 - 1)) := by
        field_simp [ne_of_gt hκ]
      rw [hκu, hu_sum]
      unfold blowupParamX
      field_simp [ne_of_gt hε, ne_of_gt hc1]
      ring
    have hbase_strictAnti : StrictAntiOn
        (fun t : ℝ => 1 - (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2))
        (Set.Ici 0) := by
      have hd_b : ∀ t : ℝ, HasDerivAt
          (fun s : ℝ => 1 - (ε / c1) * (Real.exp (κ * s) + Real.exp (-(κ * s)) - 2))
          (-(ε / c1) * (κ * Real.exp (κ * t) - κ * Real.exp (-(κ * t)))) t := by
        intro t
        have hd1 : HasDerivAt (fun s : ℝ => Real.exp (κ * s)) (κ * Real.exp (κ * t)) t :=
          ((Real.hasDerivAt_exp (κ * t)).comp t ((hasDerivAt_id t).const_mul κ)).congr_deriv
            (by ring)
        have hd2 : HasDerivAt (fun s : ℝ => Real.exp (-(κ * s))) (-κ * Real.exp (-(κ * t))) t := by
          have hneg : HasDerivAt (fun s : ℝ => -(κ * s)) (-κ) t :=
            (((hasDerivAt_id t).const_mul (-κ)).congr_of_eventuallyEq
              (Eventually.of_forall fun s => by simp)).congr_deriv (by ring)
          exact hneg.exp.congr_deriv (by ring)
        exact ((hasDerivAt_const t (1 : ℝ)).sub
          (((hd1.add hd2).sub (hasDerivAt_const t (2 : ℝ))).const_mul (ε / c1))).congr_deriv (by ring)
      apply strictAntiOn_of_deriv_neg (convex_Ici 0)
      · intro t _; exact (hd_b t).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ici, Set.mem_Ioi] at ht
        rw [(hd_b t).deriv]
        have he_gt : Real.exp (-(κ * t)) < Real.exp (κ * t) :=
          Real.exp_lt_exp.mpr (by nlinarith)
        have hcoef : 0 < ε / c1 := div_pos hε hc1
        have hdiff_pos : 0 < κ * Real.exp (κ * t) - κ * Real.exp (-(κ * t)) := by nlinarith
        nlinarith
    have hneg : ∀ t ∈ Set.Ioo 0 tStar, fibrilMassFracPrintedS55a ε c1 κ t < 0 := by
      intro t ht
      unfold fibrilMassFracPrintedS55a
      have hb_pos : 0 < 1 - (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2) := by
        have hgt := hbase_strictAnti (le_of_lt ht.1) (le_of_lt htStar_pos) ht.2
        linarith
      have hb_lt : 1 - (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2) < 1 := by
        have hpos_c : 0 < Real.exp (κ * t) + Real.exp (-(κ * t)) - 2 :=
          exp_add_exp_neg_sub_two_pos (ne_of_gt (mul_pos hκ ht.1))
        have hmul : 0 < (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2) :=
          mul_pos (div_pos hε hc1) hpos_c
        linarith
      have hpow_gt : 1 < (1 - (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2)) ^ (-c1) := by
        rw [Real.rpow_neg (le_of_lt hb_pos)]
        exact (one_lt_inv₀ (Real.rpow_pos_of_pos hb_pos c1)).mpr
          (Real.rpow_lt_one (le_of_lt hb_pos) hb_lt hc1)
      linarith
    have hblow : Tendsto (fibrilMassFracPrintedS55a ε c1 κ)
        (nhdsWithin tStar (Set.Iio tStar)) atBot := by
      let b : ℝ → ℝ := fun t => 1 - (ε / c1) * (Real.exp (κ * t) + Real.exp (-(κ * t)) - 2)
      have hb_cont : Continuous b := by
        dsimp only [b]
        fun_prop
      have hb_tend_zero : Tendsto b (nhdsWithin tStar (Set.Iio tStar)) (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : Tendsto b (nhds tStar) (nhds 0) := by
            rw [← hzero]
            exact hb_cont.continuousAt.tendsto
          exact hc.mono_left nhdsWithin_le_nhds
        · have hmem : Set.Ioo 0 tStar ∈ nhdsWithin tStar (Set.Iio tStar) := by
            rw [mem_nhdsWithin]
            refine ⟨Set.Ioi 0, isOpen_Ioi, htStar_pos, ?_⟩
            intro x hx
            exact ⟨hx.1, hx.2⟩
          filter_upwards [hmem] with t ht
          have hgt := hbase_strictAnti (le_of_lt ht.1) (le_of_lt htStar_pos) ht.2
          change 0 < b t
          dsimp only [b]
          linarith
      have hpow_top : Tendsto (fun x : ℝ => x ^ (-c1)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        have h1 : Tendsto (fun x : ℝ => x ^ c1) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hcont : ContinuousAt (fun x : ℝ => x ^ c1) 0 :=
              Real.continuousAt_rpow_const 0 c1 (Or.inr (le_of_lt hc1))
            have h0c : (0 : ℝ) ^ c1 = 0 := Real.zero_rpow (ne_of_gt hc1)
            have ht0 : Tendsto (fun x : ℝ => x ^ c1) (nhds 0) (nhds 0) := by
              simpa [h0c] using hcont.tendsto
            exact ht0.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with x hx
            exact Real.rpow_pos_of_pos hx c1
        have hinv : Tendsto (fun x : ℝ => (x ^ c1)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
          tendsto_inv_nhdsGT_zero.comp h1
        refine hinv.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (Real.rpow_neg (le_of_lt hx) c1).symm
      have hcomp_top : Tendsto (fun t : ℝ => (b t) ^ (-c1))
          (nhdsWithin tStar (Set.Iio tStar)) atTop :=
        hpow_top.comp hb_tend_zero
      have hneg_bot : Tendsto (fun t : ℝ => -((b t) ^ (-c1)))
          (nhdsWithin tStar (Set.Iio tStar)) atBot :=
        tendsto_neg_atTop_atBot.comp hcomp_top
      have hshift : Tendsto (fun t : ℝ => 1 + -((b t) ^ (-c1)))
          (nhdsWithin tStar (Set.Iio tStar)) atBot :=
        tendsto_atBot_add_const_left _ 1 hneg_bot
      exact hshift.congr (fun t => by unfold fibrilMassFracPrintedS55a; dsimp only [b]; ring)
    exact ⟨htStar_pos, hzero, hneg, hblow⟩

/-! ### Suite 5: Michaelis-Menten Saturation, Co-Oligomer Competitive Inhibition & Erratum 4 -/

/-- **Suite 5 (Eqs. 2-3, 20, 24, A1-A5, B1-B3, S55e & Verbatim Erratum 4)**:
    Proves the exact Appendix A pre-equilibrium derivation of Eq. (3), Michaelis-Menten ceilings
    and strict Abeta_xx cross-inhibition monotonicity (`alpha_{2,a}` and `kappa_a` decrease,
    `eps_a` increases), exact logarithmic-derivative identity yielding Eq. (20) (`n_2'(a)`) and
    sharp interpolation bounds `0 < n_2'(a) <= n_2(a)` and `3/(2 n_2(a) + 1) <= c_a < 3`, pure
    saturated monotonicity (Eq. 24), full 3-step saturation elasticity (SI Eq. S55e) and its
    negative-order singularity pole at `n_2'_full = -1/2`, plus Verbatim Erratum 4 (extraneous
    `M_a` in Appendix B Eqs. B1-B3 collapsing unseeded `kappa_a = 0`, and frozen `m_a(0)` in
    Eq. B3 inflating `n_2'(a)` and deflating `c_a`). -/
theorem solution_michaelis_menten_saturation_and_erratum4 :
    (∀ (P : Abeta42InhibParams) (sA kc Mf ma mb : ℝ),
      0 < sA → 0 < kc → 0 < Mf → 0 < ma → 0 ≤ mb →
      P.k2 = kc / (sA * P.KsA ^ P.n2A) →
      let Mstar := Mf * satTermA P ma
      let MI := Mf * inhibTermBA P ma mb
      let Ma := sA * (Mf + Mstar + MI)
      2 * kc * Mstar = alpha2_A P ma mb * Ma) ∧
    (∀ (P : Abeta42InhibParams) (ma mb : ℝ), 0 < ma → 0 ≤ mb →
      0 < alpha2_A P ma mb ∧
      alpha2_A P ma mb < 2 * P.k2 * ma ^ P.n2A ∧
      alpha2_A P ma mb < 2 * P.k2 * P.KsA ^ P.n2A ∧
      (∀ mb2 : ℝ, 0 < P.n2AB → mb < mb2 →
        alpha2_A P ma mb2 < alpha2_A P ma mb ∧
        Real.sqrt (alphaE_A P ma * alpha2_A P ma mb2) <
          Real.sqrt (alphaE_A P ma * alpha2_A P ma mb) ∧
        alpha1_A P ma / (2 * ma * alpha2_A P ma mb) <
          alpha1_A P ma / (2 * ma * alpha2_A P ma mb2))) ∧
    (∀ (P : Abeta42InhibParams) (ma mb : ℝ), 0 < ma → 0 ≤ mb →
      HasDerivAt (fun m => Real.log (alpha2_A P m mb * (alphaE_A P m) ^ 2))
        ((n2EffA P ma mb + 2) / ma) ma ∧
      0 < n2EffA P ma mb ∧ n2EffA P ma mb ≤ P.n2A ∧
      3 / (2 * P.n2A + 1) ≤ c1MatchOne (n2EffA P ma mb) ∧
      c1MatchOne (n2EffA P ma mb) < 3) ∧
    (∀ (n2 Ks m1 m2 : ℝ), 0 < n2 → 0 < Ks → 0 < m1 → m1 < m2 →
      0 < n2EffPure n2 Ks m1 ∧ n2EffPure n2 Ks m1 < n2 ∧
      n2EffPure n2 Ks m2 < n2EffPure n2 Ks m1) ∧
    (∀ (kPlus k2 Ks Ke n2 m : ℝ),
      0 < kPlus → 0 < k2 → 0 < Ks → 0 < Ke → 0 < n2 → 0 < m →
      HasDerivAt
        (fun x => Real.log ((k2 * x ^ n2 / (1 + (x / Ks) ^ n2)) *
          (2 * kPlus * x / (1 + x / Ke)) ^ 2))
        ((n2EffFullSat n2 Ks Ke m + 2) / m) m ∧
      (m = Ke → n2 / (1 + (m / Ks) ^ n2) = 1 / 2 →
        n2EffFullSat n2 Ks Ke m = -1 / 2 ∧ 2 * n2EffFullSat n2 Ks Ke m + 1 = 0)) ∧
    (∀ (P : Abeta42InhibParams) (ma mb Ma : ℝ), 0 < ma → 0 < mb →
      alpha2_A_PrintedAppB P ma mb 0 = 0 ∧
      Real.sqrt (alphaE_A P ma * alpha2_A_PrintedAppB P ma mb 0) = 0 ∧
      (0 < Ma → Ma ≠ 1 → alpha2_A_PrintedAppB P ma mb Ma * Ma ≠ alpha2_A P ma mb * Ma) ∧
      n2EffA_FrozenB3 P ma mb - n2EffA P ma mb =
        P.n2AA * inhibTermBA P ma mb / (1 + satTermA P ma + inhibTermBA P ma mb) ∧
      (0 < P.n2AA →
        n2EffA P ma mb < n2EffA_FrozenB3 P ma mb ∧
        c1MatchOne (n2EffA_FrozenB3 P ma mb) < c1MatchOne (n2EffA P ma mb))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P sA kc Mf ma mb hsA hkc hMf hma hmb hk2 Mstar MI Ma
    have hKsA := P.KsA_pos
    have hKsBA := P.KsBA_pos
    dsimp only [Mstar, MI, Ma]
    unfold alpha2_A satTermA inhibTermBA
    have hS_nn : 0 ≤ (ma / P.KsA) ^ P.n2A := Real.rpow_nonneg (by positivity) _
    have hI_nn : 0 ≤ (ma / P.KsBA) ^ P.n2AA * (mb / P.KsBA) ^ P.n2AB :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
    have hden_pos : 0 < 1 + (ma / P.KsA) ^ P.n2A +
        (ma / P.KsBA) ^ P.n2AA * (mb / P.KsBA) ^ P.n2AB := by linarith
    have hKs_pos : 0 < P.KsA ^ P.n2A := Real.rpow_pos_of_pos hKsA _
    have hdiv_pow : (ma / P.KsA) ^ P.n2A = ma ^ P.n2A / P.KsA ^ P.n2A :=
      Real.div_rpow (le_of_lt hma) (le_of_lt hKsA) P.n2A
    rw [hk2, hdiv_pow]
    field_simp [ne_of_gt hsA, ne_of_gt hKs_pos, ne_of_gt hden_pos]
  · intro P ma mb hma hmb
    have hKsA := P.KsA_pos
    have hKsBA := P.KsBA_pos
    have hk2 := P.k2_pos
    have hkP := P.kPlus_pos
    have hS_pos : 0 < satTermA P ma := Real.rpow_pos_of_pos (div_pos hma hKsA) _
    have hI_nn : 0 ≤ inhibTermBA P ma mb :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
    have hden_pos : 0 < 1 + satTermA P ma + inhibTermBA P ma mb := by linarith
    have hnum_pos : 0 < 2 * P.k2 * ma ^ P.n2A :=
      mul_pos (mul_pos two_pos hk2) (Real.rpow_pos_of_pos hma _)
    have hα2_pos : 0 < alpha2_A P ma mb := div_pos hnum_pos hden_pos
    have hceil_unsat : alpha2_A P ma mb < 2 * P.k2 * ma ^ P.n2A := by
      unfold alpha2_A
      exact div_lt_self hnum_pos (by linarith)
    have hceil_mm : alpha2_A P ma mb < 2 * P.k2 * P.KsA ^ P.n2A := by
      unfold alpha2_A
      have hdiv_pow : satTermA P ma = ma ^ P.n2A / P.KsA ^ P.n2A :=
        Real.div_rpow (le_of_lt hma) (le_of_lt hKsA) P.n2A
      have hKs_pos : 0 < P.KsA ^ P.n2A := Real.rpow_pos_of_pos hKsA _
      rw [div_lt_iff₀ hden_pos]
      have h1 : 2 * P.k2 * ma ^ P.n2A = (2 * P.k2 * P.KsA ^ P.n2A) * satTermA P ma := by
        rw [hdiv_pow]; field_simp [ne_of_gt hKs_pos]
      rw [h1]
      have h2 : 0 < 2 * P.k2 * P.KsA ^ P.n2A := mul_pos (mul_pos two_pos hk2) hKs_pos
      nlinarith
    refine ⟨hα2_pos, hceil_unsat, hceil_mm, ?_⟩
    intro mb2 hn2AB hmb2
    have hI_lt : inhibTermBA P ma mb < inhibTermBA P ma mb2 := by
      unfold inhibTermBA
      have h1_pos : 0 < (ma / P.KsBA) ^ P.n2AA := Real.rpow_pos_of_pos (div_pos hma hKsBA) _
      have h2_lt : (mb / P.KsBA) ^ P.n2AB < (mb2 / P.KsBA) ^ P.n2AB :=
        Real.rpow_lt_rpow (div_nonneg hmb (le_of_lt hKsBA))
          (div_lt_div_of_pos_right hmb2 hKsBA) hn2AB
      exact mul_lt_mul_of_pos_left h2_lt h1_pos
    have hα2_lt : alpha2_A P ma mb2 < alpha2_A P ma mb := by
      unfold alpha2_A
      exact div_lt_div_of_pos_left hnum_pos hden_pos (by linarith)
    have hαe_pos : 0 < alphaE_A P ma := mul_pos hkP hma
    have hα2_2_pos : 0 < alpha2_A P ma mb2 := by
      unfold alpha2_A
      have hI2_nn : 0 ≤ inhibTermBA P ma mb2 := le_of_lt (lt_of_le_of_lt hI_nn hI_lt)
      exact div_pos hnum_pos (by linarith)
    have hκ_lt : Real.sqrt (alphaE_A P ma * alpha2_A P ma mb2) <
        Real.sqrt (alphaE_A P ma * alpha2_A P ma mb) :=
      Real.sqrt_lt_sqrt (mul_nonneg (le_of_lt hαe_pos) (le_of_lt hα2_2_pos))
        (mul_lt_mul_of_pos_left hα2_lt hαe_pos)
    have hα1_pos : 0 < alpha1_A P ma :=
      mul_pos (mul_pos two_pos P.kn_pos) (Real.rpow_pos_of_pos hma _)
    have hε_lt : alpha1_A P ma / (2 * ma * alpha2_A P ma mb) <
        alpha1_A P ma / (2 * ma * alpha2_A P ma mb2) :=
      div_lt_div_of_pos_left hα1_pos (mul_pos (by linarith) hα2_2_pos)
        (mul_lt_mul_of_pos_left hα2_lt (by linarith))
    exact ⟨hα2_lt, hκ_lt, hε_lt⟩
  · intro P ma mb hma hmb
    have hKsA := P.KsA_pos
    have hKsBA := P.KsBA_pos
    have hk2 := P.k2_pos
    have hkP := P.kPlus_pos
    have hS_pos : 0 < satTermA P ma := Real.rpow_pos_of_pos (div_pos hma hKsA) _
    have hI_nn : 0 ≤ inhibTermBA P ma mb :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
    have hden_pos : 0 < 1 + satTermA P ma + inhibTermBA P ma mb := by linarith
    have hden_ne : 1 + satTermA P ma + inhibTermBA P ma mb ≠ 0 := ne_of_gt hden_pos
    have hma_ne : ma ≠ 0 := ne_of_gt hma
    have hKsA_ne : P.KsA ≠ 0 := ne_of_gt hKsA
    have hKsBA_ne : P.KsBA ≠ 0 := ne_of_gt hKsBA
    have hd_num : HasDerivAt (fun m : ℝ => 2 * P.k2 * P.kPlus ^ 2 * m ^ (P.n2A + 2))
        (2 * P.k2 * P.kPlus ^ 2 * ((P.n2A + 2) * ma ^ (P.n2A + 2 - 1))) ma :=
      (Real.hasDerivAt_rpow_const (Or.inl hma_ne)).const_mul _
    have hd_S : HasDerivAt (fun m : ℝ => satTermA P m)
        (P.n2A * satTermA P ma / ma) ma := by
      have hdiv : HasDerivAt (fun m : ℝ => m / P.KsA) (1 / P.KsA) ma := by
        simpa using (hasDerivAt_id ma).div_const P.KsA
      have hr : HasDerivAt (fun x : ℝ => x ^ P.n2A)
          (P.n2A * (ma / P.KsA) ^ (P.n2A - 1)) (ma / P.KsA) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (div_pos hma hKsA)))
      refine (hr.comp ma hdiv).congr_deriv ?_
      unfold satTermA
      have hpow : (ma / P.KsA) ^ (P.n2A - 1) * (ma / P.KsA) = (ma / P.KsA) ^ P.n2A := by
        rw [← Real.rpow_add_one (ne_of_gt (div_pos hma hKsA))]
        congr 1; ring
      rw [← hpow]
      field_simp [hma_ne, hKsA_ne]
    have hd_I : HasDerivAt (fun m : ℝ => inhibTermBA P m mb)
        (P.n2AA * inhibTermBA P ma mb / ma) ma := by
      have hdiv : HasDerivAt (fun m : ℝ => m / P.KsBA) (1 / P.KsBA) ma := by
        simpa using (hasDerivAt_id ma).div_const P.KsBA
      have hr : HasDerivAt (fun x : ℝ => x ^ P.n2AA)
          (P.n2AA * (ma / P.KsBA) ^ (P.n2AA - 1)) (ma / P.KsBA) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (div_pos hma hKsBA)))
      refine ((hr.comp ma hdiv).mul_const ((mb / P.KsBA) ^ P.n2AB)).congr_deriv ?_
      unfold inhibTermBA
      have hpow : (ma / P.KsBA) ^ (P.n2AA - 1) * (ma / P.KsBA) = (ma / P.KsBA) ^ P.n2AA := by
        rw [← Real.rpow_add_one (ne_of_gt (div_pos hma hKsBA))]
        congr 1; ring
      rw [← hpow]
      field_simp [hma_ne, hKsBA_ne]
    have hd_den : HasDerivAt (fun m : ℝ => 1 + satTermA P m + inhibTermBA P m mb)
        ((P.n2A * satTermA P ma + P.n2AA * inhibTermBA P ma mb) / ma) ma :=
      (((hasDerivAt_const ma (1 : ℝ)).add hd_S).add hd_I).congr_deriv (by ring)
    have hfn_eq : (fun m : ℝ => Real.log (alpha2_A P m mb * (alphaE_A P m) ^ 2)) =ᶠ[nhds ma]
        (fun m : ℝ => Real.log (2 * P.k2 * P.kPlus ^ 2 * m ^ (P.n2A + 2)) -
          Real.log (1 + satTermA P m + inhibTermBA P m mb)) := by
      filter_upwards [eventually_gt_nhds hma] with m hm
      have hSm : 0 ≤ satTermA P m := Real.rpow_nonneg (div_nonneg (le_of_lt hm) (le_of_lt hKsA)) _
      have hIm : 0 ≤ inhibTermBA P m mb :=
        mul_nonneg (Real.rpow_nonneg (div_nonneg (le_of_lt hm) (le_of_lt hKsBA)) _)
          (Real.rpow_nonneg (div_nonneg hmb (le_of_lt hKsBA)) _)
      have hdm : 0 < 1 + satTermA P m + inhibTermBA P m mb := by linarith
      have hnum_m : alpha2_A P m mb * (alphaE_A P m) ^ 2 =
          (2 * P.k2 * P.kPlus ^ 2 * m ^ (P.n2A + 2)) / (1 + satTermA P m + inhibTermBA P m mb) := by
        unfold alpha2_A alphaE_A
        have hpow : m ^ (P.n2A + 2) = m ^ P.n2A * m ^ 2 := by
          rw [Real.rpow_add hm, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        rw [hpow]; ring
      have hnum_m_pos : 0 < 2 * P.k2 * P.kPlus ^ 2 * m ^ (P.n2A + 2) :=
        mul_pos (mul_pos (mul_pos two_pos hk2) (sq_pos_of_pos hkP)) (Real.rpow_pos_of_pos hm _)
      rw [hnum_m, Real.log_div (ne_of_gt hnum_m_pos) (ne_of_gt hdm)]
    have hlog_num : HasDerivAt (fun m : ℝ => Real.log (2 * P.k2 * P.kPlus ^ 2 * m ^ (P.n2A + 2)))
        ((P.n2A + 2) / ma) ma := by
      have hconst_pos : 0 < 2 * P.k2 * P.kPlus ^ 2 :=
        mul_pos (mul_pos two_pos hk2) (sq_pos_of_pos hkP)
      have hnum_pos : 0 < 2 * P.k2 * P.kPlus ^ 2 * ma ^ (P.n2A + 2) :=
        mul_pos hconst_pos (Real.rpow_pos_of_pos hma _)
      refine (hd_num.log (ne_of_gt hnum_pos)).congr_deriv ?_
      have hpow : ma ^ (P.n2A + 2 - 1) * ma = ma ^ (P.n2A + 2) := by
        rw [← Real.rpow_add_one hma_ne]; congr 1; ring
      rw [mul_div_mul_left _ _ (ne_of_gt hconst_pos), ← hpow]
      have hp1_ne : ma ^ (P.n2A + 2 - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hma _)
      field_simp [hma_ne, hp1_ne]
    have hlog_den : HasDerivAt (fun m : ℝ => Real.log (1 + satTermA P m + inhibTermBA P m mb))
        (((P.n2A * satTermA P ma + P.n2AA * inhibTermBA P ma mb) / ma) /
          (1 + satTermA P ma + inhibTermBA P ma mb)) ma :=
      hd_den.log hden_ne
    have hlog_deriv : HasDerivAt (fun m => Real.log (alpha2_A P m mb * (alphaE_A P m) ^ 2))
        ((n2EffA P ma mb + 2) / ma) ma := by
      refine ((hlog_num.sub hlog_den).congr_of_eventuallyEq hfn_eq).congr_deriv ?_
      unfold n2EffA
      field_simp [hma_ne, hden_ne]
      ring
    have hn2_pos : 0 < n2EffA P ma mb := by
      unfold n2EffA
      have hnum : 0 < P.n2A + (P.n2A - P.n2AA) * inhibTermBA P ma mb := by
        nlinarith [P.n2A_pos, P.n2AA_le_n2A]
      exact div_pos hnum hden_pos
    have hn2_le : n2EffA P ma mb ≤ P.n2A := by
      unfold n2EffA
      rw [div_le_iff₀ hden_pos]
      nlinarith [P.n2A_pos, P.n2AA_nonneg]
    have hc1_ge : 3 / (2 * P.n2A + 1) ≤ c1MatchOne (n2EffA P ma mb) := by
      unfold c1MatchOne
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have hc1_lt : c1MatchOne (n2EffA P ma mb) < 3 := by
      unfold c1MatchOne
      rw [div_lt_iff₀ (by linarith)]
      linarith
    exact ⟨hlog_deriv, hn2_pos, hn2_le, hc1_ge, hc1_lt⟩
  · intro n2 Ks m1 m2 hn2 hKs hm1 hm12
    unfold n2EffPure
    have h1_pos : 0 < (m1 / Ks) ^ n2 := Real.rpow_pos_of_pos (div_pos hm1 hKs) _
    have hlt_pow : (m1 / Ks) ^ n2 < (m2 / Ks) ^ n2 :=
      Real.rpow_lt_rpow (by positivity) (div_lt_div_of_pos_right hm12 hKs) hn2
    refine ⟨div_pos hn2 (by linarith), div_lt_self hn2 (by linarith), ?_⟩
    exact div_lt_div_of_pos_left hn2 (by linarith) (by linarith)
  · intro kPlus k2 Ks Ke n2 m hkPlus hk2 hKs hKe hn2 hm
    have hm_ne : m ≠ 0 := ne_of_gt hm
    have hKs_ne : Ks ≠ 0 := ne_of_gt hKs
    have hKe_ne : Ke ≠ 0 := ne_of_gt hKe
    have hS_pos : 0 < (m / Ks) ^ n2 := Real.rpow_pos_of_pos (div_pos hm hKs) _
    have hE_pos : 0 < m / Ke := div_pos hm hKe
    have hd1_pos : 0 < 1 + (m / Ks) ^ n2 := by linarith
    have hd2_pos : 0 < 1 + m / Ke := by linarith
    have hfn_eq : (fun x : ℝ => Real.log ((k2 * x ^ n2 / (1 + (x / Ks) ^ n2)) *
        (2 * kPlus * x / (1 + x / Ke)) ^ 2)) =ᶠ[nhds m]
        (fun x : ℝ => Real.log (4 * k2 * kPlus ^ 2 * x ^ (n2 + 2)) -
          Real.log (1 + (x / Ks) ^ n2) - 2 * Real.log (1 + x / Ke)) := by
      filter_upwards [eventually_gt_nhds hm] with x hx
      have hSx : 0 < (x / Ks) ^ n2 := Real.rpow_pos_of_pos (div_pos hx hKs) _
      have hEx : 0 < x / Ke := div_pos hx hKe
      have hd1x : 0 < 1 + (x / Ks) ^ n2 := by linarith
      have hd2x : 0 < 1 + x / Ke := by linarith
      have halg : (k2 * x ^ n2 / (1 + (x / Ks) ^ n2)) * (2 * kPlus * x / (1 + x / Ke)) ^ 2 =
          (4 * k2 * kPlus ^ 2 * x ^ (n2 + 2)) / ((1 + (x / Ks) ^ n2) * (1 + x / Ke) ^ 2) := by
        have hpow : x ^ (n2 + 2) = x ^ n2 * x ^ 2 := by
          rw [Real.rpow_add hx, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        rw [hpow]
        field_simp [ne_of_gt hd1x, ne_of_gt hd2x]
        ring
      rw [halg, Real.log_div (by positivity) (by positivity),
        Real.log_mul (ne_of_gt hd1x) (by positivity), Real.log_pow]
      push_cast; ring
    have hd_num : HasDerivAt (fun x : ℝ => Real.log (4 * k2 * kPlus ^ 2 * x ^ (n2 + 2)))
        ((n2 + 2) / m) m := by
      have hconst_pos : 0 < 4 * k2 * kPlus ^ 2 := by positivity
      have hd_p : HasDerivAt (fun x : ℝ => 4 * k2 * kPlus ^ 2 * x ^ (n2 + 2))
          (4 * k2 * kPlus ^ 2 * ((n2 + 2) * m ^ (n2 + 2 - 1))) m :=
        (Real.hasDerivAt_rpow_const (Or.inl hm_ne)).const_mul _
      refine (hd_p.log (by positivity)).congr_deriv ?_
      have hpow : m ^ (n2 + 2 - 1) * m = m ^ (n2 + 2) := by
        rw [← Real.rpow_add_one hm_ne]; congr 1; ring
      have hp_ne : m ^ (n2 + 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hm _)
      rw [mul_div_mul_left _ _ (ne_of_gt hconst_pos)]
      field_simp [hm_ne, hp_ne]
      nlinarith [hpow]
    have hd_S : HasDerivAt (fun x : ℝ => Real.log (1 + (x / Ks) ^ n2))
        ((n2 * (m / Ks) ^ n2 / m) / (1 + (m / Ks) ^ n2)) m := by
      have hdiv : HasDerivAt (fun x : ℝ => x / Ks) (1 / Ks) m := by
        simpa using (hasDerivAt_id m).div_const Ks
      have hr : HasDerivAt (fun y : ℝ => y ^ n2) (n2 * (m / Ks) ^ (n2 - 1)) (m / Ks) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (div_pos hm hKs)))
      have hd_b : HasDerivAt (fun x : ℝ => 1 + (x / Ks) ^ n2)
          (n2 * (m / Ks) ^ n2 / m) m := by
        refine ((hasDerivAt_const m (1 : ℝ)).add (hr.comp m hdiv)).congr_deriv ?_
        have hpow : (m / Ks) ^ (n2 - 1) * (m / Ks) = (m / Ks) ^ n2 := by
          rw [← Real.rpow_add_one (ne_of_gt (div_pos hm hKs))]; congr 1; ring
        rw [← hpow]
        field_simp [hm_ne, hKs_ne]
        ring
      exact hd_b.log (ne_of_gt hd1_pos)
    have hd_E : HasDerivAt (fun x : ℝ => 2 * Real.log (1 + x / Ke))
        (2 * ((1 / Ke) / (1 + m / Ke))) m := by
      have hdiv : HasDerivAt (fun x : ℝ => 1 + x / Ke) (1 / Ke) m :=
        ((hasDerivAt_const m (1 : ℝ)).add ((hasDerivAt_id m).div_const Ke)).congr_deriv (by ring)
      exact (hdiv.log (ne_of_gt hd2_pos)).const_mul 2
    have hlog_full : HasDerivAt
        (fun x => Real.log ((k2 * x ^ n2 / (1 + (x / Ks) ^ n2)) *
          (2 * kPlus * x / (1 + x / Ke)) ^ 2))
        ((n2EffFullSat n2 Ks Ke m + 2) / m) m := by
      refine (((hd_num.sub hd_S).sub hd_E).congr_of_eventuallyEq hfn_eq).congr_deriv ?_
      unfold n2EffFullSat
      field_simp [hm_ne, hKe_ne, ne_of_gt hd1_pos, ne_of_gt hd2_pos]
      ring
    refine ⟨hlog_full, ?_⟩
    intro hmKe hsat
    unfold n2EffFullSat
    rw [hsat, hmKe, div_self hKe_ne]
    norm_num
  · intro P ma mb Ma hma hmb
    have hKsA := P.KsA_pos
    have hKsBA := P.KsBA_pos
    have hS_nn : 0 ≤ satTermA P ma := Real.rpow_nonneg (div_nonneg (le_of_lt hma) (le_of_lt hKsA)) _
    have hI_pos : 0 < inhibTermBA P ma mb :=
      mul_pos (Real.rpow_pos_of_pos (div_pos hma hKsBA) _)
        (Real.rpow_pos_of_pos (div_pos hmb hKsBA) _)
    have hden_pos : 0 < 1 + satTermA P ma + inhibTermBA P ma mb := by linarith
    have hα2_pos : 0 < alpha2_A P ma mb := by
      unfold alpha2_A
      exact div_pos (mul_pos (mul_pos two_pos P.k2_pos) (Real.rpow_pos_of_pos hma _)) hden_pos
    have h0 : alpha2_A_PrintedAppB P ma mb 0 = 0 := by
      unfold alpha2_A_PrintedAppB; ring
    have hκ0 : Real.sqrt (alphaE_A P ma * alpha2_A_PrintedAppB P ma mb 0) = 0 := by
      rw [h0, mul_zero, Real.sqrt_zero]
    have hquad : 0 < Ma → Ma ≠ 1 → alpha2_A_PrintedAppB P ma mb Ma * Ma ≠ alpha2_A P ma mb * Ma := by
      intro hMa hne heq
      unfold alpha2_A_PrintedAppB at heq
      have hfact : alpha2_A P ma mb * Ma * (Ma - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfact with h1 | h2
      · exact (ne_of_gt (mul_pos hα2_pos hMa)) h1
      · exact hne (sub_eq_zero.mp h2)
    have hdiff : n2EffA_FrozenB3 P ma mb - n2EffA P ma mb =
        P.n2AA * inhibTermBA P ma mb / (1 + satTermA P ma + inhibTermBA P ma mb) := by
      unfold n2EffA_FrozenB3 n2EffA
      field_simp [ne_of_gt hden_pos]
      ring
    refine ⟨h0, hκ0, hquad, hdiff, ?_⟩
    intro hn2AA
    have hgt : n2EffA P ma mb < n2EffA_FrozenB3 P ma mb := by
      have hpos : 0 < P.n2AA * inhibTermBA P ma mb / (1 + satTermA P ma + inhibTermBA P ma mb) :=
        div_pos (mul_pos hn2AA hI_pos) hden_pos
      linarith
    have hn2_pos : 0 < n2EffA P ma mb := by
      unfold n2EffA
      have hnum : 0 < P.n2A + (P.n2A - P.n2AA) * inhibTermBA P ma mb := by
        nlinarith [P.n2A_pos, P.n2AA_le_n2A]
      exact div_pos hnum hden_pos
    have hc1_lt : c1MatchOne (n2EffA_FrozenB3 P ma mb) < c1MatchOne (n2EffA P ma mb) := by
      unfold c1MatchOne
      exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    exact ⟨hgt, hc1_lt⟩

/-! ### Suite 6: Abeta42-Abeta_xx Co-Nucleation Seed Dichotomy, Gauss-Gamma & Erratum 3 -/

/-- **Suite 6 (Eqs. 7-9, 22-23, S46 & Verbatim Erratum 3 Parts A and B1)**:
    Proves the strict opposite seed-concentration monotonicity of `f_1` (decreasing) vs `f_2`
    (increasing) and the resulting opposite shift in the Abeta_xx second-sigmoid half-time
    (primary co-nucleation delays vs secondary co-nucleation accelerates upon Abeta42 seeding),
    proves Gauss-Gamma positivity `hGamma > 0`, exact functional shift identity, and Bohr-Mollerup
    log-convexity positivity `f2BarGamma >= 0` (and strict `f2BarGamma > 0` for all `c_a >= 1`),
    biphasic combined curve bounds and plateau (Eq. 9), and Verbatim Erratum 3 (missing `m_{tot,a}`
    in Eq. 7c and missing `2 c_a` denominator in Eq. 8 inflating `f_2` by `(2 c_a)^{kappa_b/kappa_a}`). -/
theorem solution_coaggregation_seed_dichotomy_and_erratum3 :
    (∀ (r cA epsA δ1 p1 δ2 p2 f1Bar f2Bar : ℝ),
      0 < r → 0 < cA → 0 < epsA → 0 ≤ δ1 → 0 ≤ p1 → δ1 + p1 < δ2 + p2 →
      0 < f1Bar → 0 < f2Bar →
      f1Factor r cA epsA δ2 p2 f1Bar < f1Factor r cA epsA δ1 p1 f1Bar ∧
      f2Factor r cA epsA δ1 p1 f2Bar < f2Factor r cA epsA δ2 p2 f2Bar ∧
      (∀ (mTotA mTotB α2B α1BB α1BA α2BA cB κB : ℝ),
        0 < mTotA → 0 < mTotB → 0 < α2B → 0 ≤ α1BB → 0 < α1BA → 0 < α2BA →
        0 < cB → 0 < κB →
        0 < epsTildeBExact mTotA mTotB α2B α1BB α1BA 0
              (f1Factor r cA epsA δ2 p2 f1Bar) 0 →
        halfTime (epsTildeBExact mTotA mTotB α2B α1BB α1BA 0
              (f1Factor r cA epsA δ1 p1 f1Bar) 0) cB κB <
          halfTime (epsTildeBExact mTotA mTotB α2B α1BB α1BA 0
              (f1Factor r cA epsA δ2 p2 f1Bar) 0) cB κB ∧
        halfTime (epsTildeBExact mTotA mTotB α2B α1BB 0 α2BA
              0 (f2Factor r cA epsA δ2 p2 f2Bar)) cB κB <
          halfTime (epsTildeBExact mTotA mTotB α2B α1BB 0 α2BA
              0 (f2Factor r cA epsA δ1 p1 f2Bar)) cB κB)) ∧
    (∀ (r cA x : ℝ), 0 < r → r < 1 → 0 < cA → 0 < x →
      0 < hGamma r cA x ∧
      hGamma r cA (x + 1 / cA) = ((r + cA * x) / (cA * x)) * hGamma r cA x ∧
      hGamma r cA x < hGamma r cA (x + 1 / cA) ∧
      0 ≤ f2BarGamma r cA x ∧
      (1 ≤ cA → 0 < f2BarGamma r cA x)) ∧
    (∀ (mTotA mTotB fracA fracB : ℝ), 0 < mTotA → 0 < mTotB →
      combinedFibrilFrac mTotA mTotB fracA fracB =
        (mTotA / (mTotA + mTotB)) * fracA + (mTotB / (mTotA + mTotB)) * fracB ∧
      combinedFibrilFrac mTotA mTotB 1 0 = mTotA / (mTotA + mTotB) ∧
      combinedFibrilFrac mTotA mTotB 1 1 = 1 ∧
      (0 < fracA → fracA < 1 → 0 < fracB → fracB < 1 →
        0 < combinedFibrilFrac mTotA mTotB fracA fracB ∧
        combinedFibrilFrac mTotA mTotB fracA fracB < 1)) ∧
    (∀ (mTotA mTotB α2B α1BB α1BA α2BA f1 f2 : ℝ),
      0 < mTotA → 0 < mTotB → 0 < α2B → 0 < α2BA → 0 < f2 →
      epsTildeBExact mTotA mTotB α2B 0 0 α2BA f1 f2 /
        epsTildeBPrintedEq7c mTotB α2B 0 0 α2BA f1 f2 = mTotA ∧
      epsTildeBExact mTotA mTotB α2B α1BB α1BA α2BA f1 f2 -
        epsTildeBPrintedEq7c mTotB α2B α1BB α1BA α2BA f1 f2 =
        (mTotA - 1) * f2 * α2BA / (2 * mTotB * α2B)) ∧
    (∀ (r cA epsA δA pA f1Bar f2Bar : ℝ),
      0 < r → 0 < cA → 0 < seedArg epsA δA pA → 0 < f1Bar → 0 < f2Bar →
      f2FactorPrintedEq8 r epsA δA pA f2Bar =
        (2 * cA) ^ r * f2Factor r cA epsA δA pA f2Bar ∧
      1 - f1FactorPrintedEq8 r epsA δA pA f1Bar =
        (2 * cA) ^ r * (1 - f1Factor r cA epsA δA pA f1Bar) ∧
      (1 / 2 < cA →
        f2Factor r cA epsA δA pA f2Bar < f2FactorPrintedEq8 r epsA δA pA f2Bar ∧
        f1FactorPrintedEq8 r epsA δA pA f1Bar < f1Factor r cA epsA δA pA f1Bar)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r cA epsA δ1 p1 δ2 p2 f1Bar f2Bar hr hcA hepsA hδ1 hp1 hseed hf1 hf2
    have harg1_pos : 0 < seedArg epsA δ1 p1 := by unfold seedArg; linarith
    have harg_lt : seedArg epsA δ1 p1 < seedArg epsA δ2 p2 := by unfold seedArg; linarith
    have hpow_lt : (seedArg epsA δ1 p1 / (2 * cA)) ^ r < (seedArg epsA δ2 p2 / (2 * cA)) ^ r :=
      Real.rpow_lt_rpow (by positivity) (div_lt_div_of_pos_right harg_lt (by linarith)) hr
    have hf1_lt : f1Factor r cA epsA δ2 p2 f1Bar < f1Factor r cA epsA δ1 p1 f1Bar := by
      unfold f1Factor
      nlinarith
    have hf2_lt : f2Factor r cA epsA δ1 p1 f2Bar < f2Factor r cA epsA δ2 p2 f2Bar := by
      unfold f2Factor
      exact mul_lt_mul_of_pos_right hpow_lt hf2
    refine ⟨hf1_lt, hf2_lt, ?_⟩
    intro mTotA mTotB α2B α1BB α1BA α2BA cB κB hmA hmB hα2B hα1BB hα1BA hα2BA hcB hκB hε_pos
    have hht_mono : ∀ ε1 ε2 : ℝ, 0 < ε1 → ε1 < ε2 → halfTime ε2 cB κB < halfTime ε1 cB κB := by
      intro ε1 ε2 hε1 hε12
      exact (solution_general_integrated_rate_law_and_erratum1.2.2.1 ε1 cB κB hε1 hcB hκB).2.2.2.2
        ε2 hε12
    have hpri_lt : epsTildeBExact mTotA mTotB α2B α1BB α1BA 0 (f1Factor r cA epsA δ2 p2 f1Bar) 0 <
        epsTildeBExact mTotA mTotB α2B α1BB α1BA 0 (f1Factor r cA epsA δ1 p1 f1Bar) 0 := by
      unfold epsTildeBExact
      apply div_lt_div_of_pos_right _ (by positivity)
      nlinarith
    have hsec_pos : 0 < epsTildeBExact mTotA mTotB α2B α1BB 0 α2BA 0
        (f2Factor r cA epsA δ1 p1 f2Bar) := by
      unfold epsTildeBExact f2Factor
      have hf2_pos : 0 < (seedArg epsA δ1 p1 / (2 * cA)) ^ r * f2Bar :=
        mul_pos (Real.rpow_pos_of_pos (div_pos harg1_pos (by linarith)) r) hf2
      exact div_pos (by nlinarith [mul_pos hmA hα2BA]) (by positivity)
    have hsec_lt : epsTildeBExact mTotA mTotB α2B α1BB 0 α2BA 0 (f2Factor r cA epsA δ1 p1 f2Bar) <
        epsTildeBExact mTotA mTotB α2B α1BB 0 α2BA 0 (f2Factor r cA epsA δ2 p2 f2Bar) := by
      unfold epsTildeBExact
      apply div_lt_div_of_pos_right _ (by positivity)
      nlinarith [mul_pos hmA hα2BA]
    exact ⟨hht_mono _ _ hε_pos hpri_lt, hht_mono _ _ hsec_pos hsec_lt⟩
  · intro r cA x hr hr1 hcA hx
    have ha_pos : 0 < cA * x := mul_pos hcA hx
    have h1mr_pos : 0 < 1 - r := by linarith
    have hg1 : 0 < Real.Gamma (1 - r) := Real.Gamma_pos_of_pos h1mr_pos
    have hg2 : 0 < Real.Gamma (r + cA * x) := Real.Gamma_pos_of_pos (by linarith)
    have hg3 : 0 < Real.Gamma (cA * x) := Real.Gamma_pos_of_pos ha_pos
    have hh_pos : 0 < hGamma r cA x := by
      unfold hGamma
      exact div_pos (mul_pos hg1 hg2) hg3
    have hshift : hGamma r cA (x + 1 / cA) = ((r + cA * x) / (cA * x)) * hGamma r cA x := by
      unfold hGamma
      have harg : cA * (x + 1 / cA) = cA * x + 1 := by field_simp [ne_of_gt hcA]
      rw [harg, show r + (cA * x + 1) = (r + cA * x) + 1 by ring,
        Real.Gamma_add_one (ne_of_gt (show 0 < r + cA * x by linarith)),
        Real.Gamma_add_one (ne_of_gt ha_pos)]
      field_simp [ne_of_gt ha_pos, ne_of_gt hg3]
    have hshift_gt : hGamma r cA x < hGamma r cA (x + 1 / cA) := by
      rw [hshift]
      have hrat : 1 < (r + cA * x) / (cA * x) := by
        rw [one_lt_div ha_pos]; linarith
      nlinarith
    have hconv := Real.convexOn_log_Gamma
    have hslope_le : ∀ (a b c : ℝ), 0 < a → a < b → b < c →
        (Real.log (Real.Gamma b) - Real.log (Real.Gamma a)) / (b - a) ≤
        (Real.log (Real.Gamma c) - Real.log (Real.Gamma a)) / (c - a) := by
      intro a b c ha hab hbc
      have h := hconv.secant_mono ha (lt_trans ha hab) (lt_trans (lt_trans ha hab) hbc)
        (ne_of_gt hab) (ne_of_gt (lt_trans hab hbc)) (le_of_lt hbc)
      simpa [Function.comp] using h
    have hslope_le2 : ∀ (a b c : ℝ), 0 < a → a < b → b < c →
        (Real.log (Real.Gamma c) - Real.log (Real.Gamma a)) / (c - a) ≤
        (Real.log (Real.Gamma c) - Real.log (Real.Gamma b)) / (c - b) := by
      intro a b c ha hab hbc
      have h := hconv.secant_mono (lt_trans (lt_trans ha hab) hbc) ha (lt_trans ha hab)
        (ne_of_lt (lt_trans hab hbc)) (ne_of_lt hbc) (le_of_lt hab)
      have h1 : (Real.log (Real.Gamma a) - Real.log (Real.Gamma c)) / (a - c) =
          (Real.log (Real.Gamma c) - Real.log (Real.Gamma a)) / (c - a) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      have h2 : (Real.log (Real.Gamma b) - Real.log (Real.Gamma c)) / (b - c) =
          (Real.log (Real.Gamma c) - Real.log (Real.Gamma b)) / (c - b) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      simpa [Function.comp, h1, h2] using h
    have hlog_inc : ∀ (u d : ℝ), 0 < u → 0 < d →
        Real.log (Real.Gamma (u + r)) - Real.log (Real.Gamma u) ≤
        Real.log (Real.Gamma (u + d + r)) - Real.log (Real.Gamma (u + d)) := by
      intro u d hu hd
      have h1 := hslope_le u (u + r) (u + d + r) hu (by linarith) (by linarith)
      have h2 := hslope_le2 u (u + d) (u + d + r) hu (by linarith) (by linarith)
      have h3 : (Real.log (Real.Gamma (u + r)) - Real.log (Real.Gamma u)) / r ≤
          (Real.log (Real.Gamma (u + d + r)) - Real.log (Real.Gamma (u + d))) / r := by
        have hs1 : u + r - u = r := by ring
        have hs2 : u + d + r - (u + d) = r := by ring
        rw [hs1] at h1
        rw [hs2] at h2
        exact le_trans h1 h2
      exact (div_le_div_iff_of_pos_right hr).mp h3
    have hf2_nonneg : 0 ≤ f2BarGamma r cA x := by
      unfold f2BarGamma hGamma
      have ha := ha_pos
      have hlog := hlog_inc (cA * x) cA ha hcA
      have hexp := Real.exp_le_exp.mpr hlog
      have hgp1 : 0 < Real.Gamma (cA * x + r) := Real.Gamma_pos_of_pos (by linarith)
      have hgp2 : 0 < Real.Gamma (cA * x + cA + r) := Real.Gamma_pos_of_pos (by linarith)
      have hgp3 : 0 < Real.Gamma (cA * x + cA) := Real.Gamma_pos_of_pos (by linarith)
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log hgp1, Real.exp_log hg3,
        Real.exp_log hgp2, Real.exp_log hgp3] at hexp
      have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt hg1)
      have hrew1 : cA * (x + 1) = cA * x + cA := by ring
      have hrew2 : r + cA * x = cA * x + r := by ring
      have hrew3 : r + (cA * x + cA) = cA * x + cA + r := by ring
      rw [hrew1, hrew2, hrew3]
      linarith [show Real.Gamma (1 - r) * (Real.Gamma (cA * x + r) / Real.Gamma (cA * x)) =
          Real.Gamma (1 - r) * Real.Gamma (cA * x + r) / Real.Gamma (cA * x) by ring,
        show Real.Gamma (1 - r) * (Real.Gamma (cA * x + cA + r) / Real.Gamma (cA * x + cA)) =
          Real.Gamma (1 - r) * Real.Gamma (cA * x + cA + r) / Real.Gamma (cA * x + cA) by ring]
    refine ⟨hh_pos, hshift, hshift_gt, hf2_nonneg, ?_⟩
    intro hcA1
    unfold f2BarGamma hGamma
    set u := cA * x
    have hu : 0 < u := ha_pos
    have hstep1 : (Real.log (Real.Gamma (u + r)) - Real.log (Real.Gamma u)) / r ≤
        Real.log (Real.Gamma (u + 1)) - Real.log (Real.Gamma u) := by
      have h := hslope_le u (u + r) (u + 1) hu (by linarith) (by linarith)
      simpa [show u + r - u = r by ring, show u + 1 - u = (1 : ℝ) by ring] using h
    have hstep2 : Real.log (Real.Gamma (u + 1)) - Real.log (Real.Gamma u) = Real.log u := by
      rw [Real.Gamma_add_one (ne_of_gt hu), Real.log_mul (ne_of_gt hu) (ne_of_gt hg3)]
      ring
    have hstep3 : Real.log u < Real.log (u + r) := Real.log_lt_log hu (by linarith)
    have hstep4 : Real.log (u + r) =
        Real.log (Real.Gamma (u + r + 1)) - Real.log (Real.Gamma (u + r)) := by
      have hgu_r : 0 < Real.Gamma (u + r) := Real.Gamma_pos_of_pos (by linarith)
      rw [Real.Gamma_add_one (ne_of_gt (show 0 < u + r by linarith)),
        Real.log_mul (ne_of_gt (show 0 < u + r by linarith)) (ne_of_gt hgu_r)]
      ring
    have hstep5 : Real.log (Real.Gamma (u + r + 1)) - Real.log (Real.Gamma (u + r)) ≤
        (Real.log (Real.Gamma (u + 1 + r)) - Real.log (Real.Gamma (u + 1))) / r := by
      have h := hslope_le2 (u + r) (u + 1) (u + 1 + r) (by linarith) (by linarith) (by linarith)
      simpa [show u + 1 + r - (u + r) = (1 : ℝ) by ring, show u + 1 + r - (u + 1) = r by ring,
        show u + r + 1 = u + 1 + r by ring] using h
    have hstep6 : Real.log (Real.Gamma (u + 1 + r)) - Real.log (Real.Gamma (u + 1)) ≤
        Real.log (Real.Gamma (u + cA + r)) - Real.log (Real.Gamma (u + cA)) := by
      by_cases heq : cA = 1
      · rw [heq]
      · have hd : 0 < cA - 1 := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr heq))
        have h := hlog_inc (u + 1) (cA - 1) (by linarith) hd
        simpa [show u + 1 + (cA - 1) = u + cA by ring] using h
    have hstrict_log : Real.log (Real.Gamma (u + r)) - Real.log (Real.Gamma u) <
        Real.log (Real.Gamma (u + cA + r)) - Real.log (Real.Gamma (u + cA)) := by
      have hlt_div : (Real.log (Real.Gamma (u + r)) - Real.log (Real.Gamma u)) / r <
          (Real.log (Real.Gamma (u + 1 + r)) - Real.log (Real.Gamma (u + 1))) / r :=
        lt_of_le_of_lt (hstep2 ▸ hstep1) (lt_of_lt_of_le (hstep4 ▸ hstep3) hstep5)
      have hlt_1 := (div_lt_div_iff_of_pos_right hr).mp hlt_div
      exact lt_of_lt_of_le hlt_1 hstep6
    have hexp := Real.exp_lt_exp.mpr hstrict_log
    have hgp1 : 0 < Real.Gamma (u + r) := Real.Gamma_pos_of_pos (by linarith)
    have hgp2 : 0 < Real.Gamma (u + cA + r) := Real.Gamma_pos_of_pos (by linarith)
    have hgp3 : 0 < Real.Gamma (u + cA) := Real.Gamma_pos_of_pos (by linarith)
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hgp1, Real.exp_log hg3,
      Real.exp_log hgp2, Real.exp_log hgp3] at hexp
    have hmul := mul_lt_mul_of_pos_left hexp hg1
    have hrew1 : cA * (x + 1) = u + cA := by dsimp only [u]; ring
    have hrew2 : r + cA * x = u + r := by dsimp only [u]; ring
    have hrew3 : r + (u + cA) = u + cA + r := by ring
    rw [hrew1, hrew2, hrew3]
    linarith [show Real.Gamma (1 - r) * (Real.Gamma (u + r) / Real.Gamma u) =
        Real.Gamma (1 - r) * Real.Gamma (u + r) / Real.Gamma u by ring,
      show Real.Gamma (1 - r) * (Real.Gamma (u + cA + r) / Real.Gamma (u + cA)) =
        Real.Gamma (1 - r) * Real.Gamma (u + cA + r) / Real.Gamma (u + cA) by ring]
  · intro mTotA mTotB fracA fracB hmA hmB
    have hsum_pos : 0 < mTotA + mTotB := by linarith
    have hsum_ne : mTotA + mTotB ≠ 0 := ne_of_gt hsum_pos
    have hconv : combinedFibrilFrac mTotA mTotB fracA fracB =
        (mTotA / (mTotA + mTotB)) * fracA + (mTotB / (mTotA + mTotB)) * fracB := by
      unfold combinedFibrilFrac
      field_simp [hsum_ne]
    have hplat : combinedFibrilFrac mTotA mTotB 1 0 = mTotA / (mTotA + mTotB) := by
      unfold combinedFibrilFrac; ring
    have hsat : combinedFibrilFrac mTotA mTotB 1 1 = 1 := by
      unfold combinedFibrilFrac
      field_simp [hsum_ne]
    refine ⟨hconv, hplat, hsat, ?_⟩
    intro hfA0 hfA1 hfB0 hfB1
    unfold combinedFibrilFrac
    exact ⟨div_pos (by nlinarith) hsum_pos, (div_lt_one hsum_pos).mpr (by nlinarith)⟩
  · intro mTotA mTotB α2B α1BB α1BA α2BA f1 f2 hmA hmB hα2B hα2BA hf2
    unfold epsTildeBExact epsTildeBPrintedEq7c
    have hden_ne : 2 * mTotB * α2B ≠ 0 := by positivity
    have hnum_ne : f2 * α2BA ≠ 0 := by positivity
    constructor
    · field_simp [hden_ne, hnum_ne]
      ring
    · field_simp [hden_ne]
      ring
  · intro r cA epsA δA pA f1Bar f2Bar hr hcA harg hf1 hf2
    unfold f1Factor f2Factor f1FactorPrintedEq8 f2FactorPrintedEq8
    have hsplit : (seedArg epsA δA pA / (2 * cA)) ^ r =
        (seedArg epsA δA pA) ^ r / (2 * cA) ^ r :=
      Real.div_rpow (le_of_lt harg) (by positivity) r
    have h2c_pos : 0 < (2 * cA) ^ r := Real.rpow_pos_of_pos (by linarith) r
    have heq2 : seedArg epsA δA pA ^ r * f2Bar =
        (2 * cA) ^ r * ((seedArg epsA δA pA / (2 * cA)) ^ r * f2Bar) := by
      rw [hsplit]
      field_simp [ne_of_gt h2c_pos]
    have heq1 : 1 - (1 - seedArg epsA δA pA ^ r * f1Bar) =
        (2 * cA) ^ r * (1 - (1 - (seedArg epsA δA pA / (2 * cA)) ^ r * f1Bar)) := by
      rw [hsplit]
      field_simp [ne_of_gt h2c_pos]
      ring
    refine ⟨heq2, heq1, ?_⟩
    intro hcA_gt
    have hgt1 : 1 < (2 * cA) ^ r := Real.one_lt_rpow (by linarith) hr
    have hbase2_pos : 0 < (seedArg epsA δA pA / (2 * cA)) ^ r * f2Bar :=
      mul_pos (Real.rpow_pos_of_pos (div_pos harg (by linarith)) r) hf2
    have hbase1_pos : 0 < (seedArg epsA δA pA / (2 * cA)) ^ r * f1Bar :=
      mul_pos (Real.rpow_pos_of_pos (div_pos harg (by linarith)) r) hf1
    constructor
    · rw [heq2]; nlinarith
    · have hlt : (seedArg epsA δA pA / (2 * cA)) ^ r * f1Bar <
          seedArg epsA δA pA ^ r * f1Bar := by
        have h' : seedArg epsA δA pA ^ r * f1Bar =
            (2 * cA) ^ r * ((seedArg epsA δA pA / (2 * cA)) ^ r * f1Bar) := by
          rw [hsplit]; field_simp [ne_of_gt h2c_pos]
        rw [h']; nlinarith
      linarith

/-! ### Suite 7: Experimental Abeta42 + Abeta40/38/37 Witnesses & MRE Model Selection -/

/-- **Suite 7 (Tables S1 & S4, Figs. 2 & 5, Appendix B)**:
    Verifies concrete exact rational evaluations on published Tables S1 and S4 Alzheimer's
    Abeta42+Abeta40 co-aggregation experiments: strong cross-inhibition (`> 2x` reduction of
    `alpha_{2,a}` at 3 uM Abeta40), concrete Erratum 4 (`> 80%` inflation of `n_2'(a)` by Eq. B3's
    frozen `m_a(0)`), concrete Erratum 3 (`2 c_a > 5/2` at 3 uM and `> 14/5` at 5 uM), Table S4's
    deep Abeta40 saturation (`n_2'(b) < 1/100`, `c_b > 29/10`) and strict timescale separation
    (`kappa_a > 4 * kappa_b`, confirming `r = kappa_b / kappa_a < 1/4 < 1`), plus all published
    empirical MRE orderings (Figs. 2 and 5). -/
theorem solution_experimental_abeta_coaggregation_witnesses :
    (satTermA witnessTableS1_Ab42_Ab40 3 = (900 : ℝ) / 121 ∧
      inhibTermBA witnessTableS1_Ab42_Ab40 3 3 = (360000 : ℝ) / 28561 ∧
      alpha2_A witnessTableS1_Ab42_Ab40 3 3 < alpha2_A witnessTableS1_Ab42_Ab40 3 0 / 2 ∧
      (18 : ℝ) / 10 * n2EffA witnessTableS1_Ab42_Ab40 3 3 <
        n2EffA_FrozenB3 witnessTableS1_Ab42_Ab40 3 3 ∧
      c1MatchOne (n2EffA_FrozenB3 witnessTableS1_Ab42_Ab40 3 3) < 9 / 10 ∧
      12 / 10 < c1MatchOne (n2EffA witnessTableS1_Ab42_Ab40 3 3) ∧
      5 / 2 < 2 * c1MatchOne (n2EffA witnessTableS1_Ab42_Ab40 3 3) ∧
      14 / 5 < 2 * c1MatchOne (n2EffA witnessTableS1_Ab42_Ab40 5 3)) ∧
    (n2EffPure 2 ((81 : ℝ) / 1000) (3 / 2) < 1 / 100 ∧
      29 / 10 < c1MatchOne (n2EffPure 2 ((81 : ℝ) / 1000) (3 / 2)) ∧
      let κA_sq := alphaE_A witnessTableS4_Ab42 (3 / 2) *
        alpha2_A witnessTableS4_Ab42 (3 / 2) (3 / 2)
      let κB_sq := ((3 : ℝ) / 2) *
        (2 * (488 / 10) * ((3 : ℝ) / 2) ^ (2 : ℝ) / (1 + ((3 / 2) / (81 / 1000)) ^ (2 : ℝ)))
      4 * Real.sqrt κB_sq < Real.sqrt κA_sq) ∧
    (((18 : ℝ) / 10000 < 49 / 10000 ∧ (49 : ℝ) / 10000 < 79 / 10000) ∧
      ((19 : ℝ) / 10000 < 37 / 10000 ∧ (37 : ℝ) / 10000 < 49 / 10000) ∧
      ((52 : ℝ) / 10000 < 94 / 10000 ∧ (94 : ℝ) / 10000 < 140 / 10000) ∧
      ((21 : ℝ) / 10000 + 19 / 10000 < 18 / 10000 + 31 / 10000 ∧
       (18 : ℝ) / 10000 + 31 / 10000 < 49 / 10000 + 43 / 10000 ∧
       (19 : ℝ) / 10000 < 31 / 10000 ∧ (31 : ℝ) / 10000 < 43 / 10000)) := by
  have hS3 : satTermA witnessTableS1_Ab42_Ab40 3 = (900 : ℝ) / 121 := by
    unfold satTermA witnessTableS1_Ab42_Ab40; norm_num
  have hI33 : inhibTermBA witnessTableS1_Ab42_Ab40 3 3 = (360000 : ℝ) / 28561 := by
    unfold inhibTermBA witnessTableS1_Ab42_Ab40; norm_num
  have hI30 : inhibTermBA witnessTableS1_Ab42_Ab40 3 0 = 0 := by
    unfold inhibTermBA witnessTableS1_Ab42_Ab40; norm_num
  have hS5 : satTermA witnessTableS1_Ab42_Ab40 5 = (2500 : ℝ) / 121 := by
    unfold satTermA witnessTableS1_Ab42_Ab40; norm_num
  have hI53 : inhibTermBA witnessTableS1_Ab42_Ab40 5 3 = (600000 : ℝ) / 28561 := by
    unfold inhibTermBA witnessTableS1_Ab42_Ab40; norm_num
  have hn2_33 : n2EffA witnessTableS1_Ab42_Ab40 3 3 =
      (2 + (360000 : ℝ) / 28561) / (1 + 900 / 121 + 360000 / 28561) := by
    unfold n2EffA; rw [hS3, hI33]; unfold witnessTableS1_Ab42_Ab40; norm_num
  have hn2_fr33 : n2EffA_FrozenB3 witnessTableS1_Ab42_Ab40 3 3 =
      2 * (1 + (360000 : ℝ) / 28561) / (1 + 900 / 121 + 360000 / 28561) := by
    unfold n2EffA_FrozenB3; rw [hS3, hI33]; unfold witnessTableS1_Ab42_Ab40; norm_num
  have hn2_53 : n2EffA witnessTableS1_Ab42_Ab40 5 3 =
      (2 + (600000 : ℝ) / 28561) / (1 + 2500 / 121 + 600000 / 28561) := by
    unfold n2EffA; rw [hS5, hI53]; unfold witnessTableS1_Ab42_Ab40; norm_num
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hS3, hI33, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold alpha2_A
      rw [hS3, hI33, hI30]
      unfold witnessTableS1_Ab42_Ab40
      norm_num
    · rw [hn2_33, hn2_fr33]; norm_num
    · unfold c1MatchOne; rw [hn2_fr33]; norm_num
    · unfold c1MatchOne; rw [hn2_33]; norm_num
    · unfold c1MatchOne; rw [hn2_33]; norm_num
    · unfold c1MatchOne; rw [hn2_53]; norm_num
  · refine ⟨?_, ?_, ?_⟩
    · unfold n2EffPure; norm_num
    · unfold c1MatchOne n2EffPure; norm_num
    · intro κA_sq κB_sq
      have hκA : κA_sq = (3 / 2) * (2 * (172 / 10) * ((3 : ℝ) / 2) ^ (2 : ℝ) /
          (1 + ((3 / 2) / (11 / 10)) ^ (2 : ℝ) +
            ((3 / 2) / (845 / 1000)) ^ (1 : ℝ) * ((3 / 2) / (845 / 1000)) ^ (1 : ℝ))) := by
        dsimp only [κA_sq]
        unfold alphaE_A alpha2_A satTermA inhibTermBA witnessTableS4_Ab42
        ring
      have hκB_nn : 0 ≤ κB_sq := by
        dsimp only [κB_sq]; positivity
      have hsq_lt : 16 * κB_sq < κA_sq := by
        rw [hκA]
        dsimp only [κB_sq]
        norm_num
      have h4_eq : 4 * Real.sqrt κB_sq = Real.sqrt (16 * κB_sq) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
        have h16 : Real.sqrt (16 : ℝ) = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h16]
      rw [h4_eq]
      exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
  · norm_num

end

end BioProblems.AmyloidCoAggregationRateLaw
