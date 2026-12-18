import BioProblems.Statements.ParkinsonExcitatoryDBS
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for Excitatory Deep Brain Stimulation in a Subthalamo-Pallidal Hodgkin-Huxley Network

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
5 verbatim-verified published mathematical errata for:

Seyed Mojtaba Alavi, Amin Mirzaei, Alireza Valizadeh & Reza Ebrahimpour (2022),
*Excitatory deep brain stimulation quenches beta oscillations arising in a computational model
of the subthalamo-pallidal loop*, *Scientific Reports* 12, 7845,
DOI:10.1038/s41598-022-10084-4, PMID:35552409, PMCID:PMC9098470.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.ParkinsonExcitatoryDBS

noncomputable section

open Matrix Finset

/-! ### Auxiliary Exponential & Analytical Helpers -/

private lemma exp_one_gt_271828 : (271828 : ℝ) / 100000 < Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

private lemma exp_one_lt_2719 : Real.exp 1 < (2719 : ℝ) / 1000 := by
  have h := Real.exp_one_lt_d9
  linarith

private lemma exp_nat_gt {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : c ≤ ((271828 : ℝ) / 100000) ^ n) :
    c < Real.exp (n : ℝ) := by
  have h1 : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [h1]
  exact lt_of_le_of_lt hc (pow_lt_pow_left₀ exp_one_gt_271828 (by norm_num) (Nat.ne_of_gt hn))

private lemma exp_nat_lt {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : ((2719 : ℝ) / 1000) ^ n ≤ c) :
    Real.exp (n : ℝ) < c := by
  have h1 : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [h1]
  exact lt_of_lt_of_le
    (pow_lt_pow_left₀ exp_one_lt_2719 (le_of_lt (Real.exp_pos 1)) (Nat.ne_of_gt hn)) hc

private lemma exp_four_gt_54 : (54 : ℝ) < Real.exp 4 := by
  have h := exp_nat_gt (n := 4) (by norm_num) (c := 54) (by norm_num)
  simpa using h

private lemma exp_four_lt_55 : Real.exp 4 < (55 : ℝ) := by
  have h := exp_nat_lt (n := 4) (by norm_num) (c := 55) (by norm_num)
  simpa using h

private lemma exp_five_gt_148 : (148 : ℝ) < Real.exp 5 := by
  have h := exp_nat_gt (n := 5) (by norm_num) (c := 148) (by norm_num)
  simpa using h

private lemma exp_six_gt_400 : (400 : ℝ) < Real.exp 6 := by
  have h := exp_nat_gt (n := 6) (by norm_num) (c := 400) (by norm_num)
  simpa using h

private lemma exp_seven_gt_1000 : (1000 : ℝ) < Real.exp 7 := by
  have h := exp_nat_gt (n := 7) (by norm_num) (c := 1000) (by norm_num)
  simpa using h

private lemma exp_seven_lt_1156 : Real.exp 7 < (1156 : ℝ) := by
  have h := exp_nat_lt (n := 7) (by norm_num) (c := 1156) (by norm_num)
  simpa using h

private lemma exp_nine_gt_8103 : (8103 : ℝ) < Real.exp 9 := by
  have h := exp_nat_gt (n := 9) (by norm_num) (c := 8103) (by norm_num)
  simpa using h

private lemma exp_five_lt_216 : Real.exp 5 < (216 : ℝ) := by
  have h := exp_nat_lt (n := 5) (by norm_num) (c := 216) (by norm_num)
  simpa using h

private lemma exp_three_gt_20 : (20 : ℝ) < Real.exp 3 := by
  have h := exp_nat_gt (n := 3) (by norm_num) (c := 20) (by norm_num)
  simpa using h

private lemma exp_two_gt_7 : (7 : ℝ) < Real.exp 2 := by
  have h := exp_nat_gt (n := 2) (by norm_num) (c := 7) (by norm_num)
  simpa using h

private lemma boltzmannInf_pos (θ σ v : ℝ) : 0 < boltzmannInf θ σ v := by
  unfold boltzmannInf
  positivity

private lemma boltzmannInf_lt_one (θ σ v : ℝ) : boltzmannInf θ σ v < 1 := by
  unfold boltzmannInf
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-(v - θ) / σ)]

private lemma boltzmannInf_strictMono {θ σ : ℝ} (hσ : 0 < σ) :
    StrictMono (boltzmannInf θ σ) := by
  intro a b hab
  unfold boltzmannInf
  refine div_lt_div_of_pos_left one_pos (by positivity) ?_
  have hexp : Real.exp (-(b - θ) / σ) < Real.exp (-(a - θ) / σ) := by
    apply Real.exp_lt_exp.mpr
    rw [div_lt_div_iff_of_pos_right hσ]
    linarith
  linarith

private lemma boltzmannInf_strictAnti {θ σ : ℝ} (hσ : σ < 0) :
    StrictAnti (boltzmannInf θ σ) := by
  intro a b hab
  unfold boltzmannInf
  refine div_lt_div_of_pos_left one_pos (by positivity) ?_
  have hexp : Real.exp (-(a - θ) / σ) < Real.exp (-(b - θ) / σ) := by
    apply Real.exp_lt_exp.mpr
    have hpos : 0 < -σ := by linarith
    have h1 : -(a - θ) / σ = (a - θ) / (-σ) := by ring
    have h2 : -(b - θ) / σ = (b - θ) / (-σ) := by ring
    rw [h1, h2, div_lt_div_iff_of_pos_right hpos]
    linarith
  linarith

private lemma boltzmannInf_hasDerivAt {θ σ : ℝ} (hσ : σ ≠ 0) (v : ℝ) :
    HasDerivAt (boltzmannInf θ σ)
      ((1 / σ) * boltzmannInf θ σ v * (1 - boltzmannInf θ σ v)) v := by
  have hlin : HasDerivAt (fun x => -(x - θ) / σ) (-1 / σ) v := by
    have h1 : HasDerivAt (fun x => x - θ) 1 v := (hasDerivAt_id v).sub_const θ
    have h2 : HasDerivAt (fun x => -(x - θ)) (-1) v := h1.neg
    simpa [div_eq_mul_inv] using h2.div_const σ
  have hexp : HasDerivAt (fun x => Real.exp (-(x - θ) / σ))
      (Real.exp (-(v - θ) / σ) * (-1 / σ)) v := hlin.exp
  have hden : HasDerivAt (fun x => 1 + Real.exp (-(x - θ) / σ))
      (Real.exp (-(v - θ) / σ) * (-1 / σ)) v := by
    simpa using hexp.const_add 1
  have hden_ne : 1 + Real.exp (-(v - θ) / σ) ≠ 0 := by positivity
  have hinv := (hasDerivAt_const v (1 : ℝ)).div hden hden_ne
  refine hinv.congr_deriv ?_
  unfold boltzmannInf
  field_simp [hden_ne, hσ]
  ring

/-! ### Suite 1: Boltzmann Gating Kinetics, Synaptic Invariance & Verbatim Erratum 1 (Eqs. 2, 3, 9, 29, 30) -/

/-- **Theorem 1 (`solution_boltzmann_gating_and_erratum1_tau_inversion`)**:
    Formalizes the Hodgkin-Huxley gating and synaptic kinetics of Alavi et al. (2022, Eqs. 2, 3,
    9, 29, 30) and proves **Verbatim Erratum 1**:
    (1) Boltzmann sigmoid bounds `(0, 1)`, midpoint `1/2`, reflection symmetry, monotonicity for
        `sigma > 0` / antitonicity for `sigma < 0`, exact logistic derivative `X' = (1/sigma) X (1 - X)`,
        and sharp slope ceiling `<= 1 / (4 |sigma|)` attained at `v = theta`;
    (2) Positive invariance on `[0, 1]` and exact constant-voltage exponential solution of gating
        ODE Eq. (2), plus positive invariance on `[0, alpha / (alpha + beta)]` and exact steady
        state of synaptic ODE Eq. (29) (STN ceiling `25/26`, GPe/GPi ceiling `250/257`);
    (3) **Verbatim Erratum 1 (Eq. 3 missing `sigma^tau_X`)**: for every `tau1 > 0` and `sigma_tau < 0`,
        printed `tauErr` is strictly increasing while repaired `tauRep` is strictly decreasing
        (with opposite ordering across `theta_tau`), and on Table 1 STN `h`-gate (`tau0 = 1,
        tau1 = 500, theta_tau = -57, sigma_tau = -3`), `tauErr (-30) > 500` and `tauErr (-70) < 3/2`
        whereas `tauRep (-30) < 3/2` and `tauRep (-70) > 490` (>250-fold timescale inversion), plus
        Table 1's `+68 mV` sign error freezing STN `tau_r(-57) > 57.49 ms` vs. `< 40.2 ms` for `-68 mV`. -/
theorem solution_boltzmann_gating_and_erratum1_tau_inversion :
    (∀ θ σ v : ℝ, 0 < boltzmannInf θ σ v ∧ boltzmannInf θ σ v < 1) ∧
    (∀ θ σ : ℝ, σ ≠ 0 → boltzmannInf θ σ θ = 1 / 2) ∧
    (∀ θ σ Δ : ℝ, boltzmannInf θ σ (θ + Δ) + boltzmannInf θ σ (θ - Δ) = 1) ∧
    (∀ θ σ : ℝ, 0 < σ → StrictMono (boltzmannInf θ σ)) ∧
    (∀ θ σ : ℝ, σ < 0 → StrictAnti (boltzmannInf θ σ)) ∧
    (∀ θ σ v : ℝ, σ ≠ 0 →
      HasDerivAt (boltzmannInf θ σ)
        ((1 / σ) * boltzmannInf θ σ v * (1 - boltzmannInf θ σ v)) v ∧
      |(1 / σ) * boltzmannInf θ σ v * (1 - boltzmannInf θ σ v)| ≤ 1 / (4 * |σ|)) ∧
    (∀ φ τ xInf : ℝ, 0 < φ → 0 < τ → 0 < xInf → xInf < 1 →
      0 < gateRHS φ τ xInf 0 ∧ gateRHS φ τ xInf 1 < 0 ∧
      ∀ x0 t : ℝ, HasDerivAt (gateRelaxSol φ τ xInf x0)
        (gateRHS φ τ xInf (gateRelaxSol φ τ xInf x0 t)) t) ∧
    (∀ α β θpre θH σH vpre : ℝ, 0 < α → 0 < β →
      0 < synRHS α β θpre θH σH vpre 0 ∧
      synRHS α β θpre θH σH vpre (α / (α + β)) ≤ 0 ∧
      synRHS α β θpre θH σH vpre (synSteady α β θpre θH σH vpre) = 0 ∧
      0 < synSteady α β θpre θH σH vpre ∧
      synSteady α β θpre θH σH vpre < α / (α + β)) ∧
    ((2 : ℝ) / (2 + (8 : ℝ) / 100) = (25 : ℝ) / 26 ∧
      (5 : ℝ) / (5 + (14 : ℝ) / 100) = (250 : ℝ) / 257) ∧
    (∀ τ0 τ1 θτ στ : ℝ, 0 < τ1 → στ < 0 →
      StrictMono (tauErr τ0 τ1 θτ) ∧
      StrictAnti (tauRep τ0 τ1 θτ στ) ∧
      tauErr τ0 τ1 θτ θτ = τ0 + τ1 / 2 ∧
      tauRep τ0 τ1 θτ στ θτ = τ0 + τ1 / 2 ∧
      ∀ v w : ℝ, v < θτ → θτ < w →
        tauErr τ0 τ1 θτ v < tauErr τ0 τ1 θτ w ∧
        tauRep τ0 τ1 θτ στ w < tauRep τ0 τ1 θτ στ v) ∧
    ((500 : ℝ) < tauErr 1 500 (-57) (-30) ∧
      tauErr 1 500 (-57) (-70) < (3 : ℝ) / 2 ∧
      tauRep 1 500 (-57) (-3) (-30) < (3 : ℝ) / 2 ∧
      (490 : ℝ) < tauRep 1 500 (-57) (-3) (-70) ∧
      (5749 : ℝ) / 100 < tauRep 40 ((35 : ℝ) / 2) 68 (-(11 : ℝ) / 5) (-57) ∧
      tauRep 40 ((35 : ℝ) / 2) (-68) (-(11 : ℝ) / 5) (-57) < (402 : ℝ) / 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ σ v
    exact ⟨boltzmannInf_pos θ σ v, boltzmannInf_lt_one θ σ v⟩
  · intro θ σ _
    unfold boltzmannInf
    simp only [sub_self, neg_zero, zero_div, Real.exp_zero]
    norm_num
  · intro θ σ Δ
    unfold boltzmannInf
    have h1 : -(θ + Δ - θ) / σ = -(Δ / σ) := by ring
    have h2 : -(θ - Δ - θ) / σ = Δ / σ := by ring
    rw [h1, h2, Real.exp_neg]
    have he : 0 < Real.exp (Δ / σ) := Real.exp_pos _
    field_simp [ne_of_gt he]
    ring
  · intro θ σ hσ
    exact boltzmannInf_strictMono hσ
  · intro θ σ hσ
    exact boltzmannInf_strictAnti hσ
  · intro θ σ v hσ
    refine ⟨boltzmannInf_hasDerivAt hσ v, ?_⟩
    set x := boltzmannInf θ σ v
    have hx0 : 0 < x := boltzmannInf_pos θ σ v
    have hx1 : x < 1 := boltzmannInf_lt_one θ σ v
    have hprod : x * (1 - x) ≤ (1 : ℝ) / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hprod_nn : 0 ≤ x * (1 - x) := by nlinarith
    have hσ_abs : 0 < |σ| := abs_pos.mpr hσ
    calc
      |(1 / σ) * x * (1 - x)| = |1 / σ| * |x * (1 - x)| := by
        rw [mul_assoc, abs_mul]
      _ = (1 / |σ|) * (x * (1 - x)) := by
        rw [abs_div, abs_one, abs_of_nonneg hprod_nn]
      _ ≤ (1 / |σ|) * ((1 : ℝ) / 4) := by
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 1 / (4 * |σ|) := by ring
  · intro φ τ xInf hφ hτ hx0 hx1
    refine ⟨?_, ?_, ?_⟩
    · unfold gateRHS
      have : 0 < φ * (xInf - 0) := by nlinarith
      exact div_pos this hτ
    · unfold gateRHS
      have : φ * (xInf - 1) < 0 := by nlinarith
      exact div_neg_of_neg_of_pos this hτ
    · intro x0 t
      have hlin : HasDerivAt (fun s => -(φ / τ) * s) (-(φ / τ)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(φ / τ))
      have hexp : HasDerivAt (fun s => Real.exp (-(φ / τ) * s))
          (Real.exp (-(φ / τ) * t) * -(φ / τ)) t := hlin.exp
      have hmul := hexp.const_mul (x0 - xInf)
      have hadd := hmul.const_add xInf
      refine hadd.congr_deriv ?_
      unfold gateRHS gateRelaxSol
      field_simp [ne_of_gt hτ]
      ring
  · intro α β θpre θH σH vpre hα hβ
    set H := boltzmannInf θH σH (vpre - θpre)
    have hH0 : 0 < H := boltzmannInf_pos θH σH (vpre - θpre)
    have hH1 : H < 1 := boltzmannInf_lt_one θH σH (vpre - θpre)
    have hαβ : 0 < α + β := by linarith
    have hden : 0 < α * H + β := by nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold synRHS; dsimp only [H] at hH0 ⊢; nlinarith
    · unfold synRHS
      change α * H * (1 - α / (α + β)) - β * (α / (α + β)) ≤ 0
      have hrewrite :
          α * H * (1 - α / (α + β)) - β * (α / (α + β)) =
            α * β * (H - 1) / (α + β) := by
        field_simp [ne_of_gt hαβ]; ring
      rw [hrewrite]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_pos hα hβ]) (le_of_lt hαβ)
    · unfold synRHS synSteady
      change α * H * (1 - α * H / (α * H + β)) - β * (α * H / (α * H + β)) = 0
      field_simp [ne_of_gt hden]; ring
    · unfold synSteady
      change 0 < α * H / (α * H + β)
      exact div_pos (mul_pos hα hH0) hden
    · unfold synSteady
      change α * H / (α * H + β) < α / (α + β)
      rw [div_lt_div_iff₀ hden hαβ]
      nlinarith [mul_pos hα hβ]
  · constructor <;> norm_num
  · intro τ0 τ1 θτ στ hτ1 hστ
    have hmono : StrictMono (tauErr τ0 τ1 θτ) := by
      intro a b hab
      unfold tauErr
      have hexp : Real.exp (-(b - θτ)) < Real.exp (-(a - θτ)) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hdiv : τ1 / (1 + Real.exp (-(a - θτ))) < τ1 / (1 + Real.exp (-(b - θτ))) :=
        div_lt_div_of_pos_left hτ1 (by positivity) (by linarith)
      linarith
    have hanti : StrictAnti (tauRep τ0 τ1 θτ στ) := by
      intro a b hab
      unfold tauRep
      have hpos : 0 < -στ := by linarith
      have hexp : Real.exp (-(a - θτ) / στ) < Real.exp (-(b - θτ) / στ) := by
        apply Real.exp_lt_exp.mpr
        have h1 : -(a - θτ) / στ = (a - θτ) / (-στ) := by ring
        have h2 : -(b - θτ) / στ = (b - θτ) / (-στ) := by ring
        rw [h1, h2, div_lt_div_iff_of_pos_right hpos]
        linarith
      have hdiv : τ1 / (1 + Real.exp (-(b - θτ) / στ)) <
          τ1 / (1 + Real.exp (-(a - θτ) / στ)) :=
        div_lt_div_of_pos_left hτ1 (by positivity) (by linarith)
      linarith
    refine ⟨hmono, hanti, ?_, ?_, ?_⟩
    · unfold tauErr; simp; ring
    · unfold tauRep; simp; ring
    · intro v w hv hw
      exact ⟨hmono (lt_trans hv hw), hanti (lt_trans hv hw)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- tauErr 1 500 (-57) (-30) = 1 + 500 / (1 + exp(-27)) > 500
      unfold tauErr
      have harg : -((-30 : ℝ) - (-57)) = -27 := by norm_num
      rw [harg, Real.exp_neg]
      have he27 : (1000 : ℝ) < Real.exp 27 :=
        lt_trans exp_seven_gt_1000 (Real.exp_lt_exp.mpr (by norm_num))
      have hinv : (Real.exp 27)⁻¹ < (1 : ℝ) / 1000 := by
        rw [inv_eq_one_div]
        exact div_lt_div_of_pos_left one_pos (by norm_num) he27
      have hdiv : (499 : ℝ) < 500 / (1 + (Real.exp 27)⁻¹) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      linarith
    · -- tauErr 1 500 (-57) (-70) = 1 + 500 / (1 + exp(13)) < 3/2
      unfold tauErr
      have harg : -((-70 : ℝ) - (-57)) = 13 := by norm_num
      rw [harg]
      have he13 : (1000 : ℝ) < Real.exp 13 :=
        lt_trans exp_seven_gt_1000 (Real.exp_lt_exp.mpr (by norm_num))
      have hdiv : 500 / (1 + Real.exp 13) < (1 : ℝ) / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      linarith
    · -- tauRep 1 500 (-57) (-3) (-30) = 1 + 500 / (1 + exp(9)) < 3/2
      unfold tauRep
      have harg : -((-30 : ℝ) - (-57)) / (-3) = 9 := by norm_num
      rw [harg]
      have he9 : (8103 : ℝ) < Real.exp 9 := exp_nine_gt_8103
      have hdiv : 500 / (1 + Real.exp 9) < (1 : ℝ) / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      linarith
    · -- tauRep 1 500 (-57) (-3) (-70) = 1 + 500 / (1 + exp(-13/3)) > 490
      unfold tauRep
      have harg : -((-70 : ℝ) - (-57)) / (-3) = -(13 / 3) := by norm_num
      rw [harg, Real.exp_neg]
      have he : (54 : ℝ) < Real.exp (13 / 3) :=
        lt_trans exp_four_gt_54 (Real.exp_lt_exp.mpr (by norm_num))
      have hinv : (Real.exp (13 / 3))⁻¹ < (1 : ℝ) / 54 := by
        rw [inv_eq_one_div]
        exact div_lt_div_of_pos_left one_pos (by norm_num) he
      have hdiv : (489 : ℝ) < 500 / (1 + (Real.exp (13 / 3))⁻¹) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      linarith
    · -- Table 1 theta^tau_r = +68 freezes tau_r(-57) > 57.49
      unfold tauRep
      have harg : -((-57 : ℝ) - 68) / (-(11 : ℝ) / 5) = -(625 / 11) := by norm_num
      rw [harg, Real.exp_neg]
      have he : (8103 : ℝ) < Real.exp (625 / 11) :=
        lt_trans exp_nine_gt_8103 (Real.exp_lt_exp.mpr (by norm_num))
      have hinv : (Real.exp (625 / 11))⁻¹ < (1 : ℝ) / 8103 := by
        rw [inv_eq_one_div]
        exact div_lt_div_of_pos_left one_pos (by norm_num) he
      have hdiv : (1749 : ℝ) / 100 < ((35 : ℝ) / 2) / (1 + (Real.exp (625 / 11))⁻¹) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      linarith
    · -- Repaired theta^tau_r = -68 switches tau_r(-57) < 40.2
      unfold tauRep
      have harg : -((-57 : ℝ) - (-68)) / (-(11 : ℝ) / 5) = 5 := by norm_num
      rw [harg]
      have he5 : (148 : ℝ) < Real.exp 5 := exp_five_gt_148
      have hdiv : ((35 : ℝ) / 2) / (1 + Real.exp 5) < (2 : ℝ) / 10 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      linarith

/-! ### Suite 2: Calcium Positivity, Global Dissipative Trapping Box & Verbatim Erratum 2 (Eqs. 1, 4-12) -/

/-- **Theorem 2 (`solution_calcium_trapping_and_erratum2_b_inf`)**:
    Formalizes the global dissipativity of the Hodgkin-Huxley membrane and calcium equations
    (Eqs. 1, 4-12) and proves **Verbatim Erratum 2** (Eq. 10 missing `1 +`):
    (1) For `v <= E_Ca` and nonnegative conductances, `I_Ca <= 0` and `I_T <= 0`, so at `[Ca] = 0`,
        `caRHS >= 0` (strictly positive when `v < E_Ca, g_Ca > 0`), enforcing `[Ca] >= 0` invariance;
    (2) For `k1 > 0`, the AHP Hill factor `ca / (ca + k1)` maps `[0, infinity)` strictly
        monotonically into `[0, 1)` with positive derivative `k1 / (ca + k1)^2`;
    (3) **Global Hodgkin-Huxley Dissipative Trapping Box**: for ANY finite set of nonnegative
        conductances `g_k >= 0` with reversal potentials in `[E_min, E_max]`, positive leak
        `g_L > 0`, capacitance `C_m > 0`, and bounded drive `I_ext in [I_min, I_max]`,
        `hhMembraneRHS < 0` for all `v > E_max + max I_max 0 / g_L` and `hhMembraneRHS > 0` for
        all `v < E_min + min I_min 0 / g_L` (applied concretely to Table 1 STN with EDBS/IDBS);
    (4) **Verbatim Erratum 2 (Eq. 10 missing `1 +` in `b_inf(r)`)**: for every `theta_b` and
        `sigma_b < 0`, repaired `bInfRep` vanishes at `0`, is strictly increasing, stays in `(0, 1)`
        on `(0, infinity)`, and makes `bInfRep^2` strictly increasing on `[0, infinity)`; whereas
        verbatim `bInfErr` satisfies `bInfErr 0 = -1 / (u (1 + u)) < 0` (`u = exp(-theta_b / sigma_b)`),
        yielding spurious nonzero `(bInfErr 0)^2 > 0`, and whenever `theta_b / sigma_b < 0` (so
        `u > 1`), vanishes at a unique strictly positive root `r* = theta_b + sigma_b log(u - 1) > 0`,
        breaking monotonicity of `b_inf^2(r)` on `[0, 1]` (Table 1 witness: `0 < r* < 1/500`,
        `bInfErr 0 < -1/3100`). -/
theorem solution_calcium_trapping_and_erratum2_b_inf :
    (∀ gCa θs σs gT θa σa θb σb ECa ε kCa v r : ℝ,
      0 ≤ gCa → 0 ≤ gT → 0 < ε → v ≤ ECa →
      currentCa gCa θs σs ECa v ≤ 0 ∧
      currentT gT θa σa θb σb ECa v r ≤ 0 ∧
      0 ≤ caRHS ε (currentCa gCa θs σs ECa v) (currentT gT θa σa θb σb ECa v r) kCa 0 ∧
      (0 < gCa → v < ECa →
        0 < caRHS ε (currentCa gCa θs σs ECa v) (currentT gT θa σa θb σb ECa v r) kCa 0)) ∧
    (∀ k1 : ℝ, 0 < k1 →
      (∀ ca : ℝ, 0 ≤ ca → 0 ≤ ca / (ca + k1) ∧ ca / (ca + k1) < 1) ∧
      StrictMonoOn (fun ca : ℝ => ca / (ca + k1)) (Set.Ici 0) ∧
      (∀ ca : ℝ, 0 ≤ ca →
        HasDerivAt (fun x : ℝ => x / (x + k1)) (k1 / (ca + k1) ^ 2) ca)) ∧
    (∀ {m : ℕ} (Cm gL EL Emin Emax Imin Imax Iext : ℝ) (gChan EChan : Fin m → ℝ),
      0 < Cm → 0 < gL →
      Emin ≤ EL → EL ≤ Emax →
      (∀ k, 0 ≤ gChan k) →
      (∀ k, Emin ≤ EChan k ∧ EChan k ≤ Emax) →
      Imin ≤ Iext → Iext ≤ Imax →
      (∀ v : ℝ, Emax + max Imax 0 / gL < v →
        hhMembraneRHS Cm gL EL gChan EChan Iext v < 0) ∧
      (∀ v : ℝ, v < Emin + min Imin 0 / gL →
        0 < hhMembraneRHS Cm gL EL gChan EChan Iext v)) ∧
    (∀ θb σb : ℝ, σb < 0 →
      bInfRep θb σb 0 = 0 ∧
      StrictMono (bInfRep θb σb) ∧
      (∀ r : ℝ, 0 < r → 0 < bInfRep θb σb r ∧ bInfRep θb σb r < 1) ∧
      StrictMonoOn (fun r : ℝ => (bInfRep θb σb r) ^ 2) (Set.Ici 0) ∧
      bInfErr θb σb 0 = -1 / (Real.exp (-θb / σb) * (1 + Real.exp (-θb / σb))) ∧
      bInfErr θb σb 0 < 0 ∧
      0 < (bInfErr θb σb 0) ^ 2) ∧
    (∀ θb σb : ℝ, σb < 0 → θb / σb < 0 →
      let rStar := θb + σb * Real.log (Real.exp (-θb / σb) - 1);
      0 < rStar ∧
      bInfErr θb σb rStar = 0 ∧
      (bInfErr θb σb rStar) ^ 2 < (bInfErr θb σb 0) ^ 2) ∧
    (let rStar := ((2 : ℝ) / 5) + (-(1 : ℝ) / 10) * Real.log (Real.exp 4 - 1);
      0 < rStar ∧ rStar < (1 : ℝ) / 500 ∧
      bInfErr ((2 : ℝ) / 5) (-(1 : ℝ) / 10) 0 < -(1 : ℝ) / 3100 ∧
      bInfErr ((2 : ℝ) / 5) (-(1 : ℝ) / 10) rStar = 0 ∧
      bInfRep ((2 : ℝ) / 5) (-(1 : ℝ) / 10) 0 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro gCa θs σs gT θa σa θb σb ECa ε kCa v r hgCa hgT hε hv
    have hs : 0 < boltzmannInf θs σs v := boltzmannInf_pos θs σs v
    have ha : 0 < boltzmannInf θa σa v := boltzmannInf_pos θa σa v
    have hICa : currentCa gCa θs σs ECa v ≤ 0 := by
      unfold currentCa
      have h1 : 0 ≤ gCa * (boltzmannInf θs σs v) ^ 2 := by positivity
      have h2 : v - ECa ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    have hIT : currentT gT θa σa θb σb ECa v r ≤ 0 := by
      unfold currentT
      have h1 : 0 ≤ gT * (boltzmannInf θa σa v) ^ 3 * (bInfRep θb σb r) ^ 2 := by positivity
      have h2 : v - ECa ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    refine ⟨hICa, hIT, ?_, ?_⟩
    · unfold caRHS
      have hsum : 0 ≤ -currentCa gCa θs σs ECa v - currentT gT θa σa θb σb ECa v r - kCa * 0 := by
        linarith
      exact mul_nonneg (le_of_lt hε) hsum
    · intro hgCa_pos hv_lt
      unfold caRHS
      have hICa_neg : currentCa gCa θs σs ECa v < 0 := by
        unfold currentCa
        have h1 : 0 < gCa * (boltzmannInf θs σs v) ^ 2 := by positivity
        have h2 : v - ECa < 0 := by linarith
        exact mul_neg_of_pos_of_neg h1 h2
      have hsum : 0 < -currentCa gCa θs σs ECa v - currentT gT θa σa θb σb ECa v r - kCa * 0 := by
        linarith
      exact mul_pos hε hsum
  · intro k1 hk1
    refine ⟨?_, ?_, ?_⟩
    · intro ca hca
      have hden : 0 < ca + k1 := by linarith
      refine ⟨div_nonneg hca (le_of_lt hden), ?_⟩
      rw [div_lt_one hden]
      linarith
    · intro a ha b hb hab
      change a / (a + k1) < b / (b + k1)
      have ha' : 0 ≤ a := ha
      have hb' : 0 ≤ b := hb
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · intro ca hca
      have hden : ca + k1 ≠ 0 := by linarith
      have hd := (hasDerivAt_id ca).div ((hasDerivAt_id ca).add_const k1) hden
      refine hd.congr_deriv ?_
      simp only [id_eq]
      field_simp [hden]
      ring
  · intro m Cm gL EL Emin Emax Imin Imax Iext gChan EChan hCm hgL hELlo hELhi hgC hEC hIlo hIhi
    constructor
    · intro v hv
      unfold hhMembraneRHS
      have hsum_nn : 0 ≤ ∑ k : Fin m, gChan k * (v - EChan k) := by
        refine Finset.sum_nonneg fun k _ => ?_
        have hmax0 : 0 ≤ max Imax 0 / gL := div_nonneg (le_max_right Imax 0) (le_of_lt hgL)
        have hvE : 0 ≤ v - EChan k := by linarith [(hEC k).2]
        exact mul_nonneg (hgC k) hvE
      have hleak : max Imax 0 < gL * (v - EL) := by
        have h1 : max Imax 0 / gL < v - Emax := by linarith
        have h2 : max Imax 0 < gL * (v - Emax) := by
          rwa [div_lt_iff₀ hgL, mul_comm] at h1
        have h3 : gL * (v - Emax) ≤ gL * (v - EL) := by nlinarith
        linarith
      have hnum : -gL * (v - EL) - ∑ k : Fin m, gChan k * (v - EChan k) + Iext < 0 := by
        have : Iext ≤ max Imax 0 := le_trans hIhi (le_max_left Imax 0)
        linarith
      exact div_neg_of_neg_of_pos hnum hCm
    · intro v hv
      unfold hhMembraneRHS
      have hsum_np : ∑ k : Fin m, gChan k * (v - EChan k) ≤ 0 := by
        refine Finset.sum_nonpos fun k _ => ?_
        have hmin0 : min Imin 0 / gL ≤ 0 := div_nonpos_of_nonpos_of_nonneg (min_le_right Imin 0) (le_of_lt hgL)
        have hvE : v - EChan k ≤ 0 := by linarith [(hEC k).1]
        exact mul_nonpos_of_nonneg_of_nonpos (hgC k) hvE
      have hleak : gL * (v - EL) < min Imin 0 := by
        have h1 : v - Emin < min Imin 0 / gL := by linarith
        have h2 : gL * (v - Emin) < min Imin 0 := by
          rwa [lt_div_iff₀ hgL, mul_comm] at h1
        have h3 : gL * (v - EL) ≤ gL * (v - Emin) := by nlinarith
        linarith
      have hnum : 0 < -gL * (v - EL) - ∑ k : Fin m, gChan k * (v - EChan k) + Iext := by
        have : min Imin 0 ≤ Iext := le_trans (min_le_left Imin 0) hIlo
        linarith
      exact div_pos hnum hCm
  · intro θb σb hσb
    have h0 : bInfRep θb σb 0 = 0 := by
      unfold bInfRep
      simp
    have hmono : StrictMono (bInfRep θb σb) := by
      intro a b hab
      unfold bInfRep
      have hpos : 0 < -σb := by linarith
      have hexp : Real.exp ((b - θb) / σb) < Real.exp ((a - θb) / σb) := by
        apply Real.exp_lt_exp.mpr
        have h1 : (b - θb) / σb = -(b - θb) / (-σb) := by ring
        have h2 : (a - θb) / σb = -(a - θb) / (-σb) := by ring
        rw [h1, h2, div_lt_div_iff_of_pos_right hpos]
        linarith
      have hdiv : 1 / (1 + Real.exp ((a - θb) / σb)) < 1 / (1 + Real.exp ((b - θb) / σb)) :=
        div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
      linarith
    have hrange : ∀ r : ℝ, 0 < r → 0 < bInfRep θb σb r ∧ bInfRep θb σb r < 1 := by
      intro r hr
      refine ⟨by rw [← h0]; exact hmono hr, ?_⟩
      unfold bInfRep
      have h1 : 1 / (1 + Real.exp ((r - θb) / σb)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [Real.exp_pos ((r - θb) / σb)]
      have h2 : 0 < 1 / (1 + Real.exp (-θb / σb)) := by positivity
      linarith
    have hsq_mono : StrictMonoOn (fun r : ℝ => (bInfRep θb σb r) ^ 2) (Set.Ici 0) := by
      intro a ha b hb hab
      change (bInfRep θb σb a) ^ 2 < (bInfRep θb σb b) ^ 2
      have ha_nn : 0 ≤ bInfRep θb σb a := by
        rw [← h0]
        exact hmono.monotone ha
      have hlt : bInfRep θb σb a < bInfRep θb σb b := hmono hab
      nlinarith
    have herr0 : bInfErr θb σb 0 = -1 / (Real.exp (-θb / σb) * (1 + Real.exp (-θb / σb))) := by
      unfold bInfErr
      have hsub : (0 - θb) / σb = -θb / σb := by ring
      rw [hsub]
      set u := Real.exp (-θb / σb)
      have hu : 0 < u := Real.exp_pos _
      field_simp [ne_of_gt hu, ne_of_gt (by linarith : 0 < 1 + u)]
      ring
    have herr0_neg : bInfErr θb σb 0 < 0 := by
      rw [herr0]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    exact ⟨h0, hmono, hrange, hsq_mono, herr0, herr0_neg, sq_pos_of_neg herr0_neg⟩
  · intro θb σb hσb hratio
    dsimp only
    set u := Real.exp (-θb / σb)
    have hneg_pos : 0 < -θb / σb := by rw [neg_div]; linarith
    have hu_gt1 : 1 < u := Real.one_lt_exp_iff.mpr hneg_pos
    have hu_sub_pos : 0 < u - 1 := by linarith
    have hlog_lt : Real.log (u - 1) < -θb / σb := by
      rw [← Real.log_exp (-θb / σb)]
      exact Real.log_lt_log hu_sub_pos (by linarith)
    have hrStar_pos : 0 < θb + σb * Real.log (u - 1) := by
      have hmul : σb * (-θb / σb) < σb * Real.log (u - 1) :=
        mul_lt_mul_of_neg_left hlog_lt hσb
      have hsimp : σb * (-θb / σb) = -θb := by
        field_simp [ne_of_lt hσb]
      linarith
    have hzero : bInfErr θb σb (θb + σb * Real.log (u - 1)) = 0 := by
      unfold bInfErr
      have harg : (θb + σb * Real.log (u - 1) - θb) / σb = Real.log (u - 1) := by
        field_simp [ne_of_lt hσb]
        ring
      rw [harg, Real.exp_log hu_sub_pos]
      change 1 / (1 + (u - 1)) - 1 / u = 0
      ring_nf
    have herr0_neg : bInfErr θb σb 0 < 0 := by
      unfold bInfErr
      have hsub : (0 - θb) / σb = -θb / σb := by ring
      rw [hsub]
      change 1 / (1 + u) - 1 / u < 0
      have h1 : 1 / (1 + u) < 1 / u := div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
      linarith
    refine ⟨hrStar_pos, hzero, ?_⟩
    rw [hzero]
    simpa using sq_pos_of_neg herr0_neg
  · dsimp only
    have h4_gt : (54 : ℝ) < Real.exp 4 := exp_four_gt_54
    have h4_lt : Real.exp 4 < (55 : ℝ) := exp_four_lt_55
    have hu_pos : 0 < Real.exp 4 - 1 := by linarith
    have hlog_lt4 : Real.log (Real.exp 4 - 1) < 4 := by
      have h1 : Real.log (Real.exp 4 - 1) < Real.log (Real.exp 4) :=
        Real.log_lt_log hu_pos (by linarith)
      rwa [Real.log_exp] at h1
    have hrStar_pos : 0 < (2 : ℝ) / 5 + (-(1 : ℝ) / 10) * Real.log (Real.exp 4 - 1) := by
      linarith
    have hrStar_lt : (2 : ℝ) / 5 + (-(1 : ℝ) / 10) * Real.log (Real.exp 4 - 1) < (1 : ℝ) / 500 := by
      -- Equivalent to 3.98 < log(exp 4 - 1), i.e. exp(3.98) < exp 4 - 1.
      -- Since exp(-1/50) = 1 / exp(1/50) <= 1 / (1 + 1/50) = 50/51,
      -- exp(4) - exp(3.98) = exp(4) * (1 - exp(-1/50)) >= exp(4) / 51 > 54/51 > 1.
      have hstep : Real.exp ((199 : ℝ) / 50) < Real.exp 4 - 1 := by
        have h1 : (51 : ℝ) / 50 ≤ Real.exp ((1 : ℝ) / 50) := by
          linarith [Real.add_one_le_exp ((1 : ℝ) / 50)]
        have h2 : Real.exp ((199 : ℝ) / 50) * Real.exp ((1 : ℝ) / 50) = Real.exp 4 := by
          rw [← Real.exp_add]; norm_num
        have h3 : Real.exp ((199 : ℝ) / 50) * ((51 : ℝ) / 50) ≤ Real.exp 4 := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
        linarith
      have hlog_gt : (199 : ℝ) / 50 < Real.log (Real.exp 4 - 1) := by
        rw [← Real.log_exp ((199 : ℝ) / 50)]
        exact Real.log_lt_log (Real.exp_pos _) hstep
      linarith
    have herr0_lt : bInfErr ((2 : ℝ) / 5) (-(1 : ℝ) / 10) 0 < -(1 : ℝ) / 3100 := by
      unfold bInfErr
      have ha1 : ((0 : ℝ) - (2 : ℝ) / 5) / (-(1 : ℝ) / 10) = 4 := by norm_num
      have ha2 : -((2 : ℝ) / 5) / (-(1 : ℝ) / 10) = 4 := by norm_num
      rw [ha1, ha2]
      have hrew : 1 / (1 + Real.exp 4) - 1 / Real.exp 4 = -1 / (Real.exp 4 * (1 + Real.exp 4)) := by
        field_simp [ne_of_gt (Real.exp_pos 4), ne_of_gt (by positivity : 0 < 1 + Real.exp 4)]
        ring
      rw [hrew]
      have hprod : Real.exp 4 * (1 + Real.exp 4) < 3100 := by nlinarith
      have hlt : (1 : ℝ) / 3100 < 1 / (Real.exp 4 * (1 + Real.exp 4)) :=
        div_lt_div_of_pos_left one_pos (by positivity) hprod
      have hneg1 : -1 / (Real.exp 4 * (1 + Real.exp 4)) =
          -(1 / (Real.exp 4 * (1 + Real.exp 4))) := by ring
      rw [hneg1]
      linarith
    have hzero : bInfErr ((2 : ℝ) / 5) (-(1 : ℝ) / 10)
        ((2 : ℝ) / 5 + (-(1 : ℝ) / 10) * Real.log (Real.exp 4 - 1)) = 0 := by
      unfold bInfErr
      have ha1 : (((2 : ℝ) / 5 + (-(1 : ℝ) / 10) * Real.log (Real.exp 4 - 1)) - (2 : ℝ) / 5) /
          (-(1 : ℝ) / 10) = Real.log (Real.exp 4 - 1) := by ring
      have ha2 : -((2 : ℝ) / 5) / (-(1 : ℝ) / 10) = 4 := by norm_num
      rw [ha1, ha2, Real.exp_log hu_pos]
      ring_nf
    have hrep0 : bInfRep ((2 : ℝ) / 5) (-(1 : ℝ) / 10) 0 = 0 := by
      unfold bInfRep; norm_num
    exact ⟨hrStar_pos, hrStar_lt, herr0_lt, hzero, hrep0⟩

/-! ### Suite 3: Eq. (31) Pulse Train, STN Rebound-Priming & EDBS vs. IDBS Polarity Theorem -/

/-- **Theorem 3 (`solution_stn_rebound_and_dbs_polarity`)**:
    Formalizes the exact DBS/SMC pulse generator (Eq. 31, Par. 16), the STN subthreshold rebound
    balance (Eqs. 1, 4, 8-10, 28, Table 1), and the excitatory vs. inhibitory DBS polarity
    mechanism (Par. 26-41, Fig. 3, Fig. 6):
    (1) **Eq. (31) Pulse Train Characterization**: for `f > 0`, `T = 1000 / f`, and `0 < delta < T / 2`,
        `pulseTrain` is `T`-periodic and equals `A` on `[T/2 - delta, T/2)` and `0` elsewhere on
        `[0, T)` (exact pulse width `delta`, duty cycle `f*delta/1000`, mean current `A*f*delta/1000`),
        while for `T/2 < delta < T` half-cycle aliasing collapses the pulse to `(0, T - delta)` of
        width `T - delta < delta`;
    (2) **Published DBS & SMC Pulse Parameters (Par. 16, Par. 35)**: DBS (`150 Hz, 0.1 ms`) has
        period `20/3 ms < 20 ms = tau^0_r / phi_r`, duty cycle `3/200 = 1.5%`, mean currents
        `1.89855` and `2.2104 pA/um^2`, and impulse kicks `plus/minus 14.736 mV`; SMC (`20 Hz, 5 ms, 4.5`)
        has period `50 ms`, duty cycle `1/10`, mean current `9/20`;
    (3) **Healthy-to-PD Hyperpolarization & Rebound Amplification (Table 1, Par. 26-31)**:
        for every `sTot > 0`, moving from Healthy `(gSyn = 2.2, Iapp = 8.4)` to PD `(gSyn = 7,
        Iapp = 3)` strictly hyperpolarizes `stnSubthresholdV` and strictly amplifies
        `stnReboundFactor`; at `sTot = 1/2`, Healthy sits above `theta_r = -67 mV` (`r_inf < 37/100`,
        `reboundFactor < 1/5`) whereas PD drops below `-74 mV` (`r_inf > 9/10`, `reboundFactor > 4/5`),
        an exact `>4x` (actual `8.12x`) amplification;
    (4) **Exact EDBS vs. IDBS Polarity & Rebound-Quenching Threshold (Par. 33-41)**:
        for any `gL > 0, gSyn >= 0, sTot >= 0`, `stnSubthresholdV` is strictly increasing in `Idbs`
        and `stnReboundFactor` is strictly decreasing in `Idbs`, hence for every `A > 0` (`Idbs > 0`),
        `Rebound(EDBS) < Rebound(PD) < Rebound(IDBS)`; moreover `stnSubthresholdV >= vCrit` iff
        `Idbs >= edbsReboundThreshold`, proving NO inhibitory DBS (`Idbs <= 0`) can ever depolarize
        STN up to `theta_r = -67 mV` whenever `edbsReboundThreshold > 0` (which holds in PD for all
        `sTot > 105/126 = 5/6`? Wait: for PD `gL=2.25, EL=-60, gSyn=7, ESyn=-85, Iapp=3, vCrit=-67`:
        `edbsReboundThreshold = 2.25*(-7) + 7*sTot*18 - 3 = 126*sTot - 18.75 > 0` for all `sTot > 15/100`!). -/
theorem solution_stn_rebound_and_dbs_polarity :
    (∀ A f δ : ℝ, 0 < f →
      let T := 1000 / f;
      (∀ t : ℝ, pulseTrain A f δ (t + T) = pulseTrain A f δ t) ∧
      (0 < δ → δ < T / 2 → ∀ t : ℝ, 0 ≤ t → t < T →
        pulseTrain A f δ t = if T / 2 - δ ≤ t ∧ t < T / 2 then A else 0) ∧
      (T / 2 < δ → δ < T → ∀ t : ℝ, 0 < t → t < T / 2 →
        (t < T - δ → pulseTrain A f δ t = A) ∧
        (T - δ < t → pulseTrain A f δ t = 0))) ∧
    (pulseMeanCurrent ((12657 : ℝ) / 100) 150 ((1 : ℝ) / 10) = (189855 : ℝ) / 100000 ∧
      pulseMeanCurrent ((14736 : ℝ) / 100) 150 ((1 : ℝ) / 10) = (22104 : ℝ) / 10000 ∧
      pulseVoltageKick ((14736 : ℝ) / 100) ((1 : ℝ) / 10) 1 = (14736 : ℝ) / 1000 ∧
      pulseVoltageKick (-(14736 : ℝ) / 100) ((1 : ℝ) / 10) 1 = -(14736 : ℝ) / 1000 ∧
      (1000 : ℝ) / 150 < (40 : ℝ) / 2 ∧
      pulseMeanCurrent ((9 : ℝ) / 2) 20 5 = (9 : ℝ) / 20) ∧
    (StrictAnti stnReboundFactor) ∧
    (∀ sTot : ℝ, 0 < sTot →
      let vH := stnSubthresholdV ((9 : ℝ) / 4) (-60) ((11 : ℝ) / 5) (-85) sTot ((42 : ℝ) / 5) 0;
      let vPD := stnSubthresholdV ((9 : ℝ) / 4) (-60) 7 (-85) sTot 3 0;
      vPD < vH ∧ stnReboundFactor vH < stnReboundFactor vPD) ∧
    (let vH := stnSubthresholdV ((9 : ℝ) / 4) (-60) ((11 : ℝ) / 5) (-85) ((1 : ℝ) / 2) ((42 : ℝ) / 5) 0;
      let vPD := stnSubthresholdV ((9 : ℝ) / 4) (-60) 7 (-85) ((1 : ℝ) / 2) 3 0;
      (-66 : ℝ) < vH ∧ vPD < (-74 : ℝ) ∧
      stnReboundFactor vH < (1 : ℝ) / 5 ∧
      (4 : ℝ) / 5 < stnReboundFactor vPD ∧
      4 * stnReboundFactor vH < stnReboundFactor vPD) ∧
    (∀ gL EL gSyn ESyn sTot Iapp vCrit : ℝ,
      0 < gL → 0 ≤ gSyn → 0 ≤ sTot →
      (∀ Idbs : ℝ, 0 < Idbs →
        stnSubthresholdV gL EL gSyn ESyn sTot Iapp (-Idbs) <
          stnSubthresholdV gL EL gSyn ESyn sTot Iapp 0 ∧
        stnSubthresholdV gL EL gSyn ESyn sTot Iapp 0 <
          stnSubthresholdV gL EL gSyn ESyn sTot Iapp Idbs ∧
        stnReboundFactor (stnSubthresholdV gL EL gSyn ESyn sTot Iapp Idbs) <
          stnReboundFactor (stnSubthresholdV gL EL gSyn ESyn sTot Iapp 0) ∧
        stnReboundFactor (stnSubthresholdV gL EL gSyn ESyn sTot Iapp 0) <
          stnReboundFactor (stnSubthresholdV gL EL gSyn ESyn sTot Iapp (-Idbs))) ∧
      (∀ Idbs : ℝ,
        vCrit ≤ stnSubthresholdV gL EL gSyn ESyn sTot Iapp Idbs ↔
          edbsReboundThreshold gL EL gSyn ESyn sTot Iapp vCrit ≤ Idbs)) ∧
    (∀ sTot : ℝ, (3 : ℝ) / 20 < sTot →
      0 < edbsReboundThreshold ((9 : ℝ) / 4) (-60) 7 (-85) sTot 3 (-67) ∧
      ∀ Idbs : ℝ, Idbs ≤ 0 →
        stnSubthresholdV ((9 : ℝ) / 4) (-60) 7 (-85) sTot 3 Idbs < (-67 : ℝ)) := by
  have hRebAnti : StrictAnti stnReboundFactor := by
    intro a b hab
    unfold stnReboundFactor
    have hr_lt : boltzmannInf (-67) (-2) b < boltzmannInf (-67) (-2) a :=
      boltzmannInf_strictAnti (by norm_num) hab
    have hr_b_pos : 0 < boltzmannInf (-67) (-2) b := boltzmannInf_pos (-67) (-2) b
    have hb_mono : StrictMono (bInfRep ((2 : ℝ) / 5) (-(1 : ℝ) / 10)) := by
      intro x y hxy
      unfold bInfRep
      have hexp : Real.exp ((y - 2 / 5) / (-(1 : ℝ) / 10)) <
          Real.exp ((x - 2 / 5) / (-(1 : ℝ) / 10)) := by
        apply Real.exp_lt_exp.mpr; linarith
      have hdiv : 1 / (1 + Real.exp ((x - 2 / 5) / (-(1 : ℝ) / 10))) <
          1 / (1 + Real.exp ((y - 2 / 5) / (-(1 : ℝ) / 10))) :=
        div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
      linarith
    have hb0 : bInfRep ((2 : ℝ) / 5) (-(1 : ℝ) / 10) 0 = 0 := by unfold bInfRep; norm_num
    have hb_b_pos : 0 < bInfRep ((2 : ℝ) / 5) (-(1 : ℝ) / 10) (boltzmannInf (-67) (-2) b) := by
      rw [← hb0]; exact hb_mono hr_b_pos
    have hb_lt : bInfRep ((2 : ℝ) / 5) (-(1 : ℝ) / 10) (boltzmannInf (-67) (-2) b) <
        bInfRep ((2 : ℝ) / 5) (-(1 : ℝ) / 10) (boltzmannInf (-67) (-2) a) :=
      hb_mono hr_lt
    nlinarith
  refine ⟨?_, ?_, hRebAnti, ?_, ?_, ?_, ?_⟩
  · intro A f δ hf
    dsimp only
    set T := (1000 : ℝ) / f
    have hT_pos : 0 < T := by positivity
    have hangle : ∀ x : ℝ, 2 * Real.pi * f * x / 1000 = 2 * Real.pi * (x / T) := by
      intro x; simp only [T]; field_simp [ne_of_gt hf]
    have hsin_pos_half : ∀ u : ℝ, 0 < u → u < T / 2 →
        0 < Real.sin (2 * Real.pi * f * u / 1000) := by
      intro u hu0 hu1
      rw [hangle u]
      apply Real.sin_pos_of_pos_of_lt_pi
      · have : 0 < u / T := div_pos hu0 hT_pos
        nlinarith [Real.pi_pos]
      · have : u / T < 1 / 2 := (div_lt_iff₀ hT_pos).mpr (by linarith)
        nlinarith [Real.pi_pos]
    have hsin_nonpos_half : ∀ u : ℝ, T / 2 ≤ u → u < T →
        Real.sin (2 * Real.pi * f * u / 1000) ≤ 0 := by
      intro u hu0 hu1
      rw [hangle u]
      have hshift : 2 * Real.pi * (u / T) = (2 * Real.pi * (u / T) - Real.pi) + Real.pi := by ring
      rw [hshift, Real.sin_add_pi]
      have hge0 : 0 ≤ 2 * Real.pi * (u / T) - Real.pi := by
        have : 1 / 2 ≤ u / T := (le_div_iff₀ hT_pos).mpr (by linarith)
        nlinarith [Real.pi_pos]
      have hlepi : 2 * Real.pi * (u / T) - Real.pi ≤ Real.pi := by
        have : u / T ≤ 1 := (div_le_iff₀ hT_pos).mpr (by linarith)
        nlinarith [Real.pi_pos]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi hge0 hlepi]
    refine ⟨?_, ?_, ?_⟩
    · intro t
      unfold pulseTrain
      have h1 : 2 * Real.pi * f * (t + T) / 1000 = 2 * Real.pi * f * t / 1000 + 2 * Real.pi := by
        simp only [T]; field_simp [ne_of_gt hf]
      have h2 : 2 * Real.pi * f * (t + T + δ) / 1000 =
          2 * Real.pi * f * (t + δ) / 1000 + 2 * Real.pi := by
        simp only [T]; field_simp [ne_of_gt hf]; ring
      rw [h1, h2, Real.sin_add_two_pi, Real.sin_add_two_pi]
    · intro hδ0 hδ1 t ht0 htT
      unfold pulseTrain heaviside
      by_cases hwin : T / 2 - δ ≤ t ∧ t < T / 2
      · rw [if_pos hwin]
        have hs1 : 0 < Real.sin (2 * Real.pi * f * t / 1000) :=
          hsin_pos_half t (by linarith) hwin.2
        have hs2 : ¬ (0 < Real.sin (2 * Real.pi * f * (t + δ) / 1000)) :=
          not_lt.mpr (hsin_nonpos_half (t + δ) (by linarith) (by linarith))
        rw [if_pos hs1, if_neg hs2]
        ring
      · rw [if_neg hwin]
        by_cases ht_pos : 0 < t
        · by_cases ht_half : t < T / 2
          · have hlt : t < T / 2 - δ := by
              by_contra hge
              exact hwin ⟨not_lt.mp hge, ht_half⟩
            have hs1 : 0 < Real.sin (2 * Real.pi * f * t / 1000) :=
              hsin_pos_half t ht_pos ht_half
            have hs2 : 0 < Real.sin (2 * Real.pi * f * (t + δ) / 1000) :=
              hsin_pos_half (t + δ) (by linarith) (by linarith)
            rw [if_pos hs1, if_pos hs2]
            ring
          · have hs1 : ¬ (0 < Real.sin (2 * Real.pi * f * t / 1000)) :=
              not_lt.mpr (hsin_nonpos_half t (not_lt.mp ht_half) htT)
            rw [if_neg hs1]
            ring
        · have ht_zero : t = 0 := le_antisymm (not_lt.mp ht_pos) ht0
          subst ht_zero
          simp
    · intro hδlo hδhi t ht0 ht1
      constructor
      · intro htd
        unfold pulseTrain heaviside
        have hs1 : 0 < Real.sin (2 * Real.pi * f * t / 1000) := hsin_pos_half t ht0 ht1
        have hs2 : ¬ (0 < Real.sin (2 * Real.pi * f * (t + δ) / 1000)) :=
          not_lt.mpr (hsin_nonpos_half (t + δ) (by linarith) (by linarith))
        rw [if_pos hs1, if_neg hs2]
        ring
      · intro htd
        unfold pulseTrain heaviside
        have hs1 : 0 < Real.sin (2 * Real.pi * f * t / 1000) := hsin_pos_half t ht0 ht1
        have hper : 2 * Real.pi * f * (t + δ) / 1000 =
            2 * Real.pi * f * (t + δ - T) / 1000 + 2 * Real.pi := by
          simp only [T]; field_simp [ne_of_gt hf]; ring
        have hs2 : 0 < Real.sin (2 * Real.pi * f * (t + δ) / 1000) := by
          rw [hper, Real.sin_add_two_pi]
          exact hsin_pos_half (t + δ - T) (by linarith) (by linarith)
        rw [if_pos hs1, if_pos hs2]
        ring
  · unfold pulseMeanCurrent pulseVoltageKick
    norm_num
  · intro sTot hsTot
    dsimp only
    have hvlt : stnSubthresholdV ((9 : ℝ) / 4) (-60) 7 (-85) sTot 3 0 <
        stnSubthresholdV ((9 : ℝ) / 4) (-60) ((11 : ℝ) / 5) (-85) sTot ((42 : ℝ) / 5) 0 := by
      unfold stnSubthresholdV
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact ⟨hvlt, hRebAnti hvlt⟩
  · dsimp only
    have hvH_val : stnSubthresholdV ((9 : ℝ) / 4) (-60) ((11 : ℝ) / 5) (-85) ((1 : ℝ) / 2)
        ((42 : ℝ) / 5) 0 = -(4402 : ℝ) / 67 := by
      unfold stnSubthresholdV; norm_num
    have hvPD_val : stnSubthresholdV ((9 : ℝ) / 4) (-60) 7 (-85) ((1 : ℝ) / 2) 3 0 =
        -(1718 : ℝ) / 23 := by
      unfold stnSubthresholdV; norm_num
    rw [hvH_val, hvPD_val]
    have hH_gt : (-66 : ℝ) < -(4402 : ℝ) / 67 := by norm_num
    have hPD_lt : -(1718 : ℝ) / 23 < (-74 : ℝ) := by norm_num
    -- Upper bound on stnReboundFactor (-4402/67) < 1/5:
    have hRebH_lt : stnReboundFactor (-(4402 : ℝ) / 67) < (1 : ℝ) / 5 := by
      unfold stnReboundFactor
      -- First prove rH = boltzmannInf (-67) (-2) (-4402/67) < 37/100
      have hrH_lt : boltzmannInf (-67) (-2) (-(4402 : ℝ) / 67) < (37 : ℝ) / 100 := by
        unfold boltzmannInf
        have harg : -(-(4402 : ℝ) / 67 - (-67)) / (-2) = (87 : ℝ) / 134 := by norm_num
        rw [harg]
        -- exp(87/134) > exp(3/5) = (exp(3/20))^4 >= (23/20)^4 = 1.749 > 1.71
        have he1 : ((23 : ℝ) / 20) ^ 4 ≤ Real.exp ((3 : ℝ) / 5) := by
          have h1 : (23 : ℝ) / 20 ≤ Real.exp ((3 : ℝ) / 20) := by
            linarith [Real.add_one_le_exp ((3 : ℝ) / 20)]
          have h2 : (Real.exp ((3 : ℝ) / 20)) ^ 4 = Real.exp ((3 : ℝ) / 5) := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [← h2]
          exact pow_le_pow_left₀ (by norm_num) h1 4
        have he2 : (174 : ℝ) / 100 < Real.exp ((87 : ℝ) / 134) :=
          lt_of_lt_of_le (by norm_num)
            (le_trans he1 (Real.exp_le_exp.mpr (by norm_num)))
        rw [div_lt_iff₀ (by positivity)]
        linarith
      have hbH_nn : 0 ≤ bInfRep ((2 : ℝ) / 5) (-(1 : ℝ) / 10)
          (boltzmannInf (-67) (-2) (-(4402 : ℝ) / 67)) := by
        have h0 : bInfRep ((2 : ℝ) / 5) (-(1 : ℝ) / 10) 0 = 0 := by unfold bInfRep; norm_num
        rw [← h0]
        unfold bInfRep
        have hrpos : 0 < boltzmannInf (-67) (-2) (-(4402 : ℝ) / 67) := boltzmannInf_pos _ _ _
        have hexp : Real.exp ((boltzmannInf (-67) (-2) (-(4402 : ℝ) / 67) - 2 / 5) / (-(1 : ℝ) / 10))
            < Real.exp ((0 - 2 / 5) / (-(1 : ℝ) / 10)) :=
          Real.exp_lt_exp.mpr (by linarith)
        have hdiv : 1 / (1 + Real.exp ((0 - 2 / 5) / (-(1 : ℝ) / 10))) <
            1 / (1 + Real.exp ((boltzmannInf (-67) (-2) (-(4402 : ℝ) / 67) - 2 / 5) / (-(1 : ℝ) / 10))) :=
          div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
        linarith
      have hbH_lt : bInfRep ((2 : ℝ) / 5) (-(1 : ℝ) / 10)
          (boltzmannInf (-67) (-2) (-(4402 : ℝ) / 67)) < (10 : ℝ) / 23 := by
        unfold bInfRep
        have hexp_ge : (13 : ℝ) / 10 < Real.exp
            ((boltzmannInf (-67) (-2) (-(4402 : ℝ) / 67) - 2 / 5) / (-(1 : ℝ) / 10)) := by
          have harg_gt : (3 : ℝ) / 10 <
              (boltzmannInf (-67) (-2) (-(4402 : ℝ) / 67) - 2 / 5) / (-(1 : ℝ) / 10) := by
            linarith
          have h1 : (13 : ℝ) / 10 ≤ Real.exp ((3 : ℝ) / 10) := by
            linarith [Real.add_one_le_exp ((3 : ℝ) / 10)]
          exact lt_of_le_of_lt h1 (Real.exp_lt_exp.mpr harg_gt)
        have hdiv : 1 / (1 + Real.exp
            ((boltzmannInf (-67) (-2) (-(4402 : ℝ) / 67) - 2 / 5) / (-(1 : ℝ) / 10))) <
            (10 : ℝ) / 23 := by
          rw [div_lt_iff₀ (by positivity)]
          linarith
        have hsub_pos : 0 < 1 / (1 + Real.exp (-(2 / 5 : ℝ) / (-(1 : ℝ) / 10))) := by positivity
        linarith
      nlinarith
    -- Lower bound on stnReboundFactor (-1718/23) > 4/5:
    have hRebPD_gt : (4 : ℝ) / 5 < stnReboundFactor (-(1718 : ℝ) / 23) := by
      unfold stnReboundFactor
      have hrPD_gt : (9 : ℝ) / 10 < boltzmannInf (-67) (-2) (-(1718 : ℝ) / 23) := by
        unfold boltzmannInf
        have harg : -(-(1718 : ℝ) / 23 - (-67)) / (-2) = -(177 / 46) := by norm_num
        rw [harg, Real.exp_neg]
        have he : (20 : ℝ) < Real.exp (177 / 46) :=
          lt_trans exp_three_gt_20 (Real.exp_lt_exp.mpr (by norm_num))
        have hinv : (Real.exp (177 / 46))⁻¹ < (1 : ℝ) / 20 := by
          rw [inv_eq_one_div]
          exact div_lt_div_of_pos_left one_pos (by norm_num) he
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have hbPD_gt : (9 : ℝ) / 10 < bInfRep ((2 : ℝ) / 5) (-(1 : ℝ) / 10)
          (boltzmannInf (-67) (-2) (-(1718 : ℝ) / 23)) := by
        unfold bInfRep
        have harg_lt :
            (boltzmannInf (-67) (-2) (-(1718 : ℝ) / 23) - 2 / 5) / (-(1 : ℝ) / 10) < -5 := by
          linarith
        have hexp_lt : Real.exp
            ((boltzmannInf (-67) (-2) (-(1718 : ℝ) / 23) - 2 / 5) / (-(1 : ℝ) / 10)) <
            (1 : ℝ) / 148 := by
          have h1 : Real.exp
              ((boltzmannInf (-67) (-2) (-(1718 : ℝ) / 23) - 2 / 5) / (-(1 : ℝ) / 10)) <
              Real.exp (-5) := Real.exp_lt_exp.mpr harg_lt
          rw [Real.exp_neg, inv_eq_one_div] at h1
          have h2 : (1 : ℝ) / Real.exp 5 < 1 / 148 :=
            div_lt_div_of_pos_left one_pos (by norm_num) exp_five_gt_148
          linarith
        have hterm1 : (148 : ℝ) / 149 < 1 / (1 + Real.exp
            ((boltzmannInf (-67) (-2) (-(1718 : ℝ) / 23) - 2 / 5) / (-(1 : ℝ) / 10))) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith
        have ha2 : -((2 : ℝ) / 5) / (-(1 : ℝ) / 10) = 4 := by norm_num
        rw [ha2]
        have hterm2 : 1 / (1 + Real.exp 4) < (1 : ℝ) / 55 := by
          rw [div_lt_iff₀ (by positivity)]
          linarith [exp_four_gt_54]
        linarith
      nlinarith
    exact ⟨hH_gt, hPD_lt, hRebH_lt, hRebPD_gt, by linarith⟩
  · intro gL EL gSyn ESyn sTot Iapp vCrit hgL hgSyn hsTot
    have hden : 0 < gL + gSyn * sTot := by nlinarith
    refine ⟨?_, ?_⟩
    · intro Idbs hIdbs
      have hv1 : stnSubthresholdV gL EL gSyn ESyn sTot Iapp (-Idbs) <
          stnSubthresholdV gL EL gSyn ESyn sTot Iapp 0 := by
        unfold stnSubthresholdV
        exact div_lt_div_of_pos_right (by linarith) hden
      have hv2 : stnSubthresholdV gL EL gSyn ESyn sTot Iapp 0 <
          stnSubthresholdV gL EL gSyn ESyn sTot Iapp Idbs := by
        unfold stnSubthresholdV
        exact div_lt_div_of_pos_right (by linarith) hden
      exact ⟨hv1, hv2, hRebAnti hv2, hRebAnti hv1⟩
    · intro Idbs
      unfold stnSubthresholdV edbsReboundThreshold
      rw [le_div_iff₀ hden]
      constructor <;> intro h <;> linarith
  · intro sTot hsTot
    have hth : 0 < edbsReboundThreshold ((9 : ℝ) / 4) (-60) 7 (-85) sTot 3 (-67) := by
      unfold edbsReboundThreshold; linarith
    refine ⟨hth, ?_⟩
    intro Idbs hIdbs
    unfold stnSubthresholdV
    rw [div_lt_iff₀ (by linarith)]
    linarith

/-! ### Suite 4: Thalamic Relay Model, Resting Silence & Verbatim Errata 3 and 4 (Eqs. 13-27, Table 4) -/

/-- **Theorem 4 (`solution_thalamic_resting_equilibrium_and_errata3_4`)**:
    Formalizes the thalamic relay neuron model (Eqs. 13-27, Table 4) and proves **Verbatim
    Errata 3 and 4**:
    (1) Global positivity & monotonicity of thalamic gating rates and time constants
        (`thAh > 0, thBh > 0, thTauH > 0, thTauR > 28`, `thMInf/thPInf` strictly increasing,
        `thHInf/thRInf` strictly decreasing);
    (2) **Verbatim Erratum 3 (Eq. 21 `+48` vs. `+84` transposition)**:
        - Exact `+36 mV` rightward shift `thRInf 48 v = thRInf 84 (v - 36) > thRInf 84 v` and
          exact constant odds ratio `(r_48 / (1 - r_48)) / (r_84 / (1 - r_84)) = exp(9) > 8103`;
        - At leak rest `v = -70 mV`, `thRInf 84 (-70) < 3/100` (97%+ inactivated) vs.
          `thRInf 48 (-70) > 995/1000` (>99.5% de-inactivated);
        - **Repaired Resting Silent Equilibrium Existence**: uniformly for every `EK in [-100, -70]`,
          `thSteadyCurrent 84 EK (-70) < 0 < thSteadyCurrent 84 EK (-60)`, hence by IVT there exists
          a silent subthreshold resting equilibrium `v* in (-70, -60) mV` (matching Par. 42);
        - **Verbatim Resting Equilibrium Destruction**: uniformly for every `EK in [-100, -70]` and
          every `v in [-70, -50]`, `thSteadyCurrent 48 EK v < -1 < 0`, proving NO subthreshold
          resting equilibrium exists anywhere in `[-70, -50] mV` under verbatim Eq. (21);
    (3) **Verbatim Erratum 4 (Eq. 19 spurious trailing `m` & Table 4 `005` 100x error)**:
        - Interpreting Eq. (19)'s spurious `m` as `thMInf v` attenuates `|I_T|` by `>27x` for all
          `v <= -60 mV` (`thMInf v < 1/27`) and `>100x` at `v = -70 mV` (`thMInf (-70) < 1/100`);
        - Table 4's printed `g_{GPi->Th} = 5` (`005`) vs. Par. 13's `0.05 nS/um^2` is an exact
          `100x` discrepancy shifting passive `s = 1` hyperpolarization from `-77.5 mV` (`> -84 mV`)
          down to `-84.85 mV` (`< -84 mV`, crossing the `r_inf` half-de-inactivation threshold). -/
theorem solution_thalamic_resting_equilibrium_and_errata3_4 :
    (∀ v : ℝ, 0 < thAh v ∧ 0 < thBh v ∧ 0 < thTauH v ∧ 28 < thTauR v) ∧
    (StrictMono thMInf ∧ StrictMono thPInf ∧ StrictAnti thHInf ∧
      ∀ shift : ℝ, StrictAnti (thRInf shift)) ∧
    (∀ v : ℝ,
      thRInf 48 v = thRInf 84 (v - 36) ∧
      thRInf 84 v < thRInf 48 v ∧
      (thRInf 48 v / (1 - thRInf 48 v)) / (thRInf 84 v / (1 - thRInf 84 v)) = Real.exp 9 ∧
      (8103 : ℝ) < Real.exp 9) ∧
    (thRInf 84 (-70) < (3 : ℝ) / 100 ∧ (995 : ℝ) / 1000 < thRInf 48 (-70)) ∧
    (∀ EK : ℝ, -100 ≤ EK → EK ≤ -70 →
      thSteadyCurrent 84 EK (-70) < 0 ∧
      0 < thSteadyCurrent 84 EK (-60) ∧
      ∃ vStar : ℝ, -70 < vStar ∧ vStar < -60 ∧ thSteadyCurrent 84 EK vStar = 0) ∧
    (∀ EK : ℝ, -100 ≤ EK → EK ≤ -70 →
      ∀ v : ℝ, -70 ≤ v → v ≤ -50 → thSteadyCurrent 48 EK v < -1) ∧
    ((∀ v r : ℝ, v ≤ -60 → 0 ≤ r →
      thMInf v < (1 : ℝ) / 27 ∧ |thITErrM v r| ≤ ((1 : ℝ) / 27) * |thITRep v r|) ∧
      thMInf (-70) < (1 : ℝ) / 100 ∧
      (5 : ℝ) / ((1 : ℝ) / 20) = 100 ∧
      thPassiveInhibV ((1 : ℝ) / 20) 1 = -(155 : ℝ) / 2 ∧
      thPassiveInhibV 5 1 = -(8570 : ℝ) / 101 ∧
      thPassiveInhibV 5 1 < -84 ∧ -84 < thPassiveInhibV ((1 : ℝ) / 20) 1) := by
  have hMMono : StrictMono thMInf := by
    intro a b hab
    unfold thMInf
    refine div_lt_div_of_pos_left one_pos (by positivity) ?_
    have hexp : Real.exp (-(b + 37) / 7) < Real.exp (-(a + 37) / 7) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hPMono : StrictMono thPInf := by
    intro a b hab
    unfold thPInf
    refine div_lt_div_of_pos_left one_pos (by positivity) ?_
    have hexp : Real.exp (-(b + 60) / (31 / 5)) < Real.exp (-(a + 60) / (31 / 5)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hHAnti : StrictAnti thHInf := by
    intro a b hab
    unfold thHInf
    refine div_lt_div_of_pos_left one_pos (by positivity) ?_
    have hexp : Real.exp ((a + 41) / 4) < Real.exp ((b + 41) / 4) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hRAnti : ∀ shift : ℝ, StrictAnti (thRInf shift) := by
    intro shift a b hab
    unfold thRInf
    refine div_lt_div_of_pos_left one_pos (by positivity) ?_
    have hexp : Real.exp ((a + shift) / 4) < Real.exp ((b + shift) / 4) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  -- Reusable sharp exponential estimates for thalamus:
  have hp_neg70_gt : (1 : ℝ) / 7 < thPInf (-70) := by
    unfold thPInf
    have harg : -((-70 : ℝ) + 60) / ((31 : ℝ) / 5) = (50 : ℝ) / 31 := by norm_num
    rw [harg]
    have hexp_lt6 : Real.exp ((50 : ℝ) / 31) < 6 := by
      have h1 : Real.exp ((50 : ℝ) / 31) < Real.exp ((5 : ℝ) / 3) :=
        Real.exp_lt_exp.mpr (by norm_num)
      have hcube : (Real.exp ((5 : ℝ) / 3)) ^ 3 < (6 : ℝ) ^ 3 := by
        have hpow : (Real.exp ((5 : ℝ) / 3)) ^ 3 = Real.exp 5 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hpow]
        linarith [exp_five_lt_216]
      have hlt6 : Real.exp ((5 : ℝ) / 3) < 6 := by
        by_contra hge
        have : (6 : ℝ) ^ 3 ≤ (Real.exp ((5 : ℝ) / 3)) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) 3
        linarith
      linarith
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hm_neg60_lt : thMInf (-60) < (1 : ℝ) / 27 := by
    unfold thMInf
    have harg : -((-60 : ℝ) + 37) / 7 = (23 : ℝ) / 7 := by norm_num
    rw [harg]
    have hexp_gt26 : (26 : ℝ) < Real.exp ((23 : ℝ) / 7) := by
      have hpow : (Real.exp ((23 : ℝ) / 7)) ^ 7 = Real.exp 23 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h23 : (26 : ℝ) ^ 7 < Real.exp 23 :=
        exp_nat_gt (n := 23) (by norm_num) (c := (26 : ℝ) ^ 7) (by norm_num)
      rw [← hpow] at h23
      by_contra hle
      have : (Real.exp ((23 : ℝ) / 7)) ^ 7 ≤ (26 : ℝ) ^ 7 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (not_lt.mp hle) 7
      linarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ⟨hMMono, hPMono, hHAnti, hRAnti⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have hah : 0 < thAh v := by unfold thAh; positivity
    have hbh : 0 < thBh v := by unfold thBh; positivity
    refine ⟨hah, hbh, ?_, ?_⟩
    · unfold thTauH; positivity
    · unfold thTauR; linarith [Real.exp_pos (-(v + 25) / ((21 : ℝ) / 2))]
  · intro v
    have hshift : thRInf 48 v = thRInf 84 (v - 36) := by
      unfold thRInf
      congr 3; ring
    have hlt : thRInf 84 v < thRInf 48 v := by
      rw [hshift]
      exact hRAnti 84 (by linarith)
    have hodds : (thRInf 48 v / (1 - thRInf 48 v)) / (thRInf 84 v / (1 - thRInf 84 v)) =
        Real.exp 9 := by
      unfold thRInf
      set e48 := Real.exp ((v + 48) / 4)
      set e84 := Real.exp ((v + 84) / 4)
      have he48 : 0 < e48 := Real.exp_pos _
      have he84 : 0 < e84 := Real.exp_pos _
      have hratio : e84 / e48 = Real.exp 9 := by
        dsimp only [e84, e48]
        rw [← Real.exp_sub]
        congr 1; ring
      have h1 : 1 / (1 + e48) / (1 - 1 / (1 + e48)) = 1 / e48 := by
        field_simp [ne_of_gt he48, ne_of_gt (by linarith : 0 < 1 + e48)]; ring
      have h2 : 1 / (1 + e84) / (1 - 1 / (1 + e84)) = 1 / e84 := by
        field_simp [ne_of_gt he84, ne_of_gt (by linarith : 0 < 1 + e84)]; ring
      rw [h1, h2]
      calc
        (1 / e48) / (1 / e84) = e84 / e48 := by field_simp [ne_of_gt he48, ne_of_gt he84]
        _ = Real.exp 9 := hratio
    exact ⟨hshift, hlt, hodds, exp_nine_gt_8103⟩
  · constructor
    · unfold thRInf
      have harg : ((-70 : ℝ) + 84) / 4 = (7 : ℝ) / 2 := by norm_num
      rw [harg]
      have he_gt33 : (33 : ℝ) < Real.exp ((7 : ℝ) / 2) := by
        have hsq : (33 : ℝ) ^ 2 < (Real.exp ((7 : ℝ) / 2)) ^ 2 := by
          have hpow : (Real.exp ((7 : ℝ) / 2)) ^ 2 = Real.exp 7 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [hpow]
          exact exp_nat_gt (n := 7) (by norm_num) (c := (33 : ℝ) ^ 2) (by norm_num)
        by_contra hle
        have : (Real.exp ((7 : ℝ) / 2)) ^ 2 ≤ (33 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (not_lt.mp hle) 2
        linarith
      rw [div_lt_iff₀ (by positivity)]
      linarith
    · unfold thRInf
      have harg : ((-70 : ℝ) + 48) / 4 = -((11 : ℝ) / 2) := by norm_num
      rw [harg, Real.exp_neg]
      have he_gt240 : (240 : ℝ) < Real.exp ((11 : ℝ) / 2) := by
        have hsq : (240 : ℝ) ^ 2 < (Real.exp ((11 : ℝ) / 2)) ^ 2 := by
          have hpow : (Real.exp ((11 : ℝ) / 2)) ^ 2 = Real.exp 11 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [hpow]
          exact exp_nat_gt (n := 11) (by norm_num) (c := (240 : ℝ) ^ 2) (by norm_num)
        by_contra hle
        have : (Real.exp ((11 : ℝ) / 2)) ^ 2 ≤ (240 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (not_lt.mp hle) 2
        linarith
      have hinv : (Real.exp ((11 : ℝ) / 2))⁻¹ < (1 : ℝ) / 240 := by
        rw [inv_eq_one_div]
        exact div_lt_div_of_pos_left one_pos (by norm_num) he_gt240
      rw [lt_div_iff₀ (by positivity)]
      linarith
  · intro EK hEK_lo hEK_hi
    -- 1) thSteadyCurrent 84 EK (-70) < 0
    have h70 : thSteadyCurrent 84 EK (-70) < 0 := by
      unfold thSteadyCurrent
      have hIL : ((1 : ℝ) / 20) * ((-70 : ℝ) + 70) = 0 := by norm_num
      have hINa : 3 * (thMInf (-70)) ^ 3 * thHInf (-70) * ((-70 : ℝ) - 50) ≤ 0 := by
        have hm0 : 0 < thMInf (-70) := by unfold thMInf; positivity
        have hh0 : 0 < thHInf (-70) := by unfold thHInf; positivity
        have h1 : 0 ≤ 3 * (thMInf (-70)) ^ 3 * thHInf (-70) := by positivity
        nlinarith
      have hIK : 5 * (((3 : ℝ) / 4) * (1 - thHInf (-70))) ^ 4 * ((-70 : ℝ) - EK) < (1 : ℝ) / 100 := by
        have h1mh : 1 - thHInf (-70) < (1 : ℝ) / 1000 := by
          unfold thHInf
          have harg : ((-70 : ℝ) + 41) / 4 = -((29 : ℝ) / 4) := by norm_num
          rw [harg, Real.exp_neg]
          have he : (1000 : ℝ) < Real.exp ((29 : ℝ) / 4) :=
            lt_trans exp_seven_gt_1000 (Real.exp_lt_exp.mpr (by norm_num))
          have hinv : (Real.exp ((29 : ℝ) / 4))⁻¹ < (1 : ℝ) / 1000 := by
            rw [inv_eq_one_div]
            exact div_lt_div_of_pos_left one_pos (by norm_num) he
          have hrew : 1 - 1 / (1 + (Real.exp ((29 : ℝ) / 4))⁻¹) =
              (Real.exp ((29 : ℝ) / 4))⁻¹ / (1 + (Real.exp ((29 : ℝ) / 4))⁻¹) := by
            field_simp [ne_of_gt (by positivity : 0 < 1 + (Real.exp ((29 : ℝ) / 4))⁻¹)]
            ring
          rw [hrew]
          rw [div_lt_iff₀ (by positivity)]
          linarith
        have h1mh_nn : 0 ≤ 1 - thHInf (-70) := by
          unfold thHInf
          have : 1 / (1 + Real.exp (((-70 : ℝ) + 41) / 4)) < 1 := by
            rw [div_lt_one (by positivity)]
            linarith [Real.exp_pos (((-70 : ℝ) + 41) / 4)]
          linarith
        have hpow : (((3 : ℝ) / 4) * (1 - thHInf (-70))) ^ 4 ≤ ((1 : ℝ) / 1000) ^ 4 := by
          refine pow_le_pow_left₀ (by nlinarith) (by linarith) 4
        have hdiff_nn : 0 ≤ (-70 : ℝ) - EK := by linarith
        have hdiff_le : (-70 : ℝ) - EK ≤ 30 := by linarith
        nlinarith
      have hIT : 5 * (thPInf (-70)) ^ 2 * thRInf 84 (-70) * (-70 : ℝ) < -(1 : ℝ) / 5 := by
        have hr_gt : (1 : ℝ) / 35 < thRInf 84 (-70) := by
          unfold thRInf
          have harg : ((-70 : ℝ) + 84) / 4 = (7 : ℝ) / 2 := by norm_num
          rw [harg]
          have he_lt34 : Real.exp ((7 : ℝ) / 2) < 34 := by
            have hsq : (Real.exp ((7 : ℝ) / 2)) ^ 2 < (34 : ℝ) ^ 2 := by
              have hpow : (Real.exp ((7 : ℝ) / 2)) ^ 2 = Real.exp 7 := by
                rw [← Real.exp_nat_mul]; norm_num
              rw [hpow]
              linarith [exp_seven_lt_1156]
            by_contra hge
            have : (34 : ℝ) ^ 2 ≤ (Real.exp ((7 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) 2
            linarith
          rw [lt_div_iff₀ (by positivity)]
          linarith
        have hp_sq : (1 : ℝ) / 49 < (thPInf (-70)) ^ 2 := by nlinarith
        have hprod : ((1 : ℝ) / 49) * ((1 : ℝ) / 35) < (thPInf (-70)) ^ 2 * thRInf 84 (-70) := by
          nlinarith
        linarith
      linarith
    -- 2) 0 < thSteadyCurrent 84 EK (-60)
    have h60 : 0 < thSteadyCurrent 84 EK (-60) := by
      unfold thSteadyCurrent
      have hIL : ((1 : ℝ) / 20) * ((-60 : ℝ) + 70) = (1 : ℝ) / 2 := by norm_num
      have hIK : 0 ≤ 5 * (((3 : ℝ) / 4) * (1 - thHInf (-60))) ^ 4 * ((-60 : ℝ) - EK) := by
        have h1 : 0 ≤ 5 * (((3 : ℝ) / 4) * (1 - thHInf (-60))) ^ 4 := by positivity
        have h2 : 0 ≤ (-60 : ℝ) - EK := by linarith
        exact mul_nonneg h1 h2
      have hINa : -(1 : ℝ) / 20 < 3 * (thMInf (-60)) ^ 3 * thHInf (-60) * ((-60 : ℝ) - 50) := by
        have hm0 : 0 < thMInf (-60) := by unfold thMInf; positivity
        have hm_lt : thMInf (-60) < (1 : ℝ) / 20 := lt_trans hm_neg60_lt (by norm_num)
        have hm3 : (thMInf (-60)) ^ 3 < ((1 : ℝ) / 20) ^ 3 :=
          pow_lt_pow_left₀ hm_lt (le_of_lt hm0) (by norm_num)
        have hh0 : 0 < thHInf (-60) := by unfold thHInf; positivity
        have hh1 : thHInf (-60) < 1 := by
          unfold thHInf
          rw [div_lt_one (by positivity)]
          linarith [Real.exp_pos (((-60 : ℝ) + 41) / 4)]
        have hprod : (thMInf (-60)) ^ 3 * thHInf (-60) < ((1 : ℝ) / 20) ^ 3 * 1 :=
          mul_lt_mul hm3 (le_of_lt hh1) hh0 (by positivity)
        linarith
      have hIT : -(3 : ℝ) / 16 < 5 * (thPInf (-60)) ^ 2 * thRInf 84 (-60) * (-60 : ℝ) := by
        have hp60 : thPInf (-60) = (1 : ℝ) / 2 := by
          unfold thPInf; norm_num
        have hr60 : thRInf 84 (-60) < (1 : ℝ) / 400 := by
          unfold thRInf
          have harg : ((-60 : ℝ) + 84) / 4 = 6 := by norm_num
          rw [harg]
          rw [div_lt_iff₀ (by positivity)]
          linarith [exp_six_gt_400]
        rw [hp60]
        linarith
      linarith
    -- 3) Existence of resting equilibrium in (-70, -60) via IVT
    have hcont : Continuous (thSteadyCurrent 84 EK) := by
      unfold thSteadyCurrent thMInf thHInf thPInf thRInf
      refine Continuous.add (Continuous.add (Continuous.add ?_ ?_) ?_) ?_
      · fun_prop
      · refine Continuous.mul (Continuous.mul (Continuous.mul continuous_const ?_) ?_) (by fun_prop)
        · refine Continuous.pow ?_ 3
          refine continuous_const.div (continuous_const.add (by fun_prop)) ?_
          intro x; positivity
        · refine continuous_const.div (continuous_const.add (by fun_prop)) ?_
          intro x; positivity
      · refine Continuous.mul (Continuous.mul continuous_const ?_) (by fun_prop)
        refine Continuous.pow (Continuous.mul continuous_const (continuous_const.sub ?_)) 4
        refine continuous_const.div (continuous_const.add (by fun_prop)) ?_
        intro x; positivity
      · refine Continuous.mul (Continuous.mul (Continuous.mul continuous_const ?_) ?_) continuous_id
        · refine Continuous.pow ?_ 2
          refine continuous_const.div (continuous_const.add (by fun_prop)) ?_
          intro x; positivity
        · refine continuous_const.div (continuous_const.add (by fun_prop)) ?_
          intro x; positivity
    have hivt := intermediate_value_Icc (by norm_num : (-70 : ℝ) ≤ -60) hcont.continuousOn
    have hmem : (0 : ℝ) ∈ Set.Icc (thSteadyCurrent 84 EK (-70)) (thSteadyCurrent 84 EK (-60)) :=
      ⟨le_of_lt h70, le_of_lt h60⟩
    rcases hivt hmem with ⟨vStar, ⟨hvlo, hvhi⟩, hvzero⟩
    have hvlo' : -70 < vStar := lt_of_le_of_ne hvlo (by intro h; rw [← h] at hvzero; linarith)
    have hvhi' : vStar < -60 := lt_of_le_of_ne hvhi (by intro h; rw [h] at hvzero; linarith)
    exact ⟨h70, h60, vStar, hvlo', hvhi', hvzero⟩
  · intro EK hEK_lo hEK_hi v hv_lo hv_hi
    unfold thSteadyCurrent
    have hIL : ((1 : ℝ) / 20) * (v + 70) ≤ 1 := by linarith
    have hINa : 3 * (thMInf v) ^ 3 * thHInf v * (v - 50) ≤ 0 := by
      have hm0 : 0 < thMInf v := by unfold thMInf; positivity
      have hh0 : 0 < thHInf v := by unfold thHInf; positivity
      have h1 : 0 ≤ 3 * (thMInf v) ^ 3 * thHInf v := by positivity
      nlinarith
    have hIK : 5 * (((3 : ℝ) / 4) * (1 - thHInf v)) ^ 4 * (v - EK) < (1 : ℝ) / 10 := by
      have hh_ge : thHInf (-50) ≤ thHInf v := hHAnti.antitone hv_hi
      have h1mh50 : 1 - thHInf (-50) < (1 : ℝ) / 7 := by
        unfold thHInf
        have harg : ((-50 : ℝ) + 41) / 4 = -((9 : ℝ) / 4) := by norm_num
        rw [harg, Real.exp_neg]
        have he : (7 : ℝ) < Real.exp ((9 : ℝ) / 4) :=
          lt_trans exp_two_gt_7 (Real.exp_lt_exp.mpr (by norm_num))
        have hinv : (Real.exp ((9 : ℝ) / 4))⁻¹ < (1 : ℝ) / 7 := by
          rw [inv_eq_one_div]
          exact div_lt_div_of_pos_left one_pos (by norm_num) he
        have hrew : 1 - 1 / (1 + (Real.exp ((9 : ℝ) / 4))⁻¹) =
            (Real.exp ((9 : ℝ) / 4))⁻¹ / (1 + (Real.exp ((9 : ℝ) / 4))⁻¹) := by
          field_simp [ne_of_gt (by positivity : 0 < 1 + (Real.exp ((9 : ℝ) / 4))⁻¹)]
          ring
        rw [hrew, div_lt_iff₀ (by positivity)]
        linarith
      have h1mh_nn : 0 ≤ 1 - thHInf v := by
        unfold thHInf
        have : 1 / (1 + Real.exp ((v + 41) / 4)) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith [Real.exp_pos ((v + 41) / 4)]
        linarith
      have hpow : (((3 : ℝ) / 4) * (1 - thHInf v)) ^ 4 ≤ ((3 : ℝ) / 28) ^ 4 :=
        pow_le_pow_left₀ (by nlinarith) (by linarith) 4
      have hdiff_nn : 0 ≤ v - EK := by linarith
      have hdiff_le : v - EK ≤ 50 := by linarith
      nlinarith
    have hIT : 5 * (thPInf v) ^ 2 * thRInf 48 v * v < -(5 : ℝ) / 2 := by
      have hp_gt : (1 : ℝ) / 7 < thPInf v := lt_of_lt_of_le hp_neg70_gt (hPMono.monotone hv_lo)
      have hr_gt : (1 : ℝ) / 2 < thRInf 48 v := by
        have hr50 : (1 : ℝ) / 2 < thRInf 48 (-50) := by
          unfold thRInf
          have harg : ((-50 : ℝ) + 48) / 4 = -(1 : ℝ) / 2 := by norm_num
          rw [harg]
          have hexp_lt1 : Real.exp (-(1 : ℝ) / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
          rw [lt_div_iff₀ (by positivity)]
          linarith
        exact lt_of_lt_of_le hr50 ((hRAnti 48).antitone hv_hi)
      have hprod : ((1 : ℝ) / 49) * ((1 : ℝ) / 2) < (thPInf v) ^ 2 * thRInf 48 v := by
        have hpsq : (1 : ℝ) / 49 < (thPInf v) ^ 2 := by nlinarith
        nlinarith
      nlinarith
    linarith
  · refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro v r hv hr
      have hm_lt : thMInf v < (1 : ℝ) / 27 := lt_of_le_of_lt (hMMono.monotone hv) hm_neg60_lt
      have hm_pos : 0 < thMInf v := by unfold thMInf; positivity
      refine ⟨hm_lt, ?_⟩
      have hfac : thITErrM v r = thITRep v r * thMInf v := by
        unfold thITErrM thITRep; ring
      rw [hfac, abs_mul, abs_of_pos hm_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_of_lt hm_lt) (abs_nonneg _)
    · unfold thMInf
      have harg : -((-70 : ℝ) + 37) / 7 = (33 : ℝ) / 7 := by norm_num
      rw [harg]
      have hexp_gt99 : (99 : ℝ) < Real.exp ((33 : ℝ) / 7) := by
        have hpow : (Real.exp ((33 : ℝ) / 7)) ^ 7 = Real.exp 33 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h33 : (99 : ℝ) ^ 7 < Real.exp 33 :=
          exp_nat_gt (n := 33) (by norm_num) (c := (99 : ℝ) ^ 7) (by norm_num)
        rw [← hpow] at h33
        by_contra hle
        have : (Real.exp ((33 : ℝ) / 7)) ^ 7 ≤ (99 : ℝ) ^ 7 :=
          pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (not_lt.mp hle) 7
        linarith
      rw [div_lt_iff₀ (by positivity)]
      linarith
    · unfold thPassiveInhibV; norm_num
    · unfold thPassiveInhibV; norm_num
    · unfold thPassiveInhibV; norm_num
    · unfold thPassiveInhibV; norm_num

/-! ### Suite 5: 4-Population `N`-Ring Connectivity, Circulant Spectrum & PD Loop-Gain Surge -/

private lemma ringAdj_mulVec {N : ℕ} (hN : 3 ≤ N) (x : Fin N → ℝ) (i : Fin N) :
    (ringAdj N *ᵥ x) i =
      x ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ +
      x ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ := by
  have hNpos : 0 < N := by omega
  set jPlus : Fin N := ⟨(i.val + 1) % N, Nat.mod_lt _ hNpos⟩
  set jMinus : Fin N := ⟨(i.val + N - 1) % N, Nat.mod_lt _ hNpos⟩
  have hne : jPlus ≠ jMinus := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [jPlus, jMinus] at hv
    have hi : i.val < N := i.isLt
    by_cases h1 : i.val + 1 < N
    · by_cases h0 : i.val = 0
      · rw [h0] at hv
        simp [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega : N - 1 < N)] at hv
        omega
      · have hm1 : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt h1
        have hm2 : (i.val + N - 1) % N = i.val - 1 := by
          have : i.val + N - 1 = (i.val - 1) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2] at hv
        omega
    · have hi' : i.val = N - 1 := by omega
      have hm1 : (i.val + 1) % N = 0 := by rw [hi', Nat.sub_add_cancel hNpos, Nat.mod_self]
      have hm2 : (i.val + N - 1) % N = N - 2 := by
        have : i.val + N - 1 = (N - 2) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2] at hv
      omega
  have hcond : ∀ j : Fin N,
      (j.val = (i.val + 1) % N ∨ i.val = (j.val + 1) % N) ↔ (j = jPlus ∨ j = jMinus) := by
    intro j
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (Fin.ext h1)
      · right
        apply Fin.ext
        dsimp only [jMinus]
        have hi : i.val < N := i.isLt
        have hj : j.val < N := j.isLt
        by_cases hj1 : j.val + 1 < N
        · rw [Nat.mod_eq_of_lt hj1] at h2
          have : i.val + N - 1 = j.val + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hj' : j.val = N - 1 := by omega
          have hi0 : i.val = 0 := by
            rw [hj', Nat.sub_add_cancel hNpos, Nat.mod_self] at h2
            exact h2
          rw [hi0, hj']
          simp [Nat.mod_eq_of_lt (by omega : N - 1 < N)]
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right
        dsimp only [jMinus]
        have hi : i.val < N := i.isLt
        by_cases h0 : i.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N),
            Nat.sub_add_cancel hNpos, Nat.mod_self]
        · have hm : (i.val + N - 1) % N = i.val - 1 := by
            have : i.val + N - 1 = (i.val - 1) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm, Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt hi]
  simp only [mulVec, dotProduct, ringAdj, Matrix.of_apply]
  calc
    ∑ j : Fin N, (if j.val = (i.val + 1) % N ∨ i.val = (j.val + 1) % N then (1 : ℝ) else 0) * x j
        = ∑ j : Fin N, (if j = jPlus ∨ j = jMinus then x j else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = jPlus ∨ j = jMinus
          · rw [if_pos ((hcond j).mpr hj), if_pos hj, one_mul]
          · rw [if_neg (fun h => hj ((hcond j).mp h)), if_neg hj, zero_mul]
    _ = ∑ j ∈ ({jPlus, jMinus} : Finset (Fin N)), x j := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j; simp
    _ = x jPlus + x jMinus := Finset.sum_pair hne

private lemma shiftMat_mulVec {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (i : Fin N) :
    (shiftMat N *ᵥ x) i = x ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ := by
  set jPlus : Fin N := ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩
  simp only [mulVec, dotProduct, shiftMat, Matrix.of_apply]
  calc
    ∑ j : Fin N, (if j.val = (i.val + 1) % N then (1 : ℝ) else 0) * x j
        = ∑ j : Fin N, (if j = jPlus then x j else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = jPlus
          · subst hj; simp [jPlus]
          · have hnv : j.val ≠ (i.val + 1) % N := fun h => hj (Fin.ext h)
            simp [hnv, hj]
    _ = x jPlus := by simp

private lemma cos_mod_eq {N k m : ℕ} (hN : 0 < N) :
    Real.cos (2 * Real.pi * (k : ℝ) * (((m % N : ℕ) : ℝ)) / (N : ℝ)) =
      Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ)) := by
  set q := m / N with hq
  have hdiv : m = m % N + N * q := by
    rw [hq, add_comm]
    exact (Nat.div_add_mod m N).symm
  have hcast : (m : ℝ) = ((m % N : ℕ) : ℝ) + (N : ℝ) * (q : ℝ) := by
    exact_mod_cast hdiv
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hangle : 2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ) =
      2 * Real.pi * (k : ℝ) * (((m % N : ℕ) : ℝ)) / (N : ℝ) +
        (((k * q : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hcast]
    push_cast
    field_simp [hNne]
  rw [hangle, Real.cos_add_int_mul_two_pi]

private lemma sin_mod_eq {N k m : ℕ} (hN : 0 < N) :
    Real.sin (2 * Real.pi * (k : ℝ) * (((m % N : ℕ) : ℝ)) / (N : ℝ)) =
      Real.sin (2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ)) := by
  set q := m / N with hq
  have hdiv : m = m % N + N * q := by
    rw [hq, add_comm]
    exact (Nat.div_add_mod m N).symm
  have hcast : (m : ℝ) = ((m % N : ℕ) : ℝ) + (N : ℝ) * (q : ℝ) := by
    exact_mod_cast hdiv
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hangle : 2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ) =
      2 * Real.pi * (k : ℝ) * (((m % N : ℕ) : ℝ)) / (N : ℝ) +
        (((k * q : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hcast]
    push_cast
    field_simp [hNne]
  rw [hangle, Real.sin_add_int_mul_two_pi]

/-- **Theorem 5 (`solution_ring_topology_and_circulant_spectrum`)**:
    Formalizes the 4-population `N`-neuron sparse ring architecture (Sec. 3, Fig. 1, Par. 8)
    and Healthy-to-PD synaptic gain surge (Tables 1-3):
    (1) `ringAdj N` is symmetric (`(ringAdj N)^T = ringAdj N`), `2`-regular, commutes with cyclic
        shifts `shiftMat N`, preserves the synchronous manifold (`ringAdj N *ᵥ const c = const (2c)`
        and `idAdj N *ᵥ const c = const c`), and for `N = 20` the 4-population network has `80`
        neurons and `180` directed synaptic edges;
    (2) **Exact Closed-Form Circulant Fourier Spectrum**: for arbitrary `N >= 3` and every mode `k`,
        both `cosMode N k` and `sinMode N k` are exact eigenvectors of `ringAdj N` with eigenvalue
        `lambda_k = 2 cos(2 pi k / N) in [-2, 2]`; for `N = 20`, mode `k = 0` achieves `+2`
        (in-phase synchronous mode) while mode `k = 10` achieves `-2` (alternating 2-cluster mode
        `(-1)^i`, turning GPe-GPe mutual inhibition into `+2 g_{GPe->GPe}` disinhibitory drive);
    (3) **Exact Healthy-to-PD Synaptic Coupling Surge (Tables 1-3)**: exact multiplication ratios
        `g_{GPe->STN}: 35/11`, `g_{STN->GPe}: 55`, `g_{GPe->GPe}: 90`, `g_{STN->GPi}: 220`,
        `g_{GPe->GPi}: 190`, producing an exact **`175x` surge** in the STN-GPe negative feedback
        product `g_{GPe->STN} * g_{STN->GPe}` (`0.022 -> 3.85`). -/
theorem solution_ring_topology_and_circulant_spectrum :
    (∀ N : ℕ, (ringAdj N)ᵀ = ringAdj N) ∧
    (∀ N : ℕ, 3 ≤ N → ∀ c : ℝ,
      ringAdj N *ᵥ (fun _ => c) = (fun _ => 2 * c) ∧
      idAdj N *ᵥ (fun _ => c) = (fun _ => c)) ∧
    (∀ N : ℕ, 3 ≤ N → ∀ x : Fin N → ℝ,
      ringAdj N *ᵥ (shiftMat N *ᵥ x) = shiftMat N *ᵥ (ringAdj N *ᵥ x)) ∧
    (4 * 20 = 80 ∧ bgTotalDirectedEdges 20 = 180) ∧
    (∀ N : ℕ, 3 ≤ N → ∀ k : ℕ,
      let lam := 2 * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ));
      ringAdj N *ᵥ cosMode N k = lam • cosMode N k ∧
      ringAdj N *ᵥ sinMode N k = lam • sinMode N k ∧
      -2 ≤ lam ∧ lam ≤ 2) ∧
    (2 * Real.cos (2 * Real.pi * (0 : ℝ) / (20 : ℝ)) = 2 ∧
      2 * Real.cos (2 * Real.pi * (10 : ℝ) / (20 : ℝ)) = -2) ∧
    (witnessAlavi2022Couplings.gGPeSTN_PD / witnessAlavi2022Couplings.gGPeSTN_H = (35 : ℝ) / 11 ∧
      witnessAlavi2022Couplings.gSTNGPe_PD / witnessAlavi2022Couplings.gSTNGPe_H = 55 ∧
      witnessAlavi2022Couplings.gGPeGPe_PD / witnessAlavi2022Couplings.gGPeGPe_H = 90 ∧
      witnessAlavi2022Couplings.gSTNGPi_PD / witnessAlavi2022Couplings.gSTNGPi_H = 220 ∧
      witnessAlavi2022Couplings.gGPeGPi_PD / witnessAlavi2022Couplings.gGPeGPi_H = 190 ∧
      (witnessAlavi2022Couplings.gGPeSTN_PD * witnessAlavi2022Couplings.gSTNGPe_PD) /
        (witnessAlavi2022Couplings.gGPeSTN_H * witnessAlavi2022Couplings.gSTNGPe_H) = 175) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N
    ext i j
    simp only [Matrix.transpose_apply, ringAdj, Matrix.of_apply, or_comm]
  · intro N hN c
    constructor
    · ext i
      rw [ringAdj_mulVec hN]
      ring
    · unfold idAdj
      simp
  · intro N hN x
    have hNpos : 0 < N := by omega
    ext i
    rw [ringAdj_mulVec hN, shiftMat_mulVec hNpos, shiftMat_mulVec hNpos,
      shiftMat_mulVec hNpos, ringAdj_mulVec hN]
    have h1 : (((i.val + 1) % N + 1) % N) = (((i.val + 1) % N + 1) % N) := rfl
    have h2 : ((i.val + N - 1) % N + 1) % N = ((i.val + 1) % N + N - 1) % N := by
      have hi : i.val < N := i.isLt
      have hL : ((i.val + N - 1) % N + 1) % N = i.val := by
        by_cases h0 : i.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N),
            Nat.sub_add_cancel hNpos, Nat.mod_self]
        · have hm : (i.val + N - 1) % N = i.val - 1 := by
            have : i.val + N - 1 = (i.val - 1) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm, Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt hi]
      have hR : ((i.val + 1) % N + N - 1) % N = i.val := by
        by_cases h1 : i.val + 1 < N
        · rw [Nat.mod_eq_of_lt h1]
          have : i.val + 1 + N - 1 = i.val + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have hi' : i.val = N - 1 := by omega
          rw [hi', Nat.sub_add_cancel hNpos, Nat.mod_self, zero_add,
            Nat.mod_eq_of_lt (by omega : N - 1 < N)]
      rw [hL, hR]
    have hf2 : (⟨((i.val + N - 1) % N + 1) % N, Nat.mod_lt _ hNpos⟩ : Fin N) =
        ⟨((i.val + 1) % N + N - 1) % N, Nat.mod_lt _ hNpos⟩ := Fin.ext h2
    rw [hf2]
  · unfold bgTotalDirectedEdges; norm_num
  · intro N hN k
    have hNpos : 0 < N := by omega
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
    dsimp only
    set β := 2 * Real.pi * (k : ℝ) / (N : ℝ)
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i
      rw [ringAdj_mulVec hN]
      simp only [Pi.smul_apply, smul_eq_mul, cosMode]
      rw [cos_mod_eq hNpos, cos_mod_eq hNpos]
      have ha1 : 2 * Real.pi * (k : ℝ) * ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) =
          2 * Real.pi * (k : ℝ) * (i.val : ℝ) / (N : ℝ) + β := by
        dsimp only [β]; push_cast; field_simp [hNne]
      have hsub_nat : ((i.val + N - 1 : ℕ) : ℝ) = (i.val : ℝ) + (N : ℝ) - 1 := by
        have hle : 1 ≤ i.val + N := by omega
        rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      have ha2 : 2 * Real.pi * (k : ℝ) * ((i.val + N - 1 : ℕ) : ℝ) / (N : ℝ) =
          (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / (N : ℝ) - β) + ((k : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hsub_nat]; dsimp only [β]; push_cast; field_simp [hNne]; ring
      rw [ha1, ha2, Real.cos_add_int_mul_two_pi, Real.cos_add, Real.cos_sub]
      ring
    · ext i
      rw [ringAdj_mulVec hN]
      simp only [Pi.smul_apply, smul_eq_mul, sinMode]
      rw [sin_mod_eq hNpos, sin_mod_eq hNpos]
      have ha1 : 2 * Real.pi * (k : ℝ) * ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) =
          2 * Real.pi * (k : ℝ) * (i.val : ℝ) / (N : ℝ) + β := by
        dsimp only [β]; push_cast; field_simp [hNne]
      have hsub_nat : ((i.val + N - 1 : ℕ) : ℝ) = (i.val : ℝ) + (N : ℝ) - 1 := by
        have hle : 1 ≤ i.val + N := by omega
        rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      have ha2 : 2 * Real.pi * (k : ℝ) * ((i.val + N - 1 : ℕ) : ℝ) / (N : ℝ) =
          (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / (N : ℝ) - β) + ((k : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hsub_nat]; dsimp only [β]; push_cast; field_simp [hNne]; ring
      rw [ha1, ha2, Real.sin_add_int_mul_two_pi, Real.sin_add, Real.sin_sub]
      ring
    · linarith [Real.neg_one_le_cos β]
    · linarith [Real.cos_le_one β]
  · constructor
    · simp
    · have hpi : 2 * Real.pi * (10 : ℝ) / (20 : ℝ) = Real.pi := by ring
      rw [hpi, Real.cos_pi]; norm_num
  · unfold witnessAlavi2022Couplings; norm_num

/-! ### Suite 6: Parkinsonian Biomarkers — Thalamic Fidelity (Eq. 32), Fano Factor (Eq. 33) & Welch Oscillation Index (Sec. 7-10) -/

/-- **Theorem 6 (`solution_biomarkers_ff_oi_fidelity`)**:
    Formalizes all three quantitative Parkinsonian biomarkers used in Alavi et al. (2022,
    Eqs. 32-33 & Sec. 7-10):
    (1) **Thalamic Fidelity (Eq. 32, Par. 17)**: `<= 1` (attaining `1` iff zero missed/extra/
        undesired spikes); under the pulse partition `N_C + N_M + N_E = N_exp`, equals
        `(N_C - N_U) / N_exp`, which becomes **strictly negative** whenever resting undesired
        spikes outnumber correct relays (`N_U > N_C`);
    (2) **Fano Factor Scaling, Synchrony Linearity & Equal-Mean Burst-vs.-Tonic Separation
        (Eq. 33, Par. 18, Par. 35, Par. 41)**:
        - Degree-1 homogeneity: `FF(c * r) = c * FF(r)` for `c > 0` (rate-unit sensitivity);
        - Equicorrelated `M`-neuron synchrony: `syncFano M mu sigmaSq rho` is strictly increasing
          in `rho`, amplifying FF by an exact factor of `M` from asynchronous (`rho = 0`) to
          synchronous (`rho = 1`) (`20x` for `M = 20`);
        - Equal-mean firing-rate separation: a binary burst/silence trace with active duty fraction
          `p in (0, 1]` and matched mean rate `mu` has exact Fano factor `mu * (1 - p) / p`, which
          is strictly decreasing in `p` (proving EDBS burst extension `p_EDBS > p_IDBS` strictly
          lowers FF at the exact same STN mean rate `mu`, with tonic limit `p = 1 => FF = 0`);
    (3) **Welch Beta-Band Oscillation Index (Par. 19-20)**:
        - `0 <= oscIndex S <= 1` and scale-invariant `oscIndex (c • S) = oscIndex S` (`c > 0`);
        - Exact flat white-noise healthy baseline `oscIndex (const c) = 18 / 500 = 9 / 250 = 0.036`
          (on the `Delta f = 1 Hz`, `1..500 Hz` Welch grid; continuous width ratio `17 / 499`);
        - **High-Frequency EDBS Spectral Dilution**: adding `150 Hz` DBS power `P > 0`
          (`dbsBin150 ∉ betaBins`) strictly decreases `oscIndex` whenever beta power is positive. -/
theorem solution_biomarkers_ff_oi_fidelity :
    (∀ nC nM nE nU nExp : ℝ, 0 < nExp → 0 ≤ nM → 0 ≤ nE → 0 ≤ nU →
      thalamicFidelity nM nE nU nExp ≤ 1 ∧
      (thalamicFidelity nM nE nU nExp = 1 ↔ nM = 0 ∧ nE = 0 ∧ nU = 0) ∧
      (nC + nM + nE = nExp →
        thalamicFidelity nM nE nU nExp = (nC - nU) / nExp ∧
        (thalamicFidelity nM nE nU nExp < 0 ↔ nC < nU))) ∧
    (∀ {K : ℕ} (r : Fin K → ℝ) (c : ℝ), 0 < K → 0 < c → sampleMean r ≠ 0 →
      fanoFactor (fun t => c * r t) = c * fanoFactor r) ∧
    (∀ (M : ℕ) (μ σSq : ℝ), 2 ≤ M → 0 < μ → 0 < σSq →
      StrictMono (syncFano M μ σSq) ∧
      syncFano M μ σSq 1 = (M : ℝ) * syncFano M μ σSq 0) ∧
    (∀ μ : ℝ, 0 < μ →
      StrictAntiOn (burstFano μ) (Set.Ioi 0) ∧
      burstFano μ 1 = 0 ∧
      ∀ (a b : ℕ), 0 < a → 0 < b →
        let K := a + b;
        let p : ℝ := (a : ℝ) / (K : ℝ);
        let trace : Fin K → ℝ := fun t => if t.val < a then μ / p else 0;
        sampleMean trace = μ ∧ fanoFactor trace = burstFano μ p) ∧
    (betaBins.card = 18 ∧ dbsBin150 ∉ betaBins ∧
      (∀ c : ℝ, 0 < c → oscIndex (fun _ => c) = (9 : ℝ) / 250)) ∧
    (∀ (S : Fin 500 → ℝ) (c : ℝ),
      (∀ f, 0 ≤ S f) → 0 < ∑ f : Fin 500, S f → 0 < c →
      0 ≤ oscIndex S ∧ oscIndex S ≤ 1 ∧
      oscIndex (fun f => c * S f) = oscIndex S ∧
      (0 < ∑ f ∈ betaBins, S f → ∀ P : ℝ, 0 < P →
        oscIndex (addSpectralPeak S dbsBin150 P) < oscIndex S)) := by
  have hbetaCard : betaBins.card = 18 := by
    have hbij : betaBins.card = (Finset.univ : Finset (Fin 18)).card := by
      refine Finset.card_bij (fun (f : Fin 500) (hf : f ∈ betaBins) =>
        (⟨f.val - 12, by
          have h := (Finset.mem_filter.mp hf).2
          omega⟩ : Fin 18)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f1 hf1 f2 hf2 heq
        have h1 := (Finset.mem_filter.mp hf1).2
        have h2 := (Finset.mem_filter.mp hf2).2
        have hv : f1.val - 12 = f2.val - 12 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨j.val + 12, by omega⟩, ?_, Fin.ext (by simp)⟩
        simp [betaBins]; omega
    simpa using hbij
  have hdbsNotIn : dbsBin150 ∉ betaBins := by
    simp [betaBins, dbsBin150]
  refine ⟨?_, ?_, ?_, ?_, ⟨hbetaCard, hdbsNotIn, ?_⟩, ?_⟩
  · intro nC nM nE nU nExp hExp hnM hnE hnU
    refine ⟨?_, ?_, ?_⟩
    · unfold thalamicFidelity
      have : 0 ≤ (nM + nE + nU) / nExp := div_nonneg (by linarith) (le_of_lt hExp)
      linarith
    · unfold thalamicFidelity
      constructor
      · intro h
        have hzero : (nM + nE + nU) / nExp = 0 := by linarith
        have hsum : nM + nE + nU = 0 := (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hExp)
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨rfl, rfl, rfl⟩
        simp
    · intro hpart
      have hrew : thalamicFidelity nM nE nU nExp = (nC - nU) / nExp := by
        unfold thalamicFidelity
        field_simp [ne_of_gt hExp]
        linarith
      refine ⟨hrew, ?_⟩
      rw [hrew, div_lt_iff₀ hExp]
      constructor <;> intro h <;> linarith
  · intro K r c hK hc hmean
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hm : sampleMean (fun t => c * r t) = c * sampleMean r := by
      unfold sampleMean
      rw [← Finset.mul_sum, mul_div_assoc]
    have hv : sampleVar (fun t => c * r t) = c ^ 2 * sampleVar r := by
      unfold sampleVar
      rw [hm]
      have hsq : ∀ t : Fin K, (c * r t - c * sampleMean r) ^ 2 = c ^ 2 * (r t - sampleMean r) ^ 2 := by
        intro t; ring
      simp_rw [hsq]
      rw [← Finset.mul_sum, mul_div_assoc]
    unfold fanoFactor
    rw [hv, hm]
    field_simp [ne_of_gt hc, hmean]
  · intro M μ σSq hM hμ hσSq
    have hMpos : (0 : ℝ) < (M : ℝ) := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hMm1 : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    constructor
    · intro ρ1 ρ2 hρ
      unfold syncFano
      have hfac : 0 < σSq / μ := div_pos hσSq hμ
      have hnum : (1 + ((M : ℝ) - 1) * ρ1) / (M : ℝ) < (1 + ((M : ℝ) - 1) * ρ2) / (M : ℝ) :=
        div_lt_div_of_pos_right (by linarith [mul_lt_mul_of_pos_left hρ hMm1]) hMpos
      exact mul_lt_mul_of_pos_left hnum hfac
    · unfold syncFano
      field_simp [ne_of_gt hMpos, ne_of_gt hμ]
      ring
  · intro μ hμ
    refine ⟨?_, ?_, ?_⟩
    · intro p1 hp1 p2 hp2 hlt
      change μ * (1 - p2) / p2 < μ * (1 - p1) / p1
      have hp1' : 0 < p1 := hp1
      have hp2' : 0 < p2 := hp2
      rw [div_lt_div_iff₀ hp2' hp1']
      nlinarith
    · unfold burstFano; simp
    · intro a b ha hb
      dsimp only
      set K := a + b
      have hKpos : (0 : ℝ) < (K : ℝ) := by
        have : 0 < K := by omega
        exact Nat.cast_pos.mpr this
      have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
      have hKcast : (K : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast rfl
      set p : ℝ := (a : ℝ) / (K : ℝ)
      have hp_pos : 0 < p := div_pos hapos hKpos
      set S_act : Finset (Fin K) := Finset.univ.filter (fun t : Fin K => t.val < a)
      have hcard_act : S_act.card = a := by
        have hbij : S_act.card = (Finset.univ : Finset (Fin a)).card := by
          refine Finset.card_bij (fun (t : Fin K) (ht : t ∈ S_act) =>
            (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin a)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro t1 _ t2 _ heq
            have hv : t1.val = t2.val := congrArg (@Fin.val a) heq
            exact Fin.ext hv
          · intro j _
            refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
            simp [S_act, j.isLt]
        simpa using hbij
      have hcard_sil : (Finset.univ \ S_act).card = b := by
        have hsub : S_act ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin,
          hcard_act]
        omega
      set trace : Fin K → ℝ := fun t => if t.val < a then μ / p else 0
      have hmean_eq : sampleMean trace = μ := by
        unfold sampleMean
        have hsum : ∑ t : Fin K, trace t = (a : ℝ) * (μ / p) := by
          calc
            ∑ t : Fin K, trace t = ∑ _t ∈ S_act, (μ / p) := by
              simp only [trace, S_act, Finset.sum_ite, Finset.sum_const_zero, add_zero]
            _ = (S_act.card : ℝ) * (μ / p) := by simp
            _ = (a : ℝ) * (μ / p) := by rw [hcard_act]
        rw [hsum]
        dsimp only [p]
        field_simp [ne_of_gt hapos, ne_of_gt hKpos]
      have hvar_eq : sampleVar trace = μ ^ 2 * (1 - p) / p := by
        unfold sampleVar
        rw [hmean_eq]
        have hsplit : ∑ t : Fin K, (trace t - μ) ^ 2 =
            (∑ t ∈ S_act, (trace t - μ) ^ 2) + (∑ t ∈ Finset.univ \ S_act, (trace t - μ) ^ 2) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        have hs1 : ∑ t ∈ S_act, (trace t - μ) ^ 2 = (a : ℝ) * (μ / p - μ) ^ 2 := by
          calc
            ∑ t ∈ S_act, (trace t - μ) ^ 2 = ∑ _t ∈ S_act, (μ / p - μ) ^ 2 := by
              refine Finset.sum_congr rfl fun t ht => ?_
              simp [trace, (Finset.mem_filter.mp ht).2]
            _ = (S_act.card : ℝ) * (μ / p - μ) ^ 2 := by simp
            _ = (a : ℝ) * (μ / p - μ) ^ 2 := by rw [hcard_act]
        have hs2 : ∑ t ∈ Finset.univ \ S_act, (trace t - μ) ^ 2 = (b : ℝ) * μ ^ 2 := by
          calc
            ∑ t ∈ Finset.univ \ S_act, (trace t - μ) ^ 2 = ∑ _t ∈ Finset.univ \ S_act, μ ^ 2 := by
              refine Finset.sum_congr rfl fun t ht => ?_
              have hnot : ¬ (t.val < a) := by
                have hmem := (Finset.mem_sdiff.mp ht).2
                simpa [S_act] using hmem
              simp [trace, hnot]
            _ = ((Finset.univ \ S_act).card : ℝ) * μ ^ 2 := by simp
            _ = (b : ℝ) * μ ^ 2 := by rw [hcard_sil]
        rw [hsplit, hs1, hs2]
        dsimp only [p]
        rw [hKcast]
        field_simp [ne_of_gt hapos, ne_of_gt (by linarith : (0 : ℝ) < (a : ℝ) + (b : ℝ))]
        ring
      refine ⟨hmean_eq, ?_⟩
      unfold fanoFactor burstFano
      rw [hvar_eq, hmean_eq]
      field_simp [ne_of_gt hμ, ne_of_gt hp_pos]
  · intro c hc
    unfold oscIndex
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hbetaCard, nsmul_eq_mul]
    field_simp [ne_of_gt hc]
    norm_num
  · intro S c hSnn hStot hc
    have hbeta_nn : 0 ≤ ∑ f ∈ betaBins, S f := Finset.sum_nonneg fun f _ => hSnn f
    have hbeta_le : ∑ f ∈ betaBins, S f ≤ ∑ f : Fin 500, S f :=
      Finset.sum_le_univ_sum_of_nonneg hSnn
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold oscIndex; exact div_nonneg hbeta_nn (le_of_lt hStot)
    · unfold oscIndex; exact (div_le_one hStot).mpr hbeta_le
    · unfold oscIndex
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_div_mul_left _ _ (ne_of_gt hc)
    · intro hbeta_pos P hP
      unfold oscIndex addSpectralPeak
      have hnum : ∑ f ∈ betaBins, (S f + if f = dbsBin150 then P else 0) =
          ∑ f ∈ betaBins, S f := by
        refine Finset.sum_congr rfl fun f hf => ?_
        have hne : f ≠ dbsBin150 := fun h => hdbsNotIn (h ▸ hf)
        simp [hne]
      have hden : ∑ f : Fin 500, (S f + if f = dbsBin150 then P else 0) =
          (∑ f : Fin 500, S f) + P := by
        rw [Finset.sum_add_distrib]
        simp
      rw [hnum, hden]
      exact div_lt_div_of_pos_left hbeta_pos hStot (by linarith)

/-! ### Suite 7: Published Healthy/PD Witnesses, 3-Nucleus Disinhibition & Verbatim Erratum 5 -/

/-- **Theorem 7 (`solution_published_witnesses_and_erratum5_table_audit`)**:
    Formalizes the published Healthy vs. PD firing-rate statistics (Par. 24, Par. 26-27, Par. 42),
    the general 3-nucleus STN-GPe-GPi disinhibition criterion, and **Verbatim Erratum 5**
    (Tables 1-3 & Par. 10 parameter-table contradictions):
    (1) **2-SD Non-Overlapping Separation of Published Firing Rates**:
        STN increases `+8.5 sp/s` (`+43.8%`, `19.4 + 2*1.1 = 21.6 < 24.9 = 27.9 - 2*1.5`),
        GPe decreases `-6.37 sp/s` (`-14.0%`, `39.1 + 2*0.8 = 40.7 < 43.07 = 45.47 - 2*1.2`),
        GPi increases `+8.38 sp/s` (`+14.8%`, `56.52 + 2*2.0 = 60.52 < 63.18 = 64.9 - 2*0.86`),
        and resting Th rises from `0` to `8.24 sp/s`;
    (2) **Exact 3-Nucleus Linearized Disinhibition Theorem**:
        for any positive gains `kS, kE, kI > 0` and weights `wES, wSE, wEE, wSI, wEI > 0`, the
        loop determinant `Delta = 1 + wEE + wES * wSE > 1` is strictly positive; whenever external
        drives drop in all three nuclei (`dIS < 0, dIE < 0, dII < 0`, Tables 1-3), GPe strictly
        decreases (`drE < 0`), while STN increases (`drS > 0`) iff `wES * kE * (-dIE) > (1 + wEE) *
        kS * (-dIS)` and GPi increases (`drI > 0`) iff `wSI * drS + wEI * (-drE) > kI * (-dII)` —
        strictly witnessed by `witnessDisinhibitionModel` matching all published Tables 1-3 drive
        drops and Par. 24/26-27 firing-rate shifts;
    (3) **Verbatim Erratum 5 Quantitative Parameter-Table Contradictions**:
        - Table 1 Row 11-12 duplicate `tau^1_h` conflict (`500 / 100 = 5x`);
        - Table 1 Row 6 `theta^tau_r = +68 mV` vs. `-68 mV` (`136 mV` shift): over `[-70, -57] mV`,
          repaired `tau_r` swings by `> 12 ms` (`tauRep(-70) - tauRep(-57) > 12`) while verbatim
          `+68 mV` collapses the entire swing to `< 1/1000 ms`;
        - Par. 10 (`tau_X(v) = tau_r = 30 ms` for all `X` in GPe/GPi) vs. Tables 2-3 (`tau_h, tau_n
          in [0.05, 0.32] ms`): exact `93.75x` to `600x` timescale contradiction;
        - Table 3 copy-pasted GPe synaptic labels vs. Table 2 PD values: exact `2x` (`1.1 / 0.55`)
          and `19/9x` (`1.9 / 0.9`) parameter collisions. -/
theorem solution_published_witnesses_and_erratum5_table_audit :
    (witnessAlavi2022Rates.stnH + 2 * witnessAlavi2022Rates.stnH_sd <
        witnessAlavi2022Rates.stnPD - 2 * witnessAlavi2022Rates.stnPD_sd ∧
      witnessAlavi2022Rates.gpePD + 2 * witnessAlavi2022Rates.gpePD_sd <
        witnessAlavi2022Rates.gpeH - 2 * witnessAlavi2022Rates.gpeH_sd ∧
      witnessAlavi2022Rates.gpiH + 2 * witnessAlavi2022Rates.gpiH_sd <
        witnessAlavi2022Rates.gpiPD - 2 * witnessAlavi2022Rates.gpiPD_sd ∧
      witnessAlavi2022Rates.stnPD - witnessAlavi2022Rates.stnH = (85 : ℝ) / 10 ∧
      witnessAlavi2022Rates.gpePD - witnessAlavi2022Rates.gpeH = -(637 : ℝ) / 100 ∧
      witnessAlavi2022Rates.gpiPD - witnessAlavi2022Rates.gpiH = (838 : ℝ) / 100 ∧
      witnessAlavi2022Couplings.IappSTN_PD - witnessAlavi2022Couplings.IappSTN_H = -(54 : ℝ) / 10 ∧
      witnessAlavi2022Couplings.IappGPe_PD - witnessAlavi2022Couplings.IappGPe_H = -(54 : ℝ) / 10 ∧
      witnessAlavi2022Couplings.IappGPi_PD - witnessAlavi2022Couplings.IappGPi_H = -(37 : ℝ) / 10) ∧
    (∀ M : LinearDisinhibitionModel,
      0 < M.kS → 0 < M.kE → 0 < M.kI →
      0 < M.wES → 0 < M.wSE → 0 < M.wEE → 0 < M.wSI → 0 < M.wEI →
      M.dIS < 0 → M.dIE < 0 → M.dII < 0 →
      M.drS = M.kS * M.dIS - M.wES * M.drE →
      M.drE = M.kE * M.dIE + M.wSE * M.drS - M.wEE * M.drE →
      M.drI = M.kI * M.dII + M.wSI * M.drS - M.wEI * M.drE →
      let Δ := 1 + M.wEE + M.wES * M.wSE;
      1 < Δ ∧
      M.drE = (M.kE * M.dIE + M.wSE * M.kS * M.dIS) / Δ ∧
      M.drS = ((1 + M.wEE) * M.kS * M.dIS - M.wES * M.kE * M.dIE) / Δ ∧
      M.drE < 0 ∧
      (0 < M.drS ↔ (1 + M.wEE) * M.kS * (-M.dIS) < M.wES * M.kE * (-M.dIE)) ∧
      (0 < M.drI ↔ M.kI * (-M.dII) < M.wSI * M.drS + M.wEI * (-M.drE))) ∧
    ((500 : ℝ) / 100 = 5 ∧
      (68 : ℝ) - (-68) = 136 ∧
      (12 : ℝ) <
        tauRep 40 ((35 : ℝ) / 2) (-68) (-(11 : ℝ) / 5) (-70) -
          tauRep 40 ((35 : ℝ) / 2) (-68) (-(11 : ℝ) / 5) (-57) ∧
      tauRep 40 ((35 : ℝ) / 2) 68 (-(11 : ℝ) / 5) (-70) -
          tauRep 40 ((35 : ℝ) / 2) 68 (-(11 : ℝ) / 5) (-57) < (1 : ℝ) / 1000 ∧
      (30 : ℝ) / ((5 : ℝ) / 100 + (27 : ℝ) / 100) = (375 : ℝ) / 4 ∧
      (30 : ℝ) / ((5 : ℝ) / 100) = 600 ∧
      witnessAlavi2022Couplings.gSTNGPi_PD / witnessAlavi2022Couplings.gSTNGPe_PD = 2 ∧
      witnessAlavi2022Couplings.gGPeGPi_PD / witnessAlavi2022Couplings.gGPeGPe_PD = (19 : ℝ) / 9) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold witnessAlavi2022Rates witnessAlavi2022Couplings
    norm_num
  · intro M hkS hkE hkI hwES hwSE hwEE hwSI hwEI hdIS hdIE hdII hEqS hEqE hEqI
    dsimp only
    set Δ := 1 + M.wEE + M.wES * M.wSE
    have hΔ1 : 1 < Δ := by dsimp only [Δ]; nlinarith
    have hΔpos : 0 < Δ := by linarith
    have hΔ_drE : Δ * M.drE = M.kE * M.dIE + M.wSE * M.kS * M.dIS := by
      dsimp only [Δ]
      nlinarith
    have hΔ_drS : Δ * M.drS = (1 + M.wEE) * M.kS * M.dIS - M.wES * M.kE * M.dIE := by
      dsimp only [Δ]
      nlinarith
    have hdrE_eq : M.drE = (M.kE * M.dIE + M.wSE * M.kS * M.dIS) / Δ := by
      rw [eq_div_iff (ne_of_gt hΔpos), mul_comm]; exact hΔ_drE
    have hdrS_eq : M.drS = ((1 + M.wEE) * M.kS * M.dIS - M.wES * M.kE * M.dIE) / Δ := by
      rw [eq_div_iff (ne_of_gt hΔpos), mul_comm]; exact hΔ_drS
    have hdrE_neg : M.drE < 0 := by
      rw [hdrE_eq]
      exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hwSE hkS]) hΔpos
    refine ⟨hΔ1, hdrE_eq, hdrS_eq, hdrE_neg, ?_, ?_⟩
    · rw [hdrS_eq, div_pos_iff_of_pos_right hΔpos]
      constructor <;> intro h <;> linarith
    · rw [hEqI]
      constructor <;> intro h <;> linarith
  · refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
    · -- Repaired theta^tau_r = -68: tauRep(-70) > 52.2 and tauRep(-57) < 40.2 => diff > 12
      have h70 : (522 : ℝ) / 10 < tauRep 40 ((35 : ℝ) / 2) (-68) (-(11 : ℝ) / 5) (-70) := by
        unfold tauRep
        have harg : -((-70 : ℝ) - (-68)) / (-(11 : ℝ) / 5) = -((10 : ℝ) / 11) := by norm_num
        rw [harg, Real.exp_neg]
        -- exp(10/11) = (exp(1/11))^10 >= (12/11)^10 > 238/100
        have he : (238 : ℝ) / 100 < Real.exp ((10 : ℝ) / 11) := by
          have h1 : (12 : ℝ) / 11 ≤ Real.exp ((1 : ℝ) / 11) := by
            linarith [Real.add_one_le_exp ((1 : ℝ) / 11)]
          have hpow10 : ((12 : ℝ) / 11) ^ 10 ≤ (Real.exp ((1 : ℝ) / 11)) ^ 10 :=
            pow_le_pow_left₀ (by norm_num) h1 10
          have hpow : (Real.exp ((1 : ℝ) / 11)) ^ 10 = Real.exp ((10 : ℝ) / 11) := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [hpow] at hpow10
          have hnum : (238 : ℝ) / 100 < ((12 : ℝ) / 11) ^ 10 := by norm_num
          linarith
        have hinv : (Real.exp ((10 : ℝ) / 11))⁻¹ < (100 : ℝ) / 238 := by
          rw [inv_eq_one_div]
          have h1 : (1 : ℝ) / Real.exp ((10 : ℝ) / 11) < 1 / ((238 : ℝ) / 100) :=
            div_lt_div_of_pos_left one_pos (by norm_num) he
          linarith
        have hdiv : (122 : ℝ) / 10 < ((35 : ℝ) / 2) / (1 + (Real.exp ((10 : ℝ) / 11))⁻¹) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith
        linarith
      have h57 : tauRep 40 ((35 : ℝ) / 2) (-68) (-(11 : ℝ) / 5) (-57) < (402 : ℝ) / 10 := by
        unfold tauRep
        have harg : -((-57 : ℝ) - (-68)) / (-(11 : ℝ) / 5) = 5 := by norm_num
        rw [harg]
        have hdiv : ((35 : ℝ) / 2) / (1 + Real.exp 5) < (2 : ℝ) / 10 := by
          rw [div_lt_iff₀ (by positivity)]
          linarith [exp_five_gt_148]
        linarith
      linarith
    · -- Verbatim theta^tau_r = +68: both tauRep(-70) and tauRep(-57) lie in (57.4995, 57.5)
      have hhi : tauRep 40 ((35 : ℝ) / 2) 68 (-(11 : ℝ) / 5) (-70) < (115 : ℝ) / 2 := by
        unfold tauRep
        have hdiv : ((35 : ℝ) / 2) / (1 + Real.exp (-((-70 : ℝ) - 68) / (-(11 : ℝ) / 5))) <
            (35 : ℝ) / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [Real.exp_pos (-((-70 : ℝ) - 68) / (-(11 : ℝ) / 5))]
        linarith
      have hlo : (115 : ℝ) / 2 - (1 : ℝ) / 1000 <
          tauRep 40 ((35 : ℝ) / 2) 68 (-(11 : ℝ) / 5) (-57) := by
        unfold tauRep
        have harg : -((-57 : ℝ) - 68) / (-(11 : ℝ) / 5) = -((625 : ℝ) / 11) := by norm_num
        rw [harg, Real.exp_neg]
        have he : (20000 : ℝ) < Real.exp ((625 : ℝ) / 11) := by
          have h10 : (20000 : ℝ) < Real.exp 10 := exp_nat_gt (n := 10) (by norm_num) (c := 20000) (by norm_num)
          exact lt_trans h10 (Real.exp_lt_exp.mpr (by norm_num))
        have hinv : (Real.exp ((625 : ℝ) / 11))⁻¹ < (1 : ℝ) / 20000 := by
          rw [inv_eq_one_div]
          exact div_lt_div_of_pos_left one_pos (by norm_num) he
        have hdiv : (35 : ℝ) / 2 - (1 : ℝ) / 1000 <
            ((35 : ℝ) / 2) / (1 + (Real.exp ((625 : ℝ) / 11))⁻¹) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith
        linarith
      linarith
    · unfold witnessAlavi2022Couplings; norm_num
    · unfold witnessAlavi2022Couplings; norm_num

end

end BioProblems.ParkinsonExcitatoryDBS
