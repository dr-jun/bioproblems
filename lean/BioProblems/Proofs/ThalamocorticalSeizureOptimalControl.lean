import BioProblems.Statements.ThalamocorticalSeizureOptimalControl
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Formal Proofs for Optimal Control Based Seizure Abatement Using Patient Derived Connectivity

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites for
Taylor, Thomas, Sinha, Dauwels, Kaiser, Thesen, and Ruths (2015, *Frontiers in Neuroscience* 9:202,
`PMC4453481.xml`).
-/

namespace BioProblems.ThalamocorticalSeizureOptimalControl

noncomputable section

open Finset

/-! ### Suite 1: Base-`epsilon` Sigmoid Equivalence, Bounds, Symmetry & Monotonicity (`Eq. 2`) -/

theorem solution_sigmoid_rpow_identity_bounds_and_symmetry :
    (∀ eps x : ℝ, 0 < eps → sigmoidBase eps x = 1 / (1 + eps ^ (-x))) ∧
    (∀ eps x : ℝ, 0 < sigmoidBase eps x ∧ sigmoidBase eps x < 1) ∧
    (∀ eps x : ℝ, sigmoidBase eps x + sigmoidBase eps (-x) = 1) ∧
    (∀ eps : ℝ, sigmoidBase eps 0 = 1 / 2) ∧
    (∀ eps x1 x2 : ℝ, 1 < eps → x1 < x2 → sigmoidBase eps x1 < sigmoidBase eps x2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro eps x heps
    unfold sigmoidBase
    rw [Real.rpow_def_of_pos heps]
    ring_nf
  · intro eps x
    unfold sigmoidBase
    have he : 0 < Real.exp (-x * Real.log eps) := Real.exp_pos _
    constructor
    · positivity
    · rw [div_lt_one (by linarith)]; linarith
  · intro eps x
    unfold sigmoidBase
    have h1 : 0 < Real.exp (-x * Real.log eps) := Real.exp_pos _
    have h2 : Real.exp (-(-x) * Real.log eps) = (Real.exp (-x * Real.log eps))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h2]
    have hd1 : 1 + Real.exp (-x * Real.log eps) ≠ 0 := by linarith
    have hd2 : 1 + (Real.exp (-x * Real.log eps))⁻¹ ≠ 0 := by positivity
    have he0 : Real.exp (-x * Real.log eps) ≠ 0 := ne_of_gt h1
    field_simp [hd1, hd2, he0]
    ring
  · intro eps
    unfold sigmoidBase; norm_num
  · intro eps x1 x2 heps hlt
    unfold sigmoidBase
    have hlog : 0 < Real.log eps := Real.log_pos heps
    have hexp : Real.exp (-x2 * Real.log eps) < Real.exp (-x1 * Real.log eps) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hd1 : 0 < 1 + Real.exp (-x1 * Real.log eps) := by linarith [Real.exp_pos (-x1 * Real.log eps)]
    have hd2 : 0 < 1 + Real.exp (-x2 * Real.log eps) := by linarith [Real.exp_pos (-x2 * Real.log eps)]
    rw [div_lt_div_iff₀ hd1 hd2]
    linarith

/-! ### Suite 2: Exact Sigmoid Derivative & Maximum Slope Bound (`Eq. 2`) -/

theorem solution_sigmoid_derivative_and_max_slope :
    (∀ eps x : ℝ,
      HasDerivAt (sigmoidBase eps)
        (Real.log eps * sigmoidBase eps x * (1 - sigmoidBase eps x)) x) ∧
    (∀ eps x : ℝ, 1 < eps →
      0 < Real.log eps * sigmoidBase eps x * (1 - sigmoidBase eps x) ∧
      Real.log eps * sigmoidBase eps x * (1 - sigmoidBase eps x) ≤ Real.log eps / 4) := by
  refine ⟨?_, ?_⟩
  · intro eps x
    have hlin : HasDerivAt (fun t : ℝ => -t * Real.log eps) (-Real.log eps) x := by
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      simpa using h1.mul_const (Real.log eps)
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t * Real.log eps))
        (Real.exp (-x * Real.log eps) * (-Real.log eps)) x := hlin.exp
    have hden : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t * Real.log eps))
        (Real.exp (-x * Real.log eps) * (-Real.log eps)) x := hexp.const_add 1
    have hne : 1 + Real.exp (-x * Real.log eps) ≠ 0 := by linarith [Real.exp_pos (-x * Real.log eps)]
    have hinv : HasDerivAt (fun t : ℝ => (1 + Real.exp (-t * Real.log eps))⁻¹)
        (-(Real.exp (-x * Real.log eps) * (-Real.log eps)) / (1 + Real.exp (-x * Real.log eps)) ^ 2) x :=
      HasDerivAt.inv hden hne
    have hfun : sigmoidBase eps = fun t : ℝ => (1 + Real.exp (-t * Real.log eps))⁻¹ := by
      funext t; unfold sigmoidBase; rw [one_div]
    rw [hfun]
    convert hinv using 1
    dsimp only
    field_simp [hne]
    ring
  · intro eps x heps
    have hlog : 0 < Real.log eps := Real.log_pos heps
    have hb := (solution_sigmoid_rpow_identity_bounds_and_symmetry.2.1 eps x)
    set f := sigmoidBase eps x
    constructor
    · have h1f : 0 < 1 - f := by linarith [hb.2]
      exact mul_pos (mul_pos hlog hb.1) h1f
    · have hsq : f * (1 - f) ≤ 1 / 4 := by nlinarith [sq_nonneg (f - 1 / 2)]
      nlinarith

/-! ### Suite 3: Cortical Control-Channel Cancellation & Closed-Form Thalamic Equilibrium (`Eq. 1`) -/

theorem solution_control_channel_invariant_and_thalamic_elimination :
    (∀ p : ThalamoParams, ∀ py inh tc u1 u2 : ℝ,
      rhsPY p py inh tc u1 - rhsIN p py inh u1 = rhsPY p py inh tc u2 - rhsIN p py inh u2) ∧
    (∀ p : ThalamoParams, 0 ≤ p.c4 * p.a → 0 ≤ p.c5 * p.c6 →
      1 ≤ thalamicDet p ∧ 0 < thalamicDet p) ∧
    (∀ p : ThalamoParams, ∀ py tc re : ℝ,
      0 < p.tau3 → 0 < p.tau4 → 0 < thalamicDet p →
      rhsTC p py tc re = 0 → rhsRE p py tc re = 0 →
      let fp := sigmoidBase p.eps py
      let r1 := p.htc - p.c6 * p.b + p.c7 * fp
      let r2 := p.hre - p.c4 * p.b + p.c5 * p.b + p.c8 * fp
      tc = ((1 + p.c4 * p.a) * r1 - p.c6 * p.a * r2) / thalamicDet p ∧
      re = (p.c5 * p.a * r1 + r2) / thalamicDet p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p py inh tc u1 u2
    unfold rhsPY rhsIN; ring
  · intro p h4 h56
    unfold thalamicDet
    have hsq : 0 ≤ p.c5 * p.c6 * p.a ^ 2 := mul_nonneg h56 (sq_nonneg p.a)
    constructor <;> linarith
  · intro p py tc re ht3 ht4 hdet htc hre
    dsimp only
    unfold rhsTC linearAct at htc
    unfold rhsRE linearAct at hre
    have heq1 : tc + p.c6 * p.a * re = p.htc - p.c6 * p.b + p.c7 * sigmoidBase p.eps py := by
      have h0 : p.htc - tc - p.c6 * (p.a * re + p.b) + p.c7 * sigmoidBase p.eps py = 0 := by nlinarith
      linarith
    have heq2 : -p.c5 * p.a * tc + (1 + p.c4 * p.a) * re =
        p.hre - p.c4 * p.b + p.c5 * p.b + p.c8 * sigmoidBase p.eps py := by
      have h0 : p.hre - re - p.c4 * (p.a * re + p.b) + p.c5 * (p.a * tc + p.b) +
          p.c8 * sigmoidBase p.eps py = 0 := by nlinarith
      linarith
    have hd0 : thalamicDet p ≠ 0 := ne_of_gt hdet
    unfold thalamicDet at hd0 ⊢
    constructor
    · rw [eq_div_iff hd0]
      linear_combination (1 + p.c4 * p.a) * heq1 - p.c6 * p.a * heq2
    · rw [eq_div_iff hd0]
      linear_combination p.c5 * p.a * heq1 + heq2

/-! ### Suite 4: Jacobian Trace Bound & Phase-Space Volume Contraction (`Eq. 1`) -/

theorem solution_jacobian_trace_and_dissipativity_bound :
    (∀ p : ThalamoParams, ∀ py : ℝ,
      0 < p.tau1 → 0 ≤ p.c1 → 1 < p.eps →
      jacobianTrace p py ≤
        -(p.tau1 * (1 - p.c1 * Real.log p.eps / 4) + p.tau2 + p.tau3 + p.tau4 * (1 + p.c4 * p.a))) ∧
    (∀ p : ThalamoParams, ∀ py : ℝ,
      0 < p.tau1 → 0 < p.tau2 → 0 < p.tau3 → 0 < p.tau4 →
      0 ≤ p.c1 → 0 ≤ p.c4 * p.a → 1 < p.eps →
      p.c1 * Real.log p.eps < 4 →
      jacobianTrace p py < 0) := by
  have hbound : ∀ p : ThalamoParams, ∀ py : ℝ,
      0 < p.tau1 → 0 ≤ p.c1 → 1 < p.eps →
      jacobianTrace p py ≤
        -(p.tau1 * (1 - p.c1 * Real.log p.eps / 4) + p.tau2 + p.tau3 + p.tau4 * (1 + p.c4 * p.a)) := by
    intro p py ht1 hc1 heps
    unfold jacobianTrace
    have hmax := (solution_sigmoid_derivative_and_max_slope.2 p.eps py heps).2
    have htc : 0 ≤ p.tau1 * p.c1 := mul_nonneg (le_of_lt ht1) hc1
    nlinarith
  refine ⟨hbound, ?_⟩
  · intro p py ht1 ht2 ht3 ht4 hc1 h4a heps hcrit
    have hle := hbound p py ht1 hc1 heps
    nlinarith

/-! ### Suite 5: Optimal-Control Quadratic Convexity, Energy Bound & `h_re` Text Audit (`PMC4453481.xml`) -/

theorem solution_control_cost_convexity_and_text_audit :
    (∀ q r x u1 u2 t : ℝ, 0 < r → 0 < t → t < 1 → u1 ≠ u2 →
      quadCost q r x (t * u1 + (1 - t) * u2) < t * quadCost q r x u1 + (1 - t) * quadCost q r x u2) ∧
    (∀ q r u : ℝ, 0 < r → u ≠ 0 → quadCost q r 0 0 < quadCost q r 0 u) ∧
    (∀ {n : ℕ} (u : Fin n → ℝ),
      (∑ i : Fin n, u i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (u i) ^ 2) ∧
    -- Verbatim text audit: Eq. (1) text omits `h_re` from `h_{py,in,tc}`, yet `h_re` shifts `RE*` by `delta / thalamicDet`
    (∀ p : ThalamoParams, ∀ delta : ℝ, 0 < thalamicDet p → delta ≠ 0 →
      (p.hre + delta) / thalamicDet p ≠ p.hre / thalamicDet p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q r x u1 u2 t hr ht0 ht1 hne
    unfold quadCost
    have hdiff : t * quadCost q r x u1 + (1 - t) * quadCost q r x u2 -
        quadCost q r x (t * u1 + (1 - t) * u2) = r * t * (1 - t) * (u1 - u2) ^ 2 := by
      unfold quadCost; ring
    have hpos : 0 < r * t * (1 - t) * (u1 - u2) ^ 2 := by
      have hsq : 0 < (u1 - u2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      positivity
    unfold quadCost at hdiff
    linarith
  · intro q r u hr hu
    unfold quadCost
    have hsq : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    nlinarith
  · intro n u
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) u
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hcs
  · intro p delta hdet hne
    have hd0 : thalamicDet p ≠ 0 := ne_of_gt hdet
    intro heq
    have h1 : p.hre + delta = p.hre := by
      have := congrArg (fun z : ℝ => z * thalamicDet p) heq
      field_simp [hd0] at this
      linarith
    exact hne (by linarith)

end

end BioProblems.ThalamocorticalSeizureOptimalControl
