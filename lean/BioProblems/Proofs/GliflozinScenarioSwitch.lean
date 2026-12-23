import BioProblems.Statements.GliflozinScenarioSwitch
open BioProblems.Statements.GliflozinScenarioSwitch

namespace BioProblems.Proofs.GliflozinScenarioSwitch

/- PMC9240120 · Sensitivity analysis, Tables 6–8, Figs. 3–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9240120/ -/
theorem solution_separation (w : ℝ) (hw : 0 ≤ w) :
    0 < surplus w 0.219 (-186227) ∧ 0 < surplus w 0.253 (-211200) ∧
    0 < surplus w 0.051 (-209383) ∧ 0 < surplus w 0.211 (-86508) ∧
    (0 < surplus w 0.229 80300 ↔ 80300000/229 < w) ∧
    (0 < surplus w 0.033 75962 ↔ 75962000/33 < w) := by
  unfold surplus
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_⟩ <;>
    constructor <;> intro h <;> linarith

theorem solution_robust (h c : ℝ) (hq : 0.032 ≤ h) (hc : c ≤ 80301) :
    79699 ≤ surplus 5000000 h c := by unfold surplus; linarith

theorem solution_rounding_witness :
    (761595 : ℝ)-685633 ≠ 75963 ∧
    (761595.4 : ℝ)-685632.6 = 75962.8 ∧
    (75962.5 : ℝ) < 75962.8 ∧ (75962.8 : ℝ) < 75963.5 := by norm_num

theorem solution_mix (p x y : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hx : 79699 ≤ x) (hy : 79699 ≤ y) : 79699 ≤ p*x+(1-p)*y := by
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hx),mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy)]

end BioProblems.Proofs.GliflozinScenarioSwitch
