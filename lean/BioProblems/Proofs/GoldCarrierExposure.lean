import BioProblems.Statements.GoldCarrierExposure
open BioProblems.Statements.GoldCarrierExposure

namespace BioProblems.Proofs.GoldCarrierExposure

/- PMC4092331 · Pharmacokinetic analysis, Figs. 2–4 and Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4092331/ -/
theorem solution_terminal (a c l h : ℝ) (hl : 0 < l) (hh : h = 0.693 / l) :
    exposure a c l = a + c*h/0.693 := by
  rw [hh]
  unfold exposure
  field_simp

theorem solution_clearance_order (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    d/a < d/b ↔ b < a := by
  rw [div_lt_div_iff₀ ha hb, mul_lt_mul_iff_right₀ hd]

theorem solution_concentration_free (a c l : ℝ) (ha : 0 ≤ a) (hc : 0 < c) (hl : 0 < l) :
    ∃ b t : ℝ, 0 ≤ b ∧ 0 < t ∧ b ≠ a ∧ exposure b t l = exposure a c l := by
  refine ⟨a+c/(2*l), c/2, by positivity, by positivity, ?_, ?_⟩
  · exact ne_of_gt (lt_add_of_pos_right _ (by positivity))
  · unfold exposure
    field_simp
    ring

theorem solution_rounding_conflict (area cl : ℝ)
    (hl : 243276.575 ≤ area) (hu : area ≤ 243276.585)
    (hp : 0 ≤ cl) (hc : cl ≤ 0.00018495) :
    area*cl < 45 ∧ cl ≠ 450/area := by
  have h : area*cl < 45 := by
    have i := mul_le_mul hu hc hp (by norm_num)
    linarith
  refine ⟨h, fun e => ?_⟩
  have hi := (eq_div_iff (show area ≠ 0 by linarith)).mp e
  nlinarith

theorem solution_conditional_repair :
    (0.0018497:ℝ) < 450/243276.58 ∧ (450:ℝ)/243276.58 < 0.0018498 ∧
    (0.0000018497:ℝ) < 0.45/243276.58 ∧ (0.45:ℝ)/243276.58 < 0.0000018498 := by norm_num

theorem solution_common_dose :
    (448:ℝ) < 107.33*4.19 ∧ (107.33:ℝ)*4.19 < 450 ∧
    (448:ℝ) < 48.123*9.35 ∧ (48.123:ℝ)*9.35 < 450 ∧
    (448:ℝ) < 64560.25*0.00697 ∧ (64560.25:ℝ)*0.00697 < 450 ∧
    (448:ℝ) < 293.04*1.53 ∧ (293.04:ℝ)*1.53 < 450 ∧
    (448:ℝ) < 211.808*2.12 ∧ (211.808:ℝ)*2.12 < 450 ∧
    (243276.58:ℝ)*0.0001849 < 45 := by norm_num

theorem solution_unique_repair (area d cl : ℝ) (ha : 0 < area) :
    area*cl = d ↔ cl = d/area := by rw [eq_div_iff ha.ne',mul_comm area cl]

end BioProblems.Proofs.GoldCarrierExposure
