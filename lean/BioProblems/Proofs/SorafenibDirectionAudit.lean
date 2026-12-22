import BioProblems.Statements.SorafenibDirectionAudit
open BioProblems.Statements.SorafenibDirectionAudit

namespace BioProblems.Proofs.SorafenibDirectionAudit

/- PMC7011964 · Table 1, Papp, metabolic stability and intrinsic clearance · https://pmc.ncbi.nlm.nih.gov/articles/PMC7011964/ -/
theorem solution_half_to_clearance (v x y : ℝ) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y) :
    elimination v x < elimination v y ↔ y < x := by
  unfold elimination
  rw [div_lt_div_iff₀ hx hy, mul_lt_mul_iff_right₀ (by positivity : 0 < v*0.693)]
theorem solution_metabolic_direction :
    elimination 2000 42.8 < elimination 2000 26.8 ∧
    (32.4:ℝ)-51.7 = -19.3 ∧ ¬ (51.7:ℝ) < 32.4 := by norm_num [elimination]
theorem solution_efflux_discrepancy (b f e : ℝ) (hb : b ≤ 1.715)
    (hf : 7.125 ≤ f) (he : 2.385 ≤ e) : efflux b f < 0.241 ∧ efflux b f ≠ e := by
  have h : efflux b f < 0.241 := by
    unfold efflux
    rw [div_lt_iff₀ (by linarith : 0 < f)]
    linarith
  exact ⟨h,ne_of_lt (by linarith)⟩
theorem solution_required_flux (f e : ℝ) (hf : 0 < f) :
    ∀ b : ℝ, efflux b f = e ↔ b = e*f := by
  intro b
  exact div_eq_iff hf.ne'
theorem solution_rounding_witness :
    2.385 < efflux 17.06 7.13 ∧ efflux 17.06 7.13 < 2.395 ∧
    (1.705:ℝ) < 17.06/10 ∧ (17.06:ℝ)/10 < 1.715 := by norm_num [efflux]
theorem solution_exposure_direction :
    (49.15:ℝ)<72.38 ∧ (109.31:ℝ)<178.65 ∧ (230.86:ℝ)<332.81 ∧
    (768.91:ℝ)<1335.12 ∧ (1689.73:ℝ)<2931.03 ∧ (3361.68:ℝ)<6141.31 ∧
    (14.09:ℝ)<25.87 ∧ (16.22:ℝ)<29.21 ∧ (15.32:ℝ)<29.08 := by norm_num
theorem solution_oral_alias (d f c a : ℝ) (ha : 0 < a) :
    d*(a*f)/(a*c) = d*f/c := by
  rw [← mul_assoc, mul_comm d a, mul_assoc, mul_div_mul_left _ _ ha.ne']

end BioProblems.Proofs.SorafenibDirectionAudit
