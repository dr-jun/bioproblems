import BioProblems.Statements.TalinololOutlet
open BioProblems.Statements.TalinololOutlet

namespace BioProblems.Proofs.TalinololOutlet

/- PMC12932482 · Transport clearance Eqs. 1–4, Figs. 5–6, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC12932482/ -/
theorem solution_cap {v k b c : ℝ} (hv : 0 < v) (hk : 0 < k) (hb : 0 ≤ b) :
    v < flux v k b c ↔ k+b < c := by
  unfold flux
  rw [lt_div_iff₀ (by positivity), mul_lt_mul_iff_right₀ hv]

theorem solution_source {v k c : ℝ} (hv : 0 < v) (hk : 0 < k) (hc : 0 ≤ c) :
    0 ≤ flux v k c c ∧ flux v k c c < v := by
  unfold flux
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [mul_pos hv hk]

theorem solution_correction {v k b c : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    flux v k b c - flux v k c c = v*c*(c-b)/((k+b)*(k+c)) := by
  unfold flux
  field_simp
  ring

theorem solution_mass (ac ca bc cb : ℝ) :
    (-ac+ca)+(-bc+cb)+(ac-ca+bc-cb) = 0 := by ring

theorem solution_counterexample : flux 1 1 0 2 = 2 ∧ flux 1 1 2 2 = 2/3 := by
  norm_num [flux]

end BioProblems.Proofs.TalinololOutlet
