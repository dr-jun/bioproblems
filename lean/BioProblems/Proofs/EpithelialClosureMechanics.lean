import BioProblems.Statements.EpithelialClosureMechanics
open BioProblems.Statements.EpithelialClosureMechanics

namespace BioProblems.Proofs.EpithelialClosureMechanics

/- arXiv:1808.01954 · Vertex model Eq. vm, Fig. 1G and Fig. 4, catch bond model and model implementation · https://arxiv.org/abs/1808.01954 -/
theorem solution_energy (p γ Γ : ℝ) (h : 0 < Γ) :
    raw p γ Γ = Γ*(p-(-γ/(2*Γ)))^2-γ^2/(4*Γ) := by
  unfold raw
  field_simp
  ring

theorem solution_counter :
    raw 1 (-2) 1 = -1 ∧ (1:ℝ)*(1-(-(-2)/(2*1)))^2 = 0 := by norm_num [raw]

theorem solution_difference (p q γ Γ : ℝ) (h : 0 < Γ) :
    raw p γ Γ - raw q γ Γ = Γ*((p+γ/(2*Γ))^2-(q+γ/(2*Γ))^2) := by
  unfold raw
  field_simp
  ring

theorem solution_off {a b c d f g : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h : f < g) :
    off a b c d g < off a b c d f := by
  apply add_lt_add
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg h) hc)) ha
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg h) hd)) hb

theorem solution_force (v f μ : ℝ) (h : 0 < μ) :
    -(μ*v-f)*v ≤ f^2/(4*μ) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2*μ*v-f)]

theorem solution_optimal_switch {p k t : ℝ} (hp : p = Real.exp (-k*t)) :
    p*(1-p) ≤ 1/4 ∧ (p*(1-p) = 1/4 ↔ k*t = Real.log 2) := by
  have h : p*(1-p) = 1/4 ↔ p = 1/2 := by
    constructor
    · intro H
      have e : (p-1/2)^2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)
    · intro H; rw [H]; norm_num
  refine ⟨by nlinarith [sq_nonneg (p-1/2)],?_⟩
  rw [h,hp,neg_mul,Real.exp_neg,← one_div,one_div,one_div,inv_inj]
  constructor
  · intro H; rw [← H,Real.log_exp]
  · intro H; rw [H,Real.exp_log (by norm_num : (0:ℝ) < 2)]

end BioProblems.Proofs.EpithelialClosureMechanics
