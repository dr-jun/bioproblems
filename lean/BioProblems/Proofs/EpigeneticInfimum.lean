import BioProblems.Statements.EpigeneticInfimum
open BioProblems.Statements.EpigeneticInfimum

namespace BioProblems.Proofs.EpigeneticInfimum

/- arXiv:2401.03596 · Control system, cost, op_cont_prob, Thm_control1 and Thm_control2 · https://arxiv.org/src/2401.03596 -/
theorem solution_strict (a : ℝ) : 0 < deficit a ∧ deficit a ≤ 1 := by
  unfold deficit
  have h : 0 < 1 + a^2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg a]

theorem solution_terminal_gap (d e t : ℝ) (hd : 0 < d) (he : e ≤ d/2)
    (ht : d ≤ t+e) : 0 < t := by linarith

theorem solution_tracking (D m k : ℝ) (hm : 0 ≤ m) (hk : k ≤ 1/3)
    (h : m ≤ D+k*m) : m ≤ 3*D/2 ∧ k*m ≤ D/2 := by
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hk hm]

theorem solution_no_minimum {α : Type*} (J : α → ℝ) (C : ℝ)
    (hc : 0 < C) (hp : ∀ a, 0 < J a)
    (hs : ∀ t : ℝ, ∃ a, J a ≤ C*deficit t) :
    ¬ ∃ a, ∀ b, J a ≤ J b := by
  rintro ⟨a,ha⟩
  have h := hp a
  let t := C/J a+1
  have ht : 1 < t := by exact lt_add_of_pos_left 1 (div_pos hc h)
  have hq : C/J a < 1+t^2 := by
    have eq : C/J a = t-1 := by unfold t; ring
    nlinarith [sq_nonneg (t-1)]
  obtain ⟨b,hb⟩ := hs t
  have hx := (div_lt_iff₀ h).mp hq
  have hlt : C*deficit t < J a := by
    unfold deficit
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  exact (not_lt.mpr (ha b)) (hb.trans_lt hlt)

theorem solution_box (a B : ℝ) (h : a^2 ≤ B^2) : deficit B ≤ deficit a := by
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

end BioProblems.Proofs.EpigeneticInfimum
