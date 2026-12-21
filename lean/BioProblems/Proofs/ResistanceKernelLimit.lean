import BioProblems.Statements.ResistanceKernelLimit
open BioProblems.Statements.ResistanceKernelLimit

namespace BioProblems.Proofs.ResistanceKernelLimit

/- C_dea_targeted, Targeted_beta, eqB, treatment strengths and Figs. 11–13
   https://arxiv.org/src/2508.12297 -/

open Filter Topology
theorem solution_domain (e x : ℝ) (he : 0 < e) :
    shapes e x ↔ x ∈ Set.Ioo (0:ℝ) 1 := by
  simp [shapes, mul_pos_iff_of_pos_left he, sub_pos]

theorem solution_endpoint (x : ℝ) (h : diversity x = 0) : x=0 ∨ x=1 := by
  rcases mul_eq_zero.mp h with ha|ha
  · exact Or.inl ha
  · exact Or.inr (by linarith)

theorem solution_decay (D : ℕ → ℝ) (e : ℝ) (h : 0 < e)
    (step : ∀ n, D (n+1) = D n - D n/(1+e)) :
    Tendsto D atTop (𝓝 0) := by
  have rule : ∀ n, D n = (e/(1+e))^n * D 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [step,ih,pow_succ]
      field_simp
      ring
  have hr : e/(1+e)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).mul_const (D 0)
  rw [zero_mul] at hh
  exact hh.congr' (Eventually.of_forall fun n => (rule n).symm)

theorem solution_unseen_threshold (x : ℝ) (j : ℕ) (hj : j ≤ 4) (h : x=j) :
    x + (x*(x-1)*(x-2)*(x-3)*(x-4))^2 = x := by
  rw [h]
  interval_cases j <;> norm_num

theorem solution_interior_peak :
    (4:ℝ) < 1/2 + ((1/2)*(1/2-1)*(1/2-2)*(1/2-3)*(1/2-4))^2 := by
  norm_num

end BioProblems.Proofs.ResistanceKernelLimit
