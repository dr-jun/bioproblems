import BioProblems.Statements.MelanomaModuleScale
open BioProblems.Statements.MelanomaModuleScale

namespace BioProblems.Proofs.MelanomaModuleScale

/- PMC7900178 · Methods, MEGENA multiscale clustering, Eq. (1) · https://pmc.ncbi.nlm.nih.gov/articles/PMC7900178/ -/
theorem solution_score (d n α : ℝ) (hd : 0 < d) (hn : 1 < n) :
    Real.log (d / Real.log n ^ α) = logScore d n α := by
  have h := Real.log_pos hn
  rw [Real.log_div hd.ne' (by positivity), Real.log_rpow h]
  rfl

theorem solution_transition (d D n N α : ℝ) (hn : 1 < n) (h : n < N) :
    logScore d n α < logScore D N α ↔
    α < (Real.log D - Real.log d) / (Real.log (Real.log N) - Real.log (Real.log n)) := by
  have hp := Real.log_lt_log (Real.log_pos hn) (Real.log_lt_log (by linarith : 0 < n) h)
  rw [lt_div_iff₀ (sub_pos.mpr hp)]
  unfold logScore
  constructor <;> intro e <;> linarith

theorem solution_tie (d D n N α : ℝ) (hn : 1 < n) (h : n < N) :
    logScore d n α = logScore D N α ↔
    α = (Real.log D - Real.log d) / (Real.log (Real.log N) - Real.log (Real.log n)) := by
  have hp := Real.log_lt_log (Real.log_pos hn) (Real.log_lt_log (by linarith : 0 < n) h)
  rw [eq_div_iff (sub_pos.mpr hp).ne']
  unfold logScore
  constructor <;> intro e <;> linarith

end BioProblems.Proofs.MelanomaModuleScale
