import BioProblems.Statements.TumorHarmonicBranch

open BioProblems.Statements.TumorHarmonicBranch

/- eq:problem, eq:conditions, eq:symbol, uniculu, L:pre, eq:feri and BifTh
   https://arxiv.org/src/1003.1216 -/
namespace BioProblems.Proofs.TumorHarmonicBranch
noncomputable section

theorem solution_symbol (a f q n g : ℝ) :
    -(n^3-n)+g*(f-a-a*q/2)= -amplitude n-g*(a*q/2+a-f) := by
  unfold amplitude;ring
theorem solution_transversal (d n g : ℝ) (h : 1 < n) (he : amplitude n=g*d) : d ≠ 0 := by
  have h1 : 0 < (n-1)*n*(n+1) := by
    have : 0 < n := by linarith
    exact mul_pos (mul_pos (sub_pos.mpr h) this) (by linarith)
  intro hd
  rw [hd,mul_zero] at he
  unfold amplitude at he
  nlinarith
theorem solution_bound_failure (n M : ℝ) (h : 0 ≤ n) (hm : M < n) :
    M/((2*n+1)*(2*n+3)) < 1/(4*(n+1)) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right hm (by linarith : 0 < 4*(n+1))]
theorem solution_spacing (n : ℝ) : amplitude (n+1)-amplitude n=3*n*(n+1) := by
  unfold amplitude;ring

end
end BioProblems.Proofs.TumorHarmonicBranch
