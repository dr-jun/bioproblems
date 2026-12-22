import BioProblems.Statements.DoxResponseKernel
open BioProblems.Statements.DoxResponseKernel

namespace BioProblems.Proofs.DoxResponseKernel

/- PMC9004764 · Eqs. (1)–(9), Model identifiability, Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9004764/ -/
theorem solution_join (g k d : ℝ) (hd : 0<d) :
    early g k d d = late g k d d := by
  unfold early late
  field_simp
  ring

theorem solution_peak (g k d t : ℝ) (hd : 0<d) (hg : 0<g) (hk : 0<k) :
    early g k d t - early g k d (g*d/(k+g)) =
        (k+g)*(t-g*d/(k+g))^2/(2*d) := by
  unfold early
  field_simp
  ring

theorem solution_peak_inside (g k d : ℝ) (hd : 0<d) (hg : 0<g) (hk : 0<k) :
    0 < g*d/(k+g) ∧ g*d/(k+g)<d := by
  refine ⟨by positivity, (div_lt_iff₀ (by positivity : 0<k+g)).2 ?_⟩
  nlinarith [mul_pos hd hk]

theorem solution_linearization (r S K R : ℝ) (hK : 0<K) (hR : 0<R) :
    -(r*R*(1-(R+S)/K))/R^2 + r*(1-S/K)*(1/R) = r/K := by
  field_simp
  ring

theorem solution_exponential_transition (k g d : ℝ) (hk : 0<k) (hg : 0<g) (hd : 0<d) :
    k-(k+g)*Real.exp (-(d*Real.log ((k+g)/k))/d) = 0 := by
  rw [neg_div, mul_div_cancel_left₀ _ hd.ne',Real.exp_neg,
    Real.exp_log (by positivity : 0<(k+g)/k)]
  field_simp
  ring

end BioProblems.Proofs.DoxResponseKernel
