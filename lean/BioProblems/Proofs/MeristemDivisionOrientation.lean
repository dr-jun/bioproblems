import BioProblems.Statements.MeristemDivisionOrientation
open BioProblems.Statements.MeristemDivisionOrientation

namespace BioProblems.Proofs.MeristemDivisionOrientation

/- PMC9249181, equations (1)–(7), shoot apical meristem · https://pmc.ncbi.nlm.nih.gov/articles/PMC9249181/ -/
theorem solution_midpoint (u : ℝ) (hu : 0 < u) :
    planeProb u = 1/2 ↔ u=1 := by
  unfold planeProb
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  constructor <;> intro he <;> linarith

theorem solution_direction (n a b : ℝ) (hn : 0<n) (h : a<b) :
    planeProb (Real.exp (-n*a)) < planeProb (Real.exp (-n*b)) := by
  unfold planeProb
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : Real.exp (-n*b)<Real.exp (-n*a) := by rw [Real.exp_lt_exp]; nlinarith
  linarith

theorem solution_common_scale (a b k : ℝ) (hk : 0 < k) :
    k*a/(k*b)=a/b := mul_div_mul_left _ _ hk.ne'

theorem solution_sensitivity (n p : ℝ) (hn : 0<n) :
    n*p*(1-p) ≤ n/4 ∧ (n*p*(1-p)=n/4 ↔ p=1/2) := by
  have h : n/4-n*p*(1-p)=n*(p-1/2)^2 := by ring
  refine ⟨by nlinarith [mul_nonneg hn.le (sq_nonneg (p-1/2))],?_⟩
  constructor
  · intro e
    by_contra he
    nlinarith [mul_pos hn (sq_pos_of_ne_zero (sub_ne_zero.mpr he))]
  · intro e; rw [e]; ring

end BioProblems.Proofs.MeristemDivisionOrientation
