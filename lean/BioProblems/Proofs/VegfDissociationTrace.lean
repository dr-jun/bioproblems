import BioProblems.Statements.VegfDissociationTrace
open BioProblems.Statements.VegfDissociationTrace

namespace BioProblems.Proofs.VegfDissociationTrace

/- PMC6262836 · Surface plasmon resonance, Eqs. 1–4, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6262836/ -/
theorem solution_sign_error :
    printed 0 1 1 1 > 1 ∧ wash 0 1 1 1 < 1 := by
  simp [printed,wash,Real.one_lt_exp_iff,Real.exp_lt_one_iff]

theorem solution_decay (b r d t : ℝ) (hr : b < r) (hd : 0 < d) (ht : 0 < t) :
    b < wash b r d t ∧ wash b r d t < r := by
  have hz := Real.exp_pos (-(d*t))
  have ho : Real.exp (-(d*t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  unfold wash
  constructor <;> nlinarith [mul_pos (sub_pos.mpr hr) hz,
    mul_pos (sub_pos.mpr hr) (sub_pos.mpr ho)]

theorem solution_wash_equation (b r d t : ℝ) :
    HasDerivAt (wash b r d) (-d*(wash b r d t-b)) t := by
  have he := (((hasDerivAt_id' t).const_mul d).neg.exp).const_mul (r-b)
  convert he.const_add b using 1
  all_goals first | rfl | (simp [wash]; ring)

theorem solution_rates (a d c r : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) :
    (a*c+d-d)/c=a ∧ a*c*r/(a*c+d)=r*c/(c+d/a) := by
  constructor
  · field_simp
    ring
  · field_simp

end BioProblems.Proofs.VegfDissociationTrace
