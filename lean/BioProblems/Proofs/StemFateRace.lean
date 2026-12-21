import BioProblems.Statements.StemFateRace
open BioProblems.Statements.StemFateRace

namespace BioProblems.Proofs.StemFateRace

/- PMC4154298, Mathematical modelling of cell-fate adoption dynamics and Supplementary Fig. S5A–E · https://doi.org/10.1242/bio.20148409 -/
theorem solution_resonant (p d a t : ℝ) :
    HasDerivAt (equalRate p d a) (a*(p*Real.exp (-a*t))-a*equalRate p d a t) t := by
  have u := (((hasDerivAt_id' t).const_mul (a*p)).const_add d).mul
    (((hasDerivAt_id' t).const_mul (-a)).exp)
  have e : a*(p*Real.exp (-a*t))-a*equalRate p d a t =
      (a*p*1)*Real.exp (-a*t)+(d+a*p*t)*(Real.exp (-a*t)*(-a*1)) := by
    unfold equalRate
    ring
  rw [e]
  exact u

theorem solution_nonresonant (a b p d : ℝ) (h : a ≠ b) :
    -a*(a/(b-a))*p - b*(d-a/(b-a)*p) = a*p-b*d := by
  have hn : b-a ≠ 0 := sub_ne_zero.mpr h.symm
  field_simp
  ring

theorem solution_fate_balance (n m L : ℝ) (h : 0 < n+m) :
    n/(n+m)*L + m/(n+m)*L = L := by
  field_simp

theorem solution_S5B_counterexamples :
    ((1:ℝ)/2 ≠ 1) ∧
    (∀ t : ℝ, 0 < t → 0 < Real.exp (-t)-Real.exp (-2*t)) ∧
    (0:ℝ)-2/(2-1)*(1/4) < 0 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  intro t ht
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

theorem solution_delay_cost (n m d : ℝ) (a : 0 < n) (b : 0 < m) (c : 0 < d) :
    m/(n+m)*(-n*d) < 0 := mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_neg_of_pos (by linarith) c)

end BioProblems.Proofs.StemFateRace
