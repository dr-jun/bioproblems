import BioProblems.Statements.MeclofenamateShares
open BioProblems.Statements.MeclofenamateShares

namespace BioProblems.Proofs.MeclofenamateShares

/- PMC7841419 · Results fractional bioactivation, Tables 1 and 2, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC7841419/ -/
theorem solution_add (a b c e d : ℝ) :
    share (a+b+c+e) d = share a d + share b d + share c d + share e d := by
  simp only [share,add_div]

theorem solution_upper (x : ℝ) (h : 0 ≤ x) : x/(1+x^6) < 1 := by
  rw [div_lt_iff₀ (by positivity : 0 < 1+x^6)]
  rcases le_total x 1 with he|he
  · rcases lt_or_eq_of_le he with hlt|rfl
    · nlinarith [show 0 ≤ x^6 by positivity]
    · norm_num
  · have hh := pow_le_pow_right₀ he (show 1 ≤ 6 by decide)
    nlinarith

theorem solution_hill_limit : Filter.Tendsto (fun x : ℝ => x/(1+x^6))
    (nhds 0) (nhds 0) := by
  have h : ContinuousAt (fun x : ℝ => x/(1+x^6)) 0 := by fun_prop (disch := norm_num)
  simpa using h.tendsto

theorem solution_defect :
    (3.8:ℝ)+5+0.2+0.3 ≠ 12.8 ∧
    (5.3:ℝ)+7.0+0.2+0.3=12.8 ∧
    (12.75:ℝ) < 100*share (3.8+5+0.12+0.18) 71.1 ∧
    100*share (3.8+5+0.12+0.18) 71.1 < 12.85 := by norm_num [share]

theorem solution_parts :
    5.25 < 100*share 3.8 71.1 ∧ 100*share 3.8 71.1 < 5.35 ∧
    6.95 < 100*share 5 71.1 ∧ 100*share 5 71.1 < 7.05 := by norm_num [share]

end BioProblems.Proofs.MeclofenamateShares
