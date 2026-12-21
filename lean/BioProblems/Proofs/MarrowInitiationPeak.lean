import BioProblems.Statements.MarrowInitiationPeak
open BioProblems.Statements.MarrowInitiationPeak

namespace BioProblems.Proofs.MarrowInitiationPeak

/- PMC7902600 · Eqs. 1–12, healthy and initiated stem cell compartments · https://pmc.ncbi.nlm.nih.gov/articles/PMC7902600/ -/
theorem solution_share (s u : ℝ) (hs : 0 < s) :
    initiated s u/s=1-u := by unfold initiated; field_simp

theorem solution_peak (m x : ℝ) (hm : 0 < m) :
    0 < 1+m-Real.exp (m*x) ↔ x < Real.log (1+m)/m := by
  rw [sub_pos,lt_div_iff₀ hm,mul_comm x,Real.lt_log_iff_exp_lt (by positivity)]

theorem solution_order (a b d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < a+b) (hd : 0 ≤ d) (he : d < e) :
    a*d+b*d^2 < a*e+b*e^2 := by
  have h : 0 < a+b*(e+d) := by
    rcases ha.eq_or_lt with h|h
    · have : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos ha (mul_pos this (by linarith))
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg hb (by linarith))
  nlinarith [mul_pos (sub_pos.mpr he) h]

end BioProblems.Proofs.MarrowInitiationPeak
