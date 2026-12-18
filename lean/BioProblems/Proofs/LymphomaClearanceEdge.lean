import BioProblems.Statements.LymphomaClearanceEdge

open BioProblems.Statements.LymphomaClearanceEdge

/- Eqs. (1), (7)–(11), Table 1 and Proposition 1
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13838791.1/PMC13838791.1.xml -/
namespace BioProblems.Proofs.LymphomaClearanceEdge
noncomputable section

theorem solution_low (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 340) : 0 < gain x := by
  unfold gain
  apply sub_pos.mpr
  rw [lt_div_iff₀ (by linarith : 0 < x+2019/100)]
  linarith
theorem solution_high (x : ℝ) (h : 340 ≤ x) (b : x ≤ 500) :
    -gain x < delta/500/(1-340/500) := by
  unfold gain delta
  have e : (1131:ℝ)/1000/(500+2019/100) ≤ 1131/1000/(x+2019/100) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  linarith
theorem solution_exclusion (x w g : ℝ)
    (hw : 0 < w) (le : w ≤ x) (hb : -g*(1-x/500) < delta/500) :
    (w*g-delta)*(alpha*(1-x/500))+delta*alpha > 0 := by
  have h1 : 0 < delta := by norm_num [delta]
  have h2 : 0 < alpha := by norm_num [alpha]
  have h3 : 0 < w*(g*(1-x/500)+delta/500) := mul_pos hw (by linarith)
  have h4 : 0 < w*g*(1-x/500)+delta*x/500 := by
    nlinarith [mul_le_mul_of_nonneg_left le h1.le]
  linarith [mul_pos h2 h4]
theorem solution_sign (s a E : ℝ) (ha : a ≠ 0) (h : a*E+s=0) : E= -s/a := by
  rw [eq_div_iff ha];linarith
theorem solution_printed_sign : (1:ℝ)/(-1) ≠ 1 ∧ (-1:ℝ)*1+1=0 := by norm_num

end
end BioProblems.Proofs.LymphomaClearanceEdge
