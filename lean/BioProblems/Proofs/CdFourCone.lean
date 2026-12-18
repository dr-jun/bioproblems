import BioProblems.Statements.CdFourCone

open BioProblems.Statements.CdFourCone

/- Eqs. (1)–(7), (20)–(30), Tables 1–2, §3.4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7049850.1/PMC7049850.1.xml -/
namespace BioProblems.Proofs.CdFourCone
noncomputable section

theorem solution_entry {s l r : ℝ} (hs : 4 ≤ s) (hl : l ≤ 48/5)
    (hr : 0 ≤ r) (hu : r ≤ 2/5) : 4/25 ≤ margin s l r := by
  unfold margin
  nlinarith [mul_le_mul_of_nonneg_right hl hr]

theorem solution_lysis_bound {z d s p : ℝ} (hp : 0 < p) (hs : 0 < s) (hz : p ≤ z)
    (hd : 0 < d) : lysis d s p ≤ lysis d s z := by
  unfold lysis
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hz (mul_pos hd hs).le]

theorem solution_patients {z w : ℝ} (hz : (2/5:ℝ)^3 ≤ z) (hw : (2/5:ℝ)^2 ≤ w) :
    11/25 < lysis (234/100) (839/10000) z ∧ 11/25 < lysis (188/100) (512/1000) w := by
  constructor
  · exact lt_of_lt_of_le (by norm_num [lysis]) (solution_lysis_bound (by norm_num) (by norm_num) hz (by norm_num))
  · exact lt_of_lt_of_le (by norm_num [lysis]) (solution_lysis_bound (by norm_num) (by norm_num) hw (by norm_num))

theorem solution_contraction {t d f : ℝ} (ht : 0 < t) (hd : 11/25 < d) (hf : f ≤ 431/1000) :
    t*(f-d) < -(9/1000)*t := by nlinarith

theorem solution_no_linear_jet {d s a : ℝ} (hd : 0 < d) (hs : 0 < s) :
    ¬ ∃ p q : ℝ, p = a ∧ q = 0 ∧ p+q = a-lysis d s 1 := by
  rintro ⟨_,_,rfl,rfl,h⟩
  have hl : 0 < lysis d s 1 := by unfold lysis; positivity
  linarith

end
end BioProblems.Proofs.CdFourCone
