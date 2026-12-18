import BioProblems.Statements.SuppressedImmuneTiming

open BioProblems.Statements.SuppressedImmuneTiming

/- Eqs. (1), (3)–(5), (8)–(16), Theorems 1–2, Figures 3–4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4129922.1/PMC4129922.1.xml -/
namespace BioProblems.Proofs.SuppressedImmuneTiming
noncomputable section

theorem solution_min (w p x y : ℝ) (h : 0 < w) (e : 0 ≤ (2*w*x+p)*(y-x))
    (k : x ≠ y) : immuneCost w p x < immuneCost w p y := by
  have s := mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr k.symm))
  unfold immuneCost
  linarith only [e,s,show w*y^2+p*y-(w*x^2+p*x)=(2*w*x+p)*(y-x)+w*(y-x)^2 by ring]
theorem solution_duration (B w p : ℝ) (h : 0 < B) (a : 0 < w) (b : p < 0) :
    0 < min 1 (max 0 (-(p*w)/(2*B))) := by
  exact lt_min one_pos (lt_max_of_lt_right (div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos b a)) (by positivity)))
theorem solution_tradeoff (b c x y r s : ℝ) (h : b < c)
    (u : r+b*x ≤ s+b*y) (v : s+c*y ≤ r+c*x) : y ≤ x := by
  by_contra! z
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr z)]
theorem solution_adjoint_error : (1:ℝ)/(1+1/2)^2 ≠ 1/(1+1/1)^2 := by norm_num

end
end BioProblems.Proofs.SuppressedImmuneTiming
