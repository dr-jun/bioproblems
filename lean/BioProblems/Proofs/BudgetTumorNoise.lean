import BioProblems.Statements.BudgetTumorNoise

open BioProblems.Statements.BudgetTumorNoise

/- Boxes 4–6, Eqs. (2.10)–(2.15), (2.19)–(2.20), §3.2
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11210878.1/PMC11210878.1.xml -/
namespace BioProblems.Proofs.BudgetTumorNoise
noncomputable section

theorem solution_corrected (q p a b : ℝ) :
    printed q p a b - corr q p a b = 2*(1-p)^2*q*(1-q)^2*a*b := by
  unfold printed corr
  ring
theorem solution_common (q p a : ℝ) : corr q p a a=0 := by simp [corr]
theorem solution_ratio (d e a b t : ℝ) (ht : 0 < t) (hd : 0 ≤ d) (he : d ≤ e)
    (h : a ≤ t*b) : (a+d*b)/(t+d) ≤ (a+e*b)/(t+e) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h)]
theorem solution_competition (q p c : ℝ) :
    q*(c*p^2*q*(1-q))=p*(c*p*q^2*(1-q)) := by ring
theorem solution_extra_power : (1:ℝ)/2*(1/2)^2*(1-1/2) ≠ (1/2)^2*(1/2)^2*(1-1/2) := by norm_num
theorem solution_noise_sign (x y : ℝ) :
    x/(x+y)^2*y = y/(x+y)^2*x := by ring
theorem solution_fraction (q p a b : ℝ) :
    (1-p)*q*a-q*(1-p)*(q*a+(1-q)*b)=(1-p)*q*(1-q)*(a-b) := by ring

end
end BioProblems.Proofs.BudgetTumorNoise
