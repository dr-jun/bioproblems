import BioProblems.Statements.PulseRefugeBarrier

open BioProblems.Statements.PulseRefugeBarrier

/- Model (1), threshold conditions λ₁ and λ₂, stroboscopic map (2), Figs. 2–5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10605942.1/PMC10605942.1.xml -/
namespace BioProblems.Proofs.PulseRefugeBarrier
noncomputable section

theorem solution_barrier (t e : ℝ) (hl : 2 ≤ t) (hr : t ≤ 3) (he : e ≤ 3/10) :
 11/10 ≤ t * perTumour t e := by
 have h : e/(1/100+t) ≤ 3/20 := by
   rw [div_le_iff₀ (by linarith : (0:ℝ)<1/100+t)]
   linarith
 have hq : (11:ℝ)/20 ≤ perTumour t e := by unfold perTumour; linarith
 nlinarith

theorem solution_pulse (t e : ℝ) (ht : 3 ≤ t) (he : e ≤ 3/10/(1+9/10)+1/90) :
 2 ≤ (1-1/10)*t ∧ (1-1/10)*e+1/10 ≤ 3/10 := by
 constructor <;> linarith

theorem solution_multipliers (m h : ℝ) (hm : m ≤ 1/(1+9/10)) (hh : 1/20 ≤ h) :
 (1-1/10)*m < 1 ∧ (1-1/10)*Real.exp (1-h/(1/100)) < 1 := by
 have h0 : Real.exp (1-h/(1/100)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
 constructor <;> linarith

theorem solution_correct_bound (g b t : ℝ) (hb : 0 < b) :
 (g+t)*(1-b*t) ≤ g+(1-b*g)^2/(4*b) := by
 have h : 0 < 4*b := by positivity
 rw [← sub_le_iff_le_add', le_div_iff₀ h]
 nlinarith [sq_nonneg (2*b*t-(1-b*g))]

end
end BioProblems.Proofs.PulseRefugeBarrier
