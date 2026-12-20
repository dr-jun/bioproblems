import BioProblems.Statements.DelayedGrowthOrbits
open BioProblems.Statements.DelayedGrowthOrbits

/- Eqs. (1)–(6), Criteria for model assessment (8)–(15) and discussion.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5339962.1/PMC5339962.1.xml -/
namespace BioProblems.Proofs.DelayedGrowthOrbits
noncomputable section

theorem solution_logistic_orbit {K V r w u : ℝ} (hk : 0 < K)
    (hv : 0 < V) (hl : V < K) (t : ℝ) :
    Logistic K (Logistic K V r u w) r t u = Logistic K V r t w := by
  have hp : 0 < K/V-1 := sub_pos.mpr ((one_lt_div hv).mpr hl)
  have hh : 0 < 1+(K/V-1)*Real.exp (r*(w-u)) := by positivity
  have he : K / Logistic K V r u w = 1+(K/V-1)*Real.exp (r*(w-u)) := by
    unfold Logistic
    field_simp
  unfold Logistic at he ⊢
  rw [he, add_sub_cancel_left, mul_assoc, ← Real.exp_add]
  congr 4
  ring

theorem solution_gompertz_orbit (L a b t w u : ℝ) :
    LogG (LogG L a b u w) (a * Real.exp (b*(w-u))) b t u = LogG L a b t w := by
  unfold LogG
  rw [show b*(w-t) = b*(w-u)+b*(u-t) by ring, Real.exp_add]
  ring

theorem solution_stationary_growth (K r t w : ℝ) (h : K ≠ 0) :
    Logistic K K r t w = K := by simp [Logistic, h]

end
end BioProblems.Proofs.DelayedGrowthOrbits
