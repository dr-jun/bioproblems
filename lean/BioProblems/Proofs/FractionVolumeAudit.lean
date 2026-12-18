import BioProblems.Statements.FractionVolumeAudit

open BioProblems.Statements.FractionVolumeAudit

/- Methods and Models, MRV definition, Table 1, Figs. 2–5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13632037.1/PMC13632037.1.xml -/
namespace BioProblems.Proofs.FractionVolumeAudit
noncomputable section

theorem solution_peak (v k g : ℝ) (hk : 0 < k) (hg : 0 ≤ g) :
 drop v k g ≤ g*k/4 := by
 unfold drop
 have h : 0 ≤ g*(k-2*v)^2 := by positivity
 field_simp
 nlinarith

theorem solution_observation (s a b : ℝ) (h : s ≠ 0)
 (h1 : 14*a = 0) (h2 : 14*a-s*b = 0) : a = 0 ∧ b = 0 := by
 have hz : s*b = 0 := by linarith
 exact ⟨by linarith,(mul_eq_zero.mp hz).resolve_left h⟩

theorem solution_week (r q : ℝ) (i j : ℕ) :
 (7*i+j:ℝ)*r - (5*i+j:ℝ)*q = i*(7*r-5*q)+j*(r-q) := by ring

theorem solution_logistic (z k a b : ℝ) :
 (z*a+(1-z)*k)*b+(1-b)*k = z*(a*b)+(1-z)*(k*b)+k-b*k := by ring

theorem solution_recover_decay (u v w z y : ℝ) (h : v ≠ u)
 (hu : v=z*u+(1-z)*y) (hv : w=z*v+(1-z)*y) : (w-v)/(v-u) = z := by
 rw [div_eq_iff (sub_ne_zero.mpr h)]
 linarith

theorem solution_gram_error : (1:ℝ)*2+0*1>1 ∧ (1:ℝ)*1-2*0 ≠ 0 := by norm_num

theorem solution_endpoints :
 (7:ℝ)*11/100-5*(24/100)<0 ∧ (11:ℝ)/100-24/100<0 ∧
 (7:ℝ)*3/10-5*(18/100)>0 ∧ (3:ℝ)/10-18/100>0 := by norm_num

end
end BioProblems.Proofs.FractionVolumeAudit
