import BioProblems.Statements.ForegutRatioObservability
open BioProblems.Statements.ForegutRatioObservability

namespace BioProblems.Proofs.ForegutRatioObservability

/- PMC12920931 · Eqs. 1–3, 6–9, 11–16, Model inference · https://pmc.ncbi.nlm.nih.gov/articles/PMC12920931/ -/
theorem solution_inversion (a b g h p : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    rateRatio a b g h p/(1-b/(a+b))-b/(a+b)*(h-g)=p := by
  have hn : 1-b/(a+b)=a/(a+b) := by field_simp; ring
  rw [hn]
  unfold rateRatio
  field_simp
  ring

theorem solution_alias (a b g h p z : ℝ) (hb : 0 < b) :
    (g+z-(p+z))*a=(g-p)*a ∧ (h-z*a/b)*b+(p+z)*a=h*b+p*a := by
  constructor
  · ring
  · field_simp
    ring

theorem solution_pure (b g h p : ℝ) : rateRatio 0 b g h p=0 := by
  unfold rateRatio
  ring

theorem solution_noise (r v : ℝ) (hv : 0 < v) :
    2*v^2*(1+r)/(2*v^2)-1=r := by field_simp; ring

end BioProblems.Proofs.ForegutRatioObservability
