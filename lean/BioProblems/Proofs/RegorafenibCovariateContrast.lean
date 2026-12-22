import BioProblems.Statements.RegorafenibCovariateContrast
open BioProblems.Statements.RegorafenibCovariateContrast

namespace BioProblems.Proofs.RegorafenibCovariateContrast

/- PMC6662550, Eqs. (1)–(4), Table 3, Fig. 3 and covariate analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC6662550/ -/
theorem solution_cross (p a b : ℝ) :
    covariate p a b 1 1 * covariate p a b 0 0 =
    covariate p a b 0 1 * covariate p a b 1 0 := by unfold covariate;ring

theorem solution_converse (p x y z : ℝ) (h : 0<p) (he : p*z=x*y) :
    covariate p (x/p-1) (y/p-1) 1 1=z := by
  unfold covariate
  simp only [mul_one,add_sub_cancel]
  field_simp
  linarith

theorem solution_ambiguity :
    covariate 1 (234/100) (569/100) 1 1 ≠ 1+234/100+569/100 ∧
    covariate 1 (234/100) (569/100) 1 0=1+234/100 ∧
    covariate 1 (234/100) (569/100) 0 1=1+569/100 := by norm_num [covariate]

theorem solution_relative (p a : ℝ) (hp : 0<p) :
    covariate p a 0 1 0/p=1+a := by
  unfold covariate
  field_simp
  ring

theorem solution_significance (q5 q005 q001 : ℝ) (h : 3.84<q5 ∧ q5<3.85)
    (j : 7.87<q005 ∧ q005<7.88) (k : 10.82<q001 ∧ q001<10.83) :
    q5<4 ∧ 4<q005 ∧ q005<q001 ∧ q001<32.69 ∧ q001<64.15 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem solution_counter (q005 : ℝ) (h : 7.87<q005) :
    (3.84:ℝ)<4 ∧ ¬q005<4 := by constructor <;> linarith

end BioProblems.Proofs.RegorafenibCovariateContrast
