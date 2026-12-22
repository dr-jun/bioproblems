import BioProblems.Statements.SurvivorMultiarmContrast
open BioProblems.Statements.SurvivorMultiarmContrast

namespace BioProblems.Proofs.SurvivorMultiarmContrast

/- PMC13010473 · Assumptions 1–2, equations (1)–(5), Theorems 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13010473/ -/
theorem solution_nested (p : ℕ → ℝ) (z : ℕ) (h : p 0=0) :
    (∑ j ∈ Finset.range z, (p (j+1)-p j))=p z := by
  induction z with
  | zero => simp [h]
  | succ z ih => rw [Finset.sum_range_succ,ih]; ring
theorem solution_remainder (e h p q m r : ℝ) (hq : 0<q) :
    score e h p q m r-e*m = (h*p-e*q)*(m-r)/q := by
  unfold score
  field_simp
  ring
theorem solution_robust (e h p q m r : ℝ) (hq : 0<q) :
    score e h p q m r=e*m ↔ h*p=e*q ∨ m=r := by
  rw [← sub_eq_zero,solution_remainder e h p q m r hq,div_eq_zero_iff]
  simp [hq.ne',sub_eq_zero]
theorem solution_augmented (e q π : ℝ) (hp : 0<π) :
    q+π*(e-q)/π=e := by
  field_simp
  ring
theorem solution_empty : ¬(0:ℝ)>0 := by norm_num
theorem solution_contrast (a b c d : ℝ) : (a-b)-(c-d)=(a-c)-(b-d) := by ring
theorem solution_counter_target :
    score (1/5) (2/5) (3/4) (3/4) 1 0 - (1/5)*1=1/5 ∧
    score (1/5) (1/5) (3/4) (3/4) 1 0 = 1/5 := by norm_num [score]
theorem solution_zero_mass (a b : ℝ) : (0:ℝ)*a=0*b := by ring

end BioProblems.Proofs.SurvivorMultiarmContrast
