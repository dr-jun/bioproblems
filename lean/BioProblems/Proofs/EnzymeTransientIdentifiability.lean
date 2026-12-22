import BioProblems.Statements.EnzymeTransientIdentifiability
open BioProblems.Statements.EnzymeTransientIdentifiability

namespace BioProblems.Proofs.EnzymeTransientIdentifiability

/- PMC7948456, Fig. 4, Table 1 footnote, Fig. 10 kinetic model · https://pmc.ncbi.nlm.nih.gov/articles/PMC7948456/ -/
theorem solution_data (A q h v : ℝ) (n : ℕ) :
    (A*(1-q^(n+1))+(n+1 : ℝ)*h*v)-(A*(1-q^n)+n*h*v)=inc A q h v n := by
  rw [pow_succ]
  unfold inc
  ring

theorem solution_difference (A q h v : ℝ) :
    inc A q h v 0-inc A q h v 1=A*(1-q)^2 := by simp [inc]; ring

theorem solution_recovery (A q h v : ℝ) (ha : A≠0) (hq : q≠1) (hh : h≠0) :
    (inc A q h v 1-inc A q h v 2)/(inc A q h v 0-inc A q h v 1)=q ∧
    (inc A q h v 0-inc A q h v 1)/(1-q)^2=A ∧
    (inc A q h v 1-q*inc A q h v 0)/(h*(1-q))=v := by
  have hu : 1-q≠0 := sub_ne_zero.mpr (Ne.symm hq)
  rw [solution_difference]
  unfold inc
  refine ⟨?_,?_,?_⟩
  · rw [div_eq_iff (mul_ne_zero ha (pow_ne_zero 2 hu))]
    ring
  · rw [div_eq_iff (pow_ne_zero 2 hu)]
  · rw [div_eq_iff (mul_ne_zero hh hu)]
    ring

theorem solution_scale_counter : (2:ℝ)*(1-1/2+3*1) ≠ 2*(1-1/2)+3*1 := by norm_num

theorem solution_scale (A v x t : ℝ) (ha : A≠0) :
    A*(1-x+v/A*t)=A*(1-x)+v*t := by field_simp

end BioProblems.Proofs.EnzymeTransientIdentifiability
