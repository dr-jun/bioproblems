import BioProblems.Statements.CancerProgenitorBalance
open BioProblems.Statements.CancerProgenitorBalance

namespace BioProblems.Proofs.CancerProgenitorBalance

/- PMC3357477 · Eqs. 1–4, stem and early progenitor compartments · https://pmc.ncbi.nlm.nih.gov/articles/PMC3357477/ -/
theorem solution_total (r v x y : ℝ) :
    normal r v x + abnormal r v x y = r*(x+y) := by
  unfold normal abnormal
  ring

theorem solution_fraction (r v x y : ℝ) (h : 0 < x+y) :
    (normal r v x*(x+y)-x*(normal r v x+abnormal r v x y))/(x+y)^2 =
      -v*(x/(x+y)) := by
  rw [solution_total]
  unfold normal
  field_simp
  ring

theorem solution_derivative (S r v t : ℝ) :
    HasDerivAt (fun u => S*Real.exp ((r-v)*u))
      (normal r v (S*Real.exp ((r-v)*t))) t := by
  have h := (((hasDerivAt_id' t).const_mul (r-v)).exp).const_mul S
  rw [show normal r v (S*Real.exp ((r-v)*t)) = S*(Real.exp ((r-v)*t)*((r-v)*1)) by unfold normal; ring]
  exact h

theorem solution_mutation_counter : 2*(2*(1:ℝ)-0)+0+2*(1-1) > 2 := by norm_num

theorem solution_excess (p m : ℝ) :
    2*(2*p-m)+m+2*(1-p)-2 = 2*p-m := by ring

theorem solution_repair (p m n : ℝ) :
    n+m+2*(1-p)=2 ↔ n=2*p-m := by constructor <;> intro h <;> linarith

theorem solution_admissible (p m : ℝ) (hp : p ≤ 1) (h : m ≤ 2*p) :
    0 ≤ 2*p-m ∧ 0 ≤ 2*(1-p) ∧ 2*p-m+m ≤ 2 := by
  exact ⟨by linarith,by linarith,by linarith⟩

theorem solution_alias (x y : ℝ) :
    normal (2*(2*(3/4)-1)) (2*(1/4)) x = normal (4*(2*(5/8)-1)) (4*(1/8)) x ∧
    abnormal (2*(2*(3/4)-1)) (2*(1/4)) x y = abnormal (4*(2*(5/8)-1)) (4*(1/8)) x y := by
  norm_num

end BioProblems.Proofs.CancerProgenitorBalance
