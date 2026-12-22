import BioProblems.Statements.MigrationLagStatistic
open BioProblems.Statements.MigrationLagStatistic

namespace BioProblems.Proofs.MigrationLagStatistic

/- PMC12848116 · Equations (1)–(5), model and mean square displacement · https://pmc.ncbi.nlm.nih.gov/articles/PMC12848116/ -/
theorem solution_relax (a b η x F dF : ℝ) (hη : 0 < η) :
    eqn a b η x 0 F dF = 0 ↔ dF = -a/η*(F-b*x) := by
  unfold eqn
  field_simp
  constructor <;> intro h <;> linarith
theorem solution_creep (a b η x dx F : ℝ) (ha : 0 < a) (hb : 0 < b) (hη : 0 < η) :
    eqn a b η x dx F 0 = 0 ↔ dx = a*b/((a+b)*η)*(F/b-x) := by
  unfold eqn
  field_simp
  constructor <;> intro h <;> linarith
theorem solution_binding (p q u : ℝ) (h : p+q ≠ 0) :
    (1-u)*p-u*q=0 ↔ u=p/(p+q) := by
  rw [eq_div_iff h]
  constructor <;> intro hx <;> linarith
theorem solution_two_lag (x y : ℝ) :
    (x+y)^2 - 2*((x^2+y^2)/2) = 2*x*y := by ring
theorem solution_diffusion (v c : ℝ) : 2*(v+c)>2*v ↔ 0<c := by constructor <;> intro h <;> linarith
theorem solution_fixed_origin : ((0:ℝ)-0)^2+((1:ℝ)-0)^2+(2-0)^2 = 5 ∧
    ((1:ℝ)^2+2^2)/2 ≠ ((1:ℝ)^2+1^2)/2 ∧ ((1:ℝ)^2+2^2)/2 ≠ 2^2 := by norm_num
theorem solution_marginals (n : ℕ) (a b : Fin n → ℝ) (h : ∀ i, (a i)^2=(b i)^2) :
    (∑ i, (a i)^2) = ∑ i, (b i)^2 := by simp_rw [h]
theorem solution_anticorrelation (x : ℝ) (hx : x ≠ 0) :
    (x+(-x))^2 < 2*x^2 ∧ 2*x^2 < (x+x)^2 := by
  constructor <;> nlinarith [sq_pos_of_ne_zero hx]

end BioProblems.Proofs.MigrationLagStatistic
