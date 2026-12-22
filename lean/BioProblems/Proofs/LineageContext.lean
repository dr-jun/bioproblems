import BioProblems.Statements.LineageContext

namespace BioProblems.Proofs.LineageContext
open BioProblems.Statements.LineageContext

theorem solution_marginal (a y z : ℝ) : mass a 1 y z + mass a (-1) y z = 1/4 := by
  unfold mass
  ring

theorem solution_optimal_parent (a y z c : ℝ) (hy : y^2=1) (hz : z^2=1) :
    4*(mass a 1 y z*(1-c)^2 + mass a (-1) y z*(-1-c)^2) =
    1-a^2+(c-a*y*z)^2 := by
  unfold mass
  linear_combination -a^2*z^2*hy - a^2*hz

theorem solution_cost_bound {ι : Type} [Fintype ι] (w cost : ι → ℝ) (d : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hl : ∀ i, d ≤ cost i) :
    d ≤ ∑ i, w i*cost i := by
  calc
    d = ∑ i, w i*d := by rw [← Finset.sum_mul,hs,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (hw i)

theorem solution_orbit {ι : Type} [Fintype ι] (e : Equiv.Perm ι) (f : ι → ℝ) :
    ∑ i, f (e i) = ∑ i, f i := Equiv.sum_comp e f

theorem solution_bias (p q n : ℝ) (hn : 1 < n) :
    (n*((p-q)^2+(2-p^2-q^2)/n)-2+2*p*q)/(n-1) = (p-q)^2 := by
  have := sub_pos.mpr hn
  have h : 0 < n := by linarith
  field_simp
  ring

end BioProblems.Proofs.LineageContext
