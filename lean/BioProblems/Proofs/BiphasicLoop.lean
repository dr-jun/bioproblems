import BioProblems.Statements.BiphasicLoop
open BioProblems.Statements.BiphasicLoop

/- J-graph definitions, syst_main, (A0), (A1), biphasic-stable, cor:summary, ex:biorxiv2.
   https://arxiv.org/src/2403.13862 -/
namespace BioProblems.Proofs.BiphasicLoop
noncomputable section

theorem solution_bend (y : ℝ) : HasDerivAt bend (bendSlope y) y := by
  unfold bend bendSlope
  convert (((hasDerivAt_id' y).pow 2).div
    ((((hasDerivAt_id' y).pow 2).const_add 1).const_mul 40) (by simp only [Pi.pow_apply]; positivity)) using 1 <;> first | rfl | (simp only [Pi.pow_apply]; field_simp; ring)

theorem solution_bound (y : ℝ) : |bendSlope y| ≤ 1/40 := by
  rw [bendSlope,abs_div,abs_of_pos (by positivity : 0 < 20*(1+y^2)^2),
    div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|y|-1),sq_abs y,sq_nonneg (y^2)]

theorem solution_branch (y : ℝ) :
    let x := -bend y
    let z := y + bend y
    let u := y - bend y
    (-x-y+u=0 ∧ x-y+z=0 ∧ (-z+y+bend y=0)) := by
  change -(-bend y)-y+(y-bend y)=0 ∧ -bend y-y+(y+bend y)=0 ∧ -(y+bend y)+y+bend y=0
  constructor
  · ring
  constructor <;> ring

theorem solution_linearization (dx dy dz q : ℝ) (h : q < 1)
    (e₁ : -dx-dy+1=0) (e₂ : dx-dy+dz=0) (e₃ : -dz+(1+q)*dy=0) :
    dx = gain q := by
  rw [gain, eq_div_iff (by linarith)]
  linear_combination q * e₁ + e₂ + e₃

theorem solution_positive (x y z : ℝ) :
    x^2+y^2+z^2 ≤ V x y z := by
  unfold V
  nlinarith [sq_nonneg (6*x+3*y+5*z),sq_nonneg (11*y+9*z),sq_nonneg z]

theorem solution_decay (x y z e : ℝ) (he : 1600*e^2 ≤ y^2) :
    (14*x+6*y+10*z)*(-x-y)+(16*y+6*x+14*z)*(x-y+z)+
    (22*z+10*x+14*y)*(-z+y+e) ≤ -7*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-10*e),sq_nonneg (y-14*e),sq_nonneg (z-22*e),sq_nonneg e]

theorem solution_walk_end (p q : ℝ) (h : p*q ≠ 0) :
    ((p*q)*(p*(-1)*q) < 0) ∧ (1:ℕ) ≠ 2 := by
  constructor
  · nlinarith [sq_pos_of_ne_zero h]
  · decide

theorem solution_cofactor {ι : Type} (terms : Finset ι) (a b : ι → ℝ)
    (h : (∑ i ∈ terms, a i)*(∑ j ∈ terms, b j) < 0) :
    ∃ i ∈ terms, ∃ j ∈ terms, a i * b j < 0 := by
  by_contra! hn
  apply (not_le_of_gt h)
  rw [Finset.sum_mul]
  apply Finset.sum_nonneg
  intro i hi
  rw [Finset.mul_sum]
  exact Finset.sum_nonneg (hn i hi)

end
end BioProblems.Proofs.BiphasicLoop
