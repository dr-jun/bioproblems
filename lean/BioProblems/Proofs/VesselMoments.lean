import BioProblems.Statements.VesselMoments
open BioProblems.Statements.VesselMoments

namespace BioProblems.Proofs.VesselMoments

/- 2108.11640 · Anderson–Chaplain model, Eq e:persist, TABC · https://arxiv.org/src/2108.11640 -/
theorem solution_separate (x y u v : ℝ) :
    gaussianValue x y u v = Real.exp (-(x^2+y^2)/2) *
      (Real.exp (-(u^2+v^2)/2)*Real.exp (x*u)*Real.exp (y*v)) := by
  unfold gaussianValue
  simp only [← Real.exp_add]
  congr 1
  ring
theorem solution_axis (h : ℝ) (hh : 0 < h) (n : ℕ) (u : Fin n → ℝ)
    (hu : Function.Injective u) : Function.Injective (fun i => Real.exp (h*u i)) := by
  intro i j e
  exact hu (mul_left_cancel₀ hh.ne' (Real.exp_injective e))
theorem solution_image (n m : ℕ) (x : Fin n → ℝ) (y : Fin m → ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y) (w : Fin n → Fin m → ℝ)
    (h : ∀ i : Fin n, ∀ j : Fin m,
      (∑ a, ∑ b, w a b * x a ^ (i:ℕ) * y b ^ (j:ℕ)) = 0) :
    ∀ a b, w a b=0 := by
  have step (j : Fin m) : (fun a => ∑ b, w a b * y b ^ (j:ℕ)) = (0 : Fin n → ℝ) := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx
    intro i
    simp only [Finset.sum_mul]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using h i j
  intro a b
  have z : w a=0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hy
    intro j
    exact congrFun (step j) a
  exact congrFun z b
theorem solution_normalized_grid (a b u v : ℝ) (i j : ℕ) :
    gaussianValue (a*i) (b*j) u v =
    Real.exp (-((a*i)^2+(b*j)^2)/2) *
      (Real.exp (-(u^2+v^2)/2)*Real.exp (a*u)^i*Real.exp (b*v)^j) := by
  rw [solution_separate,← Real.exp_nat_mul,← Real.exp_nat_mul]
  ring_nf

end BioProblems.Proofs.VesselMoments
