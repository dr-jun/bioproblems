import BioProblems.Statements.LaguerreClosureGap
open BioProblems.Statements.LaguerreClosureGap

namespace BioProblems.Proofs.LaguerreClosureGap

/- PMC10440950 · Eqs. 2.1–3.5, 3.15–3.21, Theorems 3.5–3.9, Corollary 3.10, Eq. 4.4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10440950/ -/
theorem solution_best (a b : ℝ) : 1/180 ≤ err a b := by
  unfold err
  nlinarith [sq_nonneg (b+1/6+(a-1)/2),sq_nonneg (a-1)]
theorem solution_affine (a b : ℝ) : err a b≤0 → False := by
  intro h
  linarith [solution_best a b]
theorem solution_collapse (i : ℝ) : i+(1-i)=1 ∧ 0 < i+(1-i) := by
  constructor <;> linarith
theorem solution_finite (n : ℕ) (c d : Fin n→ℝ) (x : ℝ) :
    (∑ i,c i*(1+d i*x)) = (∑ i,c i)+(∑ i,c i*d i)*x := by
  simp only [mul_add,mul_one,← mul_assoc,Finset.sum_add_distrib,Finset.sum_mul]
theorem solution_kernel : 1/(1-(1/2:ℝ))=2 ∧ (1:ℝ)<2 := by norm_num
theorem solution_square_correction (M B E : ℝ) (he : 0≤E) (h : E≤M*B) :
    E^2≤M^2*B^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ he h 2
theorem solution_taylor_counter : (2*180:ℝ)*1*(1/2)^2/2 < 180^2*err 1 (-1/6) := by
  norm_num [err]
theorem solution_uniform_obstruction (a b : ℝ) :
    ¬ (|b|<1/8 ∧ |1/4-(a/2+b)|<1/8 ∧ |1-(a+b)|<1/8) := by
  simp only [abs_lt]
  rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩
  linarith

end BioProblems.Proofs.LaguerreClosureGap
