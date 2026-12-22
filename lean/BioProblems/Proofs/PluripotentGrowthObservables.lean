import BioProblems.Statements.PluripotentGrowthObservables
open BioProblems.Statements.PluripotentGrowthObservables

namespace BioProblems.Proofs.PluripotentGrowthObservables

/- PMC13792786 · Eqs. 1–20, model discrimination and parameter identifiability · https://pmc.ncbi.nlm.nih.gov/articles/PMC13792786/ -/
theorem solution_eliminate (Y Z r G m X k : ℝ) :
    nutrient Y Z r G m X + Z*(r*m*G*X)+Y*((m-k)*X) = -Y*k*X := by
  unfold nutrient
  ring

theorem solution_observe (m X k a e : ℝ) (hx : 0 < X) :
    let rate := (m-k)*X
    let agg := a*m-e
    rate/X+k=m ∧ a*(rate/X+k)-agg=e := by
  dsimp only
  rw [mul_div_cancel_right₀ _ hx.ne']
  constructor <;> ring

theorem solution_single (Y Z r G m X z : ℝ) :
    nutrient (Y+z*r*G) (Z-z) r G m X = nutrient Y Z r G m X := by
  unfold nutrient
  ring

theorem solution_two (Y Z A B r G H : ℝ) (hr : r ≠ 0) (h : H ≠ G)
    (a : Y+Z*r*G=A+B*r*G) (b : Y+Z*r*H=A+B*r*H) :
    Y=A ∧ Z=B := by
  have ht : (Z-B)*(r*(H-G)) = 0 := by nlinarith
  have hz := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (mul_ne_zero hr (sub_ne_zero.mpr h)))
  rw [hz] at a
  exact ⟨by linarith,hz⟩

theorem solution_factor (m a c : ℝ) (hc : 0 < c) :
    (m/c)*(c*a)=m*a := by field_simp

theorem solution_bic (L M k j n : ℝ) :
    2*L+k*Real.log n < 2*M+j*Real.log n ↔
    (k-j)*Real.log n < 2*(M-L) := by constructor <;> intro h <;> linarith

end BioProblems.Proofs.PluripotentGrowthObservables
