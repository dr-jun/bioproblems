import BioProblems.Statements.NuclearExchangeBalances
open BioProblems.Statements.NuclearExchangeBalances

namespace BioProblems.Proofs.NuclearExchangeBalances

/- PMC9578710 · PDE model equations, alternative model, boundary conditions and Figs. 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9578710/ -/
theorem solution_unmatched : -(5:ℝ)+6+3-1 ≠ 0 := by norm_num
theorem solution_nuclear (f g x y : ℝ) : f-x+y+(x-y-g)=f-g := by ring
theorem solution_mass (s i e d v k h a b : ℝ) :
    (s-i)+(e-d*v)+(i-k*a+h*b)+(k*a-h*b-e)=s-d*v := by ring
theorem solution_characterization (s i e d v k h a b : ℝ) :
    balanced s i e d v k h a b ↔ i=s ∧ e=s ∧ d*v=s ∧ k*a=s+h*b := by
  unfold balanced
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith
theorem solution_family (s i e d v k h a b t : ℝ) :
    balanced s i e d v (k+t*b) (h+t*a) a b ↔ balanced s i e d v k h a b := by
  rw [solution_characterization, solution_characterization]
  have j : (k+t*b)*a=s+(h+t*a)*b ↔ k*a=s+h*b := by constructor <;> intro r <;> nlinarith
  rw [j]
theorem solution_increase (s k h h' a a' b : ℝ) (hk : 0<k) (hb : 0<b)
    (h₁ : k*a=s+h*b) (h₂ : k*a'=s+h'*b) (g : h<h') : a<a' := by
  apply lt_of_mul_lt_mul_left _ hk.le
  linarith [mul_lt_mul_of_pos_right g hb]

end BioProblems.Proofs.NuclearExchangeBalances
