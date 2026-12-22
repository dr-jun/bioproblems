import BioProblems.Statements.ThermalInterfaceGap
open BioProblems.Statements.ThermalInterfaceGap

namespace BioProblems.Proofs.ThermalInterfaceGap

/- PMC2871336 · §2 equations (1)–(4), Fig. 1, calibration and (9)–(11) · https://pmc.ncbi.nlm.nih.gov/articles/PMC2871336/ -/
theorem solution_same_field (k w g r c u dk dg : ℝ) (hn : c*u ≠ 0) :
    balance (k+dk) (w+(dk*r+dg)/(c*u)) (g+dg) r c u = balance k w g r c u := by
  have m := div_mul_cancel₀ (dk*r+dg) hn
  unfold balance
  linear_combination m
theorem solution_optical (a b p q : ℝ) (h : a*p = b*q) :
    3*a*p=3*b*q ∧ Real.sqrt (3*a*p)=Real.sqrt (3*b*q) := by
  have he : 3*a*p=3*b*q := by linarith
  exact ⟨he,congrArg Real.sqrt he⟩
theorem solution_interface (D : ℝ → ℝ) (C H : Set ℝ) (x dc dh : ℝ)
    (hc : Continuous D) (ht : ∀ z ∈ C, dc ≤ D z) (hh : ∀ z ∈ H, D z ≤ dh)
    (hx : x ∈ closure C) (hy : x ∈ closure H) : dc ≤ dh := by
  have a : closure C ⊆ D ⁻¹' Set.Ici dc := closure_minimal ht (isClosed_Ici.preimage hc)
  have b : closure H ⊆ D ⁻¹' Set.Iic dh := closure_minimal hh (isClosed_Iic.preimage hc)
  exact le_trans (show dc ≤ D x from a hx) (show D x ≤ dh from b hy)
theorem solution_cost (a g : ℝ) (hg : 0 ≤ g) :
    g^3/4 ≤ a^3+(g-a)^3 := by
  nlinarith [mul_nonneg hg (sq_nonneg (a-g/2))]
theorem solution_distinct_sources :
    (1:ℝ)*(1+(1-1/2)*6)=(1/2)*(1/2+(1-1/2)*15) ∧ (1:ℝ) ≠ 1/2 := by norm_num
theorem solution_radial_family (t r : ℝ) :
    -(6*(1+t*(1-r)^2)-8*t*r*(1-r)) + (6+t*(1-r)*(6-14*r))=0 := by ring

end BioProblems.Proofs.ThermalInterfaceGap
