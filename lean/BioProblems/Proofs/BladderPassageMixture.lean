import BioProblems.Statements.BladderPassageMixture
open BioProblems.Statements.BladderPassageMixture

namespace BioProblems.Proofs.BladderPassageMixture

/- PMC4108884 · Eqs. 1–7 and first passage from state 0 to state 2, Figs. 5–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4108884/ -/
theorem solution_probability (a b c : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hc : 0≤c) (hb1 : b≤1) (hs : a+c≤1) :
    0 ≤ mass a b c ∧ mass a b c ≤ 1 := by
  unfold mass
  exact ⟨by positivity, by nlinarith⟩
theorem solution_tail (a b c x y : ℝ) (hm : 0 < mass a b c) :
    1-(a*b*x+c*y)=1-mass a b c+mass a b c*((a*b*(1-x)+c*(1-y))/mass a b c) := by
  rw [mul_div_cancel₀ _ hm.ne']
  unfold mass
  ring
theorem solution_ambiguity (a b c r : ℝ) (hr : 0<r) :
    mass (a*r) (b/r) c=mass a b c := by
  unfold mass
  field_simp
theorem solution_erlang_typo : (1:ℕ)+1+1≠9 ∧ (1:ℕ)+3+5=9 := by norm_num
theorem solution_erlang_transform (a b c x y z : ℝ) (h : a+b+c=1) :
    a*x+b*y^3+c*z^5-x=b*(y^3-x)+c*(z^5-x) := by
  linear_combination x*h

end BioProblems.Proofs.BladderPassageMixture
