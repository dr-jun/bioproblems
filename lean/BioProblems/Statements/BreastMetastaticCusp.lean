import Mathlib

namespace BioProblems.Statements.BreastMetastaticCusp

/- PMC11132523 · Analytical methods, Eq. 1, numerical approach, Figs. 3–5 and Supplementary Fig. 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11132523/ -/
/-- Read the production amplitude a as the 1000 of the parameter list. -/
noncomputable def reduced (b r k : ℝ) :=
  1/50 + (999/50)*k^3/(k^3+b^3) - b -
    200*b*(1000/((1+200*b)*(1+(2*r*(1+b))^5)))

theorem nonvacuous : ∃ b r k : ℝ, b > 0 ∧ r > 0 ∧ k > 0 ∧ reduced b r k = 0 := by
  have hn : reduced 1 (1/4) 1 < 0 := by norm_num [reduced]
  have hp : reduced 1 2 1 > 0 := by norm_num [reduced]
  have h : ContinuousOn (fun x : ℝ => reduced 1 x 1) (Set.Icc (1/4) 2) := by
    intro x hx
    have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    unfold reduced
    fun_prop (disch := positivity)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (1/4:ℝ) ≤ 2) h
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hn.le,hp.le⟩)
  exact ⟨1,x,1,by norm_num, lt_of_lt_of_le (by norm_num) hx.1,by norm_num,he⟩

end BioProblems.Statements.BreastMetastaticCusp
