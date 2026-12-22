import BioProblems.Statements.TerminalSwitchRoots
open BioProblems.Statements.TerminalSwitchRoots

namespace BioProblems.Proofs.TerminalSwitchRoots

/- PMC2859749 · Figure 2B, Additional File 2 SBML, R01–R18 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2859749/ -/
theorem solution_three_roots :
    (∃ x ∈ Set.Ioo (1 : ℝ) (1001/1000), basal x = 0) ∧
    (∃ x ∈ Set.Ioo (249/10 : ℝ) (2491/100), basal x = 0) ∧
    (∃ x ∈ Set.Ioo (29996/100 : ℝ) (29998/100), basal x = 0) := by
  have hc : Continuous basal := by unfold basal; fun_prop
  refine ⟨intermediate_value_Ioo' (by norm_num) hc.continuousOn ?_,
    intermediate_value_Ioo (by norm_num) hc.continuousOn ?_,
    intermediate_value_Ioo' (by norm_num) hc.continuousOn ?_⟩ <;>
    norm_num [Set.mem_Ioo, basal]

theorem solution_exclusive (x y : ℝ) (hx : x ∈ Set.Ioo (1 : ℝ) (1001/1000))
    (hy : y ∈ Set.Ioo (29996/100 : ℝ) (29998/100)) :
    x < 2 ∧ 299 < opposing x ∧ 299 < y ∧ opposing y < 4 := by
  obtain ⟨x0,x1⟩ := hx
  obtain ⟨y0,y1⟩ := hy
  unfold opposing
  exact ⟨by linarith, (lt_div_iff₀ (by linarith)).mpr (by linarith),
    by linarith, (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

theorem solution_loop_margin (a b u v A B : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : a ≤ A) (hB : b ≤ B)
    (hsmall : u*A+v*B < 1) : u*a+v*b < 1 :=
  lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hA hu)
    (mul_le_mul_of_nonneg_left hB hv)) hsmall

theorem solution_nested (x L K H T y : ℝ) (hx : 0 < K-x) (hy : 0 < 1+y)
    (h : x*T = (K-x)*(H+L/(1+y))) : L = (1+y)*(x*T/(K-x)-H) := by
  field_simp
  field_simp at h
  linarith

end BioProblems.Proofs.TerminalSwitchRoots
