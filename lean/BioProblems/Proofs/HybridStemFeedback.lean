import BioProblems.Statements.HybridStemFeedback
open BioProblems.Statements.HybridStemFeedback

namespace BioProblems.Proofs.HybridStemFeedback

/- PMC7794989 · Fig. 1–2, Methods Eqs. (1)–(5), coupled and uncoupled EMP networks · https://pmc.ncbi.nlm.nih.gov/articles/PMC7794989/ -/
theorem solution_equilibrium (p q g l : ℝ)
    (h1 : p*(1+q^2) = g*(1+l*q^2)) (h2 : q*(1+p^2) = g*(1+l*p^2))
    (h : p ≠ q) :
    p*q = 1+g*l*(p+q) ∧ (p+q)*(1+g^2*l^2)=g*(1-l) := by
  have h3 : (p-q)*(1-p*q+g*l*(p+q)) = 0 := by linear_combination h1 - h2
  have h4 := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h)
  refine ⟨by linarith, ?_⟩
  linear_combination h1 / 2 + h2 / 2 + ((p+q)/2+g*l)*h4
theorem solution_stable_pair :
    toggle 3 = 1/2 ∧ toggle (1/2) = 3 ∧
    (1:ℝ)-(-50*3/(7*(1+3^2)^2))*(-50*(1/2)/(7*(1+(1/2)^2)^2)) = 25/49 := by
  norm_num [toggle]
theorem solution_third :
    ∃ x : ℝ, 1 < x ∧ x < 2 ∧ toggle x = x := by
  have h : Continuous (fun x : ℝ => toggle x-x) := by
    unfold toggle; fun_prop (disch := intros; positivity)
  obtain ⟨x,hx,e⟩ := intermediate_value_Ioo' (show (1:ℝ) ≤ 2 by norm_num) h.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (toggle 2-2) (toggle 1-1) by norm_num [Set.mem_Ioo,toggle])
  exact ⟨x,hx.1,hx.2,sub_eq_zero.mp e⟩
theorem solution_different_conditioning :
    (6:ℝ)/10 > 9/30 ∧ (6:ℝ)/(6+9) < 9/(6+9) := by norm_num

end BioProblems.Proofs.HybridStemFeedback
