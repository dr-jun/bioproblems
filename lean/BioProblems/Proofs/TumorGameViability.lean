import BioProblems.Statements.TumorGameViability

open BioProblems.Statements.TumorGameViability

/- Eqs. (1)–(18), payoff and parameter tables, Figs. 5–6
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12017572.1/PMC12017572.1.xml -/
namespace BioProblems.Proofs.TumorGameViability
noncomputable section

theorem solution_payoff :
    loadRate (1/2) (1/4) (1/4) (5/4) (36/25) (133/100)=27/800 := by
  norm_num [loadRate]
theorem solution_normal (h s r H S R : ℝ) (hs : h+s+r=1) :
    s*(S-(h*H+s*S+r*R))+r*(R-(h*H+s*S+r*R))=loadRate h s r H S R := by
  unfold loadRate
  linear_combination -(s*S+r*R)*hs
theorem solution_escape (T : ℝ → ℝ) (f : ℝ) (hf : 0 < f)
    (h : HasDerivAt T (27/800) 0) (eq : T 0 = 1/2) :
    ∃ u, 0 < u ∧ u < f ∧ 1/2 < T u := by
  have hinc := h.tendsto_slope_zero_right.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 27/800))
  have ho : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), x < f :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds hf)
  have hi : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,he,hh⟩ := (hi.and (ho.and hinc)).exists
  refine ⟨x,hx,he,?_⟩
  simp only [zero_add,smul_eq_mul,eq] at hh
  exact sub_pos.mp (pos_of_mul_pos_right hh (inv_pos.mpr hx).le)

end
end BioProblems.Proofs.TumorGameViability
