import BioProblems.Statements.EmtFeedbackCriterion
open BioProblems.Statements.EmtFeedbackCriterion

namespace BioProblems.Proofs.EmtFeedbackCriterion

/- arXiv:1307.4732 · Model and Methods, nine ODEs, Figs. 3–7 · https://arxiv.org/abs/1307.4732 -/
theorem solution_combined (a b c d : ℝ) :
    (2-a-d)^2-((a-d)^2+4*b*c)=4*gap a b c d := by unfold gap; ring
theorem solution_perron (a b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a+d+Real.sqrt ((a-d)^2+4*b*c) < 2 ↔
    a+d < 2 ∧ 0 < gap a b c d := by
  have p : 0 ≤ (a-d)^2+4*b*c := by positivity
  have q := Real.sq_sqrt p
  have w := Real.sqrt_nonneg ((a-d)^2+4*b*c)
  have j := solution_combined a b c d
  constructor
  · intro e
    refine ⟨by linarith,?_⟩
    have z := mul_pos (show 0 < 2-a-d-Real.sqrt ((a-d)^2+4*b*c) by linarith)
      (show 0 < 2-a-d+Real.sqrt ((a-d)^2+4*b*c) by linarith)
    nlinarith
  · rintro ⟨e,g⟩
    by_contra! he
    have z := mul_nonpos_of_nonpos_of_nonneg
      (show 2-a-d-Real.sqrt ((a-d)^2+4*b*c) ≤ 0 by linarith)
      (show 0 ≤ 2-a-d+Real.sqrt ((a-d)^2+4*b*c) by linarith)
    nlinarith
theorem solution_sensitivity (a b c d x y q : ℝ)
    (h : x=a*x+b*y+q) (j : y=c*x+d*y) :
    gap a b c d*x=(1-d)*q ∧ gap a b c d*y=c*q := by
  unfold gap
  constructor
  · linear_combination (1-d)*h + b*j
  · linear_combination c*h + (1-a)*j
theorem solution_activation (a b c d x y q : ℝ) (w : 0 < gap a b c d)
    (hd : d < 1) (hc : 0 < c) (hq : 0 < q)
    (h : x=a*x+b*y+q) (j : y=c*x+d*y) : 0 < x ∧ 0 < y := by
  obtain ⟨m,n⟩ := solution_sensitivity a b c d x y q h j
  exact ⟨pos_of_mul_pos_right (m.symm ▸ mul_pos (sub_pos.mpr hd) hq : 0 < gap a b c d*x) w.le,
    pos_of_mul_pos_right (n.symm ▸ mul_pos hc hq : 0 < gap a b c d*y) w.le⟩
theorem solution_equilibrium (basal drive decay x : ℝ) (hd : 0 < decay) :
    basal+drive-decay*x=0 ↔ x=(basal+drive)/decay := by
  rw [eq_div_iff hd.ne']
  constructor <;> intro h <;> nlinarith

end BioProblems.Proofs.EmtFeedbackCriterion
