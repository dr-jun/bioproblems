import BioProblems.Statements.EffectorCascade
open BioProblems.Statements.EffectorCascade

namespace BioProblems.Proofs.EffectorCascade

/- x1–x3, deterministic model, Figure 3 and BifCancer_r3
   https://arxiv.org/src/1411.7896 -/

theorem solution_factor (x : ℝ) (hx : 0 < x) :
    margin x = -3*x*hopfPoly x/(200*(x+1)) := by
  unfold margin hopfPoly
  have h : 0 < x + 1 := by positivity
  field_simp
  ring

theorem solution_order (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y ≤ 2/5) :
    hopfPoly y < hopfPoly x ∧ rate y < rate x := by
  have hp : 0 < y := hx.trans hxy
  have hq : x*y ≤ 4/25 := by nlinarith
  constructor
  · have h : 0 < 134+45*(x+y)-95*(y^2+x*y+x^2) := by
      nlinarith [mul_nonneg hx.le (show 0 ≤ 2/5-x by linarith)]
    unfold hopfPoly
    linarith [mul_pos (sub_pos.mpr hxy) h]
  · unfold rate
    field_simp
    nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < 5-2*x*y by linarith)]

theorem solution_root : ∃ x : ℝ, 0 < x ∧ x < 2/5 ∧ hopfPoly x = 0 ∧
    26862/10000 < rate x ∧ rate x < 26863/10000 := by
  let a : ℝ := 25846372/100000000
  let b : ℝ := 25846373/100000000
  have ha : 0 < a := by norm_num [a]
  have hb : b ≤ 2/5 := by norm_num [b]
  have hc : Continuous hopfPoly := by unfold hopfPoly; fun_prop
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' (show a ≤ b by norm_num [a,b])
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (hopfPoly b) (hopfPoly a) by
      norm_num [Set.mem_Icc,hopfPoly,a,b])
  have l : a < x := lt_of_le_of_ne hx.1 (by intro h; rw [← h] at hz; norm_num [hopfPoly,a] at hz)
  have r : x < b := lt_of_le_of_ne hx.2 (by intro h; rw [h] at hz; norm_num [hopfPoly,b] at hz)
  exact ⟨x,ha.trans l,r.trans_le hb,hz,
    lt_trans (by norm_num [rate,b]) (solution_order x b (ha.trans l) r hb).2,
    lt_trans (solution_order a x ha l (r.trans_le hb).le).2 (by norm_num [rate,a])⟩

end BioProblems.Proofs.EffectorCascade
