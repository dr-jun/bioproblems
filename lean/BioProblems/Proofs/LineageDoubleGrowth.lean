import BioProblems.Statements.LineageDoubleGrowth
open BioProblems.Statements.LineageDoubleGrowth

/- PA, c0ODE, ODEA, FX, slow proliferation preceding pstarnu and muless, J, detq, Y2, Ypm2 and detX.
   https://arxiv.org/src/2109.00123 -/
namespace BioProblems.Proofs.LineageDoubleGrowth
noncomputable section

theorem solution_reduced_det (z : ℝ) (hz : 0 < z) (hf : F z = 0) :
    (1+frac z/10)*z^2 = 99/100*(1-frac z) ∧
    (1+frac z/10 - (99/100+z^2/10)*(2997/1000*z)/(1+z^3)^2) *
      (100000*(1+z^3)) = branchSlope z := by
  have hp : 0 < 1+z^3 := by positivity
  unfold frac branchSlope
  unfold F at hf
  constructor
  · field_simp
    linarith
  · field_simp
    ring_nf at *
    nlinarith [congrArg (fun x : ℝ => z*x) hf]

theorem solution_physical (z : ℝ) (hz : 0 < z) (hb : z ≤ 99/100)
    (hf : F z = 0) (hs : 0 < branchSlope z) : stable z := by
  have hp : 0 < 1+z^3 := by positivity
  have h3 : z^3 ≤ (99/100:ℝ)^3 := by gcongr
  obtain ⟨ha,he⟩ := solution_reduced_det z hz hf
  refine ⟨hz, div_pos (by linarith) hp, (div_lt_iff₀ hp).2 ?_,ha,?_⟩
  · nlinarith [show 0 < z^3 by positivity]
  · exact pos_of_mul_pos_left (he.symm ▸ hs : 0 < _ * (100000*(1+z^3))) (by positivity)

theorem solution_two_attractors : ∃ z w : ℝ, stable z ∧ stable w ∧ z < w := by
  obtain ⟨a,b,c,d⟩ := nonvacuous
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨z,⟨zl,zu⟩,zf⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/20 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (F 0) (F (1/20)) from ⟨a.le,b.le⟩)
  obtain ⟨w,⟨wl,wu⟩,wf⟩ := intermediate_value_Icc (show (9/10:ℝ) ≤ 99/100 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (F (9/10)) (F (99/100)) from ⟨c.le,d.le⟩)
  have zp : 0 < z := zl.lt_of_ne (by intro e; rw [← e] at zf; linarith)
  refine ⟨z,w,solution_physical z zp (by linarith) zf ?_,
    solution_physical w (by linarith) wu wf ?_,by linarith⟩
  · unfold branchSlope
    linarith [show 0 < z^3 by positivity]
  · unfold branchSlope
    nlinarith [mul_nonneg (sq_nonneg (w-9/10)) (show 0 ≤ w+18/10 by linarith)]

theorem solution_discriminant (a b c y : ℝ) (ha : a ≠ 0) :
    a*y^2-b*y+c = 0 ↔ (2*a*y-b)^2 = b^2-4*a*c := by
  rw [← sub_eq_zero (a := (2*a*y-b)^2), show (2*a*y-b)^2-(b^2-4*a*c) =
    4*a*(a*y^2-b*y+c) by ring]
  simp [ha]
theorem solution_printed_radicand :
    let a : ℝ := 9/10
    let c : ℝ := 5499/5000000
    ∀ b : ℝ, b^2+c ≠ b^2-4*a*c := by
  intro a c b
  dsimp [a,c]
  linarith

end
end BioProblems.Proofs.LineageDoubleGrowth
