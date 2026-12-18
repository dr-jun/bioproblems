import BioProblems.Statements.AlleeFoldAndCenter

open BioProblems.Statements.AlleeFoldAndCenter

/- Panne_Jr_a, PC1, Pcritical, HopfTeo, BTToe, BAUTT and Conclusion
   https://arxiv.org/src/2306.16655 -/
namespace BioProblems.Proofs.AlleeFoldAndCenter
noncomputable section

theorem solution_fold (x : ℝ) : alleeResid (1/4) x = -(x-1/2)^2 := by unfold alleeResid; ring
theorem solution_exclusion (x c : ℝ) (hx : 0 < x) (hc : 1/4 < c) :
    alleeResid c x < 0 := by
  nlinarith [mul_pos (sub_pos.mpr hc) hx, solution_fold x, sq_nonneg (x-1/2), show alleeResid c x = alleeResid (1/4) x-(c-1/4)*x by unfold alleeResid; ring]
theorem solution_two : alleeResid (1/6) (1/3)=0 ∧ alleeResid (1/6) (3/4)=0 := by norm_num [alleeResid]
theorem solution_weak (x : ℝ) (h : 0 < x) (b : x < 1/2) :
    0 < x^2*(1-x-1/2) := by exact mul_pos (by positivity) (by linarith)

end
end BioProblems.Proofs.AlleeFoldAndCenter
