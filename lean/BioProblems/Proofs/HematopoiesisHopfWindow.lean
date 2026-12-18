import BioProblems.Statements.HematopoiesisHopfWindow

open BioProblems.Statements.HematopoiesisHopfWindow

/- problem, parameters, uniformlaw, systempureimaginaryroot, conditionhopfbifurcation and theoremhopfbifurcation
   https://arxiv.org/src/0904.2493 -/
namespace BioProblems.Proofs.HematopoiesisHopfWindow
noncomputable section

theorem solution_eliminate (b c q : ℝ) (hb : 0 < b) (h : 2*b*q=1) :
    1/20=b*(1-2*c) ↔ hopfTest c q=0 := by
  unfold hopfTest
  constructor
  · intro e
    apply (mul_eq_zero.mp (show b*(c+q/20-1/2)=0 by nlinarith)).resolve_left hb.ne'
  · intro e
    nlinarith [congrArg (fun z : ℝ => b*z) e]
theorem solution_uniqueness (c d q r : ℝ) (hc : d < c) (hq : r ≤ q) :
    hopfTest d r < hopfTest c q := by unfold hopfTest; linarith
theorem solution_frequency (b w s : ℝ) (hp : 0 < b) (hb : b ≤ 39/100)
    (hs : s ≤ 54/100) (hw : w=2*b*s) : 7*w < 3 := by
  nlinarith [mul_le_mul_of_nonneg_left hs hp.le]
theorem solution_cross (u v a b : ℝ) (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    0 < u*a+v*b := by positivity

end
end BioProblems.Proofs.HematopoiesisHopfWindow
