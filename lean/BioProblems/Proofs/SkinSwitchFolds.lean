import BioProblems.Statements.SkinSwitchFolds
open BioProblems.Statements.SkinSwitchFolds

namespace BioProblems.Proofs.SkinSwitchFolds

/- PMC12176289, reduced model (1)–(3), Figs. 3–4, Methods · https://pmc.ncbi.nlm.nih.gov/articles/PMC12176289/ -/
theorem solution_reduction (S x C F : ℝ) (hs : C+2*x-S=0) :
    hill x+S+F-(6+C/2)*x=skinR x C F := by unfold skinR; linarith

theorem solution_calcium (x C F : ℝ) (hx : x ≠ 2) :
    skinR x C F = 0 ↔ C=(4*x-F-hill x)/(1-x/2) := by
  rw [eq_div_iff (by intro h; apply hx; linarith : 1-x/2 ≠ 0)]
  unfold skinR
  constructor <;> intro h <;> nlinarith

theorem solution_boundary (C F : ℝ) (hf : F ≤ 1/4) : skinR 2 C F < 0 := by
  unfold skinR hill
  linarith

theorem solution_det_trace (L C : ℝ) :
    (-1)*(L-6-C/2)-2 = -(L-4-C/2) ∧ (-1)+(L-6-C/2)=L-4-C/2-3 := by
  constructor <;> ring

theorem solution_dissipation (L C v u : ℝ) (h : L < 7) (hc : 0 ≤ C) (hv : v ≠ 0) :
    v*((L-7-C/2)*v+u)-u*v < 0 := by
  nlinarith [mul_neg_of_neg_of_pos (by linarith : L-7-C/2 < 0) (sq_pos_of_ne_zero hv)]

theorem solution_curvature (x y : ℝ) (hy : y < x) (hx : x < 2) :
    -1/(1-x/2) < -1/(1-y/2) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem solution_output (z x S T : ℝ) (hz : x-451*z=0)
    (ht : 68000*z/(1+500*S)-T/10=0) :
    T=680000*x/451/(1+500*S) := by
  rw [show x=451*z by linarith, show 680000*(451*z)/451=10*(68000*z) by ring, mul_div_assoc]
  linarith

theorem solution_not_affine (a b c : ℝ) (h0 : 2464/1000 < a) (h1 : b < 2301/1000)
    (h2 : 2058/1000 < c) : 5*b ≠ 3*a+2*c := by linarith

theorem solution_fold_slope (x m : ℝ) (hx : x < 2) (he : (1-x/2)*m+1=0) :
    m = -1/(1-x/2) := by
  rw [eq_div_iff (by linarith : 1-x/2 ≠ 0)]
  nlinarith

end BioProblems.Proofs.SkinSwitchFolds
