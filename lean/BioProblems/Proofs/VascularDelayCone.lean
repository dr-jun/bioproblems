import BioProblems.Statements.VascularDelayCone

open BioProblems.Statements.VascularDelayCone

/- xb-415–xb-418, xb-433, thm-2.1, mainth-t434 and thm-3.1
   https://arxiv.org/src/2109.05246 -/
namespace BioProblems.Proofs.VascularDelayCone
noncomputable section

theorem solution_exit (L : ℝ) (h : L ≤ 1/3) : 1/10+(rate L (1/10) 1)/4 < 0 := by
  unfold rate
  linarith
theorem solution_integral (c m P : ℝ) (h : c ≥ 1/3) (hm : 0 ≤ m)
    (he : P=c*m) (gap : m≠0 → P < m/3) : m=0 := by
  by_contra hn
  nlinarith [gap hn]
theorem solution_equilibrium (c L m : ℝ) (hm : 0 < m) :
    L*m-c*m=0 ↔ L=c := by
  rw [← sub_mul,mul_eq_zero]
  simp [hm.ne',sub_eq_zero]

end
end BioProblems.Proofs.VascularDelayCone
