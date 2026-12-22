import BioProblems.Statements.HscNoiseDecomposition
open BioProblems.Statements.HscNoiseDecomposition

namespace BioProblems.Proofs.HscNoiseDecomposition

/- PMC3120839 · Eqs. (1)–(2), Fig. 1D, Fig. 2 and cluster stability supplement · https://pmc.ncbi.nlm.nih.gov/articles/PMC3120839/ -/
theorem solution_total (p x y u v : ℝ) :
    let m := p*x+(1-p)*y
    p*(u+(x-m)^2)+(1-p)*(v+(y-m)^2)=p*u+(1-p)*v+p*(1-p)*(x-y)^2 := by
  dsimp
  ring
theorem solution_strict (p x y : ℝ) (hp : 0 < p) (h : p < 1) (e : x ≠ y) :
    0 < p*(1-p)*(x-y)^2 := by
  exact mul_pos (mul_pos hp (sub_pos.mpr h)) (sq_pos_of_ne_zero (sub_ne_zero.mpr e))
theorem solution_scale (u v x y t : ℝ) (ht : t ≠ 0) :
    cov2 (t*u) (t*v) (t*x) (t*y)=cov2 u v x y := by
  unfold cov2
  simp only [mul_pow, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 ht)]
theorem solution_feature : cov2 1 2 1 1=5/2 ∧ cov2 2 2 2 1=8/5 := by norm_num [cov2]
theorem solution_ambiguity :
    ((0+0-2:ℝ)^2+(2+2-2)^2)/2=4 ∧ ((0+2-2:ℝ)^2+(2+0-2)^2)/2=0 ∧
    ((0-1:ℝ)^2+(2-1)^2)/2=1 := by norm_num
theorem solution_bound (u v x y k : ℝ) (h : 0 < x^2+y^2)
    (a : u^2 ≤ k*x^2) (b : v^2 ≤ k*y^2) : cov2 u v x y ≤ k := by
  unfold cov2
  rw [div_le_iff₀ h]
  nlinarith

end BioProblems.Proofs.HscNoiseDecomposition
