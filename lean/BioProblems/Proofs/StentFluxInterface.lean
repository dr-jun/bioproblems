import BioProblems.Statements.StentFluxInterface
open BioProblems.Statements.StentFluxInterface

namespace BioProblems.Proofs.StentFluxInterface

/- PMC2781163, Eqs. (4)–(7), boundary conditions and Figs. 1–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2781163/ -/
theorem solution_pair (v c d g w u e h : ℝ)
    (hs : flux v c d g = flux w u e h) :
    flux v c d g+flux (-w) u e (-h)=0 := by
  unfold flux at *
  linarith

theorem solution_slope (z : ℝ) (hz : z ≠ 0) :
    0 < 1-(1+z)*Real.exp (-z) := by
  rw [Real.exp_neg, ← div_eq_mul_inv,sub_pos,div_lt_iff₀ (Real.exp_pos z)]
  linarith [Real.add_one_lt_exp hz]

theorem solution_wall (u d L : ℝ) (hu : 0<u) (hd : 0<d) (hl : 0<L) :
    d/L < u/(1-Real.exp (-(u*L/d))) := by
  have hp : 0<u*L/d := by positivity
  have he : Real.exp (-(u*L/d)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [div_lt_div_iff₀ hl (sub_pos.mpr he)]
  have hm := Real.add_one_lt_exp (neg_ne_zero.mpr hp.ne')
  have h : 1-Real.exp (-(u*L/d)) < u*L/d := by linarith
  linarith [(lt_div_iff₀ hd).mp h]

theorem solution_drag (mu k v : ℝ) (hm : 0< mu) (hk : 0<k) : -(mu/k)*v*v≤0 := by
  nlinarith [mul_nonneg (div_pos hm hk).le (sq_nonneg v)]

end BioProblems.Proofs.StentFluxInterface
