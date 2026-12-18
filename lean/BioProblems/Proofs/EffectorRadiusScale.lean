import BioProblems.Statements.EffectorRadiusScale

open BioProblems.Statements.EffectorRadiusScale

/- eq:TE_1, eq:TE_2, tab:params, Figs. 1–2 and perturbation example
   https://arxiv.org/src/1507.06614 -/
namespace BioProblems.Proofs.EffectorRadiusScale
noncomputable section

theorem solution_elimination {g a h v E : ℝ} (hr : h*g=(3/100)*E)
    (he : (a*h+v/100)*E=13000*h) (hh : 0 < h) : branch g a h v = 390 := by
  apply mul_left_cancel₀ hh.ne'
  unfold branch
  linear_combination (a*h+v/100)*hr + (3/100)*he

theorem solution_exclusion {g a h v : ℝ} (hg : 0 < g) (hg' : g ≤ 2/5)
    (ha : a ≤ 37/100) (hh : 0 < h) (hu : h ≤ 11) (hv : v ≤ 1000) :
    branch g a h v < 390 := by
  have hm : a*h+v/100 ≤ 15 := by nlinarith [mul_le_mul_of_nonneg_right ha hh.le]
  unfold branch
  nlinarith [mul_le_mul_of_nonneg_left hm hg.le]

theorem solution_large_slope {a h b p v : ℝ} (ha : a ≤ 0) (hp : p ≤ 2*h)
    (hb : b*h ≤ 1) (hv : 1000 ≤ v) :
    0 < v/100+a*(p-2*h)-b*h := by
  linarith [mul_nonneg_of_nonpos_of_nonpos ha (sub_nonpos.mpr hp)]

theorem solution_unique_root {g M : ℝ → ℝ} (hg : StrictMonoOn g (Set.Ici 10))
    (hm : StrictMonoOn M (Set.Ici 10)) {x y : ℝ} (hx : 10 ≤ x) (hy : 10 ≤ y)
    (gp : 0 < g x) (mp : 0 < M y) (he : g x*M x = g y*M y) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((mul_lt_mul_of_pos_left (hm hx hy h) gp).trans
      (mul_lt_mul_of_pos_right (hg hx hy h) mp) |>.ne he)
  · exact h
  · exact False.elim ((mul_lt_mul_of_pos_right (hg hy hx h) mp).trans
      (mul_lt_mul_of_pos_left (hm hy hx h) gp) |>.ne he.symm)

theorem solution_saddle {c r h z : ℝ} (hc : 0 < c) (hr : 0 < r) (hh : 0 < h) (hz : 0 < z) :
    -(c*r/h)*(z/c) < 0 := by
  have hp : 0 < c*r/h*(z/c) := by positivity
  linarith

end
end BioProblems.Proofs.EffectorRadiusScale
