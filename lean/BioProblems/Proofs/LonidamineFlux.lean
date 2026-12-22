import BioProblems.Statements.LonidamineFlux
open BioProblems.Statements.LonidamineFlux

namespace BioProblems.Proofs.LonidamineFlux

/- PMC4814305 · Data fitting, Eqs 1–3 and Fig 1A–B · https://pmc-oa-opendata.s3.amazonaws.com/PMC4814305.1/PMC4814305.1.xml -/
theorem solution_reduction (K P x M i : ℝ) (hk : 0 < K) (hp : 0 ≤ P)
    (hx : 0 ≤ x) (hi : 0 ≤ i) :
    M*(P/(P+K)-x/(x+K))*((x+K)/(x+K*(1+i))) = M*K/(P+K)*(P-x)/(x+K*(1+i)) := by
  field_simp; ring
theorem solution_cross (H b D q P x y : ℝ) (hx : flux H b D q P x = 0) :
    x*flux H b D q P y = (y-x)*((H+b)*x*y+b*P*D) := by
  unfold flux at *
  linear_combination y*hx
theorem solution_unique (H b D q P : ℝ) (h : 0 < H) (g : 0 < b) (d : 0 < D)
    (u : 0 < q) (p : 0 < P) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 P ∧ flux H b D q P x=0 := by
  have c : Continuous (flux H b D q P) := by unfold flux; fun_prop
  have hl : flux H b D q P 0 < 0 := by simp [flux]; positivity
  have hr : 0 < flux H b D q P P := by simp [flux]; positivity
  obtain ⟨x,xm,he⟩ := intermediate_value_Ioo p.le c.continuousOn (show (0:ℝ) ∈
    Set.Ioo (flux H b D q P 0) (flux H b D q P P) from ⟨hl,hr⟩)
  refine ⟨x,⟨xm,he⟩,?_⟩
  rintro y ⟨ym,hy⟩
  have xp := xm.1
  have yp := ym.1
  have eq := solution_cross H b D q P x y he
  rw [hy,mul_zero] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right (by positivity))
theorem solution_inhibitor (H b D q r P x y : ℝ) (h : 0 < H) (g : 0 < b)
    (d : 0 < D) (p : 0 < P) (hd : q < r) (xp : 0 < x) (yp : 0 < y)
    (hx : flux H b D q P x = 0) (hy : flux H b D r P y = 0) : y < x := by
  have en : flux H b D q P y < 0 := by
    unfold flux at *
    nlinarith [mul_pos (mul_pos h yp) (sub_pos.mpr hd)]
  have neg := mul_neg_of_pos_of_neg xp en
  rw [solution_cross H b D q P x y hx] at neg
  by_contra! bad
  exact neg.not_ge (mul_nonneg (sub_nonneg.mpr bad) (by positivity))

end BioProblems.Proofs.LonidamineFlux
