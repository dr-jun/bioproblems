import BioProblems.Statements.SpheroidFluxMap
open BioProblems.Statements.SpheroidFluxMap

/- Eqs. 2.1–2.14 and 3.1–3.6, passive and carrier transport, single cell vs effective tissue.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7061947.1/PMC7061947.1.xml -/
namespace BioProblems.Proofs.SpheroidFluxMap
noncomputable section

theorem solution_sink (v k x y : ℝ) (hk : 0 < k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sink v k x - sink v k y = v*k*(x-y)/((x+k)*(y+k)) := by
  unfold sink
  field_simp
  ring
theorem solution_interface (q x y : ℝ) (hq : 0 ≤ q) :
    x*flux q x y-y*flux q x y = -q*(x-y)^2 ∧ x*flux q x y-y*flux q x y ≤ 0 := by
  unfold flux
  constructor
  · ring
  · nlinarith [mul_nonneg hq (sq_nonneg (x-y))]
theorem solution_wall (q x y j : ℝ) (hq : 0 < q) (hj : j = flux q x y) :
    y-x = j/q := by rw [hj]; unfold flux; field_simp
theorem solution_unique_passive (u e s a b : ℝ) (hu : 0 ≤ u) (he : 0 ≤ e)
    (hs : 0 ≤ s) (ha : 0 < a) (hb : 0 < b)
    (h : u+e+a*s+b*(u-e)^2 = 0) : u=0 ∧ e=0 ∧ s=0 := by
  have hp := mul_nonneg hb.le (sq_nonneg (u-e))
  have hq := mul_nonneg ha.le hs
  refine ⟨by linarith, by linarith, ?_⟩
  by_contra hn
  linarith [mul_pos ha (hs.lt_of_ne (Ne.symm hn))]
theorem solution_carrier_order (c d e f B x y z : ℝ) :
    (y-B*x)*(c+d*z+e*x+f*x*z)-(z-B*x)*(c+d*y+e*x+f*x*y) =
    (y-z)*(c+e*x+B*x*(d+f*x)) := by ring

theorem solution_energy_zero (A B C J : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hj : 0 ≤ J) (he : A+B+C+J=0) : A=0 ∧ B=0 ∧ C=0 ∧ J=0 :=
  ⟨by linarith,by linarith,by linarith,by linarith⟩

end
end BioProblems.Proofs.SpheroidFluxMap
