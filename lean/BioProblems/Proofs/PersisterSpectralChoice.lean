import BioProblems.Statements.PersisterSpectralChoice

open BioProblems.Statements.PersisterSpectralChoice

/- Results, Methods: long-run growth, Supplementary Note 1, eq:cphicurve
   https://arxiv.org/src/2611.00295 -/
namespace BioProblems.Proofs.PersisterSpectralChoice
noncomputable section

theorem solution_factor (a b m n d u v f : ℝ) :
    margin a b m n d u v f =
    -d*v*f^2+(d*(n-b)+a*v-b*u)*f-a*(n-b)-b*m := by unfold margin; ring

theorem solution_peak (a b m n d u v f y : ℝ)
    (h : 2*d*v*y=d*(n-b)+a*v-b*u) :
    margin a b m n d u v y-margin a b m n d u v f=d*v*(f-y)^2 := by
  rw [solution_factor,solution_factor,← h]
  ring

theorem solution_direction (c y k : ℝ) (hc : 0<c) (hy : 0<y) (hk : 0<k) :
    relativeEffect y k-relativeEffect c k=(y-c)*(k-1)/((k+c)*(k+y)) := by
  unfold relativeEffect
  field_simp
  ring

theorem solution_safe_side (a b m n d u v f : ℝ)
    (hd : a<d*f) (hb : 0<b) (hm : 0 < m+u*f)
    (h : 0 ≤ margin a b m n d u v f) : 0 < n-b-v*f := by
  unfold margin at h
  by_contra! hc
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd.le) hc,mul_pos hb hm]

theorem solution_sublevel (z A D B C root : ℝ) (hr : 0 ≤ root)
    (hq : root^2=(A-D)^2+4*B*C) :
    (A+D+root)/2 ≤ z ↔ A+D ≤ 2*z ∧ 0 ≤ (z-A)*(z-D)-B*C := by
  constructor
  · intro h
    refine ⟨by linarith,?_⟩
    have hi : root ≤ 2*z-A-D := by linarith
    nlinarith [sq_le_sq₀ hr (by linarith : 0 ≤ 2*z-A-D) |>.mpr hi]
  · rintro ⟨h,g⟩
    by_contra! hh
    have hp : 0 ≤ 2*z-A-D := by linarith
    have hi : 2*z-A-D<root := by linarith
    nlinarith [mul_pos (sub_pos.mpr hi) (show 0 < root+(2*z-A-D) by linarith)]

theorem solution_scale (c f z : ℝ) (hc : 0<c) (hf : z<f) :
    f*c/(1+c)=z ↔ c=z/(f-z) := by
  rw [div_eq_iff (by positivity : 1+c≠0), eq_div_iff (sub_pos.mpr hf).ne']
  constructor <;> intro h <;> linarith

end
end BioProblems.Proofs.PersisterSpectralChoice
