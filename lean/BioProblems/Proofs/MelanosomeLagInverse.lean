import BioProblems.Statements.MelanosomeLagInverse
open BioProblems.Statements.MelanosomeLagInverse

namespace BioProblems.Proofs.MelanosomeLagInverse

/- PMC3425493 · Melanosomal Dynamics and Mean Square Displacement Analysis, e002–e004, Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3425493/ -/
theorem solution_inverse (D v t u : ℝ) (ht : 0 < t) (hu : t < u) :
    (model D v u/u-model D v t/t)/(u-t) = v^2 ∧
    (u*(model D v t/t)-t*(model D v u/u))/(4*(u-t)) = D := by
  have hp : 0 < u := ht.trans hu
  have hd : 0 < u-t := sub_pos.mpr hu
  unfold model
  constructor <;> field_simp <;> ring

theorem solution_unique (D E v w t u : ℝ) (ht : 0 < t) (hu : t < u)
    (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : model D v t = model E w t) (g : model D v u = model E w u) :
    D = E ∧ v = w := by
  have H := solution_inverse D v t u ht hu
  rw [h,g] at H
  have G := solution_inverse E w t u ht hu
  have e := H.1.symm.trans G.1
  exact ⟨H.2.symm.trans G.2, by nlinarith⟩

theorem solution_one_lag : model 1 0 1 = model 0 2 1 ∧ model 1 0 2 ≠ model 0 2 2 := by
  norm_num [model]

theorem solution_curvature (D v h t : ℝ) :
    model D v (t+h)+model D v (t-h)-2*model D v t = 2*(v*h)^2 := by
  unfold model
  ring

theorem solution_origin_counter :
    Real.sqrt ((3 : ℝ)^2+4^2) + Real.sqrt ((3 : ℝ)^2+4^2) = 10 ∧
    stepSq 3 4 3 4 = 0 := by
  have h : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [stepSq,h]

theorem solution_corrected_step (x y X Y a b : ℝ) :
    stepSq (x+a) (y+b) (X+a) (Y+b) = stepSq x y X Y := by
  unfold stepSq
  ring

theorem solution_diffusivity_dimension (D v t L T : ℝ) (h : T ≠ 0) :
    model (L^2/T*D) (L/T*v) (T*t) = L^2*model D v t := by
  unfold model
  field_simp

theorem solution_linear_unit_counter :
    model 2 0 1 ≠ 2^2*model 1 0 1 ∧ model 4 0 1 = 2^2*model 1 0 1 := by
  norm_num [model]

theorem solution_speed_boundary (v : ℝ) (hv : 0 ≤ v) :
    (v^2 < (3/100 : ℝ)^2 ↔ v < 3/100) ∧
    (v^2 = (3/100 : ℝ)^2 ↔ v = 3/100) ∧
    ((3/100 : ℝ)^2 < v^2 ↔ 3/100 < v) := by
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h <;> nlinarith

end BioProblems.Proofs.MelanosomeLagInverse
