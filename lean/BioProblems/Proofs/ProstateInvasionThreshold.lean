import BioProblems.Statements.ProstateInvasionThreshold

open BioProblems.Statements.ProstateInvasionThreshold

namespace BioProblems.Proofs.ProstateInvasionThreshold

noncomputable section

theorem solution_face (l x y : ℝ) :
    face l x y ↔ x = (4/5-l)*y ∧ (132-40*l)*y = 100*cap l := by
  unfold face
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem solution_invasion (l x y : ℝ) (h : face l x y) :
    10*(132-40*l)*invader x y = poly l ∧
    (132-40*l)*(x+y-9000) = 1000*viablePoly l := by
  obtain ⟨h1,h2⟩ := (solution_face l x y).mp h
  rw [h1]
  unfold cap at h2
  unfold invader poly viablePoly
  constructor
  · linear_combination (l/2000-3/1250)*h2
  · linear_combination (9/5-l)*h2

theorem solution_signs (l x y : ℝ) (hl : l ≤ 1) (h : face l x y) :
    (invader x y < 0 ↔ poly l < 0) ∧ (x+y ≤ 9000 ↔ viablePoly l ≤ 0) := by
  have hd : 0 < 132-40*l := by linarith
  obtain ⟨e,f⟩ := solution_invasion l x y h
  constructor
  · rw [← e]
    have ht : 0 < 10*(132-40*l) := by positivity
    have hh : 10*(132-40*l)*invader x y < 10*(132-40*l)*0 ↔ invader x y < 0 :=
      mul_lt_mul_iff_right₀ ht
    simpa only [mul_zero] using hh.symm
  · have he : x+y ≤ 9000 ↔ (132-40*l)*(x+y-9000) ≤ 0 := by
      rw [← sub_nonpos]
      have hh : (132-40*l)*(x+y-9000) ≤ (132-40*l)*0 ↔ x+y-9000 ≤ 0 :=
        mul_le_mul_iff_right₀ hd
      simpa only [mul_zero] using hh.symm
    rw [he, f]
    constructor <;> intro h' <;> linarith

theorem solution_monotone : StrictMonoOn poly (Set.Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  have h : 0 < 2476-495*(a+b) := by linarith [ha.2,hb.2]
  unfold poly
  nlinarith [mul_pos (sub_pos.mpr hab) h]

theorem solution_threshold :
    ∃! t : ℝ, t ∈ Set.Icc (0:ℝ) 1 ∧ poly t = 0 := by
  obtain ⟨t,ht,h⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    (show ContinuousOn poly (Set.Icc 0 1) by unfold poly; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (poly 0) (poly 1) by norm_num [poly])
  exact ⟨t, ⟨ht,h⟩, fun _ hy => solution_monotone.injOn hy.1 ht (hy.2.trans h.symm)⟩

theorem solution_location (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (h : poly t = 0) :
    48278/100000 < t ∧ t < 48279/100000 := by
  constructor
  · apply (solution_monotone.lt_iff_lt (by norm_num) ht).mp
    rw [h]
    norm_num [poly]
  · apply (solution_monotone.lt_iff_lt ht (by norm_num)).mp
    rw [h]
    norm_num [poly]

/-- At y=0 the T+ equation needs a boundary convention. The interior
rate along x=r*y has a path-dependent constant term at fixed z>0. -/
theorem solution_ray (l r y z : ℝ) (hl : l ≤ 1) (hy : 0 < y) :
    plusRate l (r*y) y z =
      r*y*(1-(r+7/10)/(3/2-l)) - r*(4/5)*z/(3/2-l) := by
  have : 0 < 3/2-l := by linarith
  unfold plusRate
  field_simp
  ring

theorem solution_boundary :
    (3/2-(1:ℝ))*0 = 0 ∧
    (∀ y : ℝ, 0 < y → plusRate 1 0 y 10000 = 0 ∧
      plusRate 1 y y 10000 = -(12/5)*y - 16000) := by
  refine ⟨by ring, fun y hy => ⟨by simp [plusRate], ?_⟩⟩
  simpa only [one_mul] using (show plusRate 1 (1*y) y 10000 = -(12/5)*y - 16000 by
    rw [solution_ray 1 1 y 10000 le_rfl hy]
    ring)

/-- Restricted x=y=0 subsystem. Assign zero to the absent T+ rate
explicitly, without dividing by its zero capacity. -/
theorem solution_restricted_equilibrium (l r s : ℝ) (hl : l ≤ 1) :
    0 < cap l ∧ faceField l r s 0 10000 = (0,0,0) ∧
      (1-6000/cap l < 0 ↔ 40/99 < l) := by
  have hc : 0 < cap l := by unfold cap; linarith
  refine ⟨hc, by norm_num [faceField], ?_⟩
  rw [sub_neg, lt_div_iff₀ hc]
  unfold cap
  constructor <;> intro h <;> linarith

end

end BioProblems.Proofs.ProstateInvasionThreshold
