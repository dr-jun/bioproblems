import BioProblems.Statements.LineagePitchforkThreshold

open BioProblems.Statements.LineagePitchforkThreshold

namespace BioProblems.Proofs.LineagePitchforkThreshold

noncomputable section

open Real

private theorem residual (a x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    rate a x y * ((2+x)*(2+y)) = 8-2*x*y-x*(y+2)*gap a x y/2 := by
  unfold rate gap
  field_simp
  ring

theorem solution_branches (a x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) :
    steady a x y ↔ x*y = 4 ∧ x+y = a-2 := by
  have r := residual a x y hx hy
  have s := residual a y x hy hx
  rw [show gap a y x = gap a x y by unfold gap; ring] at s
  constructor
  · rintro ⟨p,q⟩
    rw [p, zero_mul] at r
    rw [q, zero_mul] at s
    have g : (x-y)*gap a x y = 0 := by linarith
    have z := (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr h)
    rw [z] at r
    unfold gap at z
    constructor <;> linarith
  · rintro ⟨p,q⟩
    have z : gap a x y = 0 := by unfold gap; linarith
    rw [z] at r s
    constructor
    · exact (mul_eq_zero.mp (r.trans (by linarith))).resolve_right (by positivity)
    · exact (mul_eq_zero.mp (s.trans (by linarith))).resolve_right (by positivity)

theorem solution_threshold : TargetThreshold := by
  intro a
  constructor
  · rintro ⟨x,y,hx,hy,h,e⟩
    obtain ⟨p,q⟩ := (solution_branches a x y hx hy h).mp e
    by_contra! hle
    have t : x+y ≤ 4 := by linarith
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h),
      mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ 4+(x+y) by positivity)]
  · intro ha
    let d := √((a-2)^2-16)
    have hp : 0 < (a-2)^2-16 := by nlinarith
    have hd : 0 < d := sqrt_pos.mpr hp
    have hs : d^2 = (a-2)^2-16 := sq_sqrt hp.le
    have hl : d < a-2 := by nlinarith
    let x := (a-2+d)/2
    let y := (a-2-d)/2
    have hx : 0 < x := by unfold x; linarith
    have hy : 0 < y := by unfold y; linarith
    have h : x ≠ y := by unfold x y; linarith
    refine ⟨x,y,hx,hy,h,(solution_branches a x y hx hy h).mpr ?_⟩
    unfold x y
    constructor <;> linarith

theorem solution_neutral (a x : ℝ) (hx : 0 < x) :
    (steady a x x ∧ oddMode a x = 0) ↔ (x = 2 ∧ a = 6) := by
  constructor
  · rintro ⟨⟨h,_⟩,m⟩
    have r := residual a x x hx hx
    unfold oddMode at m
    have z : gap a x x = 0 := by
      unfold gap
      have k := (div_eq_iff (show (x+2)^2 ≠ 0 by positivity)).mp (sub_eq_zero.mp m)
      linarith
    rw [h,zero_mul,z] at r
    have e : x = 2 := by nlinarith
    subst x
    unfold gap at z
    exact ⟨rfl,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    norm_num [steady,rate,oddMode]

theorem solution_grid :
    (¬ ∃ x : ℝ, 0 < x ∧ steady (599/100) x x ∧ oddMode (599/100) x = 0) ∧
    steady 6 2 2 ∧ oddMode 6 2 = 0 := by
  refine ⟨?_, (solution_neutral 6 2 (by norm_num)).mpr ⟨rfl,rfl⟩⟩
  rintro ⟨x,hx,h⟩
  have k := ((solution_neutral _ _ hx).mp h).2
  norm_num at k

/-- The reaction flux need not vanish when its stoichiometric image does.
The five fluxes at (6,2,2) are (4,2,2,4,2). -/
theorem solution_flux (p q r s t : ℝ) :
    (p-q-r = 0 ∧ s-r-t = 0 ↔ p = q+r ∧ s = r+t) ∧
    ((4:ℝ)-2-2 = 0 ∧ (4:ℝ)-2-2 = 0 ∧ (4:ℝ) ≠ 0) := by
  refine ⟨?_,by norm_num⟩
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-- Parameterization of the diagonal branch, including the sign of
the eigenvalue in the antisymmetric direction. -/
theorem solution_diagonal (x : ℝ) (hx : 0 < x) :
    let a := (x+2)^2/2 - 4/x
    steady a x x ∧ oddMode a x = 4*(x-2)/(x*(x+2)^2) ∧
    a-6 = (x-2)*(x^2+6*x+4)/(2*x) := by
  dsimp only
  unfold steady rate oddMode
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> field_simp <;> ring

end

end BioProblems.Proofs.LineagePitchforkThreshold
