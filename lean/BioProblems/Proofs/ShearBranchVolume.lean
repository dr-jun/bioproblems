import BioProblems.Statements.ShearBranchVolume

noncomputable section
namespace BioProblems.Proofs.ShearBranchVolume
open BioProblems.Statements.ShearBranchVolume

theorem solution_scale (a b t : ℝ) (ha : 0<a) (hb : 0<b) (ht : 0<t) :
    duct (t*a) (t*b)=t^8*duct a b := by
  unfold duct
  have h : 0<t*a+t*b := by positivity
  field_simp

theorem solution_best (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    duct a b ≤ duct ((a+b)/2) ((a+b)/2) := by
  unfold duct
  rw [show (a+b)/2+(a+b)/2=a+b by ring]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (a-b)]) 5

theorem solution_pair (a b p : ℝ) (h : p^3=a^3+b^3) :
    (a-b)^2*(a^2+a*b+b^2)^2=p^6-4*a^3*b^3 := by
  rw [show p^6=(p^3)^2 by ring,h]
  ring

theorem solution_children (a b p : ℝ) (ha : 0≤a) (hb : 0≤b) (h : p^3=a^3+b^3) :
    4*a^3*b^3≤p^6 ∧ (4*a^3*b^3=p^6 ↔ a=b) := by
  have e : p^6-4*a^3*b^3=(a^3-b^3)^2 := by rw [show p^6=(p^3)^2 by ring,h]; ring
  constructor
  · linarith [sq_nonneg (a^3-b^3)]
  · constructor
    · intro he
      have h0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (show (a^3-b^3)^2=0 by linarith))
      rcases lt_trichotomy a b with he'|he'|he'
      · exact False.elim ((pow_lt_pow_left₀ he' ha (by decide : 3≠0)).ne h0)
      · exact he'
      · exact False.elim ((pow_lt_pow_left₀ he' hb (by decide : 3≠0)).ne h0.symm)
    · intro he; rw [he] at e ⊢; nlinarith

theorem solution_mixture (x y : ℝ) :
    2628*x+1354*(1-x) < 2628*y+1354*(1-y) ↔ x<y := by
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.ShearBranchVolume
