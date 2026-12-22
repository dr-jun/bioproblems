import BioProblems.Statements.TubuloidSodiumFlux

noncomputable section
namespace BioProblems.Proofs.TubuloidSodiumFlux
open BioProblems.Statements.TubuloidSodiumFlux

theorem solution_nonunique (x y h : ℝ) (hx : 0 < x) (hh : 0 < h) (hy : h < y) :
    0 < x+h ∧ 0 < y-h ∧ x+h ≠ x ∧ (x+h)+(y-h)=x+y := by
  exact ⟨by linarith, by linarith, by linarith, by ring⟩

theorem solution_identification (s a b c d : ℝ) :
    (∃ x y z : ℝ, contrast x y z d=s ∧ y+z+d=a ∧ x+z+d=b ∧ x+y+d=c) ↔
    a+b+c=2*s+d := by
  unfold contrast
  constructor
  · rintro ⟨x,y,z,h,i,j,k⟩
    linarith
  · intro e
    refine ⟨s-a,s-b,s-c,?_⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem solution_fractional_inhibition (x y z d k : ℝ) (h : k < 1) :
    (contrast x y z d-contrast (k*x) y z d)/(1-k)=x ∧
    contrast (k*x) y z d+contrast x (k*y) z d+contrast x y (k*z) d =
      2*contrast x y z d+contrast (k*x) (k*y) (k*z) d := by
  unfold contrast
  constructor
  · rw [div_eq_iff (sub_pos.mpr h).ne']; ring
  · ring

theorem solution_reversal (a b x : ℝ) (hx : x ≠ 0) :
    x*(a-b*Real.exp (-x))/(1-Real.exp (-x)) =
    -((-x)*(b-a*Real.exp x)/(1-Real.exp x)) := by
  have h1 : Real.exp x ≠ 1 := fun h => hx (Real.exp_injective (h.trans Real.exp_zero.symm))
  have h2 : 1-Real.exp x ≠ 0 := sub_ne_zero.mpr h1.symm
  have h3 : 1-Real.exp (-x) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact Ne.symm (fun h => hx (neg_eq_zero.mp (Real.exp_injective (h.trans Real.exp_zero.symm))))
  rw [div_eq_iff h3]
  rw [Real.exp_neg]
  field_simp
  ring

end BioProblems.Proofs.TubuloidSodiumFlux
