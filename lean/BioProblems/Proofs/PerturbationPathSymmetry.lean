import BioProblems.Statements.PerturbationPathSymmetry

noncomputable section
namespace BioProblems.Proofs.PerturbationPathSymmetry
open BioProblems.Statements.PerturbationPathSymmetry

theorem solution_spd (a b r : ℝ) :
    a^2-2*r*a*b+b^2=((1-r)*(a+b)^2+(1+r)*(a-b)^2)/2 := by ring

theorem solution_exchange (a b c d x y r : ℝ) :
    obs b a r y x=obs a b r x y ∧ cov b a d c r=cov a b c d r := by
  unfold obs cov; constructor <;> ring

theorem solution_sign (a b c d x y r : ℝ) :
    obs (-a) (-b) r (-x) (-y)=obs a b r x y ∧
    cov (-a) (-b) (-c) (-d) r=cov a b c d r := by
  unfold obs cov; constructor <;> ring

theorem solution_not_two :
    obs 1 2 (1/2) 1 0=obs 2 1 (1/2) 0 1 ∧
    cov 1 2 3 4 (1/2)=cov 2 1 4 3 (1/2) ∧
    (2:ℝ)≠1 ∧ (2:ℝ)≠-1 ∧ (0:ℝ)≠1 := by norm_num [obs,cov]

theorem solution_restricted (r x y : ℝ) (h : r≠0) (hx : x^2=1) :
    (x*y*r=r ↔ x=y) := by
  constructor
  · intro e
    have f := mul_right_cancel₀ h (e.trans (one_mul r).symm)
    calc
      x = x * (x*y) := by rw [f,mul_one]
      _ = x^2*y := by ring
      _ = y := by rw [hx,one_mul]
  · intro e; rw [←e,←sq,hx,one_mul]

theorem solution_gain (a b x y r t : ℝ) (ht : t≠0) :
    obs (t*a) (t*b) r (x/t) (y/t)=obs a b r x y := by
  unfold obs
  field_simp

end BioProblems.Proofs.PerturbationPathSymmetry
