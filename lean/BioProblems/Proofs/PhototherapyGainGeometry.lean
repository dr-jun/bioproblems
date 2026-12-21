import BioProblems.Statements.PhototherapyGainGeometry
open BioProblems.Statements.PhototherapyGainGeometry

namespace BioProblems.Proofs.PhototherapyGainGeometry

/- PMC9999042 · Sections 2.2–3, Eqs. 9–20 and Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9999042/ -/
theorem solution_surface (i t : ℝ) :
    11129/13-photo i t = (i-t-20)^2+13*(t-105/13)^2 := by unfold photo; ring

theorem solution_max (i t : ℝ) :
    photo i t ≤ 11129/13 ∧ (photo i t = 11129/13 ↔ i=365/13 ∧ t=105/13) := by
  have a := solution_surface i t
  refine ⟨by nlinarith [sq_nonneg (i-t-20),sq_nonneg (t-105/13)],?_⟩
  constructor
  · intro h
    have e : (i-t-20)^2 = 0 := by nlinarith [sq_nonneg (i-t-20),sq_nonneg (t-105/13)]
    have f : (t-105/13)^2 = 0 := by nlinarith
    rw [sq_eq_zero_iff] at e f
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩; norm_num [photo]

theorem solution_saddle :
    heat 1 1 + heat (-1) (-1) > 2*heat 0 0 ∧
    heat 0 1 + heat 0 (-1) < 2*heat 0 0 := by norm_num [heat]

theorem solution_closure (d a b x y z w : ℝ) :
    (d+a*x+b*y)-(d+a*z+b*w) = a*(x-z)+b*(y-w) := by ring

theorem solution_printed (a b x y z w : ℝ) :
    (a*x+b*y-a*z-b*y) - (a*(x-z)+b*(y-w)) = b*(w-y) := by ring

theorem solution_counter :
    (0:ℝ)+(1:ℝ)*(1/2)-0-1*(1/2)=0 ∧ (1:ℝ)*(1/2-1/4)=1/4 := by norm_num

theorem solution_independent (d a b q : ℝ) (h : d+a+b=1) :
    d+a*q+b*q = d+(1-d)*q := by linear_combination q*h

end BioProblems.Proofs.PhototherapyGainGeometry
