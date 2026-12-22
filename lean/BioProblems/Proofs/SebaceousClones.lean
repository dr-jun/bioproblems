import BioProblems.Statements.SebaceousClones

namespace BioProblems.Proofs.SebaceousClones
open BioProblems.Statements.SebaceousClones

theorem solution_printed_drift (p L : ℝ) (h : 0 < L) :
    L * jump p 1 1 = L ∧ L * jump p 1 1 ≠ 0 := by
  have e : jump p 1 1 = 1 := by unfold jump; ring
  simp [e, h.ne']

theorem solution_generator (p x y a b : ℝ) :
    p*(x*x*a-b) + (1-p)*(y*a-b) = jump p x y * a - b := by
  unfold jump
  ring

theorem solution_conservation (p w : ℝ) : w * (jump p 1 1 - 1) = 0 := by
  unfold jump
  ring

theorem solution_critical (u z : ℝ) (hu : 0 ≤ u) (hz : z ≤ 1) :
    let d := 1+u*(1-z)
    1-(1-z)/d = u/(1+u) + z/((1+u)*d) ∧
    (1+u)*(1-u/(1+u)) = 1 ∧ (1-z)^2/d^2 = ((1-(1-z)/d)-1)^2 := by
  have hd : 0 < 1+u*(1-z) := by nlinarith
  have h : 0 < 1+u := by linarith
  dsimp
  constructor
  · generalize he : 1+u*(1-z) = d at hd ⊢
    field_simp
    rw [← he]
    ring
  constructor
  · field_simp
    ring
  · rw [← div_pow, show 1 - (1-z)/(1+u*(1-z)) - 1 = -((1-z)/(1+u*(1-z))) by ring, neg_sq]

theorem solution_identifiability (x y : ℝ) :
    let g := fun a b : ℝ => (a-1)*(b-1)*(a-b)^2
    g x 1 = 0 ∧ g 1 y = 0 ∧ g x x = 0 ∧ g 2 3 ≠ 0 ∧ g x y = g y x := by
  dsimp
  norm_num
  ring

theorem solution_neutral_replacement (a b n r : ℝ) :
    r*(n+1)+(1-2*r)*n+r*(n-1)=n ∧
    a*(1-b) - b*(1-a) = a-b ∧ a*(1-b) - b*(1-a) + (b*(1-a)-a*(1-b)) = 0 := by
  constructor
  · ring
  constructor <;> ring

theorem solution_founder_variance (m v : ℝ) (h : 0 < m) :
    11*v/(11*m)^2 = (v/m^2)/11 := by field_simp

end BioProblems.Proofs.SebaceousClones
