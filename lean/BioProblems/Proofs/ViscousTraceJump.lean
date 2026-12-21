import BioProblems.Statements.ViscousTraceJump
open BioProblems.Statements.ViscousTraceJump

namespace BioProblems.Proofs.ViscousTraceJump

/- eq:plim, One dimensional traveling waves, eqtwpos, eqtwneg, Wxpos, Gex
   https://arxiv.org/src/1409.6007 -/

/-- a and b are the decay lengths sqrt ν and sqrt (ν+1). -/
theorem solution_matching (P a b W v J : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hs : b^2 = a^2+1) (hr : W = a*v) (hl : P-W = b*v)
    (hp : b^2*J = W+a^2*P) :
    v = speed P a b ∧ J = jump P a b := by
  have he : P = (a+b)*v := by linear_combination hl + hr
  have hg : 0 < a+b := by positivity
  constructor
  · unfold speed
    rw [he, mul_div_cancel_left₀ _ hg.ne']
  · unfold jump
    rw [eq_div_iff hb.ne']
    apply mul_left_cancel₀ hb.ne'
    rw [he] at hp ⊢
    linear_combination hp + hr - a*v*hs

theorem solution_viscous (P a b : ℝ) (hp : 0 < P) (ha : 0 < a) (hb : 0 < b) :
    0 < jump P a b ∧ 0 < speed P a b := by
  unfold jump speed
  constructor <;> positivity

theorem solution_elastic (P : ℝ) : jump P 0 1 = 0 ∧ speed P 0 1 = P := by
  simp [jump, speed]

theorem solution_orientation : occupied (-1) ∧ ¬ (0:ℝ) < -1 ∧ ¬ occupied 1 := by
  norm_num [occupied]

theorem solution_interior (P W J ν D : ℝ) (h : (ν+1)*D = W-P)
    (hj : (ν+1)*J = W+ν*P) (hn : 0 ≤ ν) :
    -D = P-J ∧ -ν*D + W = J := by
  have he : 0 < ν+1 := by linarith
  constructor
  · apply mul_left_cancel₀ he.ne'
    linear_combination -h + hj
  · apply mul_left_cancel₀ he.ne'
    linear_combination -ν*h - hj

end BioProblems.Proofs.ViscousTraceJump
