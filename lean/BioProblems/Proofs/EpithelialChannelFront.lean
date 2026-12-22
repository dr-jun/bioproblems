import BioProblems.Statements.EpithelialChannelFront
open BioProblems.Statements.EpithelialChannelFront

namespace BioProblems.Proofs.EpithelialChannelFront

/- PMC13518239 · Eqs. (4)–(7), Fig. 1 and 1D channel boundary conditions · https://pmc.ncbi.nlm.nih.gov/articles/PMC13518239/ -/
theorem solution_roots (g r d : ℝ) (hg : 0 < g) :
    rate g r d = 0 ↔ r = 0 ∨ r = 1 ∨ r = d := by
  simp [rate, hg.ne', or_assoc, sub_eq_zero, eq_comm (a := (1 : ℝ)) (b := r)]

theorem solution_front (g r d : ℝ) :
    g*r*(1-r)*(1-2*r)/2 + rate g r d = g*(1-2*d)*r*(1-r)/2 := by
  unfold rate
  ring

theorem solution_solid_family (f a b y : ℝ) :
    stress f a y - stress f b y = a-b ∧ f + (-f) = 0 := by
  unfold stress
  constructor <;> ring

theorem solution_wall (g p k t d : ℝ) (hg : 0 < g) (hp : 0 < p) :
    (0 < g*(k*t/p-d-1) ↔ p*(1+d) < k*t) := by
  rw [mul_pos_iff_of_pos_left hg]
  have h : k*t/p-d-1 = k*t/p-(1+d) := by ring
  rw [h, sub_pos, lt_div_iff₀ hp, mul_comm (1+d)]

theorem solution_channel (e u a s : ℝ) (he : 0 < e) (hu : 0 < u)
    (ha : a^2 = 2*e/u) : u*(a^2*s/e)/2 = s := by
  rw [ha]
  field_simp

theorem solution_zero_drive (d g : ℝ) (hg : 0 < g) :
    (g*d < 0 ∧ g*(-d-1) < 0) ↔ -1 < d ∧ d < 0 := by
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor <;> nlinarith
  · rintro ⟨h₁,h₂⟩
    constructor <;> nlinarith

theorem solution_negative_offset :
    (-2 : ℝ) < 0 ∧ (1 : ℝ)*(-(-2)-1) > 0 := by norm_num

theorem solution_stability_window (d l f : ℝ) (hd : -1 < d) :
    (f*l < 1+d → f*l/2 < 1+d) ∧
    (2*(1+d) < f*l → 0 < f*l/2-d-1) := by
  constructor <;> intro h <;> nlinarith

end BioProblems.Proofs.EpithelialChannelFront
