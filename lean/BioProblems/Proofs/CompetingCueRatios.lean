import BioProblems.Statements.CompetingCueRatios

namespace BioProblems.Proofs.CompetingCueRatios
open BioProblems.Statements.CompetingCueRatios

theorem solution_boundary (e h n b : ℝ) (he : 0 < e) (hh : 0 ≤ h) :
    b*e^2 < autoScore e h n ↔ b*h < (n-b)*e := by
  unfold autoScore
  rw [lt_div_iff₀ (by linarith : 0 < e+h)]
  have hp : b*h < (n-b)*e ↔ e^2*(b*h) < e^2*((n-b)*e) :=
    (mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero he.ne')).symm
  rw [hp]
  constructor <;> intro q <;> linarith

theorem solution_tie (e h n b : ℝ) (he : 0 < e) (hh : 0 ≤ h) :
    autoScore e h n=b*e^2 ↔ (n-b)*e=b*h := by
  unfold autoScore
  rw [div_eq_iff (by linarith : e+h ≠ 0)]
  have hp : (n-b)*e=b*h ↔ e^2*((n-b)*e) = e^2*(b*h) :=
    (mul_right_inj' (sq_pos_of_ne_zero he.ne').ne').symm
  rw [hp]
  constructor <;> intro q <;> linarith

theorem solution_switch (e h n b : ℝ) (he : 0 < e) (hh : 0 ≤ h) (hn : b < n) :
    b*e^2 < autoScore e h n ↔ b*h/(n-b) < e := by
  rw [solution_boundary e h n b he hh,div_lt_iff₀ (sub_pos.mpr hn),mul_comm e]

theorem solution_no_switch (e h n b : ℝ) (he : 0 < e) (hh : 0 ≤ h)
    (hb : 0 ≤ b) (hn : n ≤ b) : autoScore e h n ≤ b*e^2 := by
  rw [← not_lt,solution_boundary e h n b he hh]
  exact not_lt.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) he.le).trans
    (mul_nonneg hb hh))

theorem solution_external (g d a c t q : ℝ) (hc : 0 < c) (ht : 0 < t) :
    q*t < g^2*d*a^3*t/c ↔ q*c < g^2*d*a^3 := by
  rw [lt_div_iff₀ hc,mul_right_comm q t c,mul_lt_mul_iff_left₀ ht]

theorem solution_prefactor : (1:ℝ)<3/2 ∧ (1/2:ℝ)^2*(3/2)<1 := by norm_num

theorem solution_robust (P Q a b L H : ℝ) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (ha : L ≤ a) (hb : b ≤ H) (h : H*Q < L*P) : b*Q < a*P :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb hq)
    (lt_of_lt_of_le h (mul_le_mul_of_nonneg_right ha hp))

theorem solution_straddle (P Q L H : ℝ) (h : L*P < H*Q) (j : L*Q < H*P) :
    ∃ a b c d : ℝ, (a=L ∧ b=H ∧ c=H ∧ d=L) ∧ a*P < b*Q ∧ d*Q < c*P :=
  ⟨L,H,H,L,⟨rfl,rfl,rfl,rfl⟩,h,j⟩

end BioProblems.Proofs.CompetingCueRatios
