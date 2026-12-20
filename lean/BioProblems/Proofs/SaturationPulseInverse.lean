import BioProblems.Statements.SaturationPulseInverse
open BioProblems.Statements.SaturationPulseInverse

namespace BioProblems.Proofs.SaturationPulseInverse

/- Sunassee et al., (1), fraction update immediately after (1), alpha/beta constraint, (2) and Bayesian fitting.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7081883.1/PMC7081883.1.xml -/

theorem solution_pulse_pair {a b c d x y : ℝ} (hne : x ≠ y)
    (hx : Loss a b x=Loss c d x) (hy : Loss a b y=Loss c d y) :
    a=c ∧ b=d := by
  unfold Loss at hx hy
  have h : (b-d)*(x-y)=0 := by linear_combination hy - hx
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne))
  exact ⟨by rw [hb] at hx; linarith,hb⟩

theorem solution_preserves {K g x : ℝ} (hx : 0 < x) (hk : x ≤ K)
    (hg : 0 ≤ g) (hu : g < 1) : 0 < Jump K g x ∧ Jump K g x ≤ x := by
  have ht := hx.trans_le hk
  have ha := div_nonneg hx.le ht.le
  have hb := (div_le_one ht).mpr hk
  unfold Jump
  constructor
  · nlinarith [mul_nonneg (mul_nonneg hg hx.le) ha, mul_pos (sub_pos.mpr hu) hx]
  · exact sub_le_self _ (mul_nonneg (mul_nonneg hg hx.le) (sub_nonneg.mpr hb))

theorem solution_single_pulse :
    Jump 2 (1/2) 1=Jump 3 (3/8) 1 := by norm_num [Jump]

theorem solution_aic_rank {x y : ℝ} (hx : 0 < x) (h : x < y) (k n : ℝ) (hn : 0 < n) :
    2*k-2*Real.log y < 2*k-2*Real.log x ∧
    2*k+n*Real.log x < 2*k+n*Real.log y := by
  have he := Real.log_lt_log hx h
  exact ⟨by linarith,add_lt_add_right (mul_lt_mul_of_pos_left he hn) _⟩

end BioProblems.Proofs.SaturationPulseInverse
