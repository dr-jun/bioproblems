import BioProblems.Statements.SirolimusScalingAudit
open BioProblems.Statements.SirolimusScalingAudit

namespace BioProblems.Proofs.SirolimusScalingAudit

/- PMC3660960 · Pharmacokinetic analysis, Statistical analysis, Table 2 and Figure 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3660960/ -/
theorem solution_threshold (q k : ℝ) (hq : q < 1) (hk : 0 ≤ k) :
    (k < score q ↔ k/(42+k) < q) ∧ (score q = k ↔ q = k/(42+k)) := by
  have h := sub_pos.mpr hq
  unfold score
  rw [lt_div_iff₀ h,div_lt_iff₀ (by positivity),div_eq_iff h.ne',eq_div_iff (by positivity)]
  constructor <;> constructor <;> intro hn <;> linarith

theorem solution_round (q : ℝ) (hl : 0.245 ≤ q) (hu : q < 1) :
    13.6 < score q := by
  rw [(solution_threshold q 13.6 hu (by norm_num)).1]
  linarith

theorem solution_correlation (q : ℝ) (hq : q < 1) :
    score q/(42+score q)=q := by
  have h := sub_pos.mpr hq
  have ha : 42 + score q = 42/(1-q) := by unfold score; field_simp; ring
  rw [ha]
  unfold score
  field_simp

theorem solution_reference (c s a b : ℝ) (hs : 0 < s) (ha : 0 < a) :
    scaled (scaled c s a) a b = scaled c s b ∧
    scaled (c*s^3) s a = c*a^3 ∧ (c*s^3)/s^4=c/s := by
  unfold scaled
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem solution_not_equal (c s a : ℝ) (hc : 0 < c) (hs : 0 < s) (ha : 0 < a) :
    scaled c s a = c*(a/s)^4 ↔ s = a := by
  unfold scaled
  rw [show (a/s)^4=(a/s)^3*(a/s) by ring,← mul_assoc]
  have h : 0 < c*(a/s)^3 := by positivity
  rw [eq_comm,mul_eq_left₀ h.ne',div_eq_one_iff_eq hs.ne',eq_comm]

theorem solution_label : score 0.25 = 14 ∧ (11.8:ℝ)/70 = 59/350 := by norm_num [score]

end BioProblems.Proofs.SirolimusScalingAudit
