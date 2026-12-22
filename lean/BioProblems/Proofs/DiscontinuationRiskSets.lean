import BioProblems.Statements.DiscontinuationRiskSets

namespace BioProblems.Proofs.DiscontinuationRiskSets

/- PMC6054909 · §§2–3, Assumptions 1–3, Definition 1, Theorem 1 (13)–(17) · https://pmc.ncbi.nlm.nih.gov/articles/PMC6054909/ -/
open BioProblems.Statements.DiscontinuationRiskSets

theorem solution_overlap (v t : ℝ) :
    (if v ≥ t then 1 else 0 : ℕ) + (if v ≤ t then 1 else 0) =
      1 + (if v=t then 1 else 0) := by
  rcases lt_trichotomy v t with h|h|h
  · simp [not_le.mpr h, h.le, h.ne]
  · simp [h]
  · simp [not_le.mpr h, h.le, h.ne']

theorem solution_partition (v t : ℝ) :
    (if v > t then 1 else 0 : ℕ) + (if v ≤ t then 1 else 0) = 1 := by
  by_cases h : v ≤ t
  · simp [h, not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem solution_extra (t : ℝ) (ht : 0 < t) : 0 < (1-surv (2*t))/2 := by
  have h : surv (2*t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

theorem solution_no_global_floor (ε : ℝ) (he : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ surv t < ε := by
  refine ⟨max 0 (1-Real.log ε), le_max_left _ _, ?_⟩
  unfold surv
  rw [← Real.lt_log_iff_exp_lt he]
  linarith [le_max_right (0:ℝ) (1-Real.log ε)]

theorem solution_reweight (k r x y : ℝ) (hk : 0 < k) (hr : 0 < r) :
    (r*k)*(x/(r*k))+k*(y/k)=x+y := by field_simp

theorem solution_cut (d a b : ℝ) (h : a ≤ b) :
    win d a b = 0 ↔ d ≤ a ∨ a=b := by
  unfold win
  rcases le_or_gt d a with hd|hd
  · rw [min_eq_left hd, min_eq_left (hd.trans h)]; simp [hd]
  · rw [min_eq_right hd.le, sub_eq_zero]
    rcases le_or_gt d b with hb|hb
    · rw [min_eq_left hb]; constructor <;> intro hh <;> grind
    · rw [min_eq_right hb.le]; grind

theorem solution_cut_error : (3:ℝ)>1 ∧ win 3 0 1 ≠ 0 ∧ win 3 0 1 = 1 := by
  norm_num [win]

theorem solution_telescope (d a b c : ℝ) : win d a b + win d b c = win d a c := by
  unfold win
  ring

theorem solution_excess_integrand (t : ℝ) :
    HasDerivAt (fun x : ℝ => (1-Real.exp (-(2*x)))/2) (Real.exp (-(2*t))) t := by
  have h := (((hasDerivAt_id' t).const_mul (2:ℝ)).neg.exp.const_sub (1:ℝ)).div_const (2:ℝ)
  have h' : HasDerivAt (fun x : ℝ => (1-Real.exp (-(2*x)))/2)
      (-(Real.exp (-(2*t)) * -(2 * 1)) / 2) t := h
  rw [show -(Real.exp (-(2*t)) * -(2 * 1)) / 2 = Real.exp (-(2*t)) by ring] at h'
  exact h'

theorem solution_shift_unidentified (a b r : ℝ) (hr : 0 < r) :
    a*r*(b/r)=a*b := by field_simp

end BioProblems.Proofs.DiscontinuationRiskSets
