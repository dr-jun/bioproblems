import BioProblems.Statements.MatchedCoxCensoring
open BioProblems.Statements.MatchedCoxCensoring

namespace BioProblems.Proofs.MatchedCoxCensoring

/- arXiv:1911.12430 · Causal PH model, Assumptions 1–3, partial score, Theorems 1–2 and Supplement S1 · https://arxiv.org/abs/1911.12430 -/
theorem solution_censor_law (p r : ℝ) (hp : 0 < p) (hu : p ≤ 2/5)
    (hr : 0 ≤ r) (hv : r ≤ 1/2) :
    0 ≤ compensator p r ∧ compensator p r ≤ 1 ∧
    p*r+(1-p)*compensator p r = 1/4 := by
  have h : 0 < 1-p := by linarith
  unfold compensator
  refine ⟨div_nonneg (by nlinarith) h.le, (div_le_iff₀ h).mpr (by nlinarith), ?_⟩
  field_simp
  ring

theorem solution_common_data (t : ℝ) (ht : 0 ≤ t) (he : t < 1) :
    0 ≤ (1-t)/2 ∧ (1-t)/2 ≤ 1/2 ∧ 1*((1-t)/2) = (2*(1-t))*(1/4) ∧
    (2*(1-t))/(1-t)^2 = 2*(1/(1-t)) ∧ (1-t)/4 = 1*((1-t)/4) := by
  have h : 0 < 1-t := by linarith
  refine ⟨by linarith, by linarith, by ring, ?_, by ring⟩
  field_simp

theorem solution_wrong_root (t a : ℝ) (h : t < 1) :
    (1-t)/2*(1-t) - a*((1-t)^2/4) = 0 ↔ a = 2 := by
  rw [show (1-t)/2*(1-t)-a*((1-t)^2/4) = (2-a)*((1-t)^2/4) by ring]
  have hn : 0 < (1-t)^2/4 := by have := sub_pos.mpr h; positivity
  rw [mul_eq_zero, or_iff_left hn.ne', sub_eq_zero, eq_comm]

theorem solution_incompatible (a b : ℝ) (ha : 1/2 < a) (hb : 1/2 < b)
    (hd : a+b ≤ 1) : False := by linarith

theorem solution_index_error :
    risk 1 1 0 = 1/2 ∧ risk 2 1 0 = 2/3 ∧ 1 / risk 2 1 0 ≠ 2/3 := by
  norm_num [risk]

theorem solution_derivative (a c b : ℝ) (ha : 0 < a) (hc : 0 < c) :
    HasDerivAt (fun x => 1 - risk a c x)
      (-(a * Real.exp b * c)/(c+a*Real.exp b)^2) b ∧
    -(a * Real.exp b * c)/(c+a*Real.exp b)^2 < 0 := by
  have h := (Real.hasDerivAt_exp b).const_mul a
  refine ⟨?_, div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)⟩
  unfold risk
  convert! (h.div (h.const_add c) (by positivity)).const_sub 1 using 1
  ring

theorem solution_disjoint (x : ℝ) :
    ¬ (|x-1| < 1/3 ∧ |x-2| < 1/3) := by
  simp only [abs_lt]
  intro h
  linarith

theorem solution_score_bias (t : ℝ) (h : t < 1) :
    0 < (1-t)/2*(1-t) - 1*((1-t)^2/4) := by
  nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

end BioProblems.Proofs.MatchedCoxCensoring
