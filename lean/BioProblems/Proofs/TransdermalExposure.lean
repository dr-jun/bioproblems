import BioProblems.Statements.TransdermalExposure

namespace BioProblems.Proofs.TransdermalExposure
open BioProblems.Statements.TransdermalExposure

theorem solution_residence (A B a b : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hl : 0 < b) (h : b < a) : 1/a < mrt A B a b ∧ mrt A B a b < 1/b := by
  have h0 := hl.trans h
  unfold mrt auc
  have h1 : 0 < A/a+B/b := by positivity
  rw [lt_div_iff₀ h1, div_lt_iff₀ h1]
  constructor
  · field_simp
    nlinarith [mul_pos (mul_pos hb h0) (sub_pos.mpr h)]
  · field_simp
    nlinarith [mul_pos (mul_pos ha hl) (sub_pos.mpr h)]

theorem solution_recover (A B a b E c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : b < a) (he : auc A B a b = E) (hc : A+B=c) :
    A = (a*c-a*b*E)/(a-b) ∧ B=(a*b*E-b*c)/(a-b) := by
  subst E c
  unfold auc
  have h0 := sub_pos.mpr h
  constructor <;> field_simp <;> ring

theorem solution_origin_gap (A B c : ℝ) (ha : A ≤ 41.525) (hb : B ≤ 2.325)
    (hc : 122.855 ≤ c) : 79 < c-(A+B) := by linarith

theorem solution_clearance (F c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    (F/d)/(1/c) = F*c/d := by field_simp

theorem solution_confounding (F c d r : ℝ) (hr : 0 < r) (hd : 0 < d) :
    (r*F)*c/(r*d) = F*c/d := by field_simp

end BioProblems.Proofs.TransdermalExposure
