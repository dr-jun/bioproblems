import BioProblems.Statements.BufalinTracer
open BioProblems.Statements.BufalinTracer

namespace BioProblems.Proofs.BufalinTracer

/- PMC5238771 · Pharmacokinetic studies, Fig 4, Table 2 and two exponential fits · https://pmc-oa-opendata.s3.amazonaws.com/PMC5238771.1/PMC5238771.1.xml -/
theorem solution_area_gap (A B a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : a ≤ 1.0005) (g : b ≤ 0.0015) (u : 39.9825 ≤ A) (v : 1.2465 ≤ B) :
    851.4625 < area A B a b := by
  have h₁ : 39 < A/a := (lt_div_iff₀ ha).mpr (by linarith)
  have h₂ : 830 < B/b := (lt_div_iff₀ hb).mpr (by linarith)
  unfold area; linarith
theorem solution_rate_gap (a b u v q : ℝ) (ha : 0 < a)
    (h : a ≤ 1.0005) (g : b ≤ 0.0015) (hu : 0.0475 ≤ u)
    (hv : 0.9205 ≤ v) (hq : 0.0375 ≤ q) :
    a+b < u+v+q ∧ a*b < u*q := by
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left g ha.le,mul_le_mul_of_nonneg_right hu (show 0 ≤ q by linarith)]
theorem solution_positive_inverse (A B a b q : ℝ) (ha : b < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (hq : q*(A+B)=A*b+B*a) :
    let u := a*b/q
    let v := a+b-u-q
    0 < u ∧ 0 < v ∧ u*q=a*b ∧ (u+v)*(A+B)=a*A+b*B := by
  have hp := ha.trans' hb
  have hw : 0 < q := pos_of_mul_pos_left (hq.symm ▸ (show 0 < A*b+B*a by positivity) : 0 < q*(A+B)) (by positivity)
  dsimp
  have id : (a+b-a*b/q-q)*q*(A+B)^2 = A*B*(a-b)^2 := by
    have e : (a+b-a*b/q-q)*q = (a+b)*q-a*b-q*q := by field_simp
    rw [e]
    linear_combination ((a+b)*(A+B)-q*(A+B)-(A*b+B*a))*hq
  refine ⟨by positivity,?_,div_mul_cancel₀ _ hw.ne',?_⟩
  · have hd := sub_pos.mpr ha
    have hc : 0 < (a+b-a*b/q-q)*q*(A+B)^2 := id.symm ▸ (show 0 < A*B*(a-b)^2 by positivity)
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hc (by positivity)) hw.le
  · linear_combination -hq

end BioProblems.Proofs.BufalinTracer
