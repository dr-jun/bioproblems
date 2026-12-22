import BioProblems.Statements.CentrifugalPurity

noncomputable section
namespace BioProblems.Proofs.CentrifugalPurity
open BioProblems.Statements.CentrifugalPurity

theorem solution_order {x : ℝ} (hl : 0 < x) (hu : x < 1) :
    purity x 76 40 < purity x 85 18 := by
  unfold purity
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos hl (sub_pos.mpr hu)]

theorem solution_threshold {x a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : 0 ≤ x) (hu : x ≤ 1) :
    1/2 < purity x a b ↔ b/(a+b) < x := by
  have h : 0 < a*x+b*(1-x) := by
    rcases hl.eq_or_lt with e|g
    · subst x; simpa using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos ha g) (mul_nonneg hb.le (by linarith))
  unfold purity
  rw [lt_div_iff₀ h,div_lt_iff₀ (by positivity : 0 < a+b)]
  constructor <;> intro he <;> linarith

theorem solution_endpoints :
    purity 0 76 40 = 0 ∧ purity 0 85 18 = 0 ∧
    purity 1 76 40 = 1 ∧ purity 1 85 18 = 1 ∧
    purity (1/100) 85 18 < 1/20 := by norm_num [purity]

theorem solution_drag {r d m u w : ℝ} (hu : 0 < u) :
    4*r*d^2/(3*m*((24/u)*(1+0.15*w))*u) = response r d m w := by
  unfold response
  have h : 3*m*(24/u*(1+0.15*w))*u = 4*(18*m*(1+3/20*w)) := by
    field_simp
    ring
  rw [h,show 4*r*d^2=4*(r*d^2) by ring,mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]

theorem solution_zero_slip (r d m : ℝ) : response r d m 0 = r*d^2/(18*m) := by
  simp [response]

end BioProblems.Proofs.CentrifugalPurity
