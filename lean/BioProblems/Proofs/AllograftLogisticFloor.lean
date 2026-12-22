import BioProblems.Statements.AllograftLogisticFloor

noncomputable section
namespace BioProblems.Proofs.AllograftLogisticFloor
open BioProblems.Statements.AllograftLogisticFloor

theorem solution_monotone : StrictMono prob := by
  intro x y h
  unfold prob
  exact one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_right (Real.exp_lt_exp.mpr (neg_lt_neg h)) _)
theorem solution_boundary : prob (-Real.log 999)=1/1000 := by
  rw [prob,neg_neg, Real.exp_log (by norm_num)]
  norm_num
theorem solution_logit_floor (z : ℝ) : 1/1000 ≤ prob z ↔ -Real.log 999 ≤ z := by
  rw [← solution_boundary,solution_monotone.le_iff_le]
theorem solution_interval (a b l u : ℝ) (hl : 1/1000≤prob (score a b l))
    (hu : 1/1000≤prob (score a b u)) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    1/1000≤prob (score a b ((1-t)*l+t*u)) := by
  rw [solution_logit_floor] at hl hu ⊢
  unfold score at *
  nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hu ht]
theorem solution_fig7 : (0.0003:ℝ) < 1/1000 ∧ (0.00035:ℝ) < 1/1000 := by norm_num
theorem solution_corrected_endpoint (a b : ℝ) :
    1/1000 ≤ prob (score a b 300) ↔ (-Real.log 999-a)/300 ≤ b := by
  rw [solution_logit_floor,score]
  constructor <;> intro h <;> linarith
theorem solution_benefit (a b l u : ℝ) (h : l<u) :
    0<prob (score a b l)-prob (score a b u) ↔ b<0 := by
  rw [sub_pos,solution_monotone.lt_iff_lt,score,score,add_lt_add_iff_left]
  constructor
  · intro e
    by_contra! he
    exact (not_le_of_gt e) (mul_le_mul_of_nonneg_left h.le he)
  · exact fun hb => mul_lt_mul_of_neg_left h hb
theorem solution_interaction (a b c d x : ℝ) :
    prob (score a b x)=prob (score c d x) ↔ a-c+(b-d)*x=0 := by
  rw [solution_monotone.injective.eq_iff,score,score]
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.AllograftLogisticFloor
