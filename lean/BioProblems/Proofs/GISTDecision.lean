import BioProblems.Statements.GISTDecision

open BioProblems.Statements.GISTDecision

/- TrackBNine · Eqs. 1–16 and Table 2
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6542538.1/PMC6542538.1.xml -/
namespace BioProblems.Proofs.GISTDecision
noncomputable section

theorem solution_complete_record_ambiguity (q a m r d e f w : ℝ) :
    drift q a m 0 r d e w = drift q a m 0 r (d+1) e w ∧
    drift q a m 0 0 d e w = drift q a m 0 0 d f w := by
  simp [drift]

theorem solution_blind (q a m p r d e f : ℝ) :
    drift q a m p r d e 0 = drift q a m p r d f 0 := by
  simp [drift]

theorem solution_slope (q a m p r d e : ℝ) :
    drift q a m p r d e 0 - drift q a m p r d e 1 = gain a m p r d e := by
  unfold drift gain
  ring

theorem solution_indistinguishable (q a m p r d : ℝ) (ha : 0 ≤ a) (hm : 0 < m)
    (hp : 0 < p) (hr : 0 < r) (hd : 0 < d) :
    ∃ e f : ℝ, 0 < e ∧ 0 < f ∧
    drift q a m p r d e 0 = drift q a m p r d f 0 ∧
    gain a m p r d e < 0 ∧ 0 < gain a m p r d f := by
  refine ⟨d*p/(2*(p+r)),d,by positivity,hd,solution_blind ..,?_,?_⟩
  · unfold gain
    apply mul_neg_of_pos_of_neg (by positivity)
    field_simp
    nlinarith
  · unfold gain
    apply mul_pos (by positivity)
    nlinarith

theorem solution_weighted_residual (a p : ℝ) (ha : 0 < a) :
    ((a-p)/a)^2 = (a-p)^2/a^2 ∧
    (((a-p)/a)^2 = (a-p)^2 ↔ a = 1 ∨ p = a) := by
  rw [div_pow]
  refine ⟨rfl, ?_⟩
  rw [div_eq_iff (by positivity : a^2 ≠ 0)]
  constructor
  · intro h
    have hh : (a-p)^2*(a^2-1) = 0 := by linarith
    rcases mul_eq_zero.mp hh with he|he
    · right
      nlinarith
    · left
      nlinarith
  · rintro (rfl|rfl) <;> simp

theorem solution_variant_five (m d : ℝ) (hd : 0 < d) :
    d*(0+m) < d*(1+m) := by nlinarith

theorem solution_switch_order (T s lo hi : ℝ) (hs : 0 ≤ s) (ht : s ≤ T)
    (hlo : lo < 0) (hhi : 0 < hi) :
    lo*T ≤ lo*s ∧ 0 ≤ hi*s := by constructor <;> nlinarith

end
end BioProblems.Proofs.GISTDecision
