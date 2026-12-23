import BioProblems.Statements.CaudalMonotoneLevels
open BioProblems.Statements.CaudalMonotoneLevels

namespace BioProblems.Proofs.CaudalMonotoneLevels

/- PMC8448308 · Statistical analysis, Table 2 and Fig. 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8448308/ -/
theorem solution_isotonic (a b c d x y z t p q r s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hu : rising p q r s) :
    (rising x y z t ∧
      ∀ i j k l, rising i j k l →
        loss a b c d x y z t p q r s ≤ loss a b c d i j k l p q r s)
     ↔ x=p ∧ y=q ∧ z=r ∧ t=s := by
  constructor
  · intro h
    have h0 := h.2 p q r s hu
    simp only [loss,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,add_zero] at h0
    have h1 : 0 ≤ a*(x-p)^2 := by positivity
    have h2 : 0 ≤ b*(y-q)^2 := by positivity
    have h3 : 0 ≤ c*(z-r)^2 := by positivity
    have h4 : 0 ≤ d*(t-s)^2 := by positivity
    refine ⟨?_,?_,?_,?_⟩
    · by_contra he
      linarith [mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr he))]
    · by_contra he
      linarith [mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr he))]
    · by_contra he
      linarith [mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr he))]
    · by_contra he
      linarith [mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr he))]
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨hu,?_⟩
    intro i j k l _
    simp [loss]
    positivity

theorem solution_fits :
    rising (1/2) (6/8) (18/20) (20/20) ∧ rising (5/7) (11/13) (17/19) (12/12) ∧
    (18:ℝ)/20 = 9/10 ∧ (17:ℝ)/19 < 9/10 := by norm_num [rising]

theorem solution_first (p q r x u : ℝ) (_hp : p ≤ q) (hq : q ≤ r)
    (hr : r ≤ u) (hx : 0 ≤ x) (hx' : x < 1) (h : p < r) :
    (1-x)*p + x*q < u := by
  nlinarith [mul_pos (sub_pos.mpr hx') (sub_pos.mpr h),mul_le_mul_of_nonneg_left hq hx]

theorem solution_segment (p u x : ℝ) (hp : p < 1) (hu : p ≤ u) (hu' : u ≤ 1) :
    lastPiece p u x ↔ x = 35/100+(u-p)/20/(1-p) := by
  rw [show x = 35/100+(u-p)/20/(1-p) ↔ x-35/100 = (u-p)/20/(1-p) by
    constructor <;> intro h <;> linarith,eq_div_iff (sub_pos.mpr hp).ne']
  constructor
  · exact fun h => h.2.2
  · intro h
    refine ⟨?_,?_,h⟩
    · by_contra! h1
      nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h1) (sub_pos.mpr hp)]
    · by_contra! h1
      nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr hp)]

theorem solution_targets (x : ℝ) :
    (lastPiece (18/20) (9/10) x ↔ x=35/100) ∧
    (lastPiece (17/19) (9/10) x ↔ x=141/400) ∧
    (lastPiece (18/20) (95/100) x ↔ x=375/1000) ∧
    (lastPiece (17/19) (95/100) x ↔ x=37625/100000) ∧
    (lastPiece (18/20) (99/100) x ↔ x=395/1000) ∧
    (lastPiece (17/19) (99/100) x ↔ x=39525/100000) := by
  simp only [lastPiece]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> constructor
  all_goals first | (intro h; linarith) | (rintro rfl; norm_num)

end BioProblems.Proofs.CaudalMonotoneLevels
