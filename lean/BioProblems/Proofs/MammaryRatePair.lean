import BioProblems.Statements.MammaryRatePair

open BioProblems.Statements.MammaryRatePair

namespace BioProblems.Proofs.MammaryRatePair

noncomputable section

/- PMC4632194 · 10.1038/ncomms9487
   Calculation of cell division kinetics, displays FD1–FD2, Table 2. -/
theorem solution_symmetry (a b t h : ℝ) (ha : 0 < a) (hb : 0 < b) :
    unlabelled a b t = unlabelled b a t ∧ pulse a b h = pulse b a h := by
  unfold unlabelled pulse fraction
  rw [add_comm b a]
  constructor <;> field_simp
  ring

theorem solution_counterexample (t h : ℝ) :
    unlabelled 1 3 t = unlabelled 3 1 t ∧ pulse 1 3 h = pulse 3 1 h ∧
      fraction 1 3 ≠ fraction 3 1 := by
  obtain ⟨u,v⟩ := solution_symmetry 1 3 t h (by norm_num) (by norm_num)
  exact ⟨u,v,by norm_num [fraction]⟩

theorem solution_decay (a b t : ℝ) :
    HasDerivAt (unlabelled a b) (-falling a b t) t := by
  unfold unlabelled falling
  convert ((((hasDerivAt_id' t).const_mul (-a)).exp.const_mul (fraction a b)).add
    (((hasDerivAt_id' t).const_mul (-b)).exp.const_mul (1-fraction a b))) using 1 <;>
    first | rfl | ring

theorem solution_redundancy (a b h : ℝ) (ha : 0 < a) (hb : 0 < b) :
    falling a b 0 = initialLoss a b ∧ pulse a b h = h*initialLoss a b := by
  simp only [falling, mul_zero, Real.exp_zero, pulse, fraction, initialLoss]
  constructor <;> field_simp
  ring

theorem solution_second (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (falling a b) (-(a*b)) 0 := by
  unfold falling
  have hd := ((((hasDerivAt_id' (0:ℝ)).const_mul (-a)).exp.const_mul (fraction a b*a)).add
    (((hasDerivAt_id' (0:ℝ)).const_mul (-b)).exp.const_mul ((1-fraction a b)*b)))
  convert hd using 1 <;> first | rfl | (simp only [mul_zero, Real.exp_zero, fraction]; field_simp; ring)

/-- Two initial derivatives determine the unordered pair, even at a repeated root. -/
theorem solution_unordered (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : initialLoss a b = initialLoss c d) (hp : a*b = c*d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold initialLoss at hs
  rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc 2 a b, hp, mul_assoc 2 c d] at hs
  have he := mul_left_cancel₀ (show 2*(c*d) ≠ 0 by positivity) hs
  have hz : (a-c)*(a-d) = 0 := by linear_combination -hp - a*he
  rcases mul_eq_zero.mp hz with h|h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem solution_extra_label (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a = initialLoss a b/(2*fraction a b) ∧ b = initialLoss a b/(2*(1-fraction a b)) := by
  have he : 1-fraction a b = a/(a+b) := by
    unfold fraction
    field_simp
    ring
  rw [he]
  unfold initialLoss fraction
  constructor <;> field_simp

end

end BioProblems.Proofs.MammaryRatePair
