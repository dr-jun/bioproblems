import BioProblems.Statements.HepaticFractionChoice
open BioProblems.Statements.HepaticFractionChoice

namespace BioProblems.Proofs.HepaticFractionChoice

/- PMC8058965, Calculated values, Table 1, Fig 1a, recommendations for 3–5 fractions · https://doi.org/10.1186/s13014-021-01778-6 -/
theorem solution_identity (d n : ℝ) : 5*bed d n = 6*eqd d n := by unfold bed eqd; ring

theorem solution_gap :
    ∃ d : ℝ, 0 < d ∧ eqd d 4 = 74 ∧ bed d 4 < 100 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 247 by norm_num)
  have k := Real.sqrt_nonneg (247 : ℝ)
  refine ⟨Real.sqrt 247-5, by nlinarith, ?_, ?_⟩
  · unfold eqd; nlinarith
  · unfold bed; nlinarith

theorem solution_partition (d n : ℝ) :
    (bed d n ≥ 100 ∧ ¬ eqd d n < 74) ∨
    (bed d n < 100 ∧ eqd d n ≥ 74) ∨
    (bed d n < 100 ∧ eqd d n < 74) := by
  have e := solution_identity d n
  rcases le_or_gt 100 (bed d n) with h|h
  · exact Or.inl ⟨h,by linarith⟩
  rcases le_or_gt 74 (eqd d n) with a|a
  · exact Or.inr (Or.inl ⟨h,a⟩)
  · exact Or.inr (Or.inr ⟨h,a⟩)

theorem solution_rank_reversal (w v p q : ℝ) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (h : w+v < 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    survival w p 0 < survival v q 1 ∧ survival v q 0 < survival w p 1 := by
  unfold survival
  constructor <;> nlinarith [hp.1,hp.2,hq.1,hq.2]

end BioProblems.Proofs.HepaticFractionChoice
