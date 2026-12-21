import BioProblems.Statements.AlopeciaHiddenPopulation
open BioProblems.Statements.AlopeciaHiddenPopulation

namespace BioProblems.Proofs.AlopeciaHiddenPopulation

/- PMC9979012, Methods Prevalence and Incidence, incidence cohort Table, Results by subgroup, Limitations · https://doi.org/10.1001/jamadermatol.2023.0002 -/
theorem solution_unrestricted (q p : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    Possible q p := ⟨q,q,hq,hq,by ring⟩

theorem solution_sharp (q p : ℝ) (hq : 0 ≤ q) (hp : 0 ≤ p) :
    Truthful q p ↔ q ≤ p := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact mul_le_of_le_one_left hp hs.2
  intro h
  rcases hp.eq_or_lt with z | z
  · exact ⟨0, by norm_num, by linarith⟩
  exact ⟨q/p, ⟨div_nonneg hq hp,(div_le_one z).2 h⟩, (div_mul_cancel₀ q z.ne').symm⟩

/-- For a subgroup of mass w and aggregate p these are necessary and sufficient,
including a subgroup of zero weight and a population with no complement. -/
theorem solution_group (w p x : ℝ) (hw : w ≤ 1) :
    (∃ y ∈ Set.Icc (0 : ℝ) 1, p = w*x+(1-w)*y) ↔ w*x ≤ p ∧ p ≤ w*x+1-w := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    constructor <;> nlinarith [hy.1,hy.2]
  rintro ⟨a,b⟩
  rcases hw.eq_or_lt with e | e
  · subst w; exact ⟨0,by norm_num,by linarith⟩
  have z : 0 < 1-w := by linarith
  refine ⟨(p-w*x)/(1-w), ⟨div_nonneg (by linarith) z.le, (div_le_one z).2 (by linarith)⟩, ?_⟩
  rw [mul_div_cancel₀ _ z.ne']
  ring

theorem solution_scale (r : ℝ) (hr : 0 < r) :
    r/1000 ≠ r/100000 ∧ (r/100)/1000 = r/100000 := by
  constructor
  · intro e; linarith
  · ring

theorem solution_opposite :
    Truthful (9146/10000000) (1/100) ∧ Truthful (9290/10000000) (1/200) ∧
    Truthful (9146/10000000) (1/200) ∧ Truthful (9290/10000000) (1/100) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact (solution_sharp _ _ (by norm_num) (by norm_num)).2 (by norm_num)

end BioProblems.Proofs.AlopeciaHiddenPopulation
