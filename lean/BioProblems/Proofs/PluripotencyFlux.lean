import BioProblems.Statements.PluripotencyFlux
open BioProblems.Statements.PluripotencyFlux

/- Methods, Calculation of population properties based on strongly connected components, four displays.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5787708.1/PMC5787708.1.xml -/
namespace BioProblems.Proofs.PluripotencyFlux
noncomputable section

theorem solution_printed : (2:ℝ)/3 + 1/2 ≠ 1 ∧ (1:ℝ)/3 + 1/2 ≠ 1 := by norm_num

theorem solution_columns {ι : Type} [Fintype ι] (f : ι → ι → ℝ) (j : ι)
    (h : 0 < total f j) : ∑ i, f i j/total f j = 1 := by
  rw [← Finset.sum_div]
  exact div_self h.ne'

theorem solution_conservation {ι : Type} [Fintype ι] (f : ι → ι → ℝ)
    (v : ι → ℝ) (h : ∀ j, 0 < total f j) :
    ∑ i, ∑ j, f i j/total f j * v j = ∑ j, v j := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, solution_columns f _ (h _), one_mul]

theorem solution_retention {ι : Type} [Fintype ι] (v r : ι → ℝ)
    (h : ∑ i, v i = 1) (p : ∀ i, 0 ≤ v i) (q : ∀ i, r i ≤ 1) :
    (∑ i, v i * r i) = 1 ↔ ∀ i, 0 < v i → r i = 1 := by
  have e : ∑ i, v i*(1-r i) = 1 - ∑ i, v i*r i := by
    simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,h]
  have w : ∀ i ∈ Finset.univ, 0 ≤ v i*(1-r i) :=
    fun i _ => mul_nonneg (p i) (sub_nonneg.mpr (q i))
  constructor
  · intro a i hi
    rw [a,sub_self] at e
    have z := (Finset.sum_eq_zero_iff_of_nonneg w).mp e i (Finset.mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hi.ne')).symm
  · intro a
    have g : ∀ i, v i * r i = v i := by
      intro i
      rcases (p i).eq_or_lt with hi | hi
      · simp [← hi]
      · rw [a i hi,mul_one]
    simp_rw [g,h]

end
end BioProblems.Proofs.PluripotencyFlux
