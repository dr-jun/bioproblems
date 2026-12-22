import BioProblems.Statements.StratifiedStrategyGLR
open BioProblems.Statements.StratifiedStrategyGLR

namespace BioProblems.Proofs.StratifiedStrategyGLR

/- PMC4296980 · Intersection and enriched nulls (1)–(3), GLR (4)–(8), adaptive randomisation (9)–(10) · https://pmc.ncbi.nlm.nih.gov/articles/PMC4296980/ -/
theorem solution_strict_inclusion {ι : Type} [Fintype ι] (r n w : ι → ℝ)
    (he : ∀ i, r i = n i) : ∑ i, w i * (r i - n i) = 0 := by simp [he]

theorem solution_strategy_gap :
    (1/2:ℝ)*(3/4-1/4)+1/2*(1/4-3/4)=0 ∧
    (1/2:ℝ)*(3/4-1/4)+1/2*(3/4-1/4)>0 := by norm_num

theorem solution_pool (n m p q u : ℝ) (h : (n+m)*u=n*p+m*q) :
    (n+m)*(n*(p-u)^2+m*(q-u)^2) = n*m*(p-q)^2 := by
  linear_combination ((n+m)*u-n*p-m*q)*h

theorem solution_chi_cutoff {F : ℝ → ℝ} (hs : ∀ x, F (-x) = 1-F x)
    {x a : ℝ} (hx : F x=1-a) : F x-F (-x) = 1-2*a := by
  rw [hs, hx]
  ring

theorem solution_printed_mismatch :
    (1:ℝ)-2*(1/40) ≠ 1-1/40 ∧ (1:ℝ)-2*(1/40) = 19/20 := by norm_num

theorem solution_floor {ι : Type} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (e : ℝ)
    (he : Fintype.card ι * e ≤ 1) :
    (∀ i, e ≤ e + (1-Fintype.card ι * e)*w i) ∧
    ∑ i, (e + (1-Fintype.card ι * e)*w i) = 1 := by
  constructor
  · intro i
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr he) (hw i))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    simp

end BioProblems.Proofs.StratifiedStrategyGLR
