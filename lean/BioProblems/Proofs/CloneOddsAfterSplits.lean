import BioProblems.Statements.CloneOddsAfterSplits
open BioProblems.Statements.CloneOddsAfterSplits

namespace BioProblems.Proofs.CloneOddsAfterSplits

/- PMC6612866 · Sections 2.1–2.3, Eqs. 1–13, Proposition 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6612866/ -/
theorem solution_relative_flow (a b m x y : ℝ) (hy : y ≠ 0) :
    ((a-m)*x*y - x*((b-m)*y))/y^2 = (a-b)*(x/y) := by
  field_simp
  ring

theorem solution_retention (e g c p target : ℝ) (he : 0 < e) (h : e < 1)
    (hc : 0 < c) (hp : 0 < p) :
    odds e g c p = target ↔ g = target*(1-e)*p/(e*c) := by
  unfold odds
  have hn : 0 < 1-e := by linarith
  field_simp

theorem solution_sibling_example :
    odds (1/100) 99 1 (99/100) = 100/99 ∧
    odds (1/100) (99*99/100) 1 (99/100) = 1 := by
  norm_num [odds]


/-- Negative Hessian in a direction, as pairwise contrast. -/
theorem solution_information {ι : Type} [Fintype ι] (w z : ι → ℝ)
    (hw : ∑ i, w i = 1) :
    ∑ i, ∑ j, w i * w j * (z i-z j)^2 =
      2 * ((∑ i, w i * (z i)^2) - (∑ i, w i * z i)^2) := by
  have inner (i : ι) : ∑ j, w i * w j * (z i-z j)^2 =
      w i * (z i)^2 - 2*(w i*z i)*(∑ j, w j*z j) + w i*(∑ j, w j*(z j)^2) := by
    calc
      _ = ∑ j, (w i * (z i)^2 * w j - 2*(w i*z i)*(w j*z j) + w i*(w j*(z j)^2)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, mul_one]
  simp_rw [inner]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_mul, hw]
  ring

/-- Raising a proposed rate by changing the count mean can beat the mean fit:
at mean one the score of the Poisson mass with respect to the mean vanishes,
but for a noninteger mean the integer-time mode changes. -/
theorem solution_poisson_gain {p : ℝ} (hp : 0 < p) :
    (p * ((3/2:ℝ)^2 / 2)) < p * (3/2) := by linarith

theorem solution_split_balance (e a b : ℝ) :
    (1-e)*a + e*a + b = a+b := by ring

theorem solution_time_support :
    ¬ ∃ d : ℕ, (d : ℝ) = 1/(2:ℝ) := by
  rintro ⟨d,hd⟩
  have h : (2:ℝ)*d = 1 := by linarith
  norm_cast at h
  omega

end BioProblems.Proofs.CloneOddsAfterSplits
