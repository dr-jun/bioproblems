import BioProblems.Statements.RepairExposureInvariance
open BioProblems.Statements.RepairExposureInvariance

namespace BioProblems.Proofs.RepairExposureInvariance

/- PMC11367615 · Eqs. (1)–(7), Simulation Conditions, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11367615/ -/
theorem solution_nuisance (f m x s d : ℝ) :
    normRate f m x s d = normRate f m x s 0 := by
  unfold normRate
  ring
theorem solution_telescope (x j : ℕ → ℝ) (d : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (j i-j (i+1)-d*x i) =
       j 0-j n-d*(∑ i ∈ Finset.range n, x i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,Finset.sum_range_succ]; ring
theorem solution_leak (a b x y : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hb : 0 < b)
    (hy : 0 < y) : -b*y-a*x < 0 ∧ (0:ℝ)-0=0 := by
  exact ⟨by nlinarith [mul_pos hb hy,mul_nonneg ha hx],by norm_num⟩
theorem solution_recover (d₁ d₂ t : ℝ) (ht : 0 < t)
    (h : Real.exp (-d₁*t)=Real.exp (-d₂*t)) : d₁=d₂ := by
  exact neg_injective (mul_right_cancel₀ ht.ne' (Real.exp_injective h))
theorem solution_pulse (g R E : ℝ) (hg : 0 < g) :
    R*E+g*(R*(1-E)/g)=R := by field_simp; ring

end BioProblems.Proofs.RepairExposureInvariance
