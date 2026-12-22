import BioProblems.Statements.DensitySwitchAllee
open BioProblems.Statements.DensitySwitchAllee

namespace BioProblems.Proofs.DensitySwitchAllee

/- PMC4559422 · Eqs. (1)–(6), Fig. 2 and Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4559422/ -/
theorem solution_bound (x : ℝ) (hx : x ≤ 1) :
    net 100 (999/1000) x < 1/100 := by
  unfold net rest
  have h := Real.add_one_le_exp (2*100*(999/1000-x))
  rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith
theorem solution_failure :
    rest 100 (999/1000) 0 < 1/100 ∧
    ¬ ∃ x : ℝ, 0 < x ∧ x < 1 ∧ net 100 (999/1000) x = 1/100 := by
  refine ⟨by simpa [net] using solution_bound 0 zero_le_one, ?_⟩
  rintro ⟨x,_,h,e⟩
  exact (solution_bound x h.le).ne e
theorem solution_threshold (k t d m : ℝ) (hm : 0 < m) (hu : m < 1)
    (h : net k t 0 < d) (hg : d < net k t m) (hd : 0 < d) :
    ∃ x y, 0 < x ∧ x < m ∧ m < y ∧ y < 1 ∧ net k t x = d ∧ net k t y = d := by
  have hc : Continuous (net k t) := by
    unfold net rest
    fun_prop (disch := intros; positivity)
  have h1 : net k t 1 < d := by simpa [net] using hd
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo hm.le hc.continuousOn ⟨h,hg⟩
  obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo' hu.le hc.continuousOn ⟨h1,hg⟩
  exact ⟨x,y,hx.1,hx.2,hy.1,hy.2,ex,ey⟩

end BioProblems.Proofs.DensitySwitchAllee
