import BioProblems.Statements.LineageCriticalIndex
open BioProblems.Statements.LineageCriticalIndex

namespace BioProblems.Proofs.LineageCriticalIndex

/- PMC5189937, Fig. 2 and I_C definition, S2 Appendix B, eigenmode argument · https://doi.org/10.1371/journal.pbio.2000640 -/
theorem solution_full_rank_one_eigenline :
    (1:ℝ)/2*(1/2)-1*0 ≠ 0 ∧
    ∀ x y u v, eigenHalf x y → eigenHalf u v → x*v-y*u=0 := by
  refine ⟨by norm_num, ?_⟩
  intro x y u v h k
  have hy : y = 0 := by linarith [h.1]
  have hv : v = 0 := by linarith [k.1]
  rw [hy,hv]
  ring

theorem solution_stationary (w r s : ℝ) (hr : r^2 < 1) :
    s = r^2*s + w ↔ s = w/(1-r^2) := by
  rw [eq_div_iff (by linarith : 1-r^2 ≠ 0)]
  constructor <;> intro h <;> linarith

theorem solution_common_loading (x mean a : ℝ) :
    (x+a)-(mean+a) = x-mean := by ring

theorem solution_gene_distance (s v : ℝ) (hs : 0 < s) (hv : 0 < v) :
    1 - s/(s+v) = v/(s+v) ∧ s/(s+v) < 1 := by
  have h : 0 < s+v := by positivity
  exact ⟨by field_simp; ring, (div_lt_one h).mpr (by linarith)⟩

end BioProblems.Proofs.LineageCriticalIndex
