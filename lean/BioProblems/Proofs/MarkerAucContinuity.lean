import BioProblems.Statements.MarkerAucContinuity

noncomputable section
namespace BioProblems.Proofs.MarkerAucContinuity
open BioProblems.Statements.MarkerAucContinuity

theorem solution_limit_formula (p q e : ℝ) :
    smoothed p q e = strict p q+tie p q/2+(q-p)*e := by
  unfold smoothed strict
  ring

theorem solution_tie_counter {e : ℝ} (he : e ≤ 1/8) :
    strict (3/4) (1/4) = 9/16 ∧
    smoothed (3/4) (1/4) e - strict (3/4) (1/4) ≥ 1/8 := by
  rw [solution_limit_formula]
  norm_num [strict,tie]
  linarith

theorem solution_margin {x y u v d : ℝ} (h : |x-u| ≤ d) (l : |y-v| ≤ d)
    (sep : 2*d < |x-y|) : (u > v ↔ x > y) := by
  rw [abs_le] at h l
  rw [lt_abs] at sep
  rcases sep with ht|ht <;> constructor <;> intro hh <;> linarith

theorem solution_exact_error {total changed band : ℝ} (h : 0 < total)
    (l : |changed| ≤ band) : |changed/total| ≤ band/total := by
  rw [abs_div,abs_of_pos h]
  exact div_le_div_of_nonneg_right l h.le

theorem solution_cross_strata :
    (0:ℝ)/2+0/2 ≠ (0+1+0+0)/4 := by norm_num

theorem solution_mixture {w u v : ℝ} :
    w^2*u+(1-w)^2*v+w*(1-w)*(u+v)=w*u+(1-w)*v := by ring

theorem solution_single_case {z : ℝ} (hz : z=0 ∨ z=1) :
    |z-3/4| ≥ 1/4 := by rcases hz with rfl|rfl <;> norm_num

theorem solution_shared_pairs {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    m*n*(m+n-1)/(m*n)^2 = 1/m+1/n-1/(m*n) := by field_simp; ring

theorem solution_pooled_bias (a b c d : ℝ) :
    (a+b+c+d)/4-(a+d)/2=(b+c-a-d)/4 := by ring

theorem solution_projection_bound {e M t : ℝ} (he : 0≤e) (hM : 0≤M)
    (ht : 0<t) (l : 4*M*e < t) : 4*M*e/t < 1 ∧ 0 ≤ 4*M*e := by
  exact ⟨(div_lt_one ht).mpr l, by positivity⟩

end BioProblems.Proofs.MarkerAucContinuity
