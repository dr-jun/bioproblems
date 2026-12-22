import BioProblems.Statements.AlkylMembranePacking

noncomputable section
namespace BioProblems.Proofs.AlkylMembranePacking
open BioProblems.Statements.AlkylMembranePacking

theorem solution_count_error : vol 16≠430.9 ∧ len 16≠20.475 ∧ vol 18≠484.7 ∧ len 18≠23.005 := by
  norm_num [vol,len]
theorem solution_correct_saturated : vol (16-1)=430.9 ∧ len (16-1)=20.475 ∧
    vol (18-1)=484.7 ∧ len (18-1)=23.005 := by norm_num [vol,len]
theorem solution_unit (v a l c : ℝ) (hc : 0 < c) :
    v*c^3/(a*c^2*(l*c))=v/(a*l) := by
  rw [show a*c^2*(l*c)=a*l*c^3 by ring,mul_div_mul_right _ _ (by positivity)]
theorem solution_area (x y a : ℝ) (ha : 0 < a) (h : 0 ≤ x) (hxy : x < y) :
    packing a x < packing a y := by
  have hy := h.trans hxy.le
  unfold packing len vol
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos ha (sub_pos.mpr hxy)]
theorem solution_unsaturated : vol 21≠582.9 ∧ len 21≠24.4 ∧
    (582.9:ℝ)/(71.7*24.4)<1/3 := by norm_num [vol,len]

end BioProblems.Proofs.AlkylMembranePacking
