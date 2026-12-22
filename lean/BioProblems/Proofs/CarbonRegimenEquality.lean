import BioProblems.Statements.CarbonRegimenEquality

noncomputable section
namespace BioProblems.Proofs.CarbonRegimenEquality
open BioProblems.Statements.CarbonRegimenEquality

theorem solution_all_pairs (D E d e r : ℝ) (hr : 0<r) :
    bed D d r = bed E e r ↔ (D-E)*r = E*e-D*d := by
  unfold bed
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_non_equivalent (r : ℝ) (hr : 0<r) :
    bed 63 (63/20) r < bed 66 (66/20) r := by
  unfold bed; field_simp; linarith

theorem solution_mkm (D d a b z h : ℝ) (hb : 0<b) (hp : 0<a+b*h) :
    D*(a+b*z+b*d)/(a+b*h) = bed D (z-h+d) (a/b+h) := by
  have hq : 0<a/b+h := by rw [div_add' _ _ _ hb.ne']; exact div_pos (by linarith) hb
  unfold bed; field_simp; ring

theorem solution_scaling (D d F r : ℝ) (hF : 0<F) (hr : 0<r) :
    F*bed (D/F) (d/F) r = bed D d (F*r) := by
  unfold bed; field_simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem solution_table_one :
    medians.length = 22 ∧ medians.all (fun row => row.length == 6 && row.eraseDups.length == 6) = true := by
  decide

theorem solution_percentage :
    (86-70.5 : ℝ) = 15.5 ∧ (86-70.5 : ℝ)/86 ≠ 15.5/100 := by norm_num

theorem solution_relative : (86-70.5 : ℝ)/86 = 31/172 := by norm_num

end BioProblems.Proofs.CarbonRegimenEquality
