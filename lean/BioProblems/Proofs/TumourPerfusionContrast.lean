import BioProblems.Statements.TumourPerfusionContrast
open BioProblems.Statements.TumourPerfusionContrast

namespace BioProblems.Proofs.TumourPerfusionContrast

/- PMC11970947 · Eqs. (2)–(7), Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11970947/ -/
theorem solution_contrast (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    b/a-area b/area a=b*(b-a)/(a*(1+b)) := by
  have h : 0 < b := ha.trans hb
  unfold area
  field_simp
  ring
theorem solution_strict (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    area b/area a < b/a := by
  apply sub_pos.mp
  rw [solution_contrast a b ha hb]
  have h := sub_pos.mpr hb
  have hp := ha.trans hb
  positivity
theorem solution_printed : (if (1:ℝ) > 1000 then 24*(1+0.15) else 0.44) ≠ (138/5:ℝ) := by norm_num
theorem solution_repaired (r u : ℝ) (h : 0 < r) (g : r < 1000) :
    (if r < 1000 then 24/r*(1+0.15*u) else 0.44)*r=24*(1+0.15*u) := by
  rw [if_pos g]
  field_simp
theorem solution_one : (24:ℝ)/1*(1+0.15*1)=138/5 := by norm_num

end BioProblems.Proofs.TumourPerfusionContrast
