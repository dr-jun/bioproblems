import BioProblems.Statements.SkinResistanceProfile
open BioProblems.Statements.SkinResistanceProfile

namespace BioProblems.Proofs.SkinResistanceProfile

/- PMC5368607, Eqs 1–5, Figs 6–7 and Table 2 · https://doi.org/10.1038/srep45292 -/
theorem solution_identifiability (g z d : ℝ) :
    R (g+z) (d*Real.exp z) = R g d := by
  rw [R,R,Real.exp_add,mul_div_mul_right _ _ (Real.exp_pos z).ne']
theorem solution_order (g h d e : ℝ) (hd : 0<d) (he : 0<e) :
    R g d < R h e ↔ e/d < Real.exp (h-g) := by
  rw [R,R,Real.exp_sub,div_lt_div_iff₀ hd he,div_lt_div_iff₀ hd (Real.exp_pos g)]
  rw [mul_comm e]
theorem solution_layers (a b c d : ℝ) (hp : 0<a+b) (hq : 0<c+d) :
    1/(a+b) < 1/(c+d) ↔ c+d<a+b := by
  rw [div_lt_div_iff₀ hp hq,one_mul,one_mul]
theorem solution_ranking :
    (916:ℝ)-124>595+108 ∧ (595:ℝ)-108>184+56 ∧
    (184:ℝ)-56<144+62 ∧ (595:ℝ)-108 > 300*1.233 ∧
    (595:ℝ)-108 > 700*0.6417 := by norm_num

end BioProblems.Proofs.SkinResistanceProfile
