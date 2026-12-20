import BioProblems.Statements.EpigeneticPassage
open BioProblems.Statements.EpigeneticPassage

/- Eqs. (1)–(8), Fig. 4 definitions of τ, D−P+ to D+P−.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6510448.1/PMC6510448.1.xml -/
namespace BioProblems.Proofs.EpigeneticPassage
noncomputable section

theorem solution_mass (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : direct a b c d 0 + ret a b c d 0 = 1 := by
  unfold direct ret
  field_simp
  ring
theorem solution_renew (D R F : ℝ) (hr : R < 1) :
    F = D+R*F ↔ F=D/(1-R) := by
  rw [eq_div_iff (sub_pos.mpr hr).ne']
  constructor <;> intro h <;> linarith
theorem solution_resolvent (a b c d z X Y Z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hX : (z+a+b)*X = a*Y+b*Z) (hY : (z+b+c)*Y = b+c*X)
    (hZ : (z+a+d)*Z = a+d*X) :
    X = direct a b c d z + ret a b c d z*X := by
  rw [show Y=(b+c*X)/(z+b+c) by rw [eq_div_iff (by positivity)];linarith,
      show Z=(a+d*X)/(z+a+d) by rw [eq_div_iff (by positivity)];linarith] at hX
  unfold direct ret
  field_simp at hX ⊢
  linarith
theorem solution_unit :
    direct 1 1 1 1 1 / (1-ret 1 1 1 1 1) = 2/7 ∧ (2:ℝ)/7 ≠ 4/9 := by
  norm_num [direct,ret]

end
end BioProblems.Proofs.EpigeneticPassage
