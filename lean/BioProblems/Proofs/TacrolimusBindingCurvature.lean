import BioProblems.Statements.TacrolimusBindingCurvature

open BioProblems.Statements.TacrolimusBindingCurvature

/- Equations e1–e13, equ1–equ12, model comparisons
   https://pmc-oa-opendata.s3.amazonaws.com/PMC9681907.1/PMC9681907.1.xml -/
namespace BioProblems.Proofs.TacrolimusBindingCurvature
noncomputable section

theorem solution_invert (V K x d : ℝ) (hk : 0 < K) (hx : 0 ≤ x)
    (hd : d < V) : dose V K x = d ↔ x = K*d/(V-d) := by
  have hp : 0<K+x := by positivity
  unfold dose
  rw [div_eq_iff hp.ne',eq_div_iff (sub_pos.mpr hd).ne']
  constructor <;> intro h <;> linarith

theorem solution_limit (V K x : ℝ) (hk : 0 < K) (hx : 0 ≤ x) (hv : 0 < V) :
    dose V K x < V := by
  unfold dose
  rw [div_lt_iff₀ (by positivity : 0<K+x)]
  nlinarith [mul_pos hv hk]

theorem solution_convexity (K B x y : ℝ) (hk : 0<K) (hx : 0≤x) (hy : 0≤y) :
    blood K B x - blood K B y - (1+B*K/(K+y)^2)*(x-y) =
      -B*K*(x-y)^2/((K+x)*(K+y)^2) := by
  have hp : 0 < K+x := by positivity
  have hq : 0 < K+y := by positivity
  unfold blood
  field_simp
  ring

theorem solution_ambiguity (V K x : ℝ)  :
    V*(x/(K+x)) = dose V K x := by
  unfold dose
  ring

theorem solution_low_range (K V x : ℝ) (hk : 0<K) (hv : 0<V)
    (hx : 0<x) (hb : x<K) : dose V K x < V/2 ∧ dose V K x < V*x/K := by
  unfold dose
  constructor
  · rw [div_lt_div_iff₀ (by positivity : 0<K+x) (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_lt_mul_of_pos_left hb hv]
  · exact div_lt_div_of_pos_left (by positivity) hk (by linarith)

theorem solution_subhalf : dose 1 2 1 = 1/3 ∧ (1:ℝ)/3 ≠ 1/2 := by
  norm_num [dose]

theorem solution_saturation_witness :
    blood 1 2 2 < 2*blood 1 2 1 ∧ dose 1 1 2 < 2*dose 1 1 1 := by
  norm_num [blood,dose]

end
end BioProblems.Proofs.TacrolimusBindingCurvature
