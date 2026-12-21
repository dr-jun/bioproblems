import BioProblems.Statements.LeukemiaNicheExclusion
open BioProblems.Statements.LeukemiaNicheExclusion

namespace BioProblems.Proofs.LeukemiaNicheExclusion

/- PMC11055880 · Eqs. 2–5, η₀ before Eq. 2 and equilibria following Eq. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11055880/ -/
theorem solution_gate_counter :
    1-Real.exp 0=0 ∧ (1:ℝ)/(1-2)<0 := by norm_num

theorem solution_gate (u v : ℝ) (hu : 0 < u) (hv : u < v) :
    0 < gate v ∧ gate v < gate u ∧ gate u < 1 := by
  unfold gate
  have hp : 0 < v := hu.trans hv
  exact ⟨by positivity,one_div_lt_one_div_of_lt (by positivity) (by linarith),
    (div_lt_iff₀ (by positivity : 0 < 1+u)).mpr (by linarith)⟩

theorem solution_invasion (a c r q b : ℝ) (hr : 0 < r) (hq : 0 < q)
    (hb : 0 < b) :
    a/(1+r*b/q) < c ↔ q*(a-c) < c*r*b := by
  rw [div_lt_iff₀ (by positivity)]
  field_simp
  constructor <;> intro g <;> linarith

theorem solution_weight_counter :
    (2:ℝ)>1 ∧ (3:ℝ)/(1+3*1)<1 := by norm_num

theorem solution_coexistence_det (x y r q : ℝ) :
    (-x)*(-q*y)-(-r*x)*(-y)=x*y*(q-r) := by ring

theorem solution_false_stability :
    (2:ℝ)<3 ∧ 1 < (3:ℝ)/(1+(1/2)*3) := by norm_num

end BioProblems.Proofs.LeukemiaNicheExclusion
