import BioProblems.Statements.EmtPotentialTrace
open BioProblems.Statements.EmtPotentialTrace

namespace BioProblems.Proofs.EmtPotentialTrace

/- PMC8553640, Eqs. 1–3, 6–11 and the 16-component EMT network · https://doi.org/10.1016/j.bpj.2021.08.043 -/
theorem solution_divergence : lag 0 0 1 (16*(-16)) ≠ lag 0 0 1 (-16) := by norm_num [lag]
theorem solution_trace (v f d h : ℝ) (hd : d ≠ 0) :
    lag v f d h = v^2/(4*d)+f^2/(4*d)+h/2-f*v/(2*d) ∧
    v*((v-f)/(2*d))-lag v f d h = v^2/(4*d)-f^2/(4*d)-h/2 := by
  unfold lag
  constructor <;> field_simp <;> ring

theorem solution_same_variance (a b g : ℝ) (ha : 0 < a) (hb : 0 < b) (hg : g ≠ 0) :
    -a*(b/a)-(b/a)*a+2*b=0 ∧ -g*(b/a)+(b/a)*g=0 ∧ g*(b/a) ≠ 0 := by
  refine ⟨?_, by ring, mul_ne_zero hg (div_ne_zero hb.ne' ha.ne')⟩
  field_simp
  ring

end BioProblems.Proofs.EmtPotentialTrace
