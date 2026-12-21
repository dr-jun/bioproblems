import Mathlib

namespace BioProblems.Statements.DivisionControlCone

/- Fig. 3, Methods Eqs. (13)–(36), mixed and asymmetric steady states
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4689538.1/PMC4689538.1.xml -/

noncomputable def traceGap (L x y v t : ℝ) := 2*L*t*(x-y)-v
noncomputable def delta (x y u v : ℝ) := u*y-v*x
noncomputable def numI (L x y u v t : ℝ) := 2*L*t*delta x y u v+v^2+8*L^2*t*y^2
noncomputable def numJ (L x y u v t : ℝ) := 2*L*(2+t)*delta x y u v+u^2+8*L^2*t*x^2

theorem nonvacuous : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < delta 0 1 1 (-1) ∧
    0 < traceGap 1 0 1 (-1) t := by
  exact ⟨1/4, by norm_num [traceGap,delta]⟩

end BioProblems.Statements.DivisionControlCone
