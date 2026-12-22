import BioProblems.Statements.RampStressSpheroid
open BioProblems.Statements.RampStressSpheroid

namespace BioProblems.Proofs.RampStressSpheroid

/- PMC11874651 · Fig. 2, Eqs. (1)–(9), Statistical Analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC11874651/ -/
theorem solution_initial (p r E A H J : ℝ) (e : 0<E) (a : 0<A) (h : 0<H) (j : 0<J) :
    rate p r E A H J 0 1 (H*(E+A)/(E*A)) =
    r/(E+A)+p*A^2/(H*(E+A)^2)+p/J := by
  unfold rate
  field_simp
  ring

theorem solution_printed_error :
    (1:ℝ)/2*(1/2)+(2*0+1)/1 ≠ rate 1 2 1 1 1 2 0 1 2 := by
  norm_num [rate]

theorem solution_ode (p r E A H J t z τ : ℝ)
    (e : 0<E) (a : 0<A) (j : 0<J) (ht : 0<τ) :
    r/J-(p*A/(E*(E+A))-r*H/E^2)*z/τ^2 + rate p r E A H J t z τ/τ =
    (1/(E*τ)+1/J)*r+(p+r*t)/(J*τ) := by
  unfold rate
  field_simp
  ring

theorem solution_cancellation (p r E A H : ℝ) (e : 0<E) (a : 0<A) :
    p*A/(E*(E+A))-r*H/E^2=0 ↔ p=r*(H*(E+A)/(E*A)) := by
  field_simp
  constructor <;> intro hh <;> linarith

end BioProblems.Proofs.RampStressSpheroid
