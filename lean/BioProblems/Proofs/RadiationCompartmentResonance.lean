import BioProblems.Statements.RadiationCompartmentResonance
open BioProblems.Statements.RadiationCompartmentResonance

namespace BioProblems.Proofs.RadiationCompartmentResonance

/- PMC6307263, (1)–(4) and CBCT volume comparison
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6307263.1/PMC6307263.1.xml -/

theorem solution_printed_flux (mv ma rad v : ℝ) (hv : 0 < v) :
    (mv+rad)*v = deadInput ma rad v ↔ mv = ma := by
  unfold deadInput
  rw [mul_left_inj' hv.ne', add_left_inj]

theorem solution_rate_erratum :
    (2:ℝ)+1 ≠ 2-1 ∧ (2:ℝ) ≠ deadInput 1 0 1 ∧
    Real.sqrt (4:ℝ) ≠ Real.sqrt (4^2) := by
  norm_num [deadInput]

theorem solution_confluent (a t : ℝ) :
    HasDerivAt (fun x : ℝ => x*Real.exp (a*x))
      (Real.exp (a*t)+a*(t*Real.exp (a*t))) t ∧
    HasDerivAt (fun x : ℝ => x^2/2*Real.exp (a*x))
      (t*Real.exp (a*t)+a*(t^2/2*Real.exp (a*t))) t := by
  have h := ((hasDerivAt_id' t).const_mul a).exp
  constructor
  · convert! (hasDerivAt_id' t).mul h using 1
    ring
  · convert! (((hasDerivAt_id' t).pow 2).div_const 2).mul h using 1
    simp only [Pi.pow_apply]
    ring

theorem solution_pool_total (A B m ma r h k u v w : ℝ) :
    (A-r)*u+(B*u+(m-ma-h)*v)+(r*u+deadInput ma h v-k*w)
    = (A+B)*u+m*v-k*w := by
  unfold deadInput
  ring

end BioProblems.Proofs.RadiationCompartmentResonance
