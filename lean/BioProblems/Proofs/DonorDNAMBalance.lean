import BioProblems.Statements.DonorDNAMBalance

open BioProblems.Statements.DonorDNAMBalance

namespace BioProblems.Proofs.DonorDNAMBalance

noncomputable section

open MeasureTheory

theorem solution_balance : TargetBalance := by
  intro x u μ T _ hu hx hd
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := x) (f' := fun s => u s - μ*x s) hd (hu.sub (hx.const_mul μ))
  rw [intervalIntegral.integral_sub hu (hx.const_mul μ), intervalIntegral.integral_const_mul] at h
  refine ⟨by linarith, ?_⟩
  constructor <;> intro he <;> linarith

theorem solution_change : TargetChange := by
  intro A B t a b ha hb dA dB
  have h : 0 < A t+B t := by positivity
  have hd : HasDerivAt (fun s => share (A s) (B s)) (100*(a*B t-b*A t)/(A t+B t)^2) t := by
    convert! (dA.const_mul 100).div (dA.add dB) h.ne' using 1
    simp only [Pi.add_apply]
    ring
  refine ⟨div_pos (by positivity) h, (div_lt_iff₀ h).mpr (by linarith), hd, ?_⟩
  rw [hd.deriv, div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_left (by norm_num), sub_pos]

theorem solution_increment (A B a b : ℝ) (h : 0 < A+B) (h' : 0 < (A+a)+(B+b)) :
    share (A+a) (B+b) - share A B = 100*(a*B-b*A)/(((A+a)+(B+b))*(A+B)) := by
  unfold share
  field_simp
  ring

/-- Unit gamma shape and scale, unit amplitude and decay on [0,1]. -/
theorem solution_release_gap :
    (∫ s in (0:ℝ)..1, Real.exp (-s)) ≠ (∫ s in (0:ℝ)..1, s*Real.exp (-s)) := by
  have hd (s : ℝ) : HasDerivAt (fun t => t*Real.exp (-t))
      (Real.exp (-s) - 1*(s*Real.exp (-s))) s := by
    convert! (hasDerivAt_id' s).mul (hasDerivAt_id' s).neg.exp using 1
    simp only [Pi.neg_apply]
    ring
  have h := (solution_balance (fun t => t*Real.exp (-t)) (fun t => Real.exp (-t)) 1 1
    (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun s _ => hd s)).2
  rw [one_mul] at h
  intro e
  have k := h.mp e
  simp [Real.exp_ne_zero] at k

end

end BioProblems.Proofs.DonorDNAMBalance
