import BioProblems.Statements.ReprogrammingClocks
open BioProblems.Statements.ReprogrammingClocks

/- Methods and Model eq:one, Deterministic Hypothesis and Stochastic Hypothesis.
   https://arxiv.org/src/1409.2205 -/
namespace BioProblems.Proofs.ReprogrammingClocks
noncomputable section

theorem solution_rescale (b x r t c : ℝ) :
    drive b x r (c*t)=drive b x (c*r) t := by
  unfold drive
  rw [show -r*(c*t)=-(c*r)*t by ring]

theorem solution_no_arrival (b x r t : ℝ) (h : x ≠ b) : drive b x r t ≠ b := by
  unfold drive
  intro he
  have hz : (x-b)*Real.exp (-r*t)=0 := by linarith
  exact (mul_ne_zero (sub_ne_zero.mpr h) (Real.exp_pos _).ne') hz

theorem solution_modes (a d : ℝ) (hd : 0<d) :
    (a-d<a+d) ∧ ((a-d<0 ∧ a+d<0) ↔ a+d<0) ∧
    ∀ t : ℝ, (t-a)^2-d^2=(t-(a-d))*(t-(a+d)) := by
  refine ⟨by linarith,⟨And.right,fun h => ⟨by linarith,h⟩⟩,fun t => by ring⟩

theorem solution_prefactor (K S c T : ℝ) :
    (T*Real.exp (-K*c))*Real.exp (K*(S+c)) = T*Real.exp (K*S) := by
  rw [mul_assoc,← Real.exp_add]
  ring_nf

end
end BioProblems.Proofs.ReprogrammingClocks
