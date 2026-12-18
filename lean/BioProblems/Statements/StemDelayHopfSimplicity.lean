import Mathlib

namespace BioProblems.Statements.StemDelayHopfSimplicity

noncomputable section

/-! Adimy et al., arXiv:0904.2494. Local Stability and Hopf Bifurcation
Analysis, TeX labels system1, system2, eq0, eq1 and proof of lemma2.
x=ωτ and b=β₀β₁. At an imaginary root 2bτ(cos x−1)=x².
This audit concerns the derivative at the crossing, not nonlinear orbital stability. -/
open Real

def rePart (x b τ : ℝ) := 1 + 2*b*τ*(x*sin x+cos x-1)/x^2
def imPart (x b τ : ℝ) := 2*b*τ*(x*cos x-sin x)/x^2

def TargetSimplicity : Prop :=
  ∀ x b τ : ℝ, 0 < x → x < π → 2*b*τ*(cos x-1) = x^2 →
    rePart x b τ = 2-x*sin x/(1-cos x) ∧
    imPart x b τ = (sin x-x*cos x)/(1-cos x) ∧
    0 < rePart x b τ ∧ rePart x b τ < 1-cos x ∧ 0 < imPart x b τ

def phase := π - π/6

theorem nonvacuous :
    0 < phase ∧ phase < π ∧ sin phase = 1/2 ∧
    1/(2*π) < sin phase / phase ∧ sin phase / phase < 1/2 := by
  have h : sin phase = 1/2 := by rw [phase, sin_pi_sub, sin_pi_div_six]
  have hp : 1 < phase := by unfold phase; linarith [pi_gt_three]
  refine ⟨by linarith, by unfold phase; linarith [pi_pos], h, ?_, ?_⟩
  · rw [h, div_lt_div_iff₀ (by positivity) (by linarith)]
    unfold phase
    linarith [pi_pos]
  · rw [h, div_lt_iff₀ (by linarith)]
    linarith

end

end BioProblems.Statements.StemDelayHopfSimplicity
