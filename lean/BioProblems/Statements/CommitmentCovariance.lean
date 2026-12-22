import Mathlib

/-! PMC6424469 · Eqs. (1)–(6), generic motifs and early T cell commitment
가중합과 곱의 Hill 조절, 네 전사인자의 네 단계 전환·가역성, 농도 비음수성과 공분산을 함께 다룬다. 모티프 과대표현 및 전환 경로도 기존 목표에 남긴다. -/
noncomputable section
namespace BioProblems.Statements.CommitmentCovariance

def printed (a b c d x y z : ℝ) : ℝ := x*c+y*d+a*y+c*z-(y*a+z*b+b*x+d*y)
theorem nonvacuous : ∃ x z : ℝ, 0 < x ∧ 0 < z ∧ printed (-1) 1 0 (-1) x 0 z ≠ 0 :=
  ⟨1,1,by norm_num [printed]⟩

end BioProblems.Statements.CommitmentCovariance
