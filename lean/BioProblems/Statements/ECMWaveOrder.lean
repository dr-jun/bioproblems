import Mathlib

/- 10.1098/rspa.2021.0593 · Eq. (1.3), (2.11), (3.22), Conjecture 3.17 and Lemma 3.19.
   Machine-checked component of TrackBEight §1. Scope and analytic arguments there. -/
namespace BioProblems.Statements.ECMWaveOrder
noncomputable section

def weakPair (r h : ℝ) := 0 < r ∧ 0 < h
def gap (n m v r : ℝ) := v - r*n*(1-n)*(1-m)
def admissible (A : ℝ → Prop) (c : ℝ) := 0 < c ∧ A c
def leastSpeed (A : ℝ → Prop) (c : ℝ) := admissible A c ∧ ∀ d, admissible A d → c ≤ d

theorem nonvacuous : weakPair (1/2) (1/4) ∧ gap (1/2) (1/2) (1/4) (1/2) > 0 := by
  norm_num [weakPair, gap]

end
end BioProblems.Statements.ECMWaveOrder
