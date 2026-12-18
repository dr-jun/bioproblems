import Mathlib

namespace BioProblems.Statements.RemoteTumourQuiescence

noncomputable section

/- PMC5600871 · 10.1158/0008-5472.can-17-0564
   Single tumor growth subsection, display FD1 near Fig. 5A–B. -/
-- Only the single-tumour display. The aggregate k stands for β+γ.
def proliferating (v a k t : ℝ) := v * Real.exp ((a-k)*t)
def resting (v a k t : ℝ) :=
  if a = k then k*v*t else k*(proliferating v a k t-v)/(a-k)
def volume (v a k t : ℝ) := proliferating v a k t + resting v a k t

theorem nonvacuous : volume 2 3 3 0 = 2 ∧ volume 2 3 3 1 = 8 := by
  norm_num [volume, resting, proliferating]

end

end BioProblems.Statements.RemoteTumourQuiescence
