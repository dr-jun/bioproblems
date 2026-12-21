import BioProblems.Statements.DelayedHairGraph
open BioProblems.Statements.DelayedHairGraph

namespace BioProblems.Proofs.DelayedHairGraph

/- PMC4222602, Eqs. 2–3 and 12, Limitations, sparse delayed extension in registered question · https://doi.org/10.1371/journal.pcbi.1003914 -/
open Set
theorem solution_antipodal_history (f : ℝ → ℝ) (h : LiftsLoop f) :
    ∃ t ∈ Icc (0 : ℝ) 1, f t - f 0 = Real.pi := by
  have p := Real.pi_pos
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) h.1
    (show f 0 + Real.pi ∈ Icc (f 0) (f 1) from ⟨by linarith, by linarith [h.2]⟩)
  exact ⟨t,ht,by linarith⟩

theorem solution_no_uniform_capture (f : ℝ → ℝ) (h : LiftsLoop f) :
    ¬ (∀ t ∈ Icc (0:ℝ) 1, 0 < Real.cos (f t - f 0)) := by
  obtain ⟨t, ht, e⟩ := solution_antipodal_history f h
  intro hc
  have h' := hc t ht
  rw [e,Real.cos_pi] at h'
  linarith

theorem solution_uncoupled_moments (w x y : ℝ) :
    w*x^2 + (1-w)*y^2 - (w*x+(1-w)*y)^2 = w*(1-w)*(x-y)^2 := by ring

end BioProblems.Proofs.DelayedHairGraph
