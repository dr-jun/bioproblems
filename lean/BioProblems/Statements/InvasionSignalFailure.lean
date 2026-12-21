import Mathlib

namespace BioProblems.Statements.InvasionSignalFailure

/- LaTeX (0), init, fgphipsi_reg, Hf–Hpsi, theo22 and lem_loc
   https://arxiv.org/src/1904.11210 -/

open Filter Topology
noncomputable def source (u : ℝ) := -u/(1+u)
noncomputable def printed : Prop := source 0 ≥ 0 ∧ ∀ u : ℝ, 0≤u → |source u|≤1
noncomputable def edge (H : ℝ → ℝ) (g : ℝ) : Prop :=
  H 0 = 0 ∧ Tendsto (fun t => (H t-H 0)/t) (𝓝[>] (0:ℝ)) (𝓝 g)
theorem nonvacuous : printed ∧ source 1 = -1/2 := by
  refine ⟨⟨by norm_num [source],?_⟩,by norm_num [source]⟩
  intro u hu
  unfold source
  rw [abs_div,abs_neg,abs_of_nonneg hu,abs_of_pos (show 0<1+u by linarith)]
  exact (div_le_iff₀ (by linarith : 0<1+u)).mpr (by linarith)

end BioProblems.Statements.InvasionSignalFailure
