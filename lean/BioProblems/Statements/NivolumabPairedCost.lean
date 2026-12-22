import Mathlib

namespace BioProblems.Statements.NivolumabPairedCost

/- PMC13815126 · Methods (Dosing definitions, Cost calculation), Tables 1–4 and supplementary vial comparison · https://pmc.ncbi.nlm.nih.gov/articles/PMC13815126/ -/
noncomputable def paired (p k w : ℝ) := p * (80*k) - p * (k*w)
def middle {ι : Type} [Fintype ι] (v : ι → ℝ) (m : ℝ) : Prop :=
  Fintype.card ι < 2 * (Finset.univ.filter (fun i => v i ≤ m)).card ∧
  Fintype.card ι < 2 * (Finset.univ.filter (fun i => m ≤ v i)).card

theorem nonvacuous : middle (fun _ : Fin 3 => (596:ℝ)/10) (596/10) := by
  norm_num [middle]

end BioProblems.Statements.NivolumabPairedCost
