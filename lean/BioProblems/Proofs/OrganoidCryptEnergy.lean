import BioProblems.Statements.OrganoidCryptEnergy
open BioProblems.Statements.OrganoidCryptEnergy

namespace BioProblems.Proofs.OrganoidCryptEnergy

/- PMC11999871 · Fig. 2b, Extended Data Fig. 4, large lumen energy ΔF, Equb · https://pmc.ncbi.nlm.nih.gov/articles/PMC11999871/ -/
theorem solution_derivative (d c : ℝ) :
    ∀ x : ℝ, HasDerivAt (fun t : ℝ => (1-d*t)^2*(c+t^2)) (2*(1-d*x)*q d c x) x := by
  intro x
  have h := (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).const_mul d)).pow 2).mul
    ((hasDerivAt_const x c).add ((hasDerivAt_id' x).pow 2))
  convert h using 1 <;> try rfl
  simp only [q,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
  ring
theorem solution_no_turn (d c t : ℝ) (hd : 0<d) (h : 1<8*d^2*c) :
    q d c t < 0 := by
  have e : 8*d*q d c t = 1-8*d^2*c-(4*d*t-1)^2 := by unfold q; ring
  by_contra! hn
  nlinarith [sq_nonneg (4*d*t-1),mul_nonneg hd.le hn]

end BioProblems.Proofs.OrganoidCryptEnergy
