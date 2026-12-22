import BioProblems.Statements.VesselSurfacePower
open BioProblems.Statements.VesselSurfacePower

namespace BioProblems.Proofs.VesselSurfacePower

/- PMC7449690, shear stress, immersed boundary and membrane model, equations (1)–(9) · https://pmc.ncbi.nlm.nih.gov/articles/PMC7449690/ -/
theorem solution_pressure (p n t s : ℝ) : (t+p*n)-(s+p)*n=t-s*n := by ring

theorem solution_tangency {ι : Type} [Fintype ι] (n t : ι → ℝ)
    (unit : ∑ i, n i*n i = 1) :
    ∑ i, n i*(t i-(∑ j, n j*t j)*n i) = 0 := by
  simp_rw [mul_sub, show ∀ i, n i*((∑ j, n j*t j)*n i) =
    (∑ j, n j*t j)*(n i*n i) from fun i => by ring]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, unit, mul_one, sub_self]

theorem solution_energy (x y g c : ℝ) (hg : 0 < g) (hc : 0 ≤ c) :
    g/4*(x^2+y^2) ≤ energy x y g c := by
  unfold energy
  nlinarith [mul_nonneg (mul_nonneg hg.le hc) (sq_nonneg ((1+x)*(1+y)-1))]

theorem solution_power {α β : Type} [Fintype α] [Fintype β]
    (u w : α → ℝ) (F s : β → ℝ) (K : α → β → ℝ) :
    (∑ i, w i*u i*(∑ j, F j*K i j*s j)) =
    ∑ j, s j*F j*(∑ i, u i*K i j*w i) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end BioProblems.Proofs.VesselSurfacePower
