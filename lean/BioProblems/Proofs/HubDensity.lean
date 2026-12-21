import BioProblems.Statements.HubDensity
open BioProblems.Statements.HubDensity

namespace BioProblems.Proofs.HubDensity

/- Methods equations 1–15, especially 9 and 11–15 · https://doi.org/10.1038/s41588-022-01177-x -/
theorem solution_printed_mass : drift 2 (1/2) + drift 2 (1/2) = 1/2 := by
  norm_num [drift]

theorem solution_zero_class (s z inflow : ℝ) :
    z+2*s*inflow-(z+s*(1-z))*z = s*(2*inflow)-drift s z ∧
    (-drift s z)+drift s z = 0 := by
  unfold drift
  constructor <;> ring

theorem solution_moment_offset (t m v : ℝ) :
    (v+m^2+t*m) - m^2 = v+t*m ∧ (1:ℝ) ≠ 0*1 := by
  constructor
  · ring
  · norm_num

theorem solution_hub_mass {I : Type} [Fintype I] (p s : I → ℝ)
    (K : I → I → ℝ) (hp : ∑ i, p i = 1) (hk : ∀ j, ∑ i, K i j = 1) :
    ∑ i, ((∑ j, K i j * (2*s j*p j)) - s i*p i - p i*(∑ j, s j*p j)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm,
      ← Finset.sum_mul, hp, one_mul]
  simp_rw [← Finset.sum_mul, hk, one_mul, mul_assoc]
  rw [← Finset.mul_sum]
  ring

theorem solution_escape (mass growth influx : ℝ) (hm : 0 < mass)
    (hi : 0 < influx) (he : growth * mass = mass + influx) : 1 < growth := by
  by_contra! h
  nlinarith

end BioProblems.Proofs.HubDensity
