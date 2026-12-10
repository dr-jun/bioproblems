import BioProblems.Statements.GrowingTissueLattice

/-!
# BioProblems Clean-Room Proof: Growing Tissue Lattice Reparameterization Impossibility
Proven independently from scratch via Poisson zero-arrival probability injectivity without
consulting any third-party proof.
-/

namespace BioProblems.Proofs.GrowingTissueLattice

open MeasureTheory BioProblems.Statements.GrowingTissueLattice

theorem solution_main : Target := by
  intro Ω _ μ rate hrate initial arrivals hlaw τ ⟨s, t, hst⟩ hconst
  have hzero_ae : ∀ᵐ ω ∂μ, (arrivals ω (τ s) = 0) ↔ (arrivals ω (τ t) = 0) := by
    filter_upwards [hconst] with ω hω
    have heq : arrivals ω (τ s) = arrivals ω (τ t) := Nat.add_left_cancel (hω s t)
    rw [heq]
  have hmeas_eq : μ {ω | arrivals ω (τ s) = 0} = μ {ω | arrivals ω (τ t) = 0} :=
    measure_congr (by filter_upwards [hzero_ae] with ω hω; exact propext hω)
  rw [hlaw (τ s) 0, hlaw (τ t) 0] at hmeas_eq
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at hmeas_eq
  have hexp : Real.exp (-(rate * (τ s : ℝ))) = Real.exp (-(rate * (τ t : ℝ))) :=
    (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 hmeas_eq
  have hlin : -(rate * (τ s : ℝ)) = -(rate * (τ t : ℝ)) := Real.exp_injective hexp
  have hreal : (τ s : ℝ) = (τ t : ℝ) := mul_left_cancel₀ hrate.ne' (neg_inj.1 hlin)
  exact hst (NNReal.coe_injective hreal)

end BioProblems.Proofs.GrowingTissueLattice
