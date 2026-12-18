import Mathlib

namespace BioProblems.Statements.PolarizationFlux

noncomputable section

/- PMC7186159, FD1. Closed equal-volume discretization, symmetric conductances, fixed sources. -/
variable {ι : Type} [Fintype ι]

def flux (w : ι → ι → ℝ) (u : ι → ℝ) (i : ι) :=
  ∑ j, w i j * (u j - u i)

def rhs (w : ι → ι → ℝ) (q : ι → ℝ) (k : ℝ) (u : ι → ℝ) (i : ι) :=
  flux w u i + q i - k*u i

def Steady (w : ι → ι → ℝ) (q : ι → ℝ) (k : ℝ) (u : ι → ℝ) :=
  ∀ i, rhs w q k u i = 0

theorem nonvacuous : Steady (fun _ _ : Fin 2 => (1 : ℝ))
    (fun i => if i = 0 then 3 else 0) 1 (fun i => if i = 0 then 2 else 1) := by
  intro i
  fin_cases i <;> norm_num [rhs, flux, Fin.sum_univ_two]

end

end BioProblems.Statements.PolarizationFlux
