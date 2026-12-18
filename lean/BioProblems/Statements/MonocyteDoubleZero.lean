import Mathlib

namespace BioProblems.Statements.MonocyteDoubleZero

noncomputable section

/-! Hernandez-Lopez et al., PMC12738628, (1)–(10), proof of Theorem 2.4.
The letter v denotes the CTL loss rate δ. L is λ and w denotes ω.
a₁ in (10) is the sum of principal minors, not the trace. -/
open Matrix

def steady (r b g a L β v ρ η w C T M : ℝ) : Prop :=
  r*C*(1-b*C)*(C-g)-a*C*T = 0 ∧ L*C+β*M*T-v*T = 0 ∧ ρ-η*M-w*C*M = 0

def Q (r b g a L β v ρ η w C : ℝ) :=
  r*(1-b*C)*(C-g)*(v*(η+w*C)-β*ρ)-a*L*(η+w*C)*C

def TargetElimination : Prop :=
  ∀ r b g a L β v ρ η w C T M : ℝ, 0 < C → 0 < η+w*C → 0 < v*(η+w*C)-β*ρ →
    (steady r b g a L β v ρ η w C T M ↔
      M = ρ/(η+w*C) ∧ T = L*(η+w*C)*C/(v*(η+w*C)-β*ρ) ∧ Q r b g a L β v ρ η w C = 0)

def monoJac (r b g a L β v η w C T M : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-r*(g+C*(-2+3*b*C-2*b*g))-a*T, -a*C, 0;
     L, β*M-v, β*T; -w*M, 0, -η-w*C]

def exampleJ := monoJac 14 (1/2) (3/7) 4 2 1 3 1 1 1 1 1

def cubic (d m t s : ℝ) := s^3-t*s^2+m*s-d

def TargetDouble : Prop :=
  ∀ d m t : ℝ, (∃ c : ℝ, ∀ s : ℝ, cubic d m t s = s^2*(s-c)) ↔ d = 0 ∧ m = 0

theorem nonvacuous :
    steady 14 (1/2) (3/7) 4 2 1 3 2 1 1 1 1 1 ∧
    Q 14 (1/2) (3/7) 4 2 1 3 2 1 1 1 = 0 := by
  norm_num [steady,Q]

end

end BioProblems.Statements.MonocyteDoubleZero
