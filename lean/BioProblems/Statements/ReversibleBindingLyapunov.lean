import Mathlib

/-!
# BioProblems Statement: Reversible Drug-Receptor Binding Horn-Jackson Lyapunov Dissipation
Problem ID: `crn-global-attractor-conjecture`
Source: Craciun, Dickenstein, Shiu & Sturmfels (2009), DOI: 10.1016/j.jsc.2008.08.006
License: MIT
-/

namespace BioProblems.Statements.ReversibleBindingLyapunov

/-- Rate of change of the Horn-Jackson free-energy Lyapunov function along the reversible
mass-action binding reaction `E + S ⇌ ES` with forward rate `kf`, reverse rate `kr`,
and detailed-balanced equilibrium `(e*, s*, c*)` satisfying `kf * e* * s* = kr * c*`:
`dV/dt = (kr * c - kf * e * s) * (Real.log (e * s / (e* * s*)) - Real.log (c / c*))`. -/
noncomputable def lyapunovDeriv (kf kr e s c e_eq s_eq c_eq : ℝ) : ℝ :=
  (kr * c - kf * e * s) *
    (Real.log (e * s / (e_eq * s_eq)) - Real.log (c / c_eq))

/-- Non-vacuity witness: explicit positive mass-action binding parameters and off-equilibrium
concentrations where the Lyapunov dissipation is strictly negative. -/
theorem nonvacuous :
    ∃ kf kr e s c e_eq s_eq c_eq : ℝ,
      0 < kf ∧ 0 < kr ∧
      0 < e ∧ 0 < s ∧ 0 < c ∧
      0 < e_eq ∧ 0 < s_eq ∧ 0 < c_eq ∧
      kf * e_eq * s_eq = kr * c_eq ∧
      e * s / (e_eq * s_eq) ≠ c / c_eq := by
  refine ⟨1, 1, 2, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Target H1: For every positive detailed-balanced equilibrium `(e*, s*, c*)` and positive
state `(e, s, c)`, the Horn-Jackson Lyapunov derivative satisfies `dV/dt ≤ 0`, with
`dV/dt = 0` if and only if the reaction is at mass-action balance `kf * e * s = kr * c`. -/
def TargetH1 : Prop :=
  ∀ kf kr e s c e_eq s_eq c_eq : ℝ,
    0 < kf → 0 < kr →
    0 < e → 0 < s → 0 < c →
    0 < e_eq → 0 < s_eq → 0 < c_eq →
    kf * e_eq * s_eq = kr * c_eq →
    lyapunovDeriv kf kr e s c e_eq s_eq c_eq ≤ 0 ∧
    (lyapunovDeriv kf kr e s c e_eq s_eq c_eq = 0 ↔ kf * e * s = kr * c)

end BioProblems.Statements.ReversibleBindingLyapunov
