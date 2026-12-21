import BioProblems.Statements.AcidWaveFluxCone
open BioProblems.Statements.AcidWaveFluxCone

namespace BioProblems.Proofs.AcidWaveFluxCone

/- H₁, eq:tw-system, eq:tw-bc, thm:main, thm:pro, defeta and prop:asymptotic-estimates
   https://arxiv.org/src/2607.13944 -/

theorem solution_cone (r d a c v : ℝ) (hr : 0 < r) (hd : 0 < d)
    (ha : d ≤ a) (hc : 4*r*a ≤ c^2) (hv : 0 < v) (ht : v < 1) :
    0 < fluxRhs r d c v 0 ∧ fluxRhs r d c v (c/2) < 0 := by
  unfold fluxRhs
  constructor
  · simpa using mul_pos hr (sub_pos.mpr ht)
  · rw [sub_neg,lt_div_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_left ha hr.le,mul_pos (mul_pos hr hv) hd]

theorem solution_integral_decay (c r z vInt q q0 a b : ℝ)
    (bal : q-q0 = r*(z-vInt) - c*a + b) (hb : 0 ≤ b)
    (hu : q ≤ c/2) (hl : 0 ≤ q0) : r*(z-vInt)-c/2 ≤ c*a := by linarith

theorem solution_shooting (d r c v w p q : ℝ) (hd : 0 < d) (hr : 0 < r)
    (h : v < w) :
    0 < fluxRhs r d c v p - fluxRhs r d c w q + (p-q)*(c-p-q)/d := by
  have t : fluxRhs r d c v p - fluxRhs r d c w q + (p-q)*(c-p-q)/d = r*(w-v) := by
    unfold fluxRhs
    field_simp
    ring
  rw [t]
  exact mul_pos hr (sub_pos.mpr h)

end BioProblems.Proofs.AcidWaveFluxCone
