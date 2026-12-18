import BioProblems.Statements.InvasionExactProfiles

open BioProblems.Statements.InvasionExactProfiles

/- 1806.10627 · Systems (2) and (15), profiles (13) and (24), conditions (6)–(9), (16)–(19).
   Machine-checked component of TrackBEight §5. Scope and analytic arguments there. -/
namespace BioProblems.Proofs.InvasionExactProfiles
noncomputable section

theorem solution_no_growth_transport (h t : ℝ) :
    (h+3)*t-2 - logSlope h t - 2*t = -1 := by
  unfold logSlope
  ring

theorem solution_no_growth_enzyme (h t : ℝ) :
    logSlope h t ^2 - (1+h)*t*(1-t) + (1-h)*logSlope h t - h +
      (1+h)*(2+h)*t*(1-t) = 0 := by unfold logSlope; ring

theorem solution_printed_residual :
    (1/4:ℝ)^2 ≠ ((1/8:ℝ)^2)*(1/2) := by norm_num

theorem solution_logistic_cell (d k nu mu c : ℝ) (he : nu*k = d*k^2+mu) :
    d*k^2*c*(1-c)*(1-2*c) - nu*k*c*(1-c) + 2*d*k^2*c^2*(1-c)
      + mu*c*(1-c) = 0 := by rw [he]; ring

theorem solution_growth_matrix (u v c : ℝ) :
    matrixResidual 1 (1/2) (-v/2-u/4+c/4) (1/4) u 1 (1/2) c (1-v-3*u/4) = 0 := by
  unfold matrixResidual
  ring

theorem solution_growth_flux (u v c : ℝ) :
    v+u/2 + 2*(-v/2-u/4+c/4) = c/2 := by ring

-- General sufficient relations from (16)–(19), after eliminating u''.
theorem solution_growth_identity (nu q A B chi xi ell delta m l alpha beta U u v c w' : ℝ)
    (hq : q ≠ 0) (hn : nu ≠ 0) (hu : U ≠ 0)
    (hA : m*A*xi = nu*chi) (hB : m*B = delta + m*l*beta/alpha)
    (hC : A*nu*alpha = m*l*U*q) (ha : alpha ≠ 0)
    (hD : (A*nu/U - B)*xi = -q*chi)
    (hW : w' = A/U*(nu*v + alpha*c - beta*u) - B*v)
    (hL : chi*ell*nu*alpha = xi*m*l*beta) (hx : xi ≠ 0) :
    matrixResidual nu q w' delta u m l c (1-A*v-B*u) = 0 ∧
    chi*(v+ell*u)+xi*w'/q = xi*m*l*c/nu := by
  have hv : w' = -(q*chi/xi)*v + m*l*q/nu*c - m*l*q*beta/(nu*alpha)*u := by
    have h1 : A*nu/U-B = -(q*chi/xi) := by rw [← neg_div, eq_div_iff hx]; linarith
    have h2 : A*alpha/U = m*l*q/nu := by field_simp; linarith
    have h3 : A*beta/U = m*l*q*beta/(nu*alpha) := by field_simp; linear_combination beta*hC
    rw [hW]
    rw [show A/U*(nu*v + alpha*c - beta*u) - B*v =
      (A*nu/U-B)*v + (A*alpha/U)*c - (A*beta/U)*u by ring, h1,h2,h3]
  rw [hv]
  constructor
  · unfold matrixResidual
    rw [mul_assoc q m, show m*(1-l*c-(1-A*v-B*u)) = -m*l*c+m*A*v+m*B*u by ring, hB]
    have hm : m*A = nu*chi/xi := (eq_div_iff hx).mpr hA
    rw [hm]
    field_simp
    ring
  · field_simp
    linear_combination u*hL

theorem solution_matrix_positive (u v : ℝ) (hu : u ≤ 1) (hv : v ≤ 0) :
    1/4 ≤ 1-v-3*u/4 := by linarith

end
end BioProblems.Proofs.InvasionExactProfiles
