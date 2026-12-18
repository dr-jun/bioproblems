import BioProblems.Statements.TumourControlBox

open BioProblems.Statements.TumourControlBox

/- 2407.08345 · Problem (P), Theorems 1, 3 and 4.
   Machine-checked component of TrackBEight §4. Scope and analytic arguments there. -/
namespace BioProblems.Proofs.TumourControlBox
noncomputable section

theorem solution_compatibility (lo hi : ℝ) : (∃ s, boxed lo hi s) ↔ lo ≤ hi := by
  constructor
  · rintro ⟨s,hl,hh⟩
    exact hl.trans hh
  · exact fun h => ⟨lo, le_rfl, h⟩

theorem solution_interpolation (lo hi x y t : ℝ) (hx : boxed lo hi x) (hy : boxed lo hi y)
    (ht : 0 ≤ t) (hu : t ≤ 1) : boxed lo hi ((1-t)*x+t*y) := by
  rcases hx with ⟨a,b⟩
  rcases hy with ⟨c,d⟩
  constructor <;> nlinarith

theorem solution_state (g q v a : ℝ) :
    g*(q*v) + q*(-a*v) + a*(q*v) = g*(q*v) := by ring

theorem solution_energy (v m s : ℝ) :
    (v+m*s)^2 = v^2 + m^2*s^2 + m*(2*s*v) := by ring

theorem solution_penalty (e load lam pen eps J : ℝ)
    (he : 0 ≤ e) (hl : 0 ≤ load) (hlam : 0 < lam) (hp : 0 < eps)
    (h : cost e load lam + pen/eps ≤ J) : pen ≤ eps*J := by
  unfold cost at h
  rw [mul_comm, ← div_le_iff₀ hp]
  nlinarith

theorem solution_midpoint (x y : ℝ) :
    (x^2+y^2)/2 - ((x+y)/2)^2 = (x-y)^2/4 := by ring

end
end BioProblems.Proofs.TumourControlBox
