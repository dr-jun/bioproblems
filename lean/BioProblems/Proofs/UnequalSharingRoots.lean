import BioProblems.Statements.UnequalSharingRoots
open BioProblems.Statements.UnequalSharingRoots

namespace BioProblems.Proofs.UnequalSharingRoots

/- arXiv:2001.11618v1 · Replicator equations and simplified public goods model fit-exsi and fit+exsi · https://arxiv.org/abs/2001.11618v1 -/
theorem solution_order (a b x y : ℝ) (ha : b < a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (h : x < y) : gain a b x < gain a b y ↔ a*b*x*y < 1 := by
  have h1 : 0 < y := by linarith
  have h2 : 0 < a := by linarith
  have eq : gain a b y - gain a b x =
      (a-b)*(y-x)*(1-a*b*x*y)/((1+a*x)*(1+b*x)*(1+a*y)*(1+b*y)) := by
    unfold gain; field_simp; ring
  rw [← sub_pos,eq,div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr ha) (sub_pos.mpr h)),sub_pos]
theorem solution_tangent (x : ℝ) (hx : 0 ≤ x) :
    gain 4 1 x ≤ 1/3 ∧ (gain 4 1 x = 1/3 ↔ x = 1/2) := by
  have h : 1/3-gain 4 1 x = (2*x-1)^2/(3*(1+4*x)*(1+x)) := by
    unfold gain; field_simp; ring
  have hp : 0 < 3*(1+4*x)*(1+x) := by positivity
  constructor
  · exact sub_nonneg.mp (h.symm ▸ (show 0 ≤ (2*x-1)^2/(3*(1+4*x)*(1+x)) from by positivity))
  · constructor
    · intro e
      have h0 : (2*x-1)^2/(3*(1+4*x)*(1+x)) = 0 := by linarith
      have := (div_eq_zero_iff.mp h0).resolve_right hp.ne'
      nlinarith
    · rintro rfl; norm_num [gain]

end BioProblems.Proofs.UnequalSharingRoots
