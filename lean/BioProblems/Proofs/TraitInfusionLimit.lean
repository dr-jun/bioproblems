import BioProblems.Statements.TraitInfusionLimit

open BioProblems.Statements.TraitInfusionLimit

/- LaTeX contsyst, FunctionsR, Logistic, Competition, thm_asympt, cont_HC, cont_H, Cost and OCP
   https://arxiv.org/src/1612.04698 -/
namespace BioProblems.Proofs.TraitInfusionLimit
noncomputable section

theorem solution_constraint (h c t : ℝ) (hp : 0 < h+c) :
    t ≤ h/(h+c) ↔ 0 ≤ burden h c t := by
  rw [le_div_iff₀ hp];unfold burden;constructor <;> intro h1 <;> linarith
theorem solution_potential (a b c d x y : ℝ) (hc : 0 < c) (hb : 0 < b)
    (ha : b < a) (hd : c < d) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < c*x*(a*x+b*y)+b*y*(c*x+d*y) := by
  have q : c*x*(a*x+b*y)+b*y*(c*x+d*y) =
      c*(a-b)*x^2+b*(d-c)*y^2+b*c*(x+y)^2 := by ring
  rw [q]
  have p := sub_pos.mpr ha
  have r := sub_pos.mpr hd
  rcases h with h|h <;> positivity
theorem solution_barrier (t h c x y e : ℝ) 
    (ht : 0 ≤ t) (hu : t ≤ 1) (hx : h-e ≤ x) (hy : y ≤ c+e) :
    burden h c t-e ≤ burden x y t := by
  unfold burden
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left hy ht]
theorem solution_response (a b d u v : ℝ) :
    a*(1+b*v)-a*(1+b*u)-d*(u-v) = (v-u)*(a*b+d) := by ring

end
end BioProblems.Proofs.TraitInfusionLimit
