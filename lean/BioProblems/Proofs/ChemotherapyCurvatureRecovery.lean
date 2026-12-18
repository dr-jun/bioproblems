import BioProblems.Statements.ChemotherapyCurvatureRecovery

open BioProblems.Statements.ChemotherapyCurvatureRecovery

namespace BioProblems.Proofs.ChemotherapyCurvatureRecovery

noncomputable section

theorem solution_total (l j a b d u p r x y : ℝ) :
    total l j a b d u p r x y = l*p-d*(x+y) := by
  unfold total
  ring

theorem solution_derivative (P X Y N : ℝ → ℝ) (l j a b d r t : ℝ)
    (h : ∀ z, HasDerivAt N (l*P z - d*(X z + Y z)) z)
    (hp : HasDerivAt P (-l*P t+j-a*P t) t)
    (hx : HasDerivAt X (a*P t) t) (hy : HasDerivAt Y (b*r) t) :
    HasDerivAt (deriv N) (bend l j a b d (P t) r) t := by
  have he : deriv N = fun z => l*P z - d*(X z + Y z) :=
    funext fun z => (h z).deriv
  rw [he]
  exact (hp.const_mul l).sub ((hx.add hy).const_mul d)

theorem solution_gap (l j a b d p r : ℝ) :
    gap l j a b d p r = (l+d)*a*p + d*b*r := by
  unfold gap bend
  ring

theorem solution_recovery (l j k a b d p r q s : ℝ)
    (h : p*s-q*r ≠ 0) (hl : 0 < l) (hd : 0 < d) :
    let g := gap l j a b d p r
    let f := gap l k a b d q s
    (g*s-f*r)/((l+d)*(p*s-q*r)) = a ∧
      (p*f-q*g)/(d*(p*s-q*r)) = b := by
  dsimp only
  rw [solution_gap, solution_gap]
  constructor <;> apply (div_eq_iff (mul_ne_zero (by positivity) h)).mpr <;> ring

theorem solution_single_ambiguity (l j a b d p r t : ℝ) :
    gap l j (a+t*d*r) (b-t*(l+d)*p) d p r = gap l j a b d p r := by
  rw [solution_gap, solution_gap]
  ring

theorem solution_distinct_positive :
    gap 1 1 1 4 1 1 1 = gap 1 1 2 2 1 1 1 ∧ (1:ℝ) ≠ 2 := by
  norm_num [gap,bend]

end

end BioProblems.Proofs.ChemotherapyCurvatureRecovery
