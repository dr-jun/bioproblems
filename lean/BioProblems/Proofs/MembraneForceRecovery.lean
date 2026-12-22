import BioProblems.Statements.MembraneForceRecovery
open BioProblems.Statements.MembraneForceRecovery

namespace BioProblems.Proofs.MembraneForceRecovery

/- PMC9320649 · Eqs. (1)–(5), §§2.1–2.2, Table 1 and Appendix A · https://pmc.ncbi.nlm.nih.gov/articles/PMC9320649/ -/
theorem solution_sign : pot (1/2)= -3/8 ∧ -pot (1/2) ≠ pot (1/2) := by norm_num [pot]
theorem solution_inverse (e t d v w x z u : ℝ) :
    e*t*v=d*e*w-d/e*pot x+u+z ↔ u=force e t d v w x z := by
  unfold force
  constructor <;> intro h <;> linarith
theorem solution_scale (e t d f l s v w p u q : ℝ)
    (he : 0 < e) (hf : 0 < f) (hl : 0 < l) (hs : 0 < s) :
    (l/f)*(e*t/s*v-d*e/l^2*w+d/e*p-u-q) =
    e/l*(t*l^2/(f*s))*v-d/f*(e/l)*w+(d/f)/(e/l)*p-l/f*u-l/f*q := by
  field_simp
theorem solution_one_sided (x y : ℝ) :
    -(x-y)^2 ≤ (pot x-pot y)*(x-y) := by
  unfold pot
  have h : 0 ≤ (x-y)^2*(x^2+x*y+y^2) := by
    apply mul_nonneg (sq_nonneg _)
    nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg (x+y)]
  nlinarith
theorem solution_ambiguity (e t d v w x z u : ℝ) :
    force e t d v w x (z+u)=force e t d v w x z-u := by unfold force; ring
theorem solution_smallest (x y z : ℝ) :
    (x-y)^2/2 ≤ (x-z)^2+(y-z)^2 := by nlinarith [sq_nonneg (x+y-2*z)]
theorem solution_exists {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    (A : Set E) (J : E → ℝ) (hA : IsClosed A) (h0 : 0 ∈ A) (hj : Continuous J)
    (bound : ∀ u ∈ A, ‖u‖ ≤ J u + 1) :
    ∃ u ∈ A, ∀ v ∈ A, J u ≤ J v := by
  let S := A ∩ {u | J u ≤ J 0}
  have hc : IsClosed S := hA.inter (isClosed_le hj continuous_const)
  have hz : (0:E) ∈ S := ⟨h0,le_refl (J 0)⟩
  have hk : IsCompact S := (isCompact_closedBall (0:E) (J 0+1)).of_isClosed_subset hc (by
    intro u hu
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (bound u hu.1).trans (by linarith [show J u ≤ J 0 from hu.2]))
  obtain ⟨u,hu,h⟩ := hk.exists_isMinOn ⟨0,hz⟩ hj.continuousOn
  refine ⟨u, hu.1, ?_⟩
  intro v hv
  by_cases q : J v ≤ J 0
  · exact h (show v ∈ S from ⟨hv,q⟩)
  · exact (h hz).trans (le_of_not_ge q)
theorem solution_rescale (j r k : ℝ) (p : 0 < k) (h : k*r^2 ≤ j) :
    r ≤ j/k+1 := by
  have u : r^2 ≤ j/k := (le_div_iff₀ p).mpr (by nlinarith)
  nlinarith [sq_nonneg (r-1/2)]
theorem solution_projection (a b f g : ℝ) (e : a+b=f+g) :
    a-f= -(b-g) := by linarith
theorem solution_pair_optimum (x y t : ℝ) (h : 0 < t) :
    (y/(1+t)-y)^2+t*(y/(1+t))^2 ≤ (x-y)^2+t*x^2 := by
  have p : 0 < 1+t := by linarith
  have e : (x-y)^2+t*x^2-((y/(1+t)-y)^2+t*(y/(1+t))^2)=
      (1+t)*(x-y/(1+t))^2 := by
    field_simp
    ring
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg p.le (sq_nonneg _) :
    0 ≤ (x-y)^2+t*x^2-((y/(1+t)-y)^2+t*(y/(1+t))^2))

end BioProblems.Proofs.MembraneForceRecovery
