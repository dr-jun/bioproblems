import BioProblems.Statements.SparseGroupResolvent
open BioProblems.Statements.SparseGroupResolvent

/- C1–C4, gT2, varin1–varin2, u1sparsity, u2sparsity and projection in final theorem. Remark immediately after it asking whether every optimal control vanishes for sufficiently large kappa.
   https://arxiv.org/src/2104.09814 -/
namespace BioProblems.Proofs.SparseGroupResolvent
noncomputable section

-- Weighted diffusion after testing the equation for alpha*mu+phi.
theorem solution_diffusion (a c x y z : ℝ) (ha : 0 < a) :
    0 ≤ (x^2 - x*y)/a + z^2 - c*y*z + (1+1/a+c^2)*y^2 := by
  have h : 0 ≤ ((x-y/2)^2 + 3*y^2/4)/a := by positivity
  have j : 0 ≤ (z-c*y/2)^2 + 3*(c*y)^2/4 + y^2 := by positivity
  have eq : (x^2-x*y)/a + z^2 - c*y*z + (1+1/a+c^2)*y^2 =
      ((x-y/2)^2+3*y^2/4)/a + ((z-c*y/2)^2+3*(c*y)^2/4+y^2) := by ring
  rw [eq]
  exact add_nonneg h j

-- The maximum is taken over all times, including zero and T.
theorem solution_amplitude {I : Type} (Y : I → ℝ) (t : I) (M H g : ℝ)
    (hm : 0 ≤ M) (hh : 0 ≤ H) (hg : 0 ≤ g)
    (hmax : ∀ s, Y s ≤ M) (ht : Y t = M)
    (hint : ∀ s, (Y s)^2 ≤ 2*H*M*g) :
    ∀ s, Y s ≤ 2*H*g := by
  intro s
  apply le_trans (hmax s)
  rcases hm.eq_or_lt with h|h
  · rw [← h]
    positivity
  have e := hint t
  rw [ht] at e
  exact le_of_mul_le_mul_right (by nlinarith) h

-- A uniform tracking-loss estimate implies an exact, finite penalty.
-- No separation constant or multiplier estimate enters this step.
theorem solution_exact_penalty {U : Type} [Zero U]
    (J E G : U → ℝ) (c b k : ℝ) (hb : 0 < b)
    (hk : c ≤ k) (hg : ∀ u, 0 ≤ G u) (hz : G 0 = 0) (he : E 0 = 0)
    (hpos : ∀ u, u ≠ 0 → 0 < E u) (hlip : ∀ u, -c*G u ≤ J u - J 0) :
    ∀ u, J 0 + b*E 0/2 + k*G 0 ≤ J u + b*E u/2 + k*G u ∧
      (J u + b*E u/2 + k*G u = J 0 + b*E 0/2 + k*G 0 ↔ u = 0) := by
  intro u
  by_cases h : u = 0
  · subst u
    simp
  have hp := mul_pos hb (hpos u h)
  have hi := mul_le_mul_of_nonneg_right hk (hg u)
  have hs : J 0 + b*E 0/2 + k*G 0 < J u + b*E u/2 + k*G u := by
    rw [he, hz]
    linarith [hlip u]
  exact ⟨hs.le, iff_of_false hs.ne' h⟩

-- Pair the variational inequality with zero at each time.
theorem solution_group (n d k b a : ℝ) (hn : 0 ≤ n) (hb : 0 < b)
    (dual : -d*n ≤ a) (vi : a+k*n+b*n^2 ≤ 0)
    (atZero : n = 0 → d ≤ k) : n = 0 ↔ d ≤ k := by
  refine ⟨atZero, fun h => ?_⟩
  by_contra hne
  linarith [mul_pos hb (sq_pos_of_ne_zero hne), mul_le_mul_of_nonneg_right h hn]

end
end BioProblems.Proofs.SparseGroupResolvent
