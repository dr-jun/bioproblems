import BioProblems.Statements.GrowthLawIdentity
open BioProblems.Statements.GrowthLawIdentity

/- ODE Tumor Growth Models, Eqs. (1)–(5), model comparison and power-law discussion.
   https://arxiv.org/src/1312.4857 -/
namespace BioProblems.Proofs.GrowthLawIdentity
noncomputable section

open Set

theorem solution_sharp :
    odds (powerSample 1) = (27/5)*odds (powerSample 0) ∧
    odds (powerSample 2) = (27/5)*odds (powerSample 1) ∧
    88/7 < powerSample 3 := by norm_num [odds,powerSample]

-- F is the difference of travel times in log population. G is the
-- difference of per-capita speeds. Its derivative is a difference of
-- at most two exponentials (constant derivatives are allowed).
theorem solution_four_samples (F G D H : ℝ → ℝ) (a b c d : ℝ)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hf : ∀ x ∈ Icc a d, HasDerivAt F (D x) x)
    (hg : ∀ x ∈ Icc a d, HasDerivAt G (H x) x)
    (hz : ∀ x ∈ Icc a d, D x = 0 → G x = 0)
    (fab : F a = F b) (fbc : F b = F c) (fcd : F c = F d) :
    ∃ u v, a < u ∧ u < v ∧ v < d ∧ H u = 0 ∧ H v = 0 := by
  have step (x y : ℝ) (hx : a ≤ x) (hy : y ≤ d) (h : x < y) (e : F x = F y) :
      ∃ z ∈ Ioo x y, G z = 0 := by
    have h1 : ∀ z ∈ Icc x y, HasDerivAt F (D z) z :=
      fun z h' => hf z ⟨hx.trans h'.1,h'.2.trans hy⟩
    obtain ⟨z,hz',he⟩ := exists_hasDerivAt_eq_zero (f' := D) h
      (fun z m => (h1 z m).continuousAt.continuousWithinAt) e
      (fun z m => h1 z (Ioo_subset_Icc_self m))
    exact ⟨z,hz',hz z ⟨hx.trans hz'.1.le,hz'.2.le.trans hy⟩ he⟩
  obtain ⟨r,⟨ar',rb⟩,er⟩ := step a b le_rfl (by linarith) hab fab
  obtain ⟨s,⟨bs,sc⟩,es⟩ := step b c hab.le hcd.le hbc fbc
  obtain ⟨t,⟨ct,td⟩,et⟩ := step c d (by linarith) le_rfl hcd fcd
  have next' (x y : ℝ) (hx : a < x) (hy : y < d) (h : x < y) (e : G x = G y) :
      ∃ z ∈ Ioo x y, H z = 0 := by
    have h1 : ∀ z ∈ Icc x y, HasDerivAt G (H z) z :=
      fun z h' => hg z ⟨hx.le.trans h'.1,h'.2.trans hy.le⟩
    exact exists_hasDerivAt_eq_zero (f' := H) h
      (fun z m => (h1 z m).continuousAt.continuousWithinAt) e
      (fun z m => h1 z (Ioo_subset_Icc_self m))
  obtain ⟨u,⟨ru,us⟩,eu⟩ := next' r s ar' (sc.trans hcd) (rb.trans bs) (er.trans es.symm)
  obtain ⟨v,⟨sv,vt⟩,ev⟩ := next' s t (hab.trans bs) td (sc.trans ct) (es.trans et.symm)
  exact ⟨u,v,ar'.trans ru,us.trans sv,vt.trans td,eu,ev⟩

theorem solution_two_zeros (m n k l x y : ℝ) (hm : m ≠ 0) (hxy : x < y)
    (a : m * Real.exp (k*x) = n * Real.exp (l*x))
    (b : m * Real.exp (k*y) = n * Real.exp (l*y)) : k = l ∧ m = n := by
  have e : Real.exp (k*x+l*y) = Real.exp (k*y+l*x) := by
    rw [Real.exp_add,Real.exp_add]
    apply mul_left_cancel₀ hm
    rw [← mul_assoc, ← mul_assoc, a, b]
    ring
  have he := Real.exp_injective e
  have hz : (k-l)*(y-x) = 0 := by linarith
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_pos.mpr hxy).ne')
  subst l
  exact ⟨rfl, mul_right_cancel₀ (Real.exp_pos _).ne' a⟩

end
end BioProblems.Proofs.GrowthLawIdentity
