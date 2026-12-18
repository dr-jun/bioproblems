import BioProblems.Statements.DelayedTumourPeriod

open BioProblems.Statements.DelayedTumourPeriod

/- TrackBNine · Eqs. (9)–(12), (18)–(19), (23), Theorems 4 and 8, conjectures after Figs. 6–8
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4871966.1/PMC4871966.1.xml -/
namespace BioProblems.Proofs.DelayedTumourPeriod
noncomputable section

theorem solution_wrong_delay_bound {F : ℝ → ℝ} {a : ℝ} (hf : law F a) (g : ℝ) :
    (a-g)*0 < rhs F g 0 1 := by
  have h := hf.2.1 (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr zero_le_one) zero_lt_one
  simpa [rhs,hf.1] using h

theorem solution_correct_bound {F : ℝ → ℝ} {a : ℝ} (hf : law F a) (g x y : ℝ)
    (hy : 0 ≤ y) : rhs F g x y ≤ a*y-g*x := by
  rcases hy.eq_or_lt with h|h
  · rw [← h]
    simp [rhs,hf.1]
  · unfold rhs
    linarith [hf.2.2.1 y h]

theorem solution_product_derivative (r p : ℝ → ℝ) (x v : ℝ)
    (hp : HasDerivAt p v x) (hr : r = fun t => t^3*p t) :
    HasDerivAt r (x^2*(3*p x+x*v)) x := by
  rw [hr]
  have h := ((hasDerivAt_id' x).pow 3).mul hp
  rw [show x^2*(3*p x+x*v) = ((↑(3:ℕ):ℝ)*x^(3-1:ℕ)*1)*p x+x^3*v by norm_num; ring]
  exact h

theorem solution_ratio_contact {F : ℝ → ℝ} {a : ℝ} (hf : law F a)
    (g x y z c : ℝ) (hc : 1 < c) (hy : 0 < y) (hz : 0 ≤ z) (hb : z ≤ c*y) :
    rhs F g (c*x) z < c * rhs F g x y := by
  have h1 : F z ≤ F (c*y) := hf.2.1.monotoneOn hz (hz.trans hb) hb
  have h2 := hf.2.2.2 y c hy hc
  unfold rhs
  linarith

theorem solution_unique {F : ℝ → ℝ} {a : ℝ} (hf : law F a)
    (g : ℝ → ℝ) (τ : ℝ) (u v : ℝ → ℝ)
    (hu : ∀ t, 0 < u t) (hv : ∀ t, 0 < v t)
    (du : ∀ t, HasDerivAt u (rhs F (g t) (u t) (u (t-τ))) t)
    (dv : ∀ t, HasDerivAt v (rhs F (g t) (v t) (v (t-τ))) t)
    (maxuv : ∃ t, ∀ s, u s / v s ≤ u t / v t)
    (maxvu : ∃ t, ∀ s, v s / u s ≤ v t / u t) :
    u = v := by
  have compare : ∀ U V : ℝ → ℝ, (∀ t, 0 < U t) → (∀ t, 0 < V t) →
      (∀ t, HasDerivAt U (rhs F (g t) (U t) (U (t-τ))) t) →
      (∀ t, HasDerivAt V (rhs F (g t) (V t) (V (t-τ))) t) →
      (∃ t, ∀ s, U s / V s ≤ U t / V t) → ∀ s, U s ≤ V s := by
    rintro U V hU hV dU dV ⟨t,ht⟩ s
    let c := U t / V t
    have bound : ∀ r, U r ≤ c*V r := fun r => (div_le_iff₀ (hV r)).mp (ht r)
    have he : U t = c*V t := (div_mul_cancel₀ _ (hV t).ne').symm
    by_cases hc : c ≤ 1
    · exact (bound s).trans (by nlinarith [hV s])
    have hm : IsLocalMax (fun r => U r - c*V r) t := by
      apply IsMaxOn.isLocalMax (s := Set.univ) _ Filter.univ_mem
      intro r _
      change U r - c*V r ≤ U t - c*V t
      linarith [bound r]
    have hzero := hm.hasDerivAt_eq_zero ((dU t).sub ((dV t).const_mul c))
    rw [he] at hzero
    have hlt := solution_ratio_contact hf (g t) (V t) (V (t-τ)) (U (t-τ)) c
      (lt_of_not_ge hc) (hV _) (hU _).le (bound _)
    linarith
  funext t
  exact le_antisymm (compare u v hu hv du dv maxuv t) (compare v u hv hu dv du maxvu t)

theorem solution_mean_threshold {ι : Type} [TopologicalSpace ι]
    (L : C(ι, ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ f g : C(ι, ℝ), (∀ t, f t ≤ g t) → L f ≤ L g)
    (h1 : L 1 = 1) (q e : C(ι, ℝ)) (hexp : ∀ t, e t = Real.exp (q t))
    (h0 : L q = 0) (a g ρ : ℝ) (ha : g < a) (hg : 0 < g)
    (he : ρ*g = a*L e) : 1 < ρ := by
  have hj := hL (q+1) e (fun t => by
    rw [hexp]
    exact Real.add_one_le_exp (q t))
  rw [map_add,h0,h1,zero_add] at hj
  nlinarith

theorem solution_critical_decay {F : ℝ → ℝ} {a : ℝ} (hf : law F a)
    (g x y z c ρ : ℝ) (ha : 0 < a) (hy : 0 < y) (hz : 0 ≤ z) (hb : z ≤ c*y)
    (hc : 0 < c) (hp : 0 < ρ) (hρ : ρ ≤ 1) :
    rhs F g (c*x) z < c*((a/ρ)*y-g*x) := by
  have h1 : F z ≤ F (c*y) := hf.2.1.monotoneOn hz (hz.trans hb) hb
  have h2 := hf.2.2.1 _ (mul_pos hc hy)
  have h3 : a ≤ a/ρ := (le_div_iff₀ hp).mpr (by nlinarith)
  unfold rhs
  linarith [mul_le_mul_of_nonneg_right h3 (mul_pos hc hy).le]

theorem solution_zero_history {F : ℝ → ℝ} {a : ℝ} (hf : law F a) (g : ℝ) :
    rhs F g 0 0 = 0 := by simp [rhs,hf.1]

end
end BioProblems.Proofs.DelayedTumourPeriod
