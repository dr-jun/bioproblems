import BioProblems.Statements.PolarizationFlux

open BioProblems.Statements.PolarizationFlux

namespace BioProblems.Proofs.PolarizationFlux

noncomputable section

variable {ι : Type} [Fintype ι] (w : ι → ι → ℝ)

theorem solution_balance (hw : ∀ i j, w i j = w j i) (u q : ι → ℝ) (k : ℝ) :
    ∑ i, rhs w q k u i = ∑ i, q i - k * ∑ i, u i := by
  have hc : ∑ i, flux w u i = -(∑ i, flux w u i) := by
    unfold flux
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hw j i]
    ring
  simp only [rhs, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

theorem solution_total (hw : ∀ i j, w i j = w j i) (u q : ι → ℝ) (k : ℝ)
    (hk : 0 < k) (h : Steady w q k u) : ∑ i, u i = (∑ i, q i)/k := by
  have b := solution_balance w hw u q k
  unfold Steady at h
  simp only [h, Finset.sum_const_zero] at b
  rw [eq_div_iff hk.ne']
  linarith

/-- Maximum principle at any site attaining the largest concentration. -/
theorem solution_maximum (hw : ∀ i j, 0 ≤ w i j) (u q : ι → ℝ) (k : ℝ)
    (hk : 0 < k) (h : Steady w q k u) (i : ι) (hi : ∀ j, u j ≤ u i) :
    u i ≤ q i/k := by
  have hf : flux w u i ≤ 0 := Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (hw i j) (sub_nonpos.mpr (hi j))
  have he := h i
  unfold rhs at he
  rw [le_div_iff₀ hk]
  linarith

theorem solution_comparison (hw : ∀ i j, 0 ≤ w i j) (u v q p : ι → ℝ)
    (k : ℝ) (hk : 0 < k) (hu : Steady w q k u) (hv : Steady w p k v)
    (hqp : ∀ i, q i ≤ p i) (j : ι) : u j ≤ v j := by
  have hd : Steady w (q-p) k (u-v) := by
    intro i
    have hflux : flux w (u-v) i = flux w u i - flux w v i := by
      unfold flux
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      simp only [Pi.sub_apply]
      ring
    have e := hu i
    have f := hv i
    unfold rhs at *
    rw [hflux, Pi.sub_apply, Pi.sub_apply]
    linarith
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (u-v) ⟨j, Finset.mem_univ _⟩
  have he := solution_maximum w hw _ _ _ hk hd i (fun l => hi l (Finset.mem_univ _))
  exact sub_nonpos.mp ((hi j (Finset.mem_univ _)).trans (he.trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hqp i)) hk.le)))

theorem solution_unique (hw : ∀ i j, 0 ≤ w i j) (u v q : ι → ℝ)
    (k : ℝ) (hk : 0 < k) (hu : Steady w q k u) (hv : Steady w q k v) : u = v := by
  funext j
  exact le_antisymm (solution_comparison w hw u v q q k hk hu hv (fun _ => le_rfl) j)
    (solution_comparison w hw v u q q k hk hv hu (fun _ => le_rfl) j)

end

end BioProblems.Proofs.PolarizationFlux
