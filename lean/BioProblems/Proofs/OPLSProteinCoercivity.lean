import BioProblems.Statements.OPLSProteinCoercivity

/-!
# Clean-Room Proof: Coercivity, Collision-Barrier Confinement, and Smooth Descent for OPLS Protein Energy

Independent clean-room formalization of the three analytical OPLS macromolecular optimization
foundations (`arxiv-1810.03358`):
1. Pairwise Lennard-Jones 12-6 + Coulomb coercivity and strict collision barrier (`r ≥ δ > 0`).
2. Arbitrary `N`-atom macromolecular energy lower bound and uniform sublevel interatomic clearance.
3. Smooth `L`-Lipschitz gradient descent lemma via the fundamental theorem of calculus and
   telescoping `O(1/k)` stationary-point convergence.
-/

namespace BioProblems.Proofs.OPLSProteinCoercivity

open Finset MeasureTheory
open scoped BigOperators
open BioProblems.Statements.OPLSProteinCoercivity

noncomputable section

private lemma pair_coercive (ε σ α : ℝ) (hε : 0 < ε) (hσ : 0 < σ) :
    (∃ M : ℝ, ∀ r : ℝ, 0 < r → M ≤ nonbondedPairEnergy ε σ α r) ∧
    (∀ E_cap : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → nonbondedPairEnergy ε σ α r ≤ E_cap → δ ≤ r) := by
  let β : ℝ := α / σ
  let u₀ : ℝ := max 1 (|β| / ε + 1)
  have hu₀_ge1 : 1 ≤ u₀ := le_max_left _ _
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le zero_lt_one hu₀_ge1
  have hu₀_gt : |β| / ε < u₀ := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hcore : ∀ r : ℝ, 0 < r →
      ε * (σ / r) ^ 12 - 2 * ε - |β| * u₀ ≤ nonbondedPairEnergy ε σ α r := by
    intro r hr
    set u : ℝ := σ / r
    have hu_pos : 0 < u := div_pos hσ hr
    have hrewrite : nonbondedPairEnergy ε σ α r =
        ε * u ^ 12 + (2 * ε * (u ^ 6 - 1) ^ 2 - 2 * ε) + (ε * u ^ 12 + β * u) := by
      dsimp [nonbondedPairEnergy, β, u]
      field_simp [hσ.ne', hr.ne']
      ring
    rw [hrewrite]
    have hsq : 0 ≤ 2 * ε * (u ^ 6 - 1) ^ 2 := by positivity
    have hlin : -|β| * u₀ ≤ ε * u ^ 12 + β * u := by
      by_cases hle : u ≤ u₀
      · have hβu : -(|β| * u₀) ≤ β * u := by
          have h1 : -|β| ≤ β := neg_abs_le β
          have h2 : |β| * u ≤ |β| * u₀ := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_right h1 hu_pos.le]
        have hpow : 0 ≤ ε * u ^ 12 := by positivity
        linarith
      · push Not at hle
        have hu_gt1 : 1 < u := lt_of_le_of_lt hu₀_ge1 hle
        have hu11 : u ≤ u ^ 11 := by
          have h1 : (1 : ℝ) ≤ u ^ 10 := one_le_pow₀ hu_gt1.le
          calc u = u * 1 := (mul_one u).symm
            _ ≤ u * u ^ 10 := mul_le_mul_of_nonneg_left h1 hu_pos.le
            _ = u ^ 11 := by ring
        have hβ_le : |β| ≤ ε * u ^ 11 := by
          have h1 : |β| < ε * u₀ := by linarith [(div_lt_iff₀ hε).1 hu₀_gt]
          have h2 : ε * u₀ < ε * u := mul_lt_mul_of_pos_left hle hε
          have h3 : ε * u ≤ ε * u ^ 11 := mul_le_mul_of_nonneg_left hu11 hε.le
          linarith
        have h12 : |β| * u ≤ ε * u ^ 12 := by
          calc |β| * u ≤ (ε * u ^ 11) * u := mul_le_mul_of_nonneg_right hβ_le hu_pos.le
            _ = ε * u ^ 12 := by ring
        have hneg : -|β| * u ≤ β * u := mul_le_mul_of_nonneg_right (neg_abs_le β) hu_pos.le
        have hnonneg : 0 ≤ |β| * u₀ := mul_nonneg (abs_nonneg _) hu₀_pos.le
        linarith
    linarith
  refine ⟨⟨-2 * ε - |β| * u₀, fun r hr => by
    have hpow : 0 ≤ ε * (σ / r) ^ 12 := by positivity
    linarith [hcore r hr]⟩, fun E_cap => ?_⟩
  let B : ℝ := max 1 ((E_cap + 2 * ε + |β| * u₀) / ε + 1)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  have hB_gt : (E_cap + 2 * ε + |β| * u₀) / ε < B :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  refine ⟨σ / B, div_pos hσ hB_pos, fun r hr hle => ?_⟩
  set u : ℝ := σ / r
  have hu_pos : 0 < u := div_pos hσ hr
  have h12_lt : u ^ 12 < B := by
    have h1 : ε * u ^ 12 ≤ E_cap + 2 * ε + |β| * u₀ := by linarith [hcore r hr]
    have h2 : E_cap + 2 * ε + |β| * u₀ < ε * B := by linarith [(div_lt_iff₀ hε).1 hB_gt]
    nlinarith
  have hu_le_B : u ≤ B := by
    by_cases hu1 : u ≤ 1
    · exact hu1.trans hB_ge1
    · push Not at hu1
      have h1 : (1 : ℝ) ≤ u ^ 11 := one_le_pow₀ hu1.le
      have hu_le12 : u ≤ u ^ 12 := by
        calc u = u * 1 := (mul_one u).symm
          _ ≤ u * u ^ 11 := mul_le_mul_of_nonneg_left h1 hu_pos.le
          _ = u ^ 12 := by ring
      exact hu_le12.trans h12_lt.le
  rw [div_le_iff₀ hB_pos]
  have := (div_le_iff₀ hr).1 hu_le_B
  linarith

private lemma stretchEnergy_nonneg {N : ℕ} (bonds : List (BondTerm N)) (x : Conformation N)
    (hK : ∀ b ∈ bonds, 0 ≤ b.K) : 0 ≤ stretchEnergy bonds x := by
  induction bonds with
  | nil => simp [stretchEnergy]
  | cons b bs ih =>
      simp only [stretchEnergy, List.map_cons, List.sum_cons]
      have hb : 0 ≤ b.K * (‖x b.i - x b.j‖ - b.r₀) ^ 2 :=
        mul_nonneg (hK b (by simp)) (sq_nonneg _)
      have hbs : 0 ≤ stretchEnergy bs x := ih (fun b' hb' => hK b' (by simp [hb']))
      exact add_nonneg hb hbs

private lemma descent_lemma {m : ℕ} (E : EuclideanSpace ℝ (Fin m) → ℝ) (L : ℝ)
    (hE : Differentiable ℝ E) (hLip : ∀ x y, ‖gradRn E x - gradRn E y‖ ≤ L * ‖x - y‖)
    (x y : EuclideanSpace ℝ (Fin m)) :
    E y ≤ E x + inner ℝ (gradRn E x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  let d : EuclideanSpace ℝ (Fin m) := y - x
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun s => x + s • d
  have hgrad_fderiv : ∀ z v, fderiv ℝ E z v = inner ℝ (gradRn E z) v := fun z v => by
    dsimp [gradRn]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))).symm
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r => E (γ r)) (inner ℝ (gradRn E (γ s)) d) s := by
    intro s
    have hγ : HasDerivAt γ d s := by
      have h1 : HasDerivAt (fun r : ℝ => r • d) ((1 : ℝ) • d) s := (hasDerivAt_id' s).smul_const d
      simpa [γ] using h1.const_add x
    have hcomp := (hE (γ s)).hasFDerivAt.comp_hasDerivAt s hγ
    rw [hgrad_fderiv] at hcomp
    exact hcomp
  have hcont_grad : Continuous (gradRn E) := by
    refine Metric.continuous_iff.2 fun z ε hε => ?_
    refine ⟨ε / (max L 1), div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), fun w hw => ?_⟩
    rw [dist_eq_norm] at hw ⊢
    have hLle : L ≤ max L 1 := le_max_left _ _
    have hmax_pos : 0 < max L 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc ‖gradRn E w - gradRn E z‖ ≤ L * ‖w - z‖ := hLip w z
      _ ≤ max L 1 * ‖w - z‖ := mul_le_mul_of_nonneg_right hLle (norm_nonneg _)
      _ < max L 1 * (ε / max L 1) := mul_lt_mul_of_pos_left hw hmax_pos
      _ = ε := mul_div_cancel₀ ε hmax_pos.ne'
  have hcont_γ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hcont_ip : Continuous (fun s => inner ℝ (gradRn E (γ s)) d) :=
    (hcont_grad.comp hcont_γ).inner continuous_const
  have hftc : ∫ s in (0 : ℝ)..1, inner ℝ (gradRn E (γ s)) d = E y - E x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont_ip.intervalIntegrable 0 1)
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ1 : γ 1 = y := by simp [γ, d]
    simpa [hγ0, hγ1] using h
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      inner ℝ (gradRn E (γ s)) d ≤ inner ℝ (gradRn E x) d + L * ‖d‖ ^ 2 * s := by
    intro s hs
    have hdiff : inner ℝ (gradRn E (γ s)) d - inner ℝ (gradRn E x) d =
        inner ℝ (gradRn E (γ s) - gradRn E x) d :=
      (inner_sub_left _ _ _).symm
    have hcs : inner ℝ (gradRn E (γ s) - gradRn E x) d ≤ ‖gradRn E (γ s) - gradRn E x‖ * ‖d‖ :=
      real_inner_le_norm _ _
    have hlip_s : ‖gradRn E (γ s) - gradRn E x‖ ≤ L * (s * ‖d‖) := by
      have hsub : γ s - x = s • d := by simp [γ]
      have hnorm : ‖γ s - x‖ = s * ‖d‖ := by
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      simpa [hnorm] using hLip (γ s) x
    have hmul := mul_le_mul_of_nonneg_right hlip_s (norm_nonneg d)
    nlinarith
  have hi1 : IntervalIntegrable (fun _ : ℝ => inner ℝ (gradRn E x) d) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun s : ℝ => L * ‖d‖ ^ 2 * s) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hint_le : (∫ s in (0 : ℝ)..1, inner ℝ (gradRn E (γ s)) d) ≤
      ∫ s in (0 : ℝ)..1, (inner ℝ (gradRn E x) d + L * ‖d‖ ^ 2 * s) :=
    intervalIntegral.integral_mono_on zero_le_one (hcont_ip.intervalIntegrable 0 1) (hi1.add hi2) hbound
  have hrhs : (∫ s in (0 : ℝ)..1, (inner ℝ (gradRn E x) d + L * ‖d‖ ^ 2 * s)) =
      inner ℝ (gradRn E x) d + (L / 2) * ‖d‖ ^ 2 := by
    have hint_s : (∫ s in (0 : ℝ)..1, s) = 1 / 2 := by
      have h : (∫ s in (0 : ℝ)..1, s) = (1 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => s ^ 2 / 2)
          (f' := fun s : ℝ => s)
          (fun s _ => (((hasDerivAt_id' s).pow 2).div_const 2).congr_deriv (by ring))
          (continuous_id.intervalIntegrable 0 1)
      linarith
    rw [intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_s]
    simp only [sub_zero, smul_eq_mul, one_mul]
    ring
  rw [hftc, hrhs] at hint_le
  dsimp only [d] at hint_le
  linarith

theorem solution_main : Target := by
  refine ⟨?_, ?_, ?_⟩
  · exact pair_coercive
  · intro N bonds ε σ q C_cul auxEnergy M_aux hK hε hσ haux
    have hpair_lb : ∀ i j : Fin N,
        ∃ M : ℝ, ∀ r : ℝ, 0 < r →
          M ≤ nonbondedPairEnergy (Real.sqrt (ε i * ε j)) (Real.sqrt (σ i * σ j))
            (C_cul * q i * q j) r := fun i j =>
      (pair_coercive _ _ _ (Real.sqrt_pos.2 (mul_pos (hε i) (hε j)))
        (Real.sqrt_pos.2 (mul_pos (hσ i) (hσ j)))).1
    choose M_pair hM_pair using hpair_lb
    let totalM : ℝ := ∑ i : Fin N, ∑ j ∈ univ.filter (fun j : Fin N => i < j), M_pair i j
    have hnb_ge : ∀ x : Conformation N, IsCollisionFree x → totalM ≤ nonbondedEnergy ε σ q C_cul x := by
      intro x hx
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.1 hj).2
      exact hM_pair i j ‖x i - x j‖ (hx i j (ne_of_lt hij))
    refine ⟨⟨totalM + M_aux, fun x hx => ?_⟩, fun E_cap => ?_⟩
    · dsimp [oplsEnergy]
      linarith [stretchEnergy_nonneg bonds x hK, hnb_ge x hx, haux x]
    · have hpair_bar : ∀ i j : Fin N,
          ∃ δ : ℝ, 0 < δ ∧
            ∀ r : ℝ, 0 < r →
              nonbondedPairEnergy (Real.sqrt (ε i * ε j)) (Real.sqrt (σ i * σ j))
                (C_cul * q i * q j) r ≤ E_cap - M_aux - totalM + M_pair i j → δ ≤ r := fun i j =>
        (pair_coercive _ _ _ (Real.sqrt_pos.2 (mul_pos (hε i) (hε j)))
          (Real.sqrt_pos.2 (mul_pos (hσ i) (hσ j)))).2 (E_cap - M_aux - totalM + M_pair i j)
      choose δ_pair hδ_pos hδ_bar using hpair_bar
      let S_δ : Finset ℝ := insert 1 ((univ : Finset (Fin N × Fin N)).image fun p => δ_pair p.1 p.2)
      let δ : ℝ := S_δ.min' (Finset.insert_nonempty _ _)
      have hδ_gt : 0 < δ := by
        rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hyimg
        · exact zero_lt_one
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hyimg
          exact hδ_pos p.1 p.2
      have hδ_le_pair : ∀ i j : Fin N, δ ≤ δ_pair i j := fun i j =>
        Finset.min'_le S_δ (δ_pair i j)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun p : Fin N × Fin N => δ_pair p.1 p.2)
            (mem_univ (i, j))))
      refine ⟨δ, hδ_gt, fun x hx hEcap i j hij => ?_⟩
      have hpair_dist : ∀ a b : Fin N, a < b → δ ≤ ‖x a - x b‖ := by
        intro a b hab
        have hnb_sub : nonbondedEnergy ε σ q C_cul x - totalM =
            ∑ p : Fin N, ∑ s ∈ univ.filter (fun s : Fin N => p < s),
              (nonbondedPairEnergy (Real.sqrt (ε p * ε s)) (Real.sqrt (σ p * σ s))
                (C_cul * q p * q s) ‖x p - x s‖ - M_pair p s) := by
          dsimp [nonbondedEnergy, totalM]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_sub_distrib]
        have hterm_nn : ∀ p : Fin N, ∀ s ∈ univ.filter (fun s : Fin N => p < s),
            0 ≤ nonbondedPairEnergy (Real.sqrt (ε p * ε s)) (Real.sqrt (σ p * σ s))
              (C_cul * q p * q s) ‖x p - x s‖ - M_pair p s := fun p s hs =>
          sub_nonneg.2 (hM_pair p s ‖x p - x s‖ (hx p s (ne_of_lt (Finset.mem_filter.1 hs).2)))
        have hinner_le :
            nonbondedPairEnergy (Real.sqrt (ε a * ε b)) (Real.sqrt (σ a * σ b))
              (C_cul * q a * q b) ‖x a - x b‖ - M_pair a b ≤
            ∑ s ∈ univ.filter (fun s : Fin N => a < s),
              (nonbondedPairEnergy (Real.sqrt (ε a * ε s)) (Real.sqrt (σ a * σ s))
                (C_cul * q a * q s) ‖x a - x s‖ - M_pair a s) :=
          Finset.single_le_sum (hterm_nn a) (Finset.mem_filter.2 ⟨mem_univ b, hab⟩)
        have houter_le :
            (∑ s ∈ univ.filter (fun s : Fin N => a < s),
              (nonbondedPairEnergy (Real.sqrt (ε a * ε s)) (Real.sqrt (σ a * σ s))
                (C_cul * q a * q s) ‖x a - x s‖ - M_pair a s)) ≤
            nonbondedEnergy ε σ q C_cul x - totalM := by
          rw [hnb_sub]
          exact Finset.single_le_sum (fun p _ => Finset.sum_nonneg (hterm_nn p)) (mem_univ a)
        have hcap_ab :
            nonbondedPairEnergy (Real.sqrt (ε a * ε b)) (Real.sqrt (σ a * σ b))
              (C_cul * q a * q b) ‖x a - x b‖ ≤ E_cap - M_aux - totalM + M_pair a b := by
          dsimp [oplsEnergy] at hEcap
          linarith [stretchEnergy_nonneg bonds x hK, haux x]
        exact (hδ_le_pair a b).trans (hδ_bar a b ‖x a - x b‖ (hx a b (ne_of_lt hab)) hcap_ab)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hpair_dist i j hlt
      · simpa [norm_sub_rev] using hpair_dist j i hgt
  · intro m E L E_inf x₀ hL hE hLip hEinf
    have hstep : ∀ t : ℕ,
        E (gdStep E L (t + 1) x₀) ≤
          E (gdStep E L t x₀) - (1 / (2 * L)) * ‖gradRn E (gdStep E L t x₀)‖ ^ 2 := by
      intro t
      set xt := gdStep E L t x₀
      set g := gradRn E xt
      have hsub : gdStep E L (t + 1) x₀ - xt = -(L⁻¹ • g) := by
        simp [gdStep, xt, g]
      have hdesc := descent_lemma E L hE hLip xt (gdStep E L (t + 1) x₀)
      rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
          norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL)] at hdesc
      have hsimp : -(L⁻¹ * ‖g‖ ^ 2) + L / 2 * (L⁻¹ * ‖g‖) ^ 2 = -(1 / (2 * L)) * ‖g‖ ^ 2 := by
        field_simp [hL.ne']
        ring
      linarith
    refine ⟨hstep, fun k hk => ?_⟩
    have hteles : ∀ n : ℕ,
        (1 / (2 * L)) * ∑ t ∈ Finset.range n, ‖gradRn E (gdStep E L t x₀)‖ ^ 2 ≤
          E x₀ - E (gdStep E L n x₀) := by
      intro n
      induction n with
      | zero => simp [gdStep]
      | succ j ih =>
          rw [Finset.sum_range_succ, mul_add]
          linarith [hstep j]
    have hsum_le :
        ∑ t ∈ Finset.range k, ‖gradRn E (gdStep E L t x₀)‖ ^ 2 ≤ 2 * L * (E x₀ - E_inf) := by
      have h1 : (1 / (2 * L)) * ∑ t ∈ Finset.range k, ‖gradRn E (gdStep E L t x₀)‖ ^ 2 ≤
          E x₀ - E_inf := (hteles k).trans (by linarith [hEinf (gdStep E L k x₀)])
      have h2L : 0 < 2 * L := by positivity
      have hmul := mul_le_mul_of_nonneg_left h1 h2L.le
      have hcancel : (2 * L) * ((1 / (2 * L)) * ∑ t ∈ Finset.range k, ‖gradRn E (gdStep E L t x₀)‖ ^ 2) =
          ∑ t ∈ Finset.range k, ‖gradRn E (gdStep E L t x₀)‖ ^ 2 := by
        field_simp [h2L.ne']
      linarith
    by_contra hall
    push Not at hall
    have hkne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.2 (by omega)
    have hsum_lt :
        ∑ _t ∈ Finset.range k, (2 * L * (E x₀ - E_inf) / (k : ℝ)) <
          ∑ t ∈ Finset.range k, ‖gradRn E (gdStep E L t x₀)‖ ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hkne (fun t ht => hall t (Finset.mem_range.1 ht))
    have hk_pos : (0 : ℝ) < k := by positivity
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hk_pos.ne'] at hsum_lt
    linarith

end

end BioProblems.Proofs.OPLSProteinCoercivity
