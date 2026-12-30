import BioProblems.Statements.SymbolicCRNInstabilitiesBifurcations

/-!
# Proofs for Symbolic Hunt of Instabilities and Bifurcations in Reaction Networks

Complete machine-checked Lean 4 proofs for Nicola Vassena (2025),
*Discrete and Continuous Dynamical Systems - B* 30(6):2183-2208
(DOI: `10.3934/dcdsb.2023190`, `arXiv:2303.03089`).
-/

namespace BioProblems.SymbolicCRNInstabilitiesBifurcations

/-! ### Private algebraic, spectral, and calculus helpers -/

private lemma cauchy_binet_minor {M E n : ℕ} (S : Matrix (Fin M) (Fin E) ℝ)
    (mask : Fin E → Fin M → Prop) [DecidableRel mask]
    (r' : Fin E → Fin M → ℝ) (ι : Fin n → Fin M) :
    ((symbolicJacobian S mask r').submatrix ι ι).det =
      ∑ J ∈ childSelections mask ι, behaviorCoeff S ι J * ∏ k : Fin n, r' (J k) (ι k) := by
  have h1 : ((symbolicJacobian S mask r').submatrix ι ι).det =
      ∑ g : Fin n → Fin E,
        behaviorCoeff S ι g * ∏ k : Fin n, reactivityMatrix mask r' (g k) (ι k) := by
    rw [Matrix.det_apply]
    have hstep : ∀ σ : Equiv.Perm (Fin n),
        ∏ k : Fin n, ((symbolicJacobian S mask r').submatrix ι ι) (σ k) k =
          ∑ g : Fin n → Fin E,
            (∏ k : Fin n, S (ι (σ k)) (g k)) *
              (∏ k : Fin n, reactivityMatrix mask r' (g k) (ι k)) := by
      intro σ
      have hmul : ∀ k : Fin n,
          ((symbolicJacobian S mask r').submatrix ι ι) (σ k) k =
            ∑ j : Fin E, S (ι (σ k)) j * reactivityMatrix mask r' j (ι k) := by
        intro k
        simp [symbolicJacobian, Matrix.submatrix_apply, Matrix.mul_apply]
      simp_rw [hmul, Fintype.prod_sum, Finset.prod_mul_distrib]
    simp_rw [hstep, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    have hpull : ∀ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ •
          ((∏ k : Fin n, S (ι (σ k)) (g k)) *
            (∏ k : Fin n, reactivityMatrix mask r' (g k) (ι k))) =
        (Equiv.Perm.sign σ • (∏ k : Fin n, S (ι (σ k)) (g k))) *
          (∏ k : Fin n, reactivityMatrix mask r' (g k) (ι k)) := by
      intro σ
      rw [smul_mul_assoc]
    simp_rw [hpull, ← Finset.sum_mul]
    congr 1
    rw [behaviorCoeff, Matrix.det_apply]
    rfl
  rw [h1]
  have hsub : ∑ g : Fin n → Fin E,
        behaviorCoeff S ι g * ∏ k : Fin n, reactivityMatrix mask r' (g k) (ι k) =
      ∑ g ∈ childSelections mask ι,
        behaviorCoeff S ι g * ∏ k : Fin n, reactivityMatrix mask r' (g k) (ι k) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun g _ hg => ?_)
    simp only [childSelections, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    by_cases hinj : Function.Injective g
    · have hnm : ¬ ∀ k, mask (g k) (ι k) := fun h => hg ⟨hinj, h⟩
      push Not at hnm
      rcases hnm with ⟨k, hk⟩
      have hzero : reactivityMatrix mask r' (g k) (ι k) = 0 := by
        simp [reactivityMatrix, hk]
      have hprod : ∏ i : Fin n, reactivityMatrix mask r' (g i) (ι i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) hzero
      rw [hprod, mul_zero]
    · unfold Function.Injective at hinj
      push Not at hinj
      rcases hinj with ⟨a, b, hab, hne⟩
      have hdet : behaviorCoeff S ι g = 0 := by
        unfold behaviorCoeff
        exact Matrix.det_zero_of_column_eq hne (fun k => by simp [Matrix.submatrix_apply, hab])
      rw [hdet, zero_mul]
  rw [hsub]
  refine Finset.sum_congr rfl (fun J hJ => ?_)
  simp only [childSelections, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
  congr 1
  refine Finset.prod_congr rfl (fun k _ => ?_)
  simp [reactivityMatrix, hJ.2 k]

private lemma cbComponent_det_eq {M E n : ℕ} (S : Matrix (Fin M) (Fin E) ℝ)
    (r' : Fin E → Fin M → ℝ) (ι : Fin n → Fin M) (J : Fin n → Fin E) :
    (cbComponent S r' ι J).det = behaviorCoeff S ι J * ∏ k : Fin n, r' (J k) (ι k) := by
  unfold cbComponent behaviorCoeff
  rw [Matrix.det_mul, Matrix.det_diagonal]

private lemma exists_pos_sign_of_childSelection {M E n : ℕ}
    (S : Matrix (Fin M) (Fin E) ℝ)
    (mask : Fin E → Fin M → Prop) [DecidableRel mask]
    (ι : Fin n → Fin M) (hι : Function.Injective ι)
    (J₀ : Fin n → Fin E) (hJ₀ : J₀ ∈ childSelections mask ι)
    (sgn : ℝ) (hsgn : 0 < sgn * behaviorCoeff S ι J₀) :
    ∃ r' : Fin E → Fin M → ℝ, (∀ j m, 0 < r' j m) ∧
      0 < sgn * ((symbolicJacobian S mask r').submatrix ι ι).det := by
  cases n with
  | zero =>
    refine ⟨fun _ _ => 1, fun _ _ => by norm_num, ?_⟩
    rw [cauchy_binet_minor]
    have hcard : childSelections mask ι = {J₀} := by
      ext J
      simp only [Finset.mem_singleton]
      constructor
      · intro _; ext k; exact Fin.elim0 k
      · rintro rfl; exact hJ₀
    rw [hcard, Finset.sum_singleton]
    simpa using hsgn
  | succ m =>
    let rest := (childSelections mask ι).erase J₀
    let C : ℝ := ∑ J ∈ rest, |sgn * behaviorCoeff S ι J|
    let H : ℝ := max 1 (C / (sgn * behaviorCoeff S ι J₀) + 1)
    have hH1 : 1 ≤ H := le_max_left _ _
    have hH0 : 0 < H := lt_of_lt_of_le (by norm_num) hH1
    have hHbig : C < (sgn * behaviorCoeff S ι J₀) * H := by
      have hle : C / (sgn * behaviorCoeff S ι J₀) + 1 ≤ H := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hsgn)
      have hsimpl : (sgn * behaviorCoeff S ι J₀) * (C / (sgn * behaviorCoeff S ι J₀) + 1) =
          C + sgn * behaviorCoeff S ι J₀ := by
        rw [mul_add, mul_div_cancel₀ C (ne_of_gt hsgn), mul_one]
      linarith
    let r' : Fin E → Fin M → ℝ :=
      fun j sp => if ∃ k : Fin (m + 1), J₀ k = j ∧ ι k = sp then H else 1
    refine ⟨r', ?_, ?_⟩
    · intro j sp
      dsimp only [r']
      split_ifs <;> linarith
    · rw [cauchy_binet_minor, Finset.mul_sum]
      rw [← Finset.add_sum_erase _ _ hJ₀]
      have hlead : ∏ k : Fin (m + 1), r' (J₀ k) (ι k) = H ^ (m + 1) := by
        have hterm : ∀ k : Fin (m + 1), r' (J₀ k) (ι k) = H := by
          intro k
          dsimp only [r']
          rw [if_pos ⟨k, rfl, rfl⟩]
        simp_rw [hterm]
        simp
      have hrest : ∀ J ∈ rest,
          -(|sgn * behaviorCoeff S ι J| * H ^ m) ≤
            sgn * (behaviorCoeff S ι J * ∏ k : Fin (m + 1), r' (J k) (ι k)) := by
        intro J hJ
        have hne : J ≠ J₀ := (Finset.mem_erase.mp hJ).1
        have hex : ∃ k₀ : Fin (m + 1), J k₀ ≠ J₀ k₀ := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        rcases hex with ⟨k₀, hk₀⟩
        have hnot : ¬ ∃ k : Fin (m + 1), J₀ k = J k₀ ∧ ι k = ι k₀ := by
          rintro ⟨k, hjk, hik⟩
          have hkeq : k = k₀ := hι hik
          rw [hkeq] at hjk
          exact hk₀ hjk.symm
        have hrk₀ : r' (J k₀) (ι k₀) = 1 := by
          dsimp only [r']
          rw [if_neg hnot]
        have hprod_nn : 0 ≤ ∏ k : Fin (m + 1), r' (J k) (ι k) := by
          refine Finset.prod_nonneg (fun k _ => ?_)
          dsimp only [r']
          split_ifs <;> linarith
        have hprod_le : ∏ k : Fin (m + 1), r' (J k) (ι k) ≤ H ^ m := by
          rw [← Finset.mul_prod_erase Finset.univ (fun k => r' (J k) (ι k)) (Finset.mem_univ k₀)]
          rw [hrk₀, one_mul]
          calc ∏ k ∈ Finset.univ.erase k₀, r' (J k) (ι k)
              ≤ ∏ _k ∈ Finset.univ.erase k₀, H := by
                refine Finset.prod_le_prod (fun k _ => ?_) (fun k _ => ?_)
                · dsimp only [r']; split_ifs <;> linarith
                · dsimp only [r']; split_ifs <;> linarith
            _ = H ^ (Finset.univ.erase k₀).card := Finset.prod_const H
            _ = H ^ m := by
                have hc : (Finset.univ.erase k₀).card = m := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
                    Fintype.card_fin]
                  omega
                rw [hc]
        have h1 : -|sgn * behaviorCoeff S ι J| ≤ sgn * behaviorCoeff S ι J := neg_abs_le _
        have h2 : -(|sgn * behaviorCoeff S ι J| * ∏ k : Fin (m + 1), r' (J k) (ι k)) ≤
            (sgn * behaviorCoeff S ι J) * ∏ k : Fin (m + 1), r' (J k) (ι k) := by
          have := mul_le_mul_of_nonneg_right h1 hprod_nn
          linarith
        have h3 : |sgn * behaviorCoeff S ι J| * ∏ k : Fin (m + 1), r' (J k) (ι k) ≤
            |sgn * behaviorCoeff S ι J| * H ^ m :=
          mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
        have hassoc : sgn * (behaviorCoeff S ι J * ∏ k : Fin (m + 1), r' (J k) (ι k)) =
            (sgn * behaviorCoeff S ι J) * ∏ k : Fin (m + 1), r' (J k) (ι k) := by ring
        rw [hassoc]
        linarith
      have hsum_ge : -(C * H ^ m) ≤
          ∑ J ∈ rest, sgn * (behaviorCoeff S ι J * ∏ k : Fin (m + 1), r' (J k) (ι k)) := by
        calc -(C * H ^ m)
            = ∑ J ∈ rest, -(|sgn * behaviorCoeff S ι J| * H ^ m) := by
              dsimp only [C]
              rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
          _ ≤ ∑ J ∈ rest,
                sgn * (behaviorCoeff S ι J * ∏ k : Fin (m + 1), r' (J k) (ι k)) :=
              Finset.sum_le_sum hrest
      have hlead_eq : sgn * (behaviorCoeff S ι J₀ * ∏ k : Fin (m + 1), r' (J₀ k) (ι k)) =
          (sgn * behaviorCoeff S ι J₀) * H ^ (m + 1) := by
        rw [hlead]; ring
      have hpos : 0 < H ^ m * ((sgn * behaviorCoeff S ι J₀) * H - C) :=
        mul_pos (pow_pos hH0 m) (by linarith)
      have hpow : H ^ (m + 1) = H ^ m * H := by rw [pow_succ]
      rw [hlead_eq, hpow]
      linarith

private lemma prod_X_sub_C_deg_and_nextCoeff (s : Multiset ℂ) :
    (s.map (fun a => Polynomial.X - Polynomial.C a)).prod.Monic ∧
    (s.map (fun a => Polynomial.X - Polynomial.C a)).prod.natDegree = s.card ∧
    (s ≠ 0 →
      (s.map (fun a => Polynomial.X - Polynomial.C a)).prod.coeff (s.card - 1) = -s.sum) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp [Polynomial.monic_one], by simp, fun h => (h rfl).elim⟩
  | @cons a t ih =>
    rcases ih with ⟨hm, hdeg, hnext⟩
    set q := (t.map (fun c => Polynomial.X - Polynomial.C c)).prod
    have hprod : ((a ::ₘ t).map (fun c => Polynomial.X - Polynomial.C c)).prod =
        (Polynomial.X - Polynomial.C a) * q := by
      simp [q]
    have hXmonic : (Polynomial.X - Polynomial.C a : Polynomial ℂ).Monic :=
      Polynomial.monic_X_sub_C a
    have hmonic : ((Polynomial.X - Polynomial.C a) * q).Monic := hXmonic.mul hm
    have hnatdeg : ((Polynomial.X - Polynomial.C a) * q).natDegree = (a ::ₘ t).card := by
      rw [Polynomial.Monic.natDegree_mul hXmonic hm, Polynomial.natDegree_X_sub_C, hdeg,
        Multiset.card_cons]
      omega
    rw [hprod]
    refine ⟨hmonic, hnatdeg, fun _ => ?_⟩
    rw [Multiset.card_cons, Nat.add_sub_cancel, Multiset.sum_cons]
    by_cases ht : t = 0
    · subst ht
      simp [q]
    · have hcard_pos : 0 < t.card := Multiset.card_pos.mpr ht
      have hsub : t.card = (t.card - 1) + 1 := (Nat.sub_add_cancel hcard_pos).symm
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hXcoeff : (Polynomial.X * q).coeff t.card = q.coeff (t.card - 1) := by
        conv_lhs => rw [hsub]
        exact Polynomial.coeff_X_mul q (t.card - 1)
      have hqlead : q.coeff t.card = 1 := by
        rw [← hdeg]
        exact hm.leadingCoeff
      rw [hXcoeff, hqlead, hnext ht]
      ring

private lemma exists_pos_re_eigenvalue_of_trace_pos {M : ℕ}
    (A : Matrix (Fin M) (Fin M) ℝ) (htr : 0 < A.trace) :
    ∃ z : ℂ, Polynomial.aeval z A.charpoly = 0 ∧ 0 < z.re := by
  have hM : 0 < M := by
    by_contra h0
    have hMeq : M = 0 := by omega
    subst hMeq
    simp [Matrix.trace] at htr
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let p : Polynomial ℂ := A.charpoly.map (algebraMap ℝ ℂ)
  have hp_monic : p.Monic := A.charpoly_monic.map (algebraMap ℝ ℂ)
  have hp_deg : p.natDegree = M := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hp_prod : p = (p.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    have h := hp_splits.eq_prod_roots
    rw [hp_monic.leadingCoeff, map_one, one_mul] at h
    exact h
  have hroots_info := prod_X_sub_C_deg_and_nextCoeff p.roots
  have hcard : p.roots.card = M := by
    have hd := hroots_info.2.1
    rw [← hp_prod, hp_deg] at hd
    exact hd.symm
  have hne : p.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  have hcoeff_eq : p.coeff (M - 1) = -p.roots.sum := by
    have hc := hroots_info.2.2 hne
    rw [← hp_prod, hcard] at hc
    exact hc
  have htr_eq : A.trace = -A.charpoly.coeff (M - 1) := by
    have h := Matrix.trace_eq_neg_charpoly_coeff A
    simpa [Fintype.card_fin] using h
  have hsum_eq : p.roots.sum = (A.trace : ℂ) := by
    have hmap : p.coeff (M - 1) = ((A.charpoly.coeff (M - 1) : ℝ) : ℂ) := by
      simp [p, Polynomial.coeff_map]
    rw [hmap] at hcoeff_eq
    have hneg : p.roots.sum = -((A.charpoly.coeff (M - 1) : ℝ) : ℂ) := by
      rw [hcoeff_eq, neg_neg]
    rw [hneg, htr_eq]
    push_cast
    ring
  have hre_sum : (p.roots.map Complex.re).sum = A.trace := by
    have hmap_re : ∀ s : Multiset ℂ, (s.map Complex.re).sum = s.sum.re := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih => simp [ih]
    rw [hmap_re, hsum_eq]
    simp
  have hex : ∃ z ∈ p.roots, 0 < z.re := by
    by_contra hall
    push Not at hall
    have hnonpos : (p.roots.map Complex.re).sum ≤ 0 := by
      have hle : ∀ s : Multiset ℝ, (∀ r ∈ s, r ≤ 0) → s.sum ≤ 0 := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons r t ih =>
          intro h
          rw [Multiset.sum_cons]
          have hr : r ≤ 0 := h r (Multiset.mem_cons_self r t)
          have ht : t.sum ≤ 0 := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
          linarith
      refine hle (p.roots.map Complex.re) (fun r hr => ?_)
      rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
      exact hall z hz
    linarith
  rcases hex with ⟨z, hz, hre⟩
  refine ⟨z, ?_, hre⟩
  have hisroot : p.IsRoot z := Polynomial.isRoot_of_mem_roots hz
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  exact hisroot

private lemma cubic_hurwitz_re_neg (c1 c2 c3 : ℝ)
    (h1 : 0 < c1) (h2 : 0 < c2) (h3 : 0 < c3) (h12 : c3 < c1 * c2)
    (z : ℂ) (hz : z ^ 3 + (c1 : ℂ) * z ^ 2 + (c2 : ℂ) * z + (c3 : ℂ) = 0) :
    z.re < 0 := by
  set x := z.re
  set y := z.im
  have hre : x ^ 3 - 3 * x * y ^ 2 + c1 * (x ^ 2 - y ^ 2) + c2 * x + c3 = 0 := by
    have h := congrArg Complex.re hz
    simp [pow_succ, pow_zero] at h
    dsimp only [x, y]
    linarith
  have him : y * (3 * x ^ 2 - y ^ 2 + 2 * c1 * x + c2) = 0 := by
    have h := congrArg Complex.im hz
    simp [pow_succ, pow_zero] at h
    dsimp only [x, y]
    linarith
  by_contra hnx
  have hx : 0 ≤ x := le_of_not_gt hnx
  rcases mul_eq_zero.mp him with hy0 | hquad
  · rw [hy0] at hre
    have hpoly : 0 < x ^ 3 + c1 * x ^ 2 + c2 * x + c3 := by
      have : 0 ≤ x ^ 3 := pow_nonneg hx 3
      have : 0 ≤ c1 * x ^ 2 := mul_nonneg (le_of_lt h1) (sq_nonneg x)
      have : 0 ≤ c2 * x := mul_nonneg (le_of_lt h2) hx
      linarith
    linarith
  · have hy2 : y ^ 2 = 3 * x ^ 2 + 2 * c1 * x + c2 := by linarith
    have hcomb : 8 * x ^ 3 + 8 * c1 * x ^ 2 + 2 * (c1 ^ 2 + c2) * x + (c1 * c2 - c3) = 0 := by
      nlinarith
    have hpos : 0 < 8 * x ^ 3 + 8 * c1 * x ^ 2 + 2 * (c1 ^ 2 + c2) * x + (c1 * c2 - c3) := by
      have : 0 ≤ 8 * x ^ 3 := by positivity
      have : 0 ≤ 8 * c1 * x ^ 2 := by positivity
      have : 0 ≤ 2 * (c1 ^ 2 + c2) * x := by positivity
      linarith
    linarith

private lemma hasDerivAt_mm_factor (b : ℝ) (s : ℕ) (x : ℝ)
    (hx : 0 < x) (hb : 0 ≤ b) :
    HasDerivAt (fun t => (t / (1 + b * t)) ^ s)
      ((x / (1 + b * x)) ^ s * ((s : ℝ) / (x * (1 + b * x)))) x := by
  have hden : 0 < 1 + b * x := by nlinarith
  have hden_ne : 1 + b * x ≠ 0 := ne_of_gt hden
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hlin : HasDerivAt (fun t => 1 + b * t) b x := by
    have h := (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul b)
    exact h.congr_deriv (by ring)
  have hfrac : HasDerivAt (fun t => t / (1 + b * t)) (1 / (1 + b * x) ^ 2) x := by
    have h := (hasDerivAt_id x).div hlin hden_ne
    refine h.congr_deriv ?_
    dsimp only [id]
    field_simp [hden_ne]
    ring
  have hpow := hfrac.pow s
  refine hpow.congr_deriv ?_
  cases s with
  | zero =>
    simp
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hx_ne, hden_ne]

private lemma hasDerivAt_linear_mm (a b x : ℝ) (hden : 1 + b * x ≠ 0) :
    HasDerivAt (fun t => a * t / (1 + b * t)) (a / (1 + b * x) ^ 2) x := by
  have hnum : HasDerivAt (fun t => a * t) a x := by
    exact ((hasDerivAt_id x).const_mul a).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun t => 1 + b * t) b x := by
    have h := (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul b)
    exact h.congr_deriv (by ring)
  have h := hnum.div hden_d hden
  refine h.congr_deriv ?_
  field_simp [hden]
  ring

private lemma det_fin4_formula {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
               A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
               A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
               A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) -
               A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) -
               A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
               A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

private lemma det_fin5_col4 {R : Type*} [CommRing R] (A : Matrix (Fin 5) (Fin 5) R)
    (h04 : A 0 4 = 0) (h14 : A 1 4 = 0) (h24 : A 2 4 = 0) :
    A.det =
      -A 3 4 * (A.submatrix (Fin.succAbove 3) (Fin.succAbove 4)).det +
       A 4 4 * (A.submatrix (Fin.succAbove 4) (Fin.succAbove 4)).det := by
  rw [Matrix.det_succ_column A 4, Fin.sum_univ_five]
  have h34 : (-1 : R) ^ ((3 : Fin 5).val + (4 : Fin 5).val) = -1 := by
    have : (3 : Fin 5).val + (4 : Fin 5).val = 7 := by decide
    rw [this]; ring
  have h44 : (-1 : R) ^ ((4 : Fin 5).val + (4 : Fin 5).val) = 1 := by
    have : (4 : Fin 5).val + (4 : Fin 5).val = 8 := by decide
    rw [this]; ring
  simp only [h04, h14, h24, mul_zero, zero_mul, zero_add, h34, h44]
  ring

/-! ### Main Theorem Proofs (5 `solution_*` theorems) -/

theorem solution_cauchy_binet_and_fixed_sign :
    StatementCauchyBinetAndFixedSign := by
  constructor
  · intro M E n S mask _ r' ι
    refine ⟨?_, fun J _ => cbComponent_det_eq S r' ι J⟩
    rw [cauchy_binet_minor]
    refine Finset.sum_congr rfl (fun J _ => (cbComponent_det_eq S r' ι J).symm)
  · intro M E n S mask _ ι hι
    constructor
    · intro hfixed J₁ hJ₁ J₂ hJ₂
      by_contra hneg
      push Not at hneg
      have hcases : (0 < behaviorCoeff S ι J₁ ∧ behaviorCoeff S ι J₂ < 0) ∨
          (behaviorCoeff S ι J₁ < 0 ∧ 0 < behaviorCoeff S ι J₂) := by
        rcases lt_trichotomy (behaviorCoeff S ι J₁) 0 with h1 | h1 | h1
        · right
          refine ⟨h1, ?_⟩
          by_contra h2
          have : 0 ≤ behaviorCoeff S ι J₁ * behaviorCoeff S ι J₂ :=
            mul_nonneg_of_nonpos_of_nonpos (le_of_lt h1) (le_of_not_gt h2)
          linarith
        · rw [h1, zero_mul] at hneg
          exact (lt_irrefl 0 hneg).elim
        · left
          refine ⟨h1, ?_⟩
          by_contra h2
          have : 0 ≤ behaviorCoeff S ι J₁ * behaviorCoeff S ι J₂ :=
            mul_nonneg (le_of_lt h1) (not_lt.mp h2)
          linarith
      have hboth :
          (∃ r' : Fin E → Fin M → ℝ, (∀ j m, 0 < r' j m) ∧
            0 < ((symbolicJacobian S mask r').submatrix ι ι).det) ∧
          (∃ r' : Fin E → Fin M → ℝ, (∀ j m, 0 < r' j m) ∧
            ((symbolicJacobian S mask r').submatrix ι ι).det < 0) := by
        rcases hcases with ⟨hp, hn⟩ | ⟨hn, hp⟩
        · refine ⟨?_, ?_⟩
          · rcases exists_pos_sign_of_childSelection S mask ι hι J₁ hJ₁ 1 (by linarith) with
              ⟨r', hr', hpos⟩
            exact ⟨r', hr', by linarith⟩
          · rcases exists_pos_sign_of_childSelection S mask ι hι J₂ hJ₂ (-1) (by linarith) with
              ⟨r', hr', hpos⟩
            exact ⟨r', hr', by linarith⟩
        · refine ⟨?_, ?_⟩
          · rcases exists_pos_sign_of_childSelection S mask ι hι J₂ hJ₂ 1 (by linarith) with
              ⟨r', hr', hpos⟩
            exact ⟨r', hr', by linarith⟩
          · rcases exists_pos_sign_of_childSelection S mask ι hι J₁ hJ₁ (-1) (by linarith) with
              ⟨r', hr', hpos⟩
            exact ⟨r', hr', by linarith⟩
      rcases hboth with ⟨⟨r1, hr1, hpos1⟩, ⟨r2, hr2, hneg2⟩⟩
      rcases hfixed with hzero | hpos | hneg_all
      · linarith [hzero r1 hr1]
      · linarith [hpos r2 hr2]
      · linarith [hneg_all r1 hr1]
    · intro hpair
      by_cases hex_pos : ∃ J ∈ childSelections mask ι, 0 < behaviorCoeff S ι J
      · right; left
        intro r' hr'
        dsimp only
        rw [cauchy_binet_minor]
        rcases hex_pos with ⟨J₀, hJ₀, hα₀⟩
        have hnn : ∀ J ∈ childSelections mask ι,
            0 ≤ behaviorCoeff S ι J * ∏ k : Fin n, r' (J k) (ι k) := by
          intro J hJ
          have hα : 0 ≤ behaviorCoeff S ι J := by
            have := hpair J₀ hJ₀ J hJ
            nlinarith
          exact mul_nonneg hα (Finset.prod_nonneg (fun k _ => le_of_lt (hr' (J k) (ι k))))
        have hstrict : 0 < behaviorCoeff S ι J₀ * ∏ k : Fin n, r' (J₀ k) (ι k) :=
          mul_pos hα₀ (Finset.prod_pos (fun k _ => hr' (J₀ k) (ι k)))
        exact Finset.sum_pos' hnn ⟨J₀, hJ₀, hstrict⟩
      · push Not at hex_pos
        by_cases hex_neg : ∃ J ∈ childSelections mask ι, behaviorCoeff S ι J < 0
        · right; right
          intro r' hr'
          dsimp only
          rw [cauchy_binet_minor]
          rcases hex_neg with ⟨J₀, hJ₀, hα₀⟩
          have hnp : ∀ J ∈ childSelections mask ι,
              behaviorCoeff S ι J * ∏ k : Fin n, r' (J k) (ι k) ≤ 0 := by
            intro J hJ
            exact mul_nonpos_of_nonpos_of_nonneg (hex_pos J hJ)
              (Finset.prod_nonneg (fun k _ => le_of_lt (hr' (J k) (ι k))))
          have hstrict : behaviorCoeff S ι J₀ * ∏ k : Fin n, r' (J₀ k) (ι k) < 0 :=
            mul_neg_of_neg_of_pos hα₀ (Finset.prod_pos (fun k _ => hr' (J₀ k) (ι k)))
          have hnegsum : 0 < ∑ J ∈ childSelections mask ι,
              -(behaviorCoeff S ι J * ∏ k : Fin n, r' (J k) (ι k)) :=
            Finset.sum_pos' (fun J hJ => by linarith [hnp J hJ]) ⟨J₀, hJ₀, by linarith⟩
          rw [Finset.sum_neg_distrib] at hnegsum
          linarith
        · push Not at hex_neg
          left
          intro r' _
          dsimp only
          rw [cauchy_binet_minor]
          refine Finset.sum_eq_zero (fun J hJ => ?_)
          have hzero : behaviorCoeff S ι J = 0 := le_antisymm (hex_pos J hJ) (hex_neg J hJ)
          rw [hzero, zero_mul]

theorem solution_p0_minus_characterization_and_erratum :
    StatementP0MinusCharacterizationAndErratum := by
  refine ⟨?_, ?_, ?_⟩
  · intro M E S mask _
    constructor
    · intro hp0 n ι hι J hJ
      by_contra hlt
      push Not at hlt
      have hsgn : 0 < (-((-1 : ℝ) ^ n)) * behaviorCoeff S ι J := by linarith
      rcases exists_pos_sign_of_childSelection S mask ι hι J hJ (-((-1 : ℝ) ^ n)) hsgn with
        ⟨r', hr', hneg⟩
      have hge := hp0 r' hr' n ι hι
      linarith
    · intro hall r' hr' n ι hι
      rw [cauchy_binet_minor, Finset.mul_sum]
      refine Finset.sum_nonneg (fun J hJ => ?_)
      have hassoc : (-1 : ℝ) ^ n * (behaviorCoeff S ι J * ∏ k : Fin n, r' (J k) (ι k)) =
          ((-1 : ℝ) ^ n * behaviorCoeff S ι J) * ∏ k : Fin n, r' (J k) (ι k) := by ring
      rw [hassoc]
      exact mul_nonneg (hall n ι hι J hJ)
        (Finset.prod_nonneg (fun k _ => le_of_lt (hr' (J k) (ι k))))
  · intro M E S mask _ j₀ m₀ hmask hSpos
    let r1 : Fin E → Fin M → ℝ := fun _ _ => 1
    let tr1 : ℝ := (symbolicJacobian S mask r1).trace
    let d1 : ℝ := (symbolicJacobian S mask r1) m₀ m₀
    let H : ℝ := max 1 (max ((|tr1| + 2) / S m₀ j₀ + 1) ((|d1| + 2) / S m₀ j₀ + 1))
    have hH1 : 1 ≤ H := le_max_left _ _
    have hH0 : 0 < H := lt_of_lt_of_le (by norm_num) hH1
    have hHtr : |tr1| + 1 < S m₀ j₀ * (H - 1) := by
      have hle : (|tr1| + 2) / S m₀ j₀ + 1 ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
      have hmul := mul_le_mul_of_nonneg_left (show (|tr1| + 2) / S m₀ j₀ ≤ H - 1 by linarith)
        (le_of_lt hSpos)
      have hsimpl : S m₀ j₀ * ((|tr1| + 2) / S m₀ j₀) = |tr1| + 2 :=
        mul_div_cancel₀ (|tr1| + 2) (ne_of_gt hSpos)
      linarith
    have hHd : |d1| + 1 < S m₀ j₀ * (H - 1) := by
      have hle : (|d1| + 2) / S m₀ j₀ + 1 ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
      have hmul := mul_le_mul_of_nonneg_left (show (|d1| + 2) / S m₀ j₀ ≤ H - 1 by linarith)
        (le_of_lt hSpos)
      have hsimpl : S m₀ j₀ * ((|d1| + 2) / S m₀ j₀) = |d1| + 2 :=
        mul_div_cancel₀ (|d1| + 2) (ne_of_gt hSpos)
      linarith
    let r' : Fin E → Fin M → ℝ := fun j m => if j = j₀ ∧ m = m₀ then H else 1
    have hr' : ∀ j m, 0 < r' j m := by
      intro j m; dsimp only [r']; split_ifs <;> linarith
    have hdiff_diag : ∀ m : Fin M,
        (symbolicJacobian S mask r') m m - (symbolicJacobian S mask r1) m m =
          if m = m₀ then S m₀ j₀ * (H - 1) else 0 := by
      intro m
      simp only [symbolicJacobian, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin E,
          S m j * reactivityMatrix mask r' j m - S m j * reactivityMatrix mask r1 j m =
            if j = j₀ ∧ m = m₀ then S m₀ j₀ * (H - 1) else 0 := by
        intro j
        by_cases hjm : j = j₀ ∧ m = m₀
        · rcases hjm with ⟨rfl, rfl⟩
          simp [reactivityMatrix, hmask, r', r1]
          ring
        · simp [reactivityMatrix, r', r1, hjm]
      simp_rw [hterm]
      by_cases hm : m = m₀
      · subst hm
        simp
      · simp [hm]
    have hdiag_pos : 0 < (symbolicJacobian S mask r') m₀ m₀ := by
      have hd := hdiff_diag m₀
      simp only [ite_true] at hd
      have hge : -|d1| ≤ d1 := neg_abs_le d1
      dsimp only [d1] at hge hHd
      linarith
    have htr_pos : 0 < (symbolicJacobian S mask r').trace := by
      have htr_diff : (symbolicJacobian S mask r').trace - tr1 = S m₀ j₀ * (H - 1) := by
        dsimp only [tr1]
        simp only [Matrix.trace, Matrix.diag, ← Finset.sum_sub_distrib]
        simp_rw [hdiff_diag]
        simp
      have hge : -|tr1| ≤ tr1 := neg_abs_le tr1
      linarith
    exact ⟨r', hr', hdiag_pos, htr_pos,
      exists_pos_re_eigenvalue_of_trace_pos (symbolicJacobian S mask r') htr_pos⟩
  · refine ⟨?_, ?_, ?_⟩
    · ext i
      fin_cases i <;>
      · simp [revNetS, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    · intro r' hr'
      have hG : symbolicJacobian revNetS revNetMask r' =
          !![-(r' 0 0) - r' 2 0, r' 1 1;
              r' 0 0, -(r' 1 1) - r' 3 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
        · simp [symbolicJacobian, revNetS, reactivityMatrix, revNetMask, Matrix.mul_apply,
            Fin.sum_univ_six]
          try ring
      have hdet : (symbolicJacobian revNetS revNetMask r').det =
          r' 0 0 * r' 3 1 + r' 2 0 * r' 1 1 + r' 2 0 * r' 3 1 := by
        rw [hG, Matrix.det_fin_two_of]
        ring
      have hdet_pos : 0 < (symbolicJacobian revNetS revNetMask r').det := by
        rw [hdet]
        have h00 := hr' 0 0
        have h11 := hr' 1 1
        have h20 := hr' 2 0
        have h31 := hr' 3 1
        nlinarith
      refine ⟨?_, hdet_pos⟩
      intro n ι hι
      match n with
      | 0 =>
        simp
      | 1 =>
        have hm0 : (symbolicJacobian revNetS revNetMask r').submatrix ι ι =
            !![(symbolicJacobian revNetS revNetMask r') (ι 0) (ι 0)] := by
          ext a b; fin_cases a; fin_cases b; rfl
        rw [hm0, Matrix.det_fin_one]
        generalize hidx : ι 0 = idx
        fin_cases idx
        · rw [hG]; simp; linarith [hr' 0 0, hr' 2 0]
        · rw [hG]; simp; linarith [hr' 1 1, hr' 3 1]
      | 2 =>
        have hbij : Function.Bijective ι :=
          (Fintype.bijective_iff_injective_and_card ι).mpr ⟨hι, by simp⟩
        let e : Fin 2 ≃ Fin 2 := Equiv.ofBijective ι hbij
        have hsub : ((symbolicJacobian revNetS revNetMask r').submatrix ι ι).det =
            (symbolicJacobian revNetS revNetMask r').det := by
          have : (symbolicJacobian revNetS revNetMask r').submatrix ι ι =
              (symbolicJacobian revNetS revNetMask r').submatrix e e := rfl
          rw [this, Matrix.det_submatrix_equiv_self]
        rw [hsub]
        norm_num
        exact le_of_lt hdet_pos
      | n + 3 =>
        have hle := Fintype.card_le_of_injective ι hι
        simp at hle
    · refine ⟨![(0 : Fin 6), 1], ?_, ?_, ?_⟩
      · simp only [childSelections, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro a b hab
          fin_cases a <;> fin_cases b <;> simp at hab ⊢
        · intro k
          fin_cases k <;> simp [revNetMask]
      · unfold behaviorCoeff revNetS
        simp [Matrix.det_fin_two]
      · unfold behaviorCoeff revNetS
        simp [Matrix.det_fin_two]

theorem solution_michaelis_menten_realizability :
    StatementMichaelisMentenRealizability := by
  intro M E S s xbar rbar rbar' hx hr hr' hflux
  let M_val : ℝ :=
    ∑ j : Fin E, ∑ m : Fin M, rbar' j m * xbar m / rbar j
  let K : ℝ := M_val + 1
  have hM_nn : 0 ≤ M_val :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun m _ => by
      have := hx m; have := hr j; have := hr' j m; positivity))
  have hK_pos : 0 < K := by linarith
  have hK_gt : ∀ j m, rbar' j m * xbar m / rbar j < K := by
    intro j m
    have hle1 : rbar' j m * xbar m / rbar j ≤ ∑ m' : Fin M, rbar' j m' * xbar m' / rbar j :=
      Finset.single_le_sum (f := fun m' : Fin M => rbar' j m' * xbar m' / rbar j)
        (fun m' _ => by have := hx m'; have := hr j; have := hr' j m'; positivity)
        (Finset.mem_univ m)
    have hle2 : ∑ m' : Fin M, rbar' j m' * xbar m' / rbar j ≤ M_val :=
      Finset.single_le_sum (f := fun j' : Fin E => ∑ m' : Fin M, rbar' j' m' * xbar m' / rbar j')
        (fun j' _ => Finset.sum_nonneg (fun m' _ => by
          have := hx m'; have := hr j'; have := hr' j' m'; positivity))
        (Finset.mem_univ j)
    linarith
  let b : Fin E → Fin M → ℝ := fun j m =>
    if s j m = 0 then 0 else ((K * rbar j / rbar' j m) * ((s j m : ℝ) / xbar m) - 1) / xbar m
  have hb_pos_of_s : ∀ j m, 0 < s j m → 0 < b j m := by
    intro j m hs
    have hs1 : (1 : ℝ) ≤ (s j m : ℝ) := by exact_mod_cast hs
    have hne0 : s j m ≠ 0 := Nat.ne_of_gt hs
    dsimp only [b]
    rw [if_neg hne0]
    have hx_pos := hx m
    have hr_pos := hr j
    have hr'_pos := hr' j m
    have hlt := hK_gt j m
    have hratio : 1 < (K * rbar j / rbar' j m) * ((s j m : ℝ) / xbar m) := by
      have h1 : 1 < K * rbar j / (rbar' j m * xbar m) := by
        rw [one_lt_div (mul_pos hr'_pos hx_pos)]
        have := (div_lt_iff₀ hr_pos).mp hlt
        linarith
      have h2 : K * rbar j / (rbar' j m * xbar m) =
          (K * rbar j / rbar' j m) * (1 / xbar m) := by
        field_simp [ne_of_gt hr'_pos, ne_of_gt hx_pos]
      have h3 : (K * rbar j / rbar' j m) * (1 / xbar m) ≤
          (K * rbar j / rbar' j m) * ((s j m : ℝ) / xbar m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_right hs1 (le_of_lt hx_pos)
      linarith
    exact div_pos (by linarith) hx_pos
  have hb_nn : ∀ j m, 0 ≤ b j m := by
    intro j m
    by_cases hs : s j m = 0
    · dsimp only [b]; rw [if_pos hs]
    · exact le_of_lt (hb_pos_of_s j m (Nat.pos_of_ne_zero hs))
  have h1_add_bx : ∀ j m, s j m ≠ 0 →
      1 + b j m * xbar m = (K * rbar j / rbar' j m) * ((s j m : ℝ) / xbar m) := by
    intro j m hs
    dsimp only [b]
    rw [if_neg hs]
    have hx_ne : xbar m ≠ 0 := ne_of_gt (hx m)
    field_simp [hx_ne]
    ring
  have hprod_pos : ∀ j, 0 < ∏ m : Fin M, (xbar m / (1 + b j m * xbar m)) ^ s j m := by
    intro j
    refine Finset.prod_pos (fun m _ => pow_pos (div_pos (hx m) ?_) (s j m))
    have := hb_nn j m; have := hx m; nlinarith
  let a : Fin E → ℝ := fun j =>
    K * rbar j / ∏ m : Fin M, (xbar m / (1 + b j m * xbar m)) ^ s j m
  have ha_pos : ∀ j, 0 < a j := fun j => div_pos (mul_pos hK_pos (hr j)) (hprod_pos j)
  have hval : ∀ j, mmRate (s j) (a j) (b j) xbar = K * rbar j := by
    intro j
    unfold mmRate
    dsimp only [a]
    exact div_mul_cancel₀ (K * rbar j) (ne_of_gt (hprod_pos j))
  refine ⟨K, a, b, hK_pos, ha_pos, hb_nn, hb_pos_of_s, hval, ?_, ?_⟩
  · intro j m
    have hfun : (fun t => mmRate (s j) (a j) (b j) (Function.update xbar m t)) =
        (fun t => (a j * ∏ m' ∈ Finset.univ.erase m,
            (xbar m' / (1 + b j m' * xbar m')) ^ s j m') *
          (t / (1 + b j m * t)) ^ s j m) := by
      funext t
      unfold mmRate
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
      have herase : ∏ m' ∈ Finset.univ.erase m,
          (Function.update xbar m t m' / (1 + b j m' * Function.update xbar m t m')) ^ s j m' =
          ∏ m' ∈ Finset.univ.erase m, (xbar m' / (1 + b j m' * xbar m')) ^ s j m' := by
        refine Finset.prod_congr rfl (fun m' hm' => ?_)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')]
      rw [herase, Function.update_self]
      ring
    rw [hfun]
    have hfac := hasDerivAt_mm_factor (b j m) (s j m) (xbar m) (hx m) (hb_nn j m)
    have hfull := hfac.const_mul (a j * ∏ m' ∈ Finset.univ.erase m,
      (xbar m' / (1 + b j m' * xbar m')) ^ s j m')
    refine hfull.congr_deriv ?_
    have hrecombine : (a j * ∏ m' ∈ Finset.univ.erase m,
          (xbar m' / (1 + b j m' * xbar m')) ^ s j m') *
        ((xbar m / (1 + b j m * xbar m)) ^ s j m *
          ((s j m : ℝ) / (xbar m * (1 + b j m * xbar m)))) =
        mmRate (s j) (a j) (b j) xbar *
          ((s j m : ℝ) / (xbar m * (1 + b j m * xbar m))) := by
      unfold mmRate
      rw [← Finset.mul_prod_erase Finset.univ
        (fun m' => (xbar m' / (1 + b j m' * xbar m')) ^ s j m') (Finset.mem_univ m)]
      ring
    rw [hrecombine, hval j]
    by_cases hs : s j m = 0
    · simp [hs]
    · rw [if_neg hs, h1_add_bx j m hs]
      have hx_ne : xbar m ≠ 0 := ne_of_gt (hx m)
      have hr_ne : rbar j ≠ 0 := ne_of_gt (hr j)
      have hr'_ne : rbar' j m ≠ 0 := ne_of_gt (hr' j m)
      have hK_ne : K ≠ 0 := ne_of_gt hK_pos
      have hs_ne : (s j m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
      field_simp [hx_ne, hr_ne, hr'_ne, hK_ne, hs_ne]
  · have hvec : (fun j => mmRate (s j) (a j) (b j) xbar) = K • rbar := by
      ext j; simp [hval j]
    rw [hvec, Matrix.mulVec_smul, hflux, smul_zero]

theorem solution_example1_hopf_and_printed_f0_erratum :
    StatementExampleOneHopfAndPrintedF0Erratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r0A r1A r1B r2B r3C
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
      · simp [ex1S, ex1R, ex1G, Matrix.mul_apply, Fin.sum_univ_five]
        try ring
    · unfold ex1G
      simp [Matrix.det_fin_three]
      ring
  · refine ⟨?_, ?_, ?_⟩ <;>
    · unfold ex1S
      simp [Matrix.det_fin_three]
  · intro z
    refine ⟨?_, ?_⟩
    · intro hz
      have hpoly : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (ex1G 1 1 1 1 1).map (algebraMap ℝ ℂ)).det =
          z ^ 3 + (4 : ℂ) * z ^ 2 + (6 : ℂ) * z + (4 : ℂ) := by
        simp [ex1G, Matrix.det_fin_three]
        ring
      rw [hpoly] at hz
      exact cubic_hurwitz_re_neg 4 6 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) z hz
    · simp [ex1G, Matrix.det_fin_three]
      ring
  · refine ⟨?_, ?_⟩
    · set mu : ℂ := Complex.I * (Real.sqrt 6 : ℂ)
      have hmu2 : mu ^ 2 = -6 := by
        dsimp only [mu]
        rw [mul_pow, Complex.I_sq]
        have hsq : ((Real.sqrt 6 : ℝ) : ℂ) ^ 2 = (6 : ℂ) := by
          exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
        rw [hsq]
        ring
      refine ⟨![2 * (mu + 1), (mu - 5 / 2) * (mu + 1), mu - 5 / 2], ?_, ?_⟩
      · intro h0
        have hv0 := congrFun h0 0
        have hre := congrArg Complex.re hv0
        simp [mu] at hre
      · ext i
        fin_cases i
        · simp [ex1G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
        · simp [ex1G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          linear_combination -(mu + 3 / 2) * hmu2
        · simp [ex1G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
    · refine ⟨![(-1 : ℂ), 2, -4], ?_, ?_⟩
      · intro h0
        have hv0 := congrFun h0 0
        norm_num at hv0
      · ext i
        fin_cases i <;>
        · simp [ex1G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ex1F1; norm_num
    · have hfn : (fun t => ex1F1 t 1) = (fun t => (14 : ℝ) * t / (1 + 1 * t)) := by
        funext t
        unfold ex1F1
        have h196 : (1 + (13 : ℝ) * 1) ^ 2 = 196 := by norm_num
        rw [h196]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      rw [hfn]
      exact (hasDerivAt_linear_mm 14 1 1 (by norm_num)).congr_deriv (by norm_num)
    · have hfn : (fun t => ex1F1 1 t) = (fun t => (1372 : ℝ) * (t / (1 + 13 * t)) ^ 2) := by
        funext t
        unfold ex1F1
        have h2 : (1 + (1 : ℝ)) = 2 := by norm_num
        rw [h2, div_pow]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      rw [hfn]
      exact ((hasDerivAt_mm_factor 13 2 1 (by norm_num) (by norm_num)).const_mul 1372).congr_deriv
        (by norm_num)
    · unfold ex1F2; norm_num
    · unfold ex1F2
      exact (hasDerivAt_linear_mm 49 6 1 (by norm_num)).congr_deriv (by norm_num)
    · unfold ex1F3; norm_num
    · unfold ex1F3
      exact (hasDerivAt_linear_mm 49 6 1 (by norm_num)).congr_deriv (by norm_num)
    · unfold ex1F0Printed; norm_num
    · unfold ex1F0Printed; norm_num
    · unfold ex1F0Printed ex1F1 ex1F2; norm_num
    · unfold ex1F0Printed
      exact (hasDerivAt_linear_mm 96 6 1 (by norm_num)).congr_deriv (by norm_num)
    · intro z hz
      have hpoly : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (ex1G (96 / 49) (7 / 2) 1 1 1).map (algebraMap ℝ ℂ)).det =
          z ^ 3 + ((241 / 98 : ℝ) : ℂ) * z ^ 2 + ((482 / 49 : ℝ) : ℂ) * z +
            ((535 / 49 : ℝ) : ℂ) := by
        simp [ex1G, Matrix.det_fin_three]
        ring
      rw [hpoly] at hz
      exact cubic_hurwitz_re_neg (241 / 98) (482 / 49) (535 / 49)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) z hz
    · unfold ex1F0Corrected; norm_num
    · unfold ex1F0Corrected
      exact (hasDerivAt_linear_mm 196 13 1 (by norm_num)).congr_deriv (by norm_num)
    · ext i
      fin_cases i <;>
      · simp [ex1S, ex1F1, ex1F2, ex1F3, ex1F0Corrected, Matrix.mulVec, dotProduct,
          Fin.sum_univ_five]
        try norm_num

theorem solution_example2_multistationarity_and_hopf_cores :
    StatementExampleTwoMultistationarityAndHopfCores := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r1A r2B r3C r3D r4C r5D r6D r6E r7E
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [ex2S, ex2R, ex2G, Matrix.mul_apply, Fin.sum_univ_eight]
      try ring
  · refine ⟨?_, ?_, ?_⟩
    · ext i
      fin_cases i <;>
      · simp [ex2S, ex2Flux, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
        try norm_num
    · rw [det_fin5_col4 (ex2S.submatrix id ![0, 1, 2, 4, 6])
        (by simp [ex2S]) (by simp [ex2S]) (by simp [ex2S])]
      rw [det_fin4_formula, det_fin4_formula]
      simp [ex2S, Fin.succAbove]
      norm_num
    · rw [det_fin5_col4 (ex2S.submatrix id ![0, 1, 2, 4, 5])
        (by simp [ex2S]) (by simp [ex2S]) (by simp [ex2S])]
      rw [det_fin4_formula, det_fin4_formula]
      simp [ex2S, Fin.succAbove]
      norm_num
  · refine ⟨?_, ?_⟩
    · intro r7E
      rw [det_fin5_col4 (ex2G 1 1 1 1 (1 / 4) 1 (1 / 4) 1 r7E)
        (by simp [ex2G]) (by simp [ex2G]) (by simp [ex2G])]
      rw [det_fin4_formula, det_fin4_formula]
      simp [ex2G, Fin.succAbove]
      ring
    · let p : ℝ → ℝ := fun lam =>
        (lam • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
          ex2G 1 1 1 1 (1 / 4) 1 (1 / 4) 1 (1 / 2)).det
      have hp_eq : ∀ lam : ℝ,
          p lam = lam ^ 5 + 5 * lam ^ 4 + 101 / 16 * lam ^ 3 +
            65 / 32 * lam ^ 2 - 3 / 4 * lam - 3 / 32 := by
        intro lam
        dsimp only [p]
        rw [det_fin5_col4 _ (by simp [ex2G]) (by simp [ex2G]) (by simp [ex2G])]
        rw [det_fin4_formula, det_fin4_formula]
        simp [ex2G, Fin.succAbove]
        ring
      have hp_cont : ContinuousOn p (Set.Icc 0 1) := by
        have h : p = fun lam => lam ^ 5 + 5 * lam ^ 4 + 101 / 16 * lam ^ 3 +
            65 / 32 * lam ^ 2 - 3 / 4 * lam - 3 / 32 := funext hp_eq
        rw [h]
        fun_prop
      have hp0 : p 0 = -3 / 32 := by rw [hp_eq]; norm_num
      have hp1 : p 1 = 27 / 2 := by rw [hp_eq]; norm_num
      have h0_mem : (0 : ℝ) ∈ Set.Icc (p 0) (p 1) := by rw [hp0, hp1]; constructor <;> norm_num
      rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hp_cont h0_mem with
        ⟨lam, ⟨h0le, hle1⟩, hplam⟩
      have h0lt : 0 < lam := lt_of_le_of_ne h0le (fun heq => by rw [← heq, hp0] at hplam; norm_num at hplam)
      have hlt1 : lam < 1 := lt_of_le_of_ne hle1 (fun heq => by rw [heq, hp1] at hplam; norm_num at hplam)
      exact ⟨lam, h0lt, hlt1, hplam⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      have hpoly : (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - ex2SJ4.map (algebraMap ℝ ℂ)).det =
          (z + 1) * (z ^ 3 + (3 : ℂ) * z ^ 2 + (2 : ℂ) * z + (1 : ℂ)) := by
        rw [det_fin4_formula]
        simp [ex2SJ4]
        ring
      rw [hpoly] at hz
      rcases mul_eq_zero.mp hz with hlin | hcub
      · have hz1 : z = -1 := by linear_combination hlin
        rw [hz1]; simp
      · exact cubic_hurwitz_re_neg 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) z hcub
    · refine ⟨?_, ?_⟩
      · unfold ex2SJ3
        simp [Matrix.det_fin_three]
      · let q : ℝ → ℝ := fun lam => (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - ex2SJ3).det
        have hq_eq : ∀ lam : ℝ, q lam = lam ^ 3 + 3 * lam ^ 2 + 2 * lam - 1 := by
          intro lam
          dsimp only [q]
          simp [ex2SJ3, Matrix.det_fin_three]
          ring
        have hq_cont : ContinuousOn q (Set.Icc 0 1) := by
          have h : q = fun lam => lam ^ 3 + 3 * lam ^ 2 + 2 * lam - 1 := funext hq_eq
          rw [h]
          fun_prop
        have hq0 : q 0 = -1 := by rw [hq_eq]; norm_num
        have hq1 : q 1 = 5 := by rw [hq_eq]; norm_num
        have h0_mem : (0 : ℝ) ∈ Set.Icc (q 0) (q 1) := by rw [hq0, hq1]; constructor <;> norm_num
        rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hq_cont h0_mem with
          ⟨lam, ⟨h0le, hle1⟩, hqlam⟩
        have h0lt : 0 < lam := lt_of_le_of_ne h0le (fun heq => by rw [← heq, hq0] at hqlam; norm_num at hqlam)
        have hlt1 : lam < 1 := lt_of_le_of_ne hle1 (fun heq => by rw [heq, hq1] at hqlam; norm_num at hqlam)
        exact ⟨lam, h0lt, hlt1, hqlam⟩
    · intro r5D
      rw [det_fin4_formula]
      simp [ex2GJ4]
      ring
    · let H3 : ℝ → ℝ := fun r => 11 * r ^ 3 + 38 * r ^ 2 + 48 * r - 56
      have hH_cont : ContinuousOn H3 (Set.Icc (1 / 2) 2) := by
        dsimp only [H3]; fun_prop
      have hH_half : H3 (1 / 2) = -169 / 8 := by dsimp only [H3]; norm_num
      have hH_two : H3 2 = 280 := by dsimp only [H3]; norm_num
      have h0_mem : (0 : ℝ) ∈ Set.Icc (H3 (1 / 2)) (H3 2) := by
        rw [hH_half, hH_two]; constructor <;> norm_num
      rcases intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 2) hH_cont h0_mem with
        ⟨r5D, ⟨hle_lo, hle_hi⟩, hH0⟩
      have hlt_lo : 1 / 2 < r5D :=
        lt_of_le_of_ne hle_lo (fun heq => by rw [← heq, hH_half] at hH0; norm_num at hH0)
      have hlt_hi : r5D < 2 :=
        lt_of_le_of_ne hle_hi (fun heq => by rw [heq, hH_two] at hH0; norm_num at hH0)
      have hb1_pos : 0 < r5D + 6 := by linarith
      have hb3_pos : 0 < 16 * r5D - 8 := by linarith
      let omega : ℝ := Real.sqrt ((16 * r5D - 8) / (r5D + 6))
      have homega_pos : 0 < omega := Real.sqrt_pos.mpr (div_pos hb3_pos hb1_pos)
      have homega_sq : omega ^ 2 = (16 * r5D - 8) / (r5D + 6) :=
        Real.sq_sqrt (le_of_lt (div_pos hb3_pos hb1_pos))
      refine ⟨r5D, hlt_lo, hlt_hi, omega, homega_pos, ?_⟩
      have hdet_eq :
          (((Complex.I * (omega : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
            (ex2GJ4 r5D).map (algebraMap ℝ ℂ)).det) =
          (Complex.I * (omega : ℂ)) ^ 4 + ((r5D : ℂ) + 6) * (Complex.I * (omega : ℂ)) ^ 3 +
          (6 * (r5D : ℂ) + 8) * (Complex.I * (omega : ℂ)) ^ 2 +
          (16 * (r5D : ℂ) - 8) * (Complex.I * (omega : ℂ)) + 8 * (r5D : ℂ) := by
        rw [det_fin4_formula]
        simp [ex2GJ4]
        ring
      rw [hdet_eq]
      have hreal_part : omega ^ 4 - (6 * r5D + 8) * omega ^ 2 + 8 * r5D = 0 := by
        have h1 : omega ^ 4 = (omega ^ 2) ^ 2 := by ring
        rw [h1, homega_sq]
        have hb1_ne : r5D + 6 ≠ 0 := ne_of_gt hb1_pos
        field_simp [hb1_ne]
        dsimp only [H3] at hH0
        linarith
      have him_part : (16 * r5D - 8) - (r5D + 6) * omega ^ 2 = 0 := by
        rw [homega_sq]
        have hb1_ne : r5D + 6 ≠ 0 := ne_of_gt hb1_pos
        field_simp [hb1_ne]
        ring
      have hrealC : ((omega : ℂ) ^ 4 - ((6 * r5D + 8 : ℝ) : ℂ) * (omega : ℂ) ^ 2 +
          ((8 * r5D : ℝ) : ℂ)) = 0 := by
        exact_mod_cast hreal_part
      have himC : (((16 * r5D - 8 : ℝ) : ℂ) - ((r5D + 6 : ℝ) : ℂ) * (omega : ℂ) ^ 2) = 0 := by
        exact_mod_cast him_part
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
      have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; linear_combination -hI2
      push_cast at hrealC himC ⊢
      linear_combination
        hrealC + Complex.I * (omega : ℂ) * himC +
        (omega : ℂ) ^ 4 * hI4 +
        ((r5D : ℂ) + 6) * (omega : ℂ) ^ 3 * hI3 +
        (6 * (r5D : ℂ) + 8) * (omega : ℂ) ^ 2 * hI2
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have hfn : (fun x : ℝ => 4 * x / (1 + x)) = (fun x : ℝ => 4 * x / (1 + 1 * x)) := by
        funext x; ring
      rw [hfn]; exact (hasDerivAt_linear_mm 4 1 1 (by norm_num)).congr_deriv (by norm_num)
    · exact (hasDerivAt_linear_mm 16 3 1 (by norm_num)).congr_deriv (by norm_num)
    · have hfn : (fun x : ℝ => 8 * (x / (1 + x)) * (1 / (1 + 1))) =
          (fun x : ℝ => 4 * x / (1 + 1 * x)) := by funext x; ring
      rw [hfn]; exact (hasDerivAt_linear_mm 4 1 1 (by norm_num)).congr_deriv (by norm_num)
    · exact (hasDerivAt_linear_mm 64 15 1 (by norm_num)).congr_deriv (by norm_num)
    · have hfn : (fun x : ℝ => 32 * (x / (1 + 7 * x)) * (1 / (1 + 1))) =
          (fun x : ℝ => 16 * x / (1 + 7 * x)) := by funext x; ring
      rw [hfn]; exact (hasDerivAt_linear_mm 16 7 1 (by norm_num)).congr_deriv (by norm_num)
    · have hfn : (fun x : ℝ => 32 * (1 / (1 + 7 * 1)) * (x / (1 + x))) =
          (fun x : ℝ => 4 * x / (1 + 1 * x)) := by funext x; ring
      rw [hfn]; exact (hasDerivAt_linear_mm 4 1 1 (by norm_num)).congr_deriv (by norm_num)
    · exact (hasDerivAt_linear_mm 72 11 1 (by norm_num)).congr_deriv (by norm_num)
    · exact ((hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)).congr_deriv (by norm_num)
    · have hfn : (fun x : ℝ => 8 * x / (1 + x)) = (fun x : ℝ => 8 * x / (1 + 1 * x)) := by
        funext x; ring
      rw [hfn]; exact (hasDerivAt_linear_mm 8 1 1 (by norm_num)).congr_deriv (by norm_num)
    · have hfn : (fun x : ℝ => 8 * x * 1 / (1 + 3 * 1)) = (fun x : ℝ => 2 * x) := by
        funext x; ring
      rw [hfn]; exact ((hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)).congr_deriv (by norm_num)
    · have hfn : (fun x : ℝ => 8 * 1 * x / (1 + 3 * x)) = (fun x : ℝ => 8 * x / (1 + 3 * x)) := by
        funext x; ring
      rw [hfn]; exact (hasDerivAt_linear_mm 8 3 1 (by norm_num)).congr_deriv (by norm_num)
    · have hfn : (fun x : ℝ => 2 * x / (1 + x)) = (fun x : ℝ => 2 * x / (1 + 1 * x)) := by
        funext x; ring
      rw [hfn]; exact (hasDerivAt_linear_mm 2 1 1 (by norm_num)).congr_deriv (by norm_num)
    · have hfn : (fun x : ℝ => 512 * (x / (1 + 63 * x)) * (1 / (1 + 3 * 1))) =
          (fun x : ℝ => 128 * x / (1 + 63 * x)) := by funext x; ring
      rw [hfn]; exact (hasDerivAt_linear_mm 128 63 1 (by norm_num)).congr_deriv (by norm_num)
    · have hfn : (fun x : ℝ => 512 * (1 / (1 + 63 * 1)) * (x / (1 + 3 * x))) =
          (fun x : ℝ => 8 * x / (1 + 3 * x)) := by funext x; ring
      rw [hfn]; exact (hasDerivAt_linear_mm 8 3 1 (by norm_num)).congr_deriv (by norm_num)

end BioProblems.SymbolicCRNInstabilitiesBifurcations
