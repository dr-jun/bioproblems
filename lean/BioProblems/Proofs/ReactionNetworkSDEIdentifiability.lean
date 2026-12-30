import BioProblems.Statements.ReactionNetworkSDEIdentifiability

/-!
# Proofs for Identifiability of SDEs for Reaction Networks

Complete machine-checked Lean 4 proofs for Louis Faul, Linard Hoessly, and
Panqiu Xia (2026), *European Journal of Applied Mathematics* 37(6):1487-1505
(DOI:10.1017/S0956792526100382), arXiv:2505.07638.
-/

namespace BioProblems.ReactionNetworkSDEIdentifiability

/-! ### Helper Lemmas: Multivariable Monomial Independence (Lemma 7.2, L927-L936) -/

private lemma prod_fst_sum_smul {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    [SMul ℝ α] [SMul ℝ β] (s : Finset ι) (g : ι → ℝ) (f : ι → α × β) :
    (∑ i ∈ s, g i • f i).1 = ∑ i ∈ s, g i • (f i).1 :=
  map_sum (AddMonoidHom.fst α β) (fun i => g i • f i) s

private lemma prod_snd_sum_smul {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    [SMul ℝ α] [SMul ℝ β] (s : Finset ι) (g : ι → ℝ) (f : ι → α × β) :
    (∑ i ∈ s, g i • f i).2 = ∑ i ∈ s, g i • (f i).2 :=
  map_sum (AddMonoidHom.snd α β) (fun i => g i • f i) s

private lemma eval_finSuccEquiv_cons {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (t : ℝ) (y : Fin n → ℝ) :
    Polynomial.eval t ((MvPolynomial.finSuccEquiv ℝ n p).map (MvPolynomial.eval y)) =
      MvPolynomial.eval (Fin.cons t y) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hp]
    refine congrArg (MvPolynomial.eval (Fin.cons t y) p * ·) ?_
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · intro j
      simp [MvPolynomial.finSuccEquiv_X_succ]

private lemma mvPoly_eq_zero_of_eval_eq_zero_on_box :
    ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a b : Fin n → ℝ),
      (∀ i, a i < b i) →
      (∀ x : Fin n → ℝ, (∀ i, a i < x i ∧ x i < b i) → MvPolynomial.eval x p = 0) →
      p = 0
  | 0, p, _, _, _, h => by
    have h0 : MvPolynomial.eval Fin.elim0 p = 0 := h Fin.elim0 (fun i => i.elim0)
    ext d
    have hd : d = 0 := Finsupp.ext fun i => i.elim0
    subst hd
    have hsub : p.support ⊆ {0} := fun m _ =>
      Finset.mem_singleton.mpr (Finsupp.ext fun i => i.elim0)
    have hev : MvPolynomial.eval Fin.elim0 p = MvPolynomial.coeff 0 p := by
      rw [MvPolynomial.eval_eq']
      rw [Finset.sum_subset hsub]
      · simp
      · intro m _ hm
        have hcz : MvPolynomial.coeff m p = 0 := by
          simpa [MvPolynomial.mem_support_iff] using hm
        simp [hcz]
    rw [← hev, h0, MvPolynomial.coeff_zero]
  | n + 1, p, a, b, hab, h => by
    set q := MvPolynomial.finSuccEquiv ℝ n p
    have hq : q = 0 := by
      apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_zero]
      apply mvPoly_eq_zero_of_eval_eq_zero_on_box (q.coeff k)
        (fun i => a i.succ) (fun i => b i.succ) (fun i => hab i.succ)
      intro y hy
      set r : Polynomial ℝ := q.map (MvPolynomial.eval y)
      have hr_zero : r = 0 := by
        by_contra hne
        have hsub : Set.Ioo (a 0) (b 0) ⊆ (r.roots.toFinset : Set ℝ) := by
          intro t ht
          have hrt : r.eval t = 0 := by
            dsimp only [r, q]
            rw [eval_finSuccEquiv_cons]
            apply h (Fin.cons t y)
            intro i
            refine Fin.cases ?_ ?_ i
            · simpa using ht
            · intro j; simpa using hy j
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
          exact hrt
        exact Set.Ioo_infinite (hab 0) ((r.roots.toFinset.finite_toSet).subset hsub)
      have hcoeff : r.coeff k = 0 := by rw [hr_zero]; simp
      simpa [r, Polynomial.coeff_map] using hcoeff
    exact (MvPolynomial.finSuccEquiv ℝ n).injective (by simp [q, hq])

private lemma eval_monomial_equiv {n : ℕ} (y : Complex n) (c : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm y) c) =
      c * monomialVal y x := by
  rw [MvPolynomial.eval_monomial, monomialVal]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

private lemma monomial_independence_open {n : ℕ} (Y : Finset (Complex n))
    (c : Complex n → ℝ) (U : Set (Fin n → ℝ))
    (hU : IsOpen U) (hUne : U.Nonempty)
    (hsum : ∀ x ∈ U, ∑ y ∈ Y, c y * monomialVal y x = 0) :
    ∀ y ∈ Y, c y = 0 := by
  rcases hUne with ⟨x₀, hx₀⟩
  rcases Metric.isOpen_iff.mp hU x₀ hx₀ with ⟨ε, hε, hball⟩
  set p : MvPolynomial (Fin n) ℝ :=
    ∑ y ∈ Y, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm y) (c y)
  have hp : p = 0 := by
    apply mvPoly_eq_zero_of_eval_eq_zero_on_box p
      (fun i => x₀ i - ε / 2) (fun i => x₀ i + ε / 2) (fun i => by linarith)
    intro x hx
    have hxU : x ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(hx i).1, (hx i).2]
    have hev : MvPolynomial.eval x p = ∑ y ∈ Y, c y * monomialVal y x := by
      simp [p, map_sum, eval_monomial_equiv]
    rw [hev]
    exact hsum x hxU
  intro y hy
  have hcoeff : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm y) p = 0 := by
    rw [hp, MvPolynomial.coeff_zero]
  simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single y] at hcoeff
  · simpa using hcoeff
  · intro y' _ hne
    have hneq : Finsupp.equivFunOnFinite.symm y' ≠ Finsupp.equivFunOnFinite.symm y :=
      fun heq => hne (Finsupp.equivFunOnFinite.symm.injective heq)
    simp [hneq]
  · intro hny; exact absurd hy hny

private lemma isOpen_posOrthant (n : ℕ) : IsOpen {x : Fin n → ℝ | PosVec x} := by
  have heq : {x : Fin n → ℝ | PosVec x} = ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Set.Ioi 0 := by
    ext x; simp [PosVec]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)

private lemma posOrthant_nonempty (n : ℕ) : ({x : Fin n → ℝ | PosVec x}).Nonempty :=
  ⟨fun _ => 1, fun _ => by norm_num⟩

private lemma monomialVal_pos {n : ℕ} (y : Complex n) {x : Fin n → ℝ} (hx : PosVec x) :
    0 < monomialVal y x :=
  Finset.prod_pos fun i _ => pow_pos (hx i) (y i)

private lemma sum_by_source {n d : ℕ} (net : ReactionNet n d) (Y : Finset (Complex n))
    (hY : ∀ r : Fin d, (net r).src ∈ Y) (f : Fin d → ℝ) (x : Fin n → ℝ) :
    ∑ r : Fin d, f r * monomialVal (net r).src x =
      ∑ y ∈ Y, (∑ r : Fin d, if (net r).src = y then f r else 0) * monomialVal y x := by
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_ite_eq Y (net r).src (fun y => f r * monomialVal y x)]
  simp [hY r]

private lemma sum_subtype_eq_sum_ite {n d : ℕ} {M : Type*} [AddCommMonoid M]
    (net : ReactionNet n d) (y : Complex n) (f : Fin d → M) :
    (∑ r : {r : Fin d // (net r).src = y}, f r.1) =
      ∑ r : Fin d, if (net r).src = y then f r else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter fun r => (net r).src = y)]
  intro r
  simp

private lemma drift_diff_eq_zero_iff_source_sums {n d : ℕ} (net : ReactionNet n d)
    (κ κ' : Fin d → ℝ) (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hUne : U.Nonempty) :
    (∀ x ∈ U, cleDrift net κ x = cleDrift net κ' x) ↔
      ∀ y : Complex n, ∀ i : Fin n,
        ∑ r : Fin d, (if (net r).src = y then (κ r - κ' r) * reactionVec (net r) i else 0) = 0 := by
  set Y : Finset (Complex n) := Finset.univ.image (fun r => (net r).src)
  have hY : ∀ r : Fin d, (net r).src ∈ Y := fun r => Finset.mem_image_of_mem _ (Finset.mem_univ r)
  constructor
  · intro h y i
    by_cases hy : y ∈ Y
    · apply monomial_independence_open Y
        (fun z => ∑ r : Fin d, if (net r).src = z then (κ r - κ' r) * reactionVec (net r) i else 0)
        U hU hUne ?_ y hy
      intro x hx
      rw [← sum_by_source net Y hY (fun r => (κ r - κ' r) * reactionVec (net r) i) x]
      have hi := congrFun (h x hx) i
      simp only [cleDrift] at hi
      have hsub : ∑ r : Fin d, ((κ r - κ' r) * reactionVec (net r) i) * monomialVal (net r).src x =
          (∑ r : Fin d, reactionVec (net r) i * κ r * monomialVal (net r).src x) -
          (∑ r : Fin d, reactionVec (net r) i * κ' r * monomialVal (net r).src x) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [hsub, hi, sub_self]
    · refine Finset.sum_eq_zero fun r _ => ?_
      have hne : (net r).src ≠ y := fun heq => hy (heq ▸ hY r)
      simp [hne]
  · intro h x _
    ext i
    simp only [cleDrift]
    apply sub_eq_zero.mp
    have hsub : (∑ r : Fin d, reactionVec (net r) i * κ r * monomialVal (net r).src x) -
        (∑ r : Fin d, reactionVec (net r) i * κ' r * monomialVal (net r).src x) =
        ∑ r : Fin d, ((κ r - κ' r) * reactionVec (net r) i) * monomialVal (net r).src x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hsub, sum_by_source net Y hY _ x]
    exact Finset.sum_eq_zero fun y _ => by rw [h y i, zero_mul]

private lemma diff_diff_eq_zero_iff_source_sums {n d : ℕ} (net : ReactionNet n d)
    (κ κ' : Fin d → ℝ) (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hUne : U.Nonempty) :
    (∀ x ∈ U, cleDiffusion net κ x = cleDiffusion net κ' x) ↔
      ∀ y : Complex n, ∀ i j : Fin n,
        ∑ r : Fin d, (if (net r).src = y then
          (κ r - κ' r) * (reactionVec (net r) i * reactionVec (net r) j) else 0) = 0 := by
  set Y : Finset (Complex n) := Finset.univ.image (fun r => (net r).src)
  have hY : ∀ r : Fin d, (net r).src ∈ Y := fun r => Finset.mem_image_of_mem _ (Finset.mem_univ r)
  constructor
  · intro h y i j
    by_cases hy : y ∈ Y
    · apply monomial_independence_open Y
        (fun z => ∑ r : Fin d, if (net r).src = z then
          (κ r - κ' r) * (reactionVec (net r) i * reactionVec (net r) j) else 0)
        U hU hUne ?_ y hy
      intro x hx
      rw [← sum_by_source net Y hY
        (fun r => (κ r - κ' r) * (reactionVec (net r) i * reactionVec (net r) j)) x]
      have hij : cleDiffusion net κ x i j = cleDiffusion net κ' x i j := by
        rw [h x hx]
      simp only [cleDiffusion, Matrix.of_apply] at hij
      have hsub :
          ∑ r : Fin d, ((κ r - κ' r) * (reactionVec (net r) i * reactionVec (net r) j)) *
            monomialVal (net r).src x =
          (∑ r : Fin d, reactionVec (net r) i * reactionVec (net r) j * κ r *
            monomialVal (net r).src x) -
          (∑ r : Fin d, reactionVec (net r) i * reactionVec (net r) j * κ' r *
            monomialVal (net r).src x) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [hsub, hij, sub_self]
    · refine Finset.sum_eq_zero fun r _ => ?_
      have hne : (net r).src ≠ y := fun heq => hy (heq ▸ hY r)
      simp [hne]
  · intro h x _
    ext i j
    simp only [cleDiffusion, Matrix.of_apply]
    apply sub_eq_zero.mp
    have hsub :
        (∑ r : Fin d, reactionVec (net r) i * reactionVec (net r) j * κ r *
          monomialVal (net r).src x) -
        (∑ r : Fin d, reactionVec (net r) i * reactionVec (net r) j * κ' r *
          monomialVal (net r).src x) =
        ∑ r : Fin d, ((κ r - κ' r) * (reactionVec (net r) i * reactionVec (net r) j)) *
          monomialVal (net r).src x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hsub, sum_by_source net Y hY _ x]
    exact Finset.sum_eq_zero fun y _ => by rw [h y i j, zero_mul]

private lemma genIdent_iff_linIndep {n d : ℕ} (net : ReactionNet n d) :
    GenReactionIdentifiable net ↔ GenVecLinearIndependent net := by
  constructor
  · intro hId y
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    rcases hne with ⟨r₀, hr₀⟩
    set M : ℝ := 1 + ∑ r : {r : Fin d // (net r).src = y}, |g r|
    have hM_ge : ∀ r : {r : Fin d // (net r).src = y}, |g r| < M := fun r => by
      have hle : |g r| ≤ ∑ s : {r : Fin d // (net r).src = y}, |g s| :=
        Finset.single_le_sum (fun s _ => abs_nonneg (g s)) (Finset.mem_univ r)
      linarith
    have hM_pos : 0 < M := by
      have hnn : 0 ≤ ∑ s : {r : Fin d // (net r).src = y}, |g s| :=
        Finset.sum_nonneg fun s _ => abs_nonneg (g s)
      linarith
    let κ : Fin d → ℝ := fun r =>
      if h : (net r).src = y then M + g ⟨r, h⟩ else 1
    let κ' : Fin d → ℝ := fun r =>
      if (net r).src = y then M else 1
    have hκ : PosVec κ := fun r => by
      dsimp only [κ]
      split_ifs with h
      · have := neg_lt_of_abs_lt (hM_ge ⟨r, h⟩)
        linarith
      · norm_num
    have hκ' : PosVec κ' := fun r => by
      dsimp only [κ']
      split_ifs
      · exact hM_pos
      · norm_num
    have hdiff_sub : ∀ r : Fin d, κ r - κ' r =
        if h : (net r).src = y then g ⟨r, h⟩ else 0 := fun r => by
      dsimp only [κ, κ']
      split_ifs <;> ring
    have h1 : ∀ z i, ∑ r : Fin d, (if (net r).src = z then (κ r - κ' r) * reactionVec (net r) i else 0) = 0 := by
      intro z i
      by_cases hz : z = y
      · subst hz
        have hfst := congrFun (congrArg Prod.fst hg) i
        rw [prod_fst_sum_smul] at hfst
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Prod.fst_zero, Pi.zero_apply, genReactionVec] at hfst
        have heq : (∑ r : Fin d, if (net r).src = z then (κ r - κ' r) * reactionVec (net r) i else 0) =
            ∑ r : {r : Fin d // (net r).src = z}, g r * reactionVec (net r.1) i := by
          rw [← sum_subtype_eq_sum_ite net z (fun r => (κ r - κ' r) * reactionVec (net r) i)]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hdiff_sub r.1]; simp [r.2]
        exact heq.trans hfst
      · refine Finset.sum_eq_zero fun r _ => ?_
        rw [hdiff_sub r]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hz
        · simp
        · rfl
    have h2 : ∀ z i j, ∑ r : Fin d, (if (net r).src = z then
        (κ r - κ' r) * (reactionVec (net r) i * reactionVec (net r) j) else 0) = 0 := by
      intro z i j
      by_cases hz : z = y
      · subst hz
        have hsnd : (∑ r : {r : Fin d // (net r).src = z}, g r • genReactionVec (net r.1)).2 i j = 0 := by
          rw [hg]; rfl
        rw [prod_snd_sum_smul] at hsnd
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          genReactionVec, reactionOuter, Matrix.of_apply] at hsnd
        have heq : (∑ r : Fin d, if (net r).src = z then
            (κ r - κ' r) * (reactionVec (net r) i * reactionVec (net r) j) else 0) =
            ∑ r : {r : Fin d // (net r).src = z}, g r * (reactionVec (net r.1) i * reactionVec (net r.1) j) := by
          rw [← sum_subtype_eq_sum_ite net z (fun r => (κ r - κ' r) * (reactionVec (net r) i * reactionVec (net r) j))]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hdiff_sub r.1]; simp [r.2]
        exact heq.trans hsnd
      · refine Finset.sum_eq_zero fun r _ => ?_
        rw [hdiff_sub r]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hz
        · simp
        · rfl
    have heq := hId κ κ' hκ hκ' (fun x hx => ⟨
      ((drift_diff_eq_zero_iff_source_sums net κ κ' _ (isOpen_posOrthant n) (posOrthant_nonempty n)).mpr h1) x hx,
      ((diff_diff_eq_zero_iff_source_sums net κ κ' _ (isOpen_posOrthant n) (posOrthant_nonempty n)).mpr h2) x hx⟩)
    have h0 : κ r₀.1 - κ' r₀.1 = 0 := by rw [heq, sub_self]
    rw [hdiff_sub r₀.1] at h0
    simp only [r₀.2, ↓reduceDIte] at h0
    exact hr₀ h0
  · intro hLin κ κ' _ _ hEq
    have h1 := (drift_diff_eq_zero_iff_source_sums net κ κ' _ (isOpen_posOrthant n) (posOrthant_nonempty n)).mp
      (fun x hx => (hEq x hx).1)
    have h2 := (diff_diff_eq_zero_iff_source_sums net κ κ' _ (isOpen_posOrthant n) (posOrthant_nonempty n)).mp
      (fun x hx => (hEq x hx).2)
    ext r
    set y := (net r).src
    have hli := (Fintype.linearIndependent_iff.mp (hLin y)) (fun s => κ s.1 - κ' s.1)
    have hsum0 : ∑ s : {s : Fin d // (net s).src = y}, (κ s.1 - κ' s.1) • genReactionVec (net s.1) = 0 := by
      apply Prod.ext
      · rw [prod_fst_sum_smul]
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Prod.fst_zero, Pi.zero_apply, genReactionVec]
        rw [sum_subtype_eq_sum_ite net y (fun r => (κ r - κ' r) * reactionVec (net r) i)]
        exact h1 y i
      · rw [prod_snd_sum_smul]
        ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Prod.snd_zero, Matrix.zero_apply, genReactionVec, reactionOuter, Matrix.of_apply]
        rw [sum_subtype_eq_sum_ite net y (fun r => (κ r - κ' r) * (reactionVec (net r) i * reactionVec (net r) j))]
        exact h2 y i j
    exact sub_eq_zero.mp (hli hsum0 ⟨r, rfl⟩)

private lemma odeIdent_iff_odeVecLinIndep {n d : ℕ} (net : ReactionNet n d) :
    OdeReactionIdentifiable net ↔ OdeVecLinearIndependent net := by
  constructor
  · intro hId y
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    rcases hne with ⟨r₀, hr₀⟩
    set M : ℝ := 1 + ∑ r : {r : Fin d // (net r).src = y}, |g r|
    have hM_ge : ∀ r : {r : Fin d // (net r).src = y}, |g r| < M := fun r => by
      have hle : |g r| ≤ ∑ s : {r : Fin d // (net r).src = y}, |g s| :=
        Finset.single_le_sum (fun s _ => abs_nonneg (g s)) (Finset.mem_univ r)
      linarith
    have hM_pos : 0 < M := by
      have hnn : 0 ≤ ∑ s : {r : Fin d // (net r).src = y}, |g s| :=
        Finset.sum_nonneg fun s _ => abs_nonneg (g s)
      linarith
    let κ : Fin d → ℝ := fun r => if h : (net r).src = y then M + g ⟨r, h⟩ else 1
    let κ' : Fin d → ℝ := fun r => if (net r).src = y then M else 1
    have hκ : PosVec κ := fun r => by
      dsimp only [κ]; split_ifs with h
      · have := neg_lt_of_abs_lt (hM_ge ⟨r, h⟩); linarith
      · norm_num
    have hκ' : PosVec κ' := fun r => by
      dsimp only [κ']; split_ifs
      · exact hM_pos
      · norm_num
    have hdiff_sub : ∀ r : Fin d, κ r - κ' r = if h : (net r).src = y then g ⟨r, h⟩ else 0 := fun r => by
      dsimp only [κ, κ']; split_ifs <;> ring
    have h1 : ∀ z i, ∑ r : Fin d, (if (net r).src = z then (κ r - κ' r) * reactionVec (net r) i else 0) = 0 := by
      intro z i
      by_cases hz : z = y
      · subst hz
        have hfst := congrFun hg i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hfst
        have heq : (∑ r : Fin d, if (net r).src = z then (κ r - κ' r) * reactionVec (net r) i else 0) =
            ∑ r : {r : Fin d // (net r).src = z}, g r * reactionVec (net r.1) i := by
          rw [← sum_subtype_eq_sum_ite net z (fun r => (κ r - κ' r) * reactionVec (net r) i)]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hdiff_sub r.1]; simp [r.2]
        exact heq.trans hfst
      · refine Finset.sum_eq_zero fun r _ => ?_
        rw [hdiff_sub r]; split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hz
        · simp
        · rfl
    have heq := hId κ κ' hκ hκ'
      ((drift_diff_eq_zero_iff_source_sums net κ κ' _ (isOpen_posOrthant n) (posOrthant_nonempty n)).mpr h1)
    have h0 : κ r₀.1 - κ' r₀.1 = 0 := by rw [heq, sub_self]
    rw [hdiff_sub r₀.1] at h0
    simp only [r₀.2, ↓reduceDIte] at h0
    exact hr₀ h0
  · intro hLin κ κ' _ _ hEq
    have h1 := (drift_diff_eq_zero_iff_source_sums net κ κ' _ (isOpen_posOrthant n) (posOrthant_nonempty n)).mp hEq
    ext r
    set y := (net r).src
    have hli := (Fintype.linearIndependent_iff.mp (hLin y)) (fun s => κ s.1 - κ' s.1)
    have hsum0 : ∑ s : {s : Fin d // (net s).src = y}, (κ s.1 - κ' s.1) • reactionVec (net s.1) = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [sum_subtype_eq_sum_ite net y (fun r => (κ r - κ' r) * reactionVec (net r) i)]
      exact h1 y i
    exact sub_eq_zero.mp (hli hsum0 ⟨r, rfl⟩)

/-! ### Solution 1: Monomial Independence & Reaction-Identifiability (Theorem 5.6 / Theorem 3.3(1)) -/

theorem solution_reaction_identifiability_and_monomial_independence :
    StatementReactionIdentifiabilityEquiv := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Lemma 7.2 (monomial independence on arbitrary nonempty open sets)
    intro n Y c U hU hUne hsum y hy
    exact monomial_independence_open Y c U hU hUne hsum y hy
  · -- Part 2: 3-way equivalence (Theorem 5.6 / Theorem 3.3(1))
    intro n d net
    have h12 : GenReactionIdentifiable net ↔ LocalGenReactionIdentifiable net := by
      constructor
      · intro hGlob
        let U : Set (Fin n → ℝ) := {x | ∀ i, (0 : ℝ) < x i ∧ x i < 1}
        refine ⟨U, ?_, ⟨fun _ => 1 / 2, fun _ => by norm_num⟩, ?_, fun x hx i => (hx i).1, ?_⟩
        · have heq : U = ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Set.Ioo 0 1 := by
            ext x; simp [U]
          rw [heq]
          exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
        · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset (fun x hx => ?_)
          rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num)]
          intro i
          rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_le]
          constructor <;> linarith [(hx i).1, (hx i).2]
        · intro κ κ' hκ hκ' hEqU
          have hUopen : IsOpen U := by
            have heq : U = ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Set.Ioo 0 1 := by
              ext x; simp [U]
            rw [heq]
            exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
          have hUne : U.Nonempty := ⟨fun _ => 1 / 2, fun _ => by norm_num⟩
          have h1 := (drift_diff_eq_zero_iff_source_sums net κ κ' U hUopen hUne).mp
            (fun x hx => (hEqU x hx).1)
          have h2 := (diff_diff_eq_zero_iff_source_sums net κ κ' U hUopen hUne).mp
            (fun x hx => (hEqU x hx).2)
          exact hGlob κ κ' hκ hκ' (fun x hx => ⟨
            ((drift_diff_eq_zero_iff_source_sums net κ κ' _ (isOpen_posOrthant n) (posOrthant_nonempty n)).mpr h1) x hx,
            ((diff_diff_eq_zero_iff_source_sums net κ κ' _ (isOpen_posOrthant n) (posOrthant_nonempty n)).mpr h2) x hx⟩)
      · rintro ⟨U, _, _, _, hUpos, hLoc⟩ κ κ' hκ hκ' hEq
        exact hLoc κ κ' hκ hκ' (fun x hx => hEq x (hUpos x hx))
    exact ⟨h12, h12.symm.trans (genIdent_iff_linIndep net)⟩
  · -- Part 3: Lemma 5.7 (ODE identifiability implies SDE/generator identifiability)
    intro n d net hOde κ κ' hκ hκ' hEq
    exact hOde κ κ' hκ hκ' (fun x hx => (hEq x hx).1)
  · -- Part 4: Lemma 5.8 (subnetwork non-identifiability inheritance, fixing L819 typo)
    intro n d₁ d₂ net₁ net₂ ι hι hEmbed hNotId hId₂
    apply hNotId
    intro κ₁ κ₁' hκ₁ hκ₁' hEq₁
    classical
    let κ₂ : Fin d₂ → ℝ := fun r₂ => if h : ∃ r₁ : Fin d₁, ι r₁ = r₂ then κ₁ (Classical.choose h) else 1
    let κ₂' : Fin d₂ → ℝ := fun r₂ => if h : ∃ r₁ : Fin d₁, ι r₁ = r₂ then κ₁' (Classical.choose h) else 1
    have hκ₂ : PosVec κ₂ := fun r₂ => by
      dsimp only [κ₂]; split_ifs with h
      · exact hκ₁ _
      · norm_num
    have hκ₂' : PosVec κ₂' := fun r₂ => by
      dsimp only [κ₂']; split_ifs with h
      · exact hκ₁' _
      · norm_num
    have hκ₂_at : ∀ r₁ : Fin d₁, κ₂ (ι r₁) = κ₁ r₁ := fun r₁ => by
      have hex : ∃ s : Fin d₁, ι s = ι r₁ := ⟨r₁, rfl⟩
      dsimp only [κ₂]; rw [dif_pos hex]
      exact congrArg κ₁ (hι (Classical.choose_spec hex))
    have hκ₂'_at : ∀ r₁ : Fin d₁, κ₂' (ι r₁) = κ₁' r₁ := fun r₁ => by
      have hex : ∃ s : Fin d₁, ι s = ι r₁ := ⟨r₁, rfl⟩
      dsimp only [κ₂']; rw [dif_pos hex]
      exact congrArg κ₁' (hι (Classical.choose_spec hex))
    have hsub_zero : ∀ r₂ : Fin d₂, r₂ ∉ Finset.univ.image ι → κ₂ r₂ - κ₂' r₂ = 0 := by
      intro r₂ hnot
      have hno : ¬ ∃ r₁ : Fin d₁, ι r₁ = r₂ := by
        rintro ⟨r₁, hr₁⟩
        exact hnot (Finset.mem_image.mpr ⟨r₁, Finset.mem_univ r₁, hr₁⟩)
      dsimp only [κ₂, κ₂']
      rw [dif_neg hno, dif_neg hno, sub_self]
    have hEq₂ : ∀ x : Fin n → ℝ, PosVec x →
        cleDrift net₂ κ₂ x = cleDrift net₂ κ₂' x ∧
        cleDiffusion net₂ κ₂ x = cleDiffusion net₂ κ₂' x := by
      intro x hx
      constructor
      · ext i
        apply sub_eq_zero.mp
        simp only [cleDrift]
        rw [← Finset.sum_sub_distrib]
        have hstep :
            ∑ r₂ : Fin d₂, (reactionVec (net₂ r₂) i * κ₂ r₂ * monomialVal (net₂ r₂).src x -
              reactionVec (net₂ r₂) i * κ₂' r₂ * monomialVal (net₂ r₂).src x) =
            ∑ r₂ ∈ Finset.univ.image ι,
              (reactionVec (net₂ r₂) i * (κ₂ r₂ - κ₂' r₂) * monomialVal (net₂ r₂).src x) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))]
          · refine Finset.sum_congr rfl fun r₂ _ => by ring
          · intro r₂ _ hnot
            have hk := sub_eq_zero.mp (hsub_zero r₂ hnot)
            rw [hk]; ring
        rw [hstep, Finset.sum_image (fun a _ b _ h => hι h)]
        have hi := congrFun (hEq₁ x hx).1 i
        simp only [cleDrift] at hi
        have hrew :
            ∑ r₁ : Fin d₁, reactionVec (net₂ (ι r₁)) i * (κ₂ (ι r₁) - κ₂' (ι r₁)) *
              monomialVal (net₂ (ι r₁)).src x =
            (∑ r₁ : Fin d₁, reactionVec (net₁ r₁) i * κ₁ r₁ * monomialVal (net₁ r₁).src x) -
            (∑ r₁ : Fin d₁, reactionVec (net₁ r₁) i * κ₁' r₁ * monomialVal (net₁ r₁).src x) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [hEmbed, hκ₂_at, hκ₂'_at]; ring
        rw [hrew, hi, sub_self]
      · ext i j
        apply sub_eq_zero.mp
        simp only [cleDiffusion, Matrix.of_apply]
        rw [← Finset.sum_sub_distrib]
        have hstep :
            ∑ r₂ : Fin d₂, (reactionVec (net₂ r₂) i * reactionVec (net₂ r₂) j * κ₂ r₂ *
                monomialVal (net₂ r₂).src x -
              reactionVec (net₂ r₂) i * reactionVec (net₂ r₂) j * κ₂' r₂ *
                monomialVal (net₂ r₂).src x) =
            ∑ r₂ ∈ Finset.univ.image ι,
              (reactionVec (net₂ r₂) i * reactionVec (net₂ r₂) j * (κ₂ r₂ - κ₂' r₂) *
                monomialVal (net₂ r₂).src x) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))]
          · refine Finset.sum_congr rfl fun r₂ _ => by ring
          · intro r₂ _ hnot
            have hk := sub_eq_zero.mp (hsub_zero r₂ hnot)
            rw [hk]; ring
        rw [hstep, Finset.sum_image (fun a _ b _ h => hι h)]
        have hij : cleDiffusion net₁ κ₁ x i j = cleDiffusion net₁ κ₁' x i j := by rw [(hEq₁ x hx).2]
        simp only [cleDiffusion, Matrix.of_apply] at hij
        have hrew :
            ∑ r₁ : Fin d₁, reactionVec (net₂ (ι r₁)) i * reactionVec (net₂ (ι r₁)) j *
              (κ₂ (ι r₁) - κ₂' (ι r₁)) * monomialVal (net₂ (ι r₁)).src x =
            (∑ r₁ : Fin d₁, reactionVec (net₁ r₁) i * reactionVec (net₁ r₁) j * κ₁ r₁ *
              monomialVal (net₁ r₁).src x) -
            (∑ r₁ : Fin d₁, reactionVec (net₁ r₁) i * reactionVec (net₁ r₁) j * κ₁' r₁ *
              monomialVal (net₁ r₁).src x) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [hEmbed, hκ₂_at, hκ₂'_at]; ring
        rw [hrew, hij, sub_self]
    have hSame := hId₂ κ₂ κ₂' hκ₂ hκ₂' hEq₂
    ext r₁
    rw [← hκ₂_at r₁, ← hκ₂'_at r₁, hSame]
  · -- Part 5: Example 5.8 (cancer birth-death: SDE identifiable, NOT ODE identifiable)
    refine ⟨?_, ?_⟩
    · intro κ κ' _ _ hEq
      have h1 := hEq ![1] (fun i => by fin_cases i; norm_num)
      have hd : cleDrift exCancerBDNet κ ![1] 0 = cleDrift exCancerBDNet κ' ![1] 0 := congrFun h1.1 0
      have hb : cleDiffusion exCancerBDNet κ ![1] 0 0 = cleDiffusion exCancerBDNet κ' ![1] 0 0 := by
        rw [h1.2]
      simp [cleDrift, cleDiffusion, exCancerBDNet, reactionVec, monomialVal, Fin.sum_univ_two] at hd hb
      ext i
      fin_cases i
      · change κ 0 = κ' 0; linarith
      · change κ 1 = κ' 1; linarith
    · intro hOde
      have hEq : ∀ x : Fin 1 → ℝ, PosVec x →
          cleDrift exCancerBDNet ![3 / 2, 1] x = cleDrift exCancerBDNet ![2, 3 / 2] x := by
        intro x _
        ext i; fin_cases i
        simp [cleDrift, exCancerBDNet, reactionVec, monomialVal, Fin.sum_univ_two]
        ring
      have hSame := hOde ![3 / 2, 1] ![2, 3 / 2]
        (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hEq
      have h0 := congrFun hSame 0
      norm_num at h0
  · -- Part 6: Example 1.1 / 5.4 (1D non-identifiable RN)
    refine ⟨?_, ?_⟩
    · intro hId
      have hEq : ∀ x : Fin 1 → ℝ, PosVec x →
          cleDrift ex11Net ![1, 4, 1, 2] x = cleDrift ex11Net ![4, 1, 1, 1] x ∧
          cleDiffusion ex11Net ![1, 4, 1, 2] x = cleDiffusion ex11Net ![4, 1, 1, 1] x := by
        intro x _
        constructor
        · ext i; fin_cases i
          simp [cleDrift, ex11Net, reactionVec, monomialVal, Fin.sum_univ_four]
          ring
        · ext i j; fin_cases i; fin_cases j
          simp [cleDiffusion, ex11Net, reactionVec, monomialVal, Fin.sum_univ_four]
          ring
      have hSame := hId ![1, 4, 1, 2] ![4, 1, 1, 1]
        (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hEq
      have h0 := congrFun hSame 0
      norm_num at h0
    · intro s _
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp [cleDrift, cleDiffusion, ex11Net, reactionVec, monomialVal, Fin.sum_univ_four]
        ring

/-! ### Helper Lemmas for Confoundability (Theorem 5.9, L836-L838) -/

private lemma reactionVec_ne_zero_of_ne {n : ℕ} {r : Reaction n} (h : r.prod ≠ r.src) :
    ∃ i : Fin n, reactionVec r i ≠ 0 := by
  by_contra hall
  push Not at hall
  apply h
  ext i
  have hi := hall i
  simp only [reactionVec, sub_eq_zero, Nat.cast_inj] at hi
  exact hi

private lemma trace_pos_of_mem_genCone {n d : ℕ} (net : ReactionNet n d)
    (hnt : NontrivialNet net) {y : Complex n} (hy : IsSource net y)
    {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ} (hp : p ∈ genCone net y) :
    0 < Matrix.trace p.2 := by
  rcases hp with ⟨α, hα, _, hp2⟩
  rcases hy with ⟨r₀, hr₀⟩
  rcases reactionVec_ne_zero_of_ne (hnt r₀) with ⟨i₀, hi₀⟩
  rw [hp2, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.of_apply]
  have hterm_nn : ∀ i : Fin n,
      0 ≤ ∑ r : Fin d, if (net r).src = y then α r * (reactionVec (net r) i * reactionVec (net r) i) else 0 := by
    intro i
    refine Finset.sum_nonneg fun r _ => ?_
    split_ifs
    · exact mul_nonneg (le_of_lt (hα r)) (mul_self_nonneg _)
    · exact le_rfl
  have hi₀_pos :
      0 < ∑ r : Fin d, if (net r).src = y then α r * (reactionVec (net r) i₀ * reactionVec (net r) i₀) else 0 := by
    refine Finset.sum_pos' (fun r _ => ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
    · split_ifs
      · exact mul_nonneg (le_of_lt (hα r)) (mul_self_nonneg _)
      · exact le_rfl
    · simp only [hr₀, ↓reduceIte]
      exact mul_pos (hα r₀) (mul_self_pos.mpr hi₀)
  exact Finset.sum_pos' (fun i _ => hterm_nn i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩

private lemma genCone_confound_iff {n d₁ d₂ : ℕ} (net₁ : ReactionNet n d₁) (net₂ : ReactionNet n d₂)
    (hnt₁ : NontrivialNet net₁) (hnt₂ : NontrivialNet net₂) :
    GenConfoundable net₁ net₂ ↔
      (∀ y, IsSource net₁ y ↔ IsSource net₂ y) ∧
      (∀ y, IsSource net₁ y → (genCone net₁ y ∩ genCone net₂ y).Nonempty) := by
  set Y : Finset (Complex n) :=
    (Finset.univ.image fun r => (net₁ r).src) ∪ (Finset.univ.image fun r => (net₂ r).src)
  have hY₁ : ∀ r : Fin d₁, (net₁ r).src ∈ Y := fun r =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  have hY₂ : ∀ r : Fin d₂, (net₂ r).src ∈ Y := fun r =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  constructor
  · rintro ⟨κ₁, κ₂, hκ₁, hκ₂, hEq⟩
    have hdrift : ∀ y i,
        (∑ r : Fin d₁, if (net₁ r).src = y then κ₁ r * reactionVec (net₁ r) i else 0) =
        (∑ r : Fin d₂, if (net₂ r).src = y then κ₂ r * reactionVec (net₂ r) i else 0) := by
      intro y i
      by_cases hy : y ∈ Y
      · apply sub_eq_zero.mp
        apply monomial_independence_open Y
          (fun z => (∑ r : Fin d₁, if (net₁ r).src = z then κ₁ r * reactionVec (net₁ r) i else 0) -
                    (∑ r : Fin d₂, if (net₂ r).src = z then κ₂ r * reactionVec (net₂ r) i else 0))
          _ (isOpen_posOrthant n) (posOrthant_nonempty n) ?_ y hy
        intro x hx
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [← sum_by_source net₁ Y hY₁ (fun r => κ₁ r * reactionVec (net₁ r) i) x,
            ← sum_by_source net₂ Y hY₂ (fun r => κ₂ r * reactionVec (net₂ r) i) x]
        have hi := congrFun (hEq x hx).1 i
        simp only [cleDrift] at hi
        have hs1 : ∑ r : Fin d₁, κ₁ r * reactionVec (net₁ r) i * monomialVal (net₁ r).src x =
            ∑ r : Fin d₁, reactionVec (net₁ r) i * κ₁ r * monomialVal (net₁ r).src x :=
          Finset.sum_congr rfl fun r _ => by ring
        have hs2 : ∑ r : Fin d₂, κ₂ r * reactionVec (net₂ r) i * monomialVal (net₂ r).src x =
            ∑ r : Fin d₂, reactionVec (net₂ r) i * κ₂ r * monomialVal (net₂ r).src x :=
          Finset.sum_congr rfl fun r _ => by ring
        rw [hs1, hs2, hi, sub_self]
      · have h1 : ∑ r : Fin d₁, (if (net₁ r).src = y then κ₁ r * reactionVec (net₁ r) i else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have hne : (net₁ r).src ≠ y := fun h => hy (h ▸ hY₁ r)
            simp [hne]
        have h2 : ∑ r : Fin d₂, (if (net₂ r).src = y then κ₂ r * reactionVec (net₂ r) i else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have hne : (net₂ r).src ≠ y := fun h => hy (h ▸ hY₂ r)
            simp [hne]
        rw [h1, h2]
    have hdiff : ∀ y i j,
        (∑ r : Fin d₁, if (net₁ r).src = y then
          κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) =
        (∑ r : Fin d₂, if (net₂ r).src = y then
          κ₂ r * (reactionVec (net₂ r) i * reactionVec (net₂ r) j) else 0) := by
      intro y i j
      by_cases hy : y ∈ Y
      · apply sub_eq_zero.mp
        apply monomial_independence_open Y
          (fun z => (∑ r : Fin d₁, if (net₁ r).src = z then
              κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) -
            (∑ r : Fin d₂, if (net₂ r).src = z then
              κ₂ r * (reactionVec (net₂ r) i * reactionVec (net₂ r) j) else 0))
          _ (isOpen_posOrthant n) (posOrthant_nonempty n) ?_ y hy
        intro x hx
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [← sum_by_source net₁ Y hY₁
              (fun r => κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j)) x,
            ← sum_by_source net₂ Y hY₂
              (fun r => κ₂ r * (reactionVec (net₂ r) i * reactionVec (net₂ r) j)) x]
        have hij : cleDiffusion net₁ κ₁ x i j = cleDiffusion net₂ κ₂ x i j := by rw [(hEq x hx).2]
        simp only [cleDiffusion, Matrix.of_apply] at hij
        have hs1 : ∑ r : Fin d₁, κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) *
              monomialVal (net₁ r).src x =
            ∑ r : Fin d₁, reactionVec (net₁ r) i * reactionVec (net₁ r) j * κ₁ r *
              monomialVal (net₁ r).src x :=
          Finset.sum_congr rfl fun r _ => by ring
        have hs2 : ∑ r : Fin d₂, κ₂ r * (reactionVec (net₂ r) i * reactionVec (net₂ r) j) *
              monomialVal (net₂ r).src x =
            ∑ r : Fin d₂, reactionVec (net₂ r) i * reactionVec (net₂ r) j * κ₂ r *
              monomialVal (net₂ r).src x :=
          Finset.sum_congr rfl fun r _ => by ring
        rw [hs1, hs2, hij, sub_self]
      · have h1 : ∑ r : Fin d₁, (if (net₁ r).src = y then
            κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have hne : (net₁ r).src ≠ y := fun h => hy (h ▸ hY₁ r)
            simp [hne]
        have h2 : ∑ r : Fin d₂, (if (net₂ r).src = y then
            κ₂ r * (reactionVec (net₂ r) i * reactionVec (net₂ r) j) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have hne : (net₂ r).src ≠ y := fun h => hy (h ▸ hY₂ r)
            simp [hne]
        rw [h1, h2]
    have hmem : ∀ y,
        let p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
          (fun i => ∑ r : Fin d₁, if (net₁ r).src = y then κ₁ r * reactionVec (net₁ r) i else 0,
           Matrix.of fun i j => ∑ r : Fin d₁, if (net₁ r).src = y then
             κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0)
        p ∈ genCone net₁ y ∧ p ∈ genCone net₂ y := by
      intro y
      refine ⟨⟨κ₁, hκ₁, rfl, rfl⟩, ⟨κ₂, hκ₂, ?_, ?_⟩⟩
      · ext i; exact hdrift y i
      · ext i j; exact hdiff y i j
    constructor
    · intro y
      constructor
      · intro hy₁
        have hpos : 0 < Matrix.trace (Matrix.of fun i j => ∑ r : Fin d₁, if (net₁ r).src = y then
            κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) :=
          trace_pos_of_mem_genCone net₁ hnt₁ hy₁ (hmem y).1
        by_contra hy₂
        have hzero : Matrix.of (fun i j => ∑ r : Fin d₂, if (net₂ r).src = y then
            κ₂ r * (reactionVec (net₂ r) i * reactionVec (net₂ r) j) else 0) = 0 := by
          ext i j
          simp only [Matrix.of_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          have hne : (net₂ r).src ≠ y := fun h => hy₂ ⟨r, h⟩
          simp [hne]
        have heqM : Matrix.of (fun i j => ∑ r : Fin d₁, if (net₁ r).src = y then
            κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) = 0 := by
          rw [← hzero]; ext i j; exact hdiff y i j
        rw [heqM, Matrix.trace_zero] at hpos
        exact lt_irrefl 0 hpos
      · intro hy₂
        have hpos : 0 < Matrix.trace (Matrix.of fun i j => ∑ r : Fin d₁, if (net₁ r).src = y then
            κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) :=
          trace_pos_of_mem_genCone net₂ hnt₂ hy₂ (hmem y).2
        by_contra hy₁
        have hzero : Matrix.of (fun i j => ∑ r : Fin d₁, if (net₁ r).src = y then
            κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) = 0 := by
          ext i j
          simp only [Matrix.of_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          have hne : (net₁ r).src ≠ y := fun h => hy₁ ⟨r, h⟩
          simp [hne]
        rw [hzero, Matrix.trace_zero] at hpos
        exact lt_irrefl 0 hpos
    · intro y _
      exact ⟨_, hmem y⟩
  · rintro ⟨hSrc, hCone⟩
    have hChoice : ∀ y : Complex n, IsSource net₁ y →
        ∃ α : Fin d₁ → ℝ, ∃ β : Fin d₂ → ℝ, PosVec α ∧ PosVec β ∧
          (∀ i, (∑ r : Fin d₁, if (net₁ r).src = y then α r * reactionVec (net₁ r) i else 0) =
                (∑ r : Fin d₂, if (net₂ r).src = y then β r * reactionVec (net₂ r) i else 0)) ∧
          (∀ i j, (∑ r : Fin d₁, if (net₁ r).src = y then
              α r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) =
            (∑ r : Fin d₂, if (net₂ r).src = y then
              β r * (reactionVec (net₂ r) i * reactionVec (net₂ r) j) else 0)) := by
      intro y hy
      rcases hCone y hy with ⟨p, ⟨α, hα, hp1, hp2⟩, ⟨β, hβ, hq1, hq2⟩⟩
      refine ⟨α, β, hα, hβ, fun i => by rw [← congrFun hp1 i, hq1], fun i j => ?_⟩
      have hM : Matrix.of (fun i j => ∑ r : Fin d₁, if (net₁ r).src = y then
          α r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) =
        Matrix.of (fun i j => ∑ r : Fin d₂, if (net₂ r).src = y then
          β r * (reactionVec (net₂ r) i * reactionVec (net₂ r) j) else 0) := hp2.symm.trans hq2
      simpa using congrArg (fun M => M i j) hM
    classical
    let αLoc : Complex n → Fin d₁ → ℝ := fun y =>
      if hy : IsSource net₁ y then Classical.choose (hChoice y hy) else fun _ => 1
    let βLoc : Complex n → Fin d₂ → ℝ := fun y =>
      if hy : IsSource net₁ y then Classical.choose (Classical.choose_spec (hChoice y hy)) else fun _ => 1
    let κ₁ : Fin d₁ → ℝ := fun r => αLoc (net₁ r).src r
    let κ₂ : Fin d₂ → ℝ := fun r => βLoc (net₂ r).src r
    have hκ₁ : PosVec κ₁ := fun r => by
      have hy : IsSource net₁ (net₁ r).src := ⟨r, rfl⟩
      dsimp only [κ₁, αLoc]
      rw [dif_pos hy]
      exact (Classical.choose_spec (Classical.choose_spec (hChoice _ hy))).1 r
    have hκ₂ : PosVec κ₂ := fun r => by
      have hy : IsSource net₁ (net₂ r).src := (hSrc _).mpr ⟨r, rfl⟩
      dsimp only [κ₂, βLoc]
      rw [dif_pos hy]
      exact (Classical.choose_spec (Classical.choose_spec (hChoice _ hy))).2.1 r
    refine ⟨κ₁, κ₂, hκ₁, hκ₂, fun x _ => ⟨?_, ?_⟩⟩
    · ext i
      simp only [cleDrift]
      have hrew₁ : ∑ r : Fin d₁, reactionVec (net₁ r) i * κ₁ r * monomialVal (net₁ r).src x =
          ∑ r : Fin d₁, (κ₁ r * reactionVec (net₁ r) i) * monomialVal (net₁ r).src x :=
        Finset.sum_congr rfl fun r _ => by ring
      have hrew₂ : ∑ r : Fin d₂, reactionVec (net₂ r) i * κ₂ r * monomialVal (net₂ r).src x =
          ∑ r : Fin d₂, (κ₂ r * reactionVec (net₂ r) i) * monomialVal (net₂ r).src x :=
        Finset.sum_congr rfl fun r _ => by ring
      rw [hrew₁, hrew₂, sum_by_source net₁ Y hY₁ _ x, sum_by_source net₂ Y hY₂ _ x]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      by_cases hy : IsSource net₁ y
      · have hspec := (Classical.choose_spec (Classical.choose_spec (hChoice y hy))).2.2.1 i
        have hL : (∑ r : Fin d₁, if (net₁ r).src = y then κ₁ r * reactionVec (net₁ r) i else 0) =
            ∑ r : Fin d₁, if (net₁ r).src = y then αLoc y r * reactionVec (net₁ r) i else 0 :=
          Finset.sum_congr rfl fun r _ => by split_ifs with h <;> simp [κ₁, h]
        have hR : (∑ r : Fin d₂, if (net₂ r).src = y then κ₂ r * reactionVec (net₂ r) i else 0) =
            ∑ r : Fin d₂, if (net₂ r).src = y then βLoc y r * reactionVec (net₂ r) i else 0 :=
          Finset.sum_congr rfl fun r _ => by split_ifs with h <;> simp [κ₂, h]
        rw [hL, hR]
        simpa only [αLoc, βLoc, dif_pos hy] using hspec
      · have hy₂ : ¬ IsSource net₂ y := fun h => hy ((hSrc y).mpr h)
        have hL : (∑ r : Fin d₁, if (net₁ r).src = y then κ₁ r * reactionVec (net₁ r) i else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have hne : (net₁ r).src ≠ y := fun h => hy ⟨r, h⟩
            simp [hne]
        have hR : (∑ r : Fin d₂, if (net₂ r).src = y then κ₂ r * reactionVec (net₂ r) i else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have hne : (net₂ r).src ≠ y := fun h => hy₂ ⟨r, h⟩
            simp [hne]
        rw [hL, hR]
    · ext i j
      simp only [cleDiffusion, Matrix.of_apply]
      have hrew₁ : ∑ r : Fin d₁, reactionVec (net₁ r) i * reactionVec (net₁ r) j * κ₁ r *
            monomialVal (net₁ r).src x =
          ∑ r : Fin d₁, (κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j)) *
            monomialVal (net₁ r).src x :=
        Finset.sum_congr rfl fun r _ => by ring
      have hrew₂ : ∑ r : Fin d₂, reactionVec (net₂ r) i * reactionVec (net₂ r) j * κ₂ r *
            monomialVal (net₂ r).src x =
          ∑ r : Fin d₂, (κ₂ r * (reactionVec (net₂ r) i * reactionVec (net₂ r) j)) *
            monomialVal (net₂ r).src x :=
        Finset.sum_congr rfl fun r _ => by ring
      rw [hrew₁, hrew₂, sum_by_source net₁ Y hY₁ _ x, sum_by_source net₂ Y hY₂ _ x]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      by_cases hy : IsSource net₁ y
      · have hspec := (Classical.choose_spec (Classical.choose_spec (hChoice y hy))).2.2.2 i j
        have hL : (∑ r : Fin d₁, if (net₁ r).src = y then
              κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) =
            ∑ r : Fin d₁, if (net₁ r).src = y then
              αLoc y r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0 :=
          Finset.sum_congr rfl fun r _ => by split_ifs with h <;> simp [κ₁, h]
        have hR : (∑ r : Fin d₂, if (net₂ r).src = y then
              κ₂ r * (reactionVec (net₂ r) i * reactionVec (net₂ r) j) else 0) =
            ∑ r : Fin d₂, if (net₂ r).src = y then
              βLoc y r * (reactionVec (net₂ r) i * reactionVec (net₂ r) j) else 0 :=
          Finset.sum_congr rfl fun r _ => by split_ifs with h <;> simp [κ₂, h]
        rw [hL, hR]
        simpa only [αLoc, βLoc, dif_pos hy] using hspec
      · have hy₂ : ¬ IsSource net₂ y := fun h => hy ((hSrc y).mpr h)
        have hL : (∑ r : Fin d₁, if (net₁ r).src = y then
              κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have hne : (net₁ r).src ≠ y := fun h => hy ⟨r, h⟩
            simp [hne]
        have hR : (∑ r : Fin d₂, if (net₂ r).src = y then
              κ₂ r * (reactionVec (net₂ r) i * reactionVec (net₂ r) j) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have hne : (net₂ r).src ≠ y := fun h => hy₂ ⟨r, h⟩
            simp [hne]
        rw [hL, hR]

/-! ### Solution 2: Confoundability & Published Erratum #1 (Theorem 3.3(2), L404) -/

theorem solution_confoundability_and_thm33_erratum :
    StatementConfoundabilityAndThm33Erratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Strict trace positivity of diffusion cones (Remark 5.11, L975)
    intro n d net hnt y hy p hp
    exact trace_pos_of_mem_genCone net hnt hy hp
  · -- Part 2: Theorem 5.9 (generator confoundability iff same sources + intersecting cones)
    intro n d₁ d₂ net₁ net₂ hnt₁ hnt₂
    exact genCone_confound_iff net₁ net₂ hnt₁ hnt₂
  · -- Part 3: Lemma 5.12 (ODE unconfoundable -> generator unconfoundable)
    intro n d₁ d₂ net₁ net₂ hNotOde ⟨κ₁, κ₂, hκ₁, hκ₂, hEq⟩
    exact hNotOde ⟨κ₁, κ₂, hκ₁, hκ₂, fun x hx => (hEq x hx).1⟩
  · -- Part 4: Lemma 5.13 (adding a common reaction preserves confoundability)
    intro n d₁ d₂ net₁ net₂ r₀ ⟨κ₁, κ₂, hκ₁, hκ₂, hEq⟩
    refine ⟨Fin.cons 1 κ₁, Fin.cons 1 κ₂, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases (by norm_num) (fun j => hκ₁ j) i
    · intro i; refine Fin.cases (by norm_num) (fun j => hκ₂ j) i
    · intro x hx
      constructor
      · ext i
        simp only [cleDrift, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        have hi := congrFun (hEq x hx).1 i
        simp only [cleDrift] at hi
        rw [hi]
      · ext i j
        simp only [cleDiffusion, Matrix.of_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        have hij : cleDiffusion net₁ κ₁ x i j = cleDiffusion net₂ κ₂ x i j := by rw [(hEq x hx).2]
        simp only [cleDiffusion, Matrix.of_apply] at hij
        rw [hij]
  · -- Part 5: Example 5.10 (`example_cofoundability`, L842-L853)
    refine ⟨?_, ?_⟩
    · refine ⟨![5, 1, 1], ![3, 1, 1],
        fun i => by fin_cases i <;> norm_num,
        fun i => by fin_cases i <;> norm_num, ?_⟩
      intro x _
      constructor
      · ext i; fin_cases i
        simp [cleDrift, ex510Net1, ex510Net2, reactionVec, monomialVal, Fin.sum_univ_three]
        ring
      · ext i j; fin_cases i; fin_cases j
        simp [cleDiffusion, ex510Net1, ex510Net2, reactionVec, monomialVal, Fin.sum_univ_three]
        ring
    · intro s _
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp [cleDrift, cleDiffusion, ex510Net1, ex510Net2, reactionVec, monomialVal, Fin.sum_univ_three]
        ring
  · -- Part 6: Corrected Theorem 3.3(2) (De Morgan negation of Theorem 5.9: `∃ y`, NOT `∀ y`)
    intro n d₁ d₂ net₁ net₂ hnt₁ hnt₂
    rw [genCone_confound_iff net₁ net₂ hnt₁ hnt₂]
    rw [not_and_or]
    constructor
    · intro h
      rcases h with h1 | h2
      · exact Or.inl h1
      · push Not at h2
        rcases h2 with ⟨y, hy, hempty⟩
        exact Or.inr ⟨y, hy, hempty⟩
    · intro h
      rcases h with h1 | ⟨y, hy, hempty⟩
      · exact Or.inl h1
      · right
        intro hall
        have hne := hall y hy
        rw [hempty] at hne
        exact Set.not_nonempty_empty hne
  · -- Part 7: Published Erratum #1 refutation (`N₁ = {∅ → S, S → 2S}` vs `N₂ = {∅ → S, S → 3S}`)
    refine ⟨?_, ?_, ⟨0, rfl⟩, ?_⟩
    · rintro ⟨κ₁, κ₂, _, hκ₂, hEq⟩
      have ha1 := congrFun (hEq ![1] (fun i => by fin_cases i; norm_num)).1 0
      have ha2 := congrFun (hEq ![2] (fun i => by fin_cases i; norm_num)).1 0
      have hb1 : cleDiffusion erratumThm33Net1 κ₁ ![1] 0 0 =
          cleDiffusion erratumThm33Net2 κ₂ ![1] 0 0 := by
        rw [(hEq ![1] (fun i => by fin_cases i; norm_num)).2]
      have hb2 : cleDiffusion erratumThm33Net1 κ₁ ![2] 0 0 =
          cleDiffusion erratumThm33Net2 κ₂ ![2] 0 0 := by
        rw [(hEq ![2] (fun i => by fin_cases i; norm_num)).2]
      simp [cleDrift, cleDiffusion, erratumThm33Net1, erratumThm33Net2, reactionVec, monomialVal,
        Fin.sum_univ_two] at ha1 ha2 hb1 hb2
      have hpos : 0 < κ₂ 1 := hκ₂ 1
      linarith
    · intro y
      constructor
      · rintro ⟨r, hr⟩
        fin_cases r
        · exact ⟨0, hr⟩
        · exact ⟨1, hr⟩
      · rintro ⟨r, hr⟩
        fin_cases r
        · exact ⟨0, hr⟩
        · exact ⟨1, hr⟩
    · refine ⟨(![1], !![1]), ⟨![1, 1], fun i => by fin_cases i <;> norm_num, ?_, ?_⟩,
        ⟨![1, 1], fun i => by fin_cases i <;> norm_num, ?_, ?_⟩⟩
      · ext i; fin_cases i
        simp [erratumThm33Net1, reactionVec, Fin.sum_univ_two]
      · ext i j; fin_cases i; fin_cases j
        simp [erratumThm33Net1, reactionVec, Fin.sum_univ_two]
      · ext i; fin_cases i
        simp [erratumThm33Net2, reactionVec, Fin.sum_univ_two]
      · ext i j; fin_cases i; fin_cases j
        simp [erratumThm33Net2, reactionVec, Fin.sum_univ_two]

/-! ### Helper Lemmas for General Linear Conjugacy `G = D P` (Section 3.1) -/

private lemma linConjMatrix_mulVec {n : ℕ} (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (z : Fin n → ℝ) (i : Fin n) :
    (linConjMatrix c σ).mulVec z i = c i * z (σ i) := by
  simp [linConjMatrix, Matrix.mulVec, dotProduct]

private lemma linConjMatrix_mul_inv {n : ℕ} {c : Fin n → ℝ} (hc : PosVec c)
    (σ : Equiv.Perm (Fin n)) :
    linConjMatrix c σ * linConjInv c σ = 1 := by
  ext i k
  simp only [Matrix.mul_apply, linConjMatrix, linConjInv, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp only [↓reduceIte, Equiv.apply_eq_iff_eq]
    by_cases hik : i = k
    · subst hik; simp [mul_inv_cancel₀ (ne_of_gt (hc i))]
    · simp [hik, Ne.symm hik]
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma linConjInv_mul_matrix {n : ℕ} {c : Fin n → ℝ} (hc : PosVec c)
    (σ : Equiv.Perm (Fin n)) :
    linConjInv c σ * linConjMatrix c σ = 1 := by
  ext i k
  simp only [Matrix.mul_apply, linConjMatrix, linConjInv, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    by_cases hik : i = k
    · subst hik; simp [inv_mul_cancel₀ (ne_of_gt (hc (σ.symm i)))]
    · simp [hik, Ne.symm hik]
  · intro j _ hne
    have hneq : σ j ≠ i := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma monomialVal_linConj {n : ℕ} (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (y : Complex n) (z : Fin n → ℝ) :
    monomialVal y ((linConjMatrix c σ).mulVec z) =
      monomialVal y c * monomialVal (permComplex σ y) z := by
  unfold monomialVal permComplex
  simp_rw [linConjMatrix_mulVec, mul_pow, Finset.prod_mul_distrib]
  congr 1
  exact Fintype.prod_equiv σ (fun i => z (σ i) ^ y i) (fun j => z j ^ y (σ.symm j))
    (fun i => by simp)

private lemma permComplex_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Complex n) :
    permComplex σ.symm (permComplex σ y) = y := by
  ext i; simp [permComplex]

private lemma permComplex_apply_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Complex n) :
    permComplex σ (permComplex σ.symm y) = y := by
  ext i; simp [permComplex]

private lemma permComplex_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permComplex σ) := by
  intro y₁ y₂ h
  simpa [permComplex_symm_apply] using congrArg (permComplex σ.symm) h

private lemma linConj_mul_mat_mul_transpose_entry {n : ℕ} (c : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (linConjMatrix c σ * M * (linConjMatrix c σ).transpose) i j =
      c i * c j * M (σ i) (σ j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, linConjMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single (σ i)]
    · simp only [↓reduceIte]; ring
    · intro k _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma trace_pos_of_mem_genConeTransformed {n d : ℕ} {c : Fin n → ℝ} (hc : PosVec c)
    (σ : Equiv.Perm (Fin n)) (net : ReactionNet n d) (hnt : NontrivialNet net)
    {yTilde : Complex n} (hy : IsSource net yTilde)
    {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hp : p ∈ genConeTransformed c σ net yTilde) :
    0 < Matrix.trace p.2 := by
  rcases hp with ⟨β, hβ, _, hp2⟩
  rcases hy with ⟨r₀, hr₀⟩
  rcases reactionVec_ne_zero_of_ne (hnt r₀) with ⟨j₀, hj₀⟩
  rw [hp2, Matrix.trace]
  simp only [Matrix.diag_apply, linConj_mul_mat_mul_transpose_entry, Matrix.of_apply]
  have hnn : ∀ i : Fin n,
      0 ≤ c i * c i * (∑ r : Fin d, if (net r).src = yTilde then
        β r * (reactionVec (net r) (σ i) * reactionVec (net r) (σ i)) else 0) := by
    intro i
    refine mul_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun r _ => ?_)
    split_ifs
    · exact mul_nonneg (le_of_lt (hβ r)) (mul_self_nonneg _)
    · exact le_rfl
  refine Finset.sum_pos' (fun i _ => hnn i) ⟨σ.symm j₀, Finset.mem_univ _, ?_⟩
  rw [Equiv.apply_symm_apply]
  refine mul_pos (mul_pos (hc _) (hc _)) ?_
  refine Finset.sum_pos' (fun r _ => ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
  · split_ifs
    · exact mul_nonneg (le_of_lt (hβ r)) (mul_self_nonneg _)
    · exact le_rfl
  · simp only [hr₀, ↓reduceIte]
    exact mul_pos (hβ r₀) (mul_self_pos.mpr hj₀)

private lemma linConjRates_iff_G_form {n d₁ d₂ : ℕ} {c : Fin n → ℝ} (hc : PosVec c)
    (σ : Equiv.Perm (Fin n)) (net₁ : ReactionNet n d₁) (κ₁ : Fin d₁ → ℝ)
    (net₂ : ReactionNet n d₂) (κ₂ : Fin d₂ → ℝ) :
    LinearlyConjugatedRates c σ net₁ κ₁ net₂ κ₂ ↔
      ∀ z : Fin n → ℝ, PosVec z →
        cleDrift net₁ κ₁ ((linConjMatrix c σ).mulVec z) =
          (linConjMatrix c σ).mulVec (cleDrift net₂ κ₂ z) ∧
        cleDiffusion net₁ κ₁ ((linConjMatrix c σ).mulVec z) =
          linConjMatrix c σ * cleDiffusion net₂ κ₂ z * (linConjMatrix c σ).transpose := by
  set G := linConjMatrix c σ
  set Ginv := linConjInv c σ
  have hGGi : G * Ginv = 1 := linConjMatrix_mul_inv hc σ
  have hGiG : Ginv * G = 1 := linConjInv_mul_matrix hc σ
  have hGGiT : Ginv.transpose * G.transpose = 1 := by
    rw [← Matrix.transpose_mul, hGGi, Matrix.transpose_one]
  have hGiGT : G.transpose * Ginv.transpose = 1 := by
    rw [← Matrix.transpose_mul, hGiG, Matrix.transpose_one]
  constructor
  · intro h z hz
    rcases h z hz with ⟨hd, hb⟩
    constructor
    · calc cleDrift net₁ κ₁ (G.mulVec z)
          = (G * Ginv).mulVec (cleDrift net₁ κ₁ (G.mulVec z)) := by rw [hGGi, Matrix.one_mulVec]
        _ = G.mulVec (Ginv.mulVec (cleDrift net₁ κ₁ (G.mulVec z))) := by rw [← Matrix.mulVec_mulVec]
        _ = G.mulVec (cleDrift net₂ κ₂ z) := by rw [hd]
    · calc cleDiffusion net₁ κ₁ (G.mulVec z)
          = (G * Ginv) * cleDiffusion net₁ κ₁ (G.mulVec z) * (Ginv.transpose * G.transpose) := by
              rw [hGGi, hGGiT, Matrix.one_mul, Matrix.mul_one]
        _ = G * (Ginv * cleDiffusion net₁ κ₁ (G.mulVec z) * Ginv.transpose) * G.transpose := by
              simp only [Matrix.mul_assoc]
        _ = G * cleDiffusion net₂ κ₂ z * G.transpose := by rw [hb]
  · intro h z hz
    rcases h z hz with ⟨hd, hb⟩
    constructor
    · rw [hd, Matrix.mulVec_mulVec, hGiG, Matrix.one_mulVec]
    · rw [hb]
      calc Ginv * (G * cleDiffusion net₂ κ₂ z * G.transpose) * Ginv.transpose
          = (Ginv * G) * cleDiffusion net₂ κ₂ z * (G.transpose * Ginv.transpose) := by
              simp only [Matrix.mul_assoc]
        _ = cleDiffusion net₂ κ₂ z := by rw [hGiG, hGiGT, Matrix.one_mul, Matrix.mul_one]

/-! ### Solution 3: Linear Conjugacy under `G = D P` & Published Errata #2 and #3 -/

theorem solution_linear_conjugacy_and_rate_errata :
    StatementLinearConjugacyAndErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Corrected Theorem 3.6 (`G = D P` equivalence)
    intro n d₁ d₂ net₁ net₂ c σ hnt₁ hnt₂ hc
    set Y : Finset (Complex n) :=
      (Finset.univ.image fun r => permComplex σ (net₁ r).src) ∪
      (Finset.univ.image fun r => (net₂ r).src)
    have hY₁ : ∀ r : Fin d₁, permComplex σ (net₁ r).src ∈ Y := fun r =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    have hY₂ : ∀ r : Fin d₂, (net₂ r).src ∈ Y := fun r =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    constructor
    · rintro ⟨κ₁, κ₂, hκ₁, hκ₂, hConj⟩
      rw [linConjRates_iff_G_form hc σ] at hConj
      let β : Fin d₂ → ℝ := fun r => κ₂ r / monomialVal (permComplex σ.symm (net₂ r).src) c
      have hβ : PosVec β := fun r => div_pos (hκ₂ r) (monomialVal_pos _ hc)
      -- Monomial matching at every complex ỹ = permComplex σ y
      have hdrift : ∀ y : Complex n, ∀ i : Fin n,
          (∑ r : Fin d₁, if (net₁ r).src = y then κ₁ r * reactionVec (net₁ r) i else 0) =
          (linConjMatrix c σ).mulVec
            (fun k => ∑ r : Fin d₂, if (net₂ r).src = permComplex σ y then
              β r * reactionVec (net₂ r) k else 0) i := by
        intro y i
        set yTilde := permComplex σ y
        have hmc : 0 < monomialVal y c := monomialVal_pos y hc
        have hscaled :
            monomialVal y c *
              (∑ r : Fin d₁, if (net₁ r).src = y then κ₁ r * reactionVec (net₁ r) i else 0) =
            c i * (∑ r : Fin d₂, if (net₂ r).src = yTilde then
              κ₂ r * reactionVec (net₂ r) (σ i) else 0) := by
          by_cases hyT : yTilde ∈ Y
          · apply sub_eq_zero.mp
            have hcoeff0 :
                (∑ r : Fin d₁, if permComplex σ (net₁ r).src = yTilde then
                  κ₁ r * monomialVal (net₁ r).src c * reactionVec (net₁ r) i else 0) -
                (∑ r : Fin d₂, if (net₂ r).src = yTilde then
                  c i * (κ₂ r * reactionVec (net₂ r) (σ i)) else 0) = 0 := by
              apply monomial_independence_open Y
                (fun z => (∑ r : Fin d₁, if permComplex σ (net₁ r).src = z then
                    κ₁ r * monomialVal (net₁ r).src c * reactionVec (net₁ r) i else 0) -
                  (∑ r : Fin d₂, if (net₂ r).src = z then
                    c i * (κ₂ r * reactionVec (net₂ r) (σ i)) else 0))
                _ (isOpen_posOrthant n) (posOrthant_nonempty n) ?_ yTilde hyT
              intro z hz
              simp_rw [sub_mul, Finset.sum_sub_distrib]
              have hL : ∑ y' ∈ Y, (∑ r : Fin d₁, if permComplex σ (net₁ r).src = y' then
                  κ₁ r * monomialVal (net₁ r).src c * reactionVec (net₁ r) i else 0) *
                  monomialVal y' z =
                cleDrift net₁ κ₁ ((linConjMatrix c σ).mulVec z) i := by
                simp_rw [Finset.sum_mul, ite_mul, zero_mul]
                rw [Finset.sum_comm]
                simp only [cleDrift]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.sum_ite_eq Y (permComplex σ (net₁ r).src)]
                simp only [hY₁ r, ↓reduceIte, monomialVal_linConj]
                ring
              have hR : ∑ y' ∈ Y, (∑ r : Fin d₂, if (net₂ r).src = y' then
                  c i * (κ₂ r * reactionVec (net₂ r) (σ i)) else 0) * monomialVal y' z =
                (linConjMatrix c σ).mulVec (cleDrift net₂ κ₂ z) i := by
                rw [← sum_by_source net₂ Y hY₂ _ z, linConjMatrix_mulVec]
                simp only [cleDrift, Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                ring
              rw [hL, hR, congrFun (hConj z hz).1 i, sub_self]
            have hL_eq :
                (∑ r : Fin d₁, if permComplex σ (net₁ r).src = yTilde then
                  κ₁ r * monomialVal (net₁ r).src c * reactionVec (net₁ r) i else 0) =
                monomialVal y c *
                  (∑ r : Fin d₁, if (net₁ r).src = y then κ₁ r * reactionVec (net₁ r) i else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hiff : permComplex σ (net₁ r).src = yTilde ↔ (net₁ r).src = y :=
                ⟨fun h => permComplex_inj σ h, fun h => congrArg (permComplex σ) h⟩
              by_cases h : (net₁ r).src = y
              · simp [h, yTilde]; ring
              · simp [mt hiff.mp h, h]
            have hR_eq :
                (∑ r : Fin d₂, if (net₂ r).src = yTilde then
                  c i * (κ₂ r * reactionVec (net₂ r) (σ i)) else 0) =
                c i * (∑ r : Fin d₂, if (net₂ r).src = yTilde then
                  κ₂ r * reactionVec (net₂ r) (σ i) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              split_ifs <;> ring
            linarith
          · have h1 : (∑ r : Fin d₁, if (net₁ r).src = y then κ₁ r * reactionVec (net₁ r) i else 0) = 0 :=
              Finset.sum_eq_zero fun r _ => by
                have hne : (net₁ r).src ≠ y := fun h => hyT (by simpa [yTilde, h] using hY₁ r)
                simp [hne]
            have h2 : (∑ r : Fin d₂, if (net₂ r).src = yTilde then
                κ₂ r * reactionVec (net₂ r) (σ i) else 0) = 0 :=
              Finset.sum_eq_zero fun r _ => by
                have hne : (net₂ r).src ≠ yTilde := fun h => hyT (h ▸ hY₂ r)
                simp [hne]
            rw [h1, h2, mul_zero, mul_zero]
        rw [linConjMatrix_mulVec]
        apply mul_left_cancel₀ (ne_of_gt hmc)
        calc monomialVal y c *
              (∑ r : Fin d₁, if (net₁ r).src = y then κ₁ r * reactionVec (net₁ r) i else 0)
            = c i * (∑ r : Fin d₂, if (net₂ r).src = yTilde then
                κ₂ r * reactionVec (net₂ r) (σ i) else 0) := hscaled
          _ = monomialVal y c * (c i * (∑ r : Fin d₂, if (net₂ r).src = yTilde then
                β r * reactionVec (net₂ r) (σ i) else 0)) := by
              rw [← mul_assoc, mul_comm (monomialVal y c) (c i), mul_assoc]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              split_ifs with h
              · dsimp only [β]
                rw [h, permComplex_symm_apply]
                field_simp [ne_of_gt hmc]
              · simp
      have hdiff : ∀ y : Complex n, ∀ i j : Fin n,
          (∑ r : Fin d₁, if (net₁ r).src = y then
            κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) =
          (linConjMatrix c σ *
            Matrix.of (fun a b => ∑ r : Fin d₂, if (net₂ r).src = permComplex σ y then
              β r * (reactionVec (net₂ r) a * reactionVec (net₂ r) b) else 0) *
            (linConjMatrix c σ).transpose) i j := by
        intro y i j
        set yTilde := permComplex σ y
        have hmc : 0 < monomialVal y c := monomialVal_pos y hc
        have hscaled :
            monomialVal y c *
              (∑ r : Fin d₁, if (net₁ r).src = y then
                κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) =
            c i * c j * (∑ r : Fin d₂, if (net₂ r).src = yTilde then
              κ₂ r * (reactionVec (net₂ r) (σ i) * reactionVec (net₂ r) (σ j)) else 0) := by
          by_cases hyT : yTilde ∈ Y
          · apply sub_eq_zero.mp
            have hcoeff0 :
                (∑ r : Fin d₁, if permComplex σ (net₁ r).src = yTilde then
                  κ₁ r * monomialVal (net₁ r).src c *
                    (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) -
                (∑ r : Fin d₂, if (net₂ r).src = yTilde then
                  c i * c j * (κ₂ r * (reactionVec (net₂ r) (σ i) * reactionVec (net₂ r) (σ j))) else 0) = 0 := by
              apply monomial_independence_open Y
                (fun z => (∑ r : Fin d₁, if permComplex σ (net₁ r).src = z then
                    κ₁ r * monomialVal (net₁ r).src c *
                      (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) -
                  (∑ r : Fin d₂, if (net₂ r).src = z then
                    c i * c j * (κ₂ r * (reactionVec (net₂ r) (σ i) * reactionVec (net₂ r) (σ j))) else 0))
                _ (isOpen_posOrthant n) (posOrthant_nonempty n) ?_ yTilde hyT
              intro z hz
              simp_rw [sub_mul, Finset.sum_sub_distrib]
              have hL : ∑ y' ∈ Y, (∑ r : Fin d₁, if permComplex σ (net₁ r).src = y' then
                  κ₁ r * monomialVal (net₁ r).src c *
                    (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) *
                  monomialVal y' z =
                cleDiffusion net₁ κ₁ ((linConjMatrix c σ).mulVec z) i j := by
                simp_rw [Finset.sum_mul, ite_mul, zero_mul]
                rw [Finset.sum_comm]
                simp only [cleDiffusion, Matrix.of_apply]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.sum_ite_eq Y (permComplex σ (net₁ r).src)]
                simp only [hY₁ r, ↓reduceIte, monomialVal_linConj]
                ring
              have hR : ∑ y' ∈ Y, (∑ r : Fin d₂, if (net₂ r).src = y' then
                  c i * c j * (κ₂ r * (reactionVec (net₂ r) (σ i) * reactionVec (net₂ r) (σ j))) else 0) *
                  monomialVal y' z =
                (linConjMatrix c σ * cleDiffusion net₂ κ₂ z * (linConjMatrix c σ).transpose) i j := by
                rw [← sum_by_source net₂ Y hY₂ _ z, linConj_mul_mat_mul_transpose_entry]
                simp only [cleDiffusion, Matrix.of_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                ring
              have hij : cleDiffusion net₁ κ₁ ((linConjMatrix c σ).mulVec z) i j =
                  (linConjMatrix c σ * cleDiffusion net₂ κ₂ z * (linConjMatrix c σ).transpose) i j := by
                rw [(hConj z hz).2]
              rw [hL, hR, hij, sub_self]
            have hL_eq :
                (∑ r : Fin d₁, if permComplex σ (net₁ r).src = yTilde then
                  κ₁ r * monomialVal (net₁ r).src c *
                    (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) =
                monomialVal y c *
                  (∑ r : Fin d₁, if (net₁ r).src = y then
                    κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hiff : permComplex σ (net₁ r).src = yTilde ↔ (net₁ r).src = y :=
                ⟨fun h => permComplex_inj σ h, fun h => congrArg (permComplex σ) h⟩
              by_cases h : (net₁ r).src = y
              · simp [h, yTilde]; ring
              · simp [mt hiff.mp h, h]
            have hR_eq :
                (∑ r : Fin d₂, if (net₂ r).src = yTilde then
                  c i * c j * (κ₂ r * (reactionVec (net₂ r) (σ i) * reactionVec (net₂ r) (σ j))) else 0) =
                c i * c j * (∑ r : Fin d₂, if (net₂ r).src = yTilde then
                  κ₂ r * (reactionVec (net₂ r) (σ i) * reactionVec (net₂ r) (σ j)) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              split_ifs <;> ring
            linarith
          · have h1 : (∑ r : Fin d₁, if (net₁ r).src = y then
                κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) = 0 :=
              Finset.sum_eq_zero fun r _ => by
                have hne : (net₁ r).src ≠ y := fun h => hyT (by simpa [yTilde, h] using hY₁ r)
                simp [hne]
            have h2 : (∑ r : Fin d₂, if (net₂ r).src = yTilde then
                κ₂ r * (reactionVec (net₂ r) (σ i) * reactionVec (net₂ r) (σ j)) else 0) = 0 :=
              Finset.sum_eq_zero fun r _ => by
                have hne : (net₂ r).src ≠ yTilde := fun h => hyT (h ▸ hY₂ r)
                simp [hne]
            rw [h1, h2, mul_zero, mul_zero]
        rw [linConj_mul_mat_mul_transpose_entry, Matrix.of_apply]
        apply mul_left_cancel₀ (ne_of_gt hmc)
        have hsum :
            (∑ r : Fin d₂, if (net₂ r).src = yTilde then
              κ₂ r * (reactionVec (net₂ r) (σ i) * reactionVec (net₂ r) (σ j)) else 0) =
            monomialVal y c * (∑ r : Fin d₂, if (net₂ r).src = yTilde then
              β r * (reactionVec (net₂ r) (σ i) * reactionVec (net₂ r) (σ j)) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs with h
          · dsimp only [β]
            rw [h, permComplex_symm_apply]
            field_simp [ne_of_gt hmc]
          · simp
        rw [hscaled, hsum]
        ring
      have hmem : ∀ y,
          let p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
            (fun i => ∑ r : Fin d₁, if (net₁ r).src = y then κ₁ r * reactionVec (net₁ r) i else 0,
             Matrix.of fun i j => ∑ r : Fin d₁, if (net₁ r).src = y then
               κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0)
          p ∈ genCone net₁ y ∧ p ∈ genConeTransformed c σ net₂ (permComplex σ y) := by
        intro y
        refine ⟨⟨κ₁, hκ₁, rfl, rfl⟩, ⟨β, hβ, ?_, ?_⟩⟩
        · ext i; exact hdrift y i
        · ext i j; exact hdiff y i j
      constructor
      · intro y
        constructor
        · intro hy₁
          have hpos := trace_pos_of_mem_genCone net₁ hnt₁ hy₁ (hmem y).1
          by_contra hy₂
          have hM0 : Matrix.of (fun a b => ∑ r : Fin d₂, if (net₂ r).src = permComplex σ y then
              β r * (reactionVec (net₂ r) a * reactionVec (net₂ r) b) else 0) = 0 := by
            ext a b; simp only [Matrix.of_apply, Matrix.zero_apply]
            refine Finset.sum_eq_zero fun r _ => ?_
            have hne : (net₂ r).src ≠ permComplex σ y := fun h => hy₂ ⟨r, h⟩
            simp [hne]
          have hM10 : Matrix.of (fun i j => ∑ r : Fin d₁, if (net₁ r).src = y then
              κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) = 0 := by
            ext i j
            simp only [Matrix.of_apply, Matrix.zero_apply]
            rw [hdiff y i j, hM0, Matrix.mul_zero, Matrix.zero_mul]; rfl
          rw [hM10, Matrix.trace_zero] at hpos
          exact lt_irrefl 0 hpos
        · intro hy₂
          have hpos := trace_pos_of_mem_genConeTransformed hc σ net₂ hnt₂ hy₂ (hmem y).2
          by_contra hy₁
          have hM10 : Matrix.of (fun i j => ∑ r : Fin d₁, if (net₁ r).src = y then
              κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) = 0 := by
            ext i j; simp only [Matrix.of_apply, Matrix.zero_apply]
            refine Finset.sum_eq_zero fun r _ => ?_
            have hne : (net₁ r).src ≠ y := fun h => hy₁ ⟨r, h⟩
            simp [hne]
          rw [hM10, Matrix.trace_zero] at hpos
          exact lt_irrefl 0 hpos
      · intro y _
        exact ⟨_, hmem y⟩
    · rintro ⟨hSrc, hCone⟩
      have hChoice : ∀ y : Complex n, IsSource net₁ y →
          ∃ α : Fin d₁ → ℝ, ∃ β : Fin d₂ → ℝ, PosVec α ∧ PosVec β ∧
            (∀ i, (∑ r : Fin d₁, if (net₁ r).src = y then α r * reactionVec (net₁ r) i else 0) =
              (linConjMatrix c σ).mulVec
                (fun k => ∑ r : Fin d₂, if (net₂ r).src = permComplex σ y then
                  β r * reactionVec (net₂ r) k else 0) i) ∧
            (∀ i j, (∑ r : Fin d₁, if (net₁ r).src = y then
                α r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) =
              (linConjMatrix c σ *
                Matrix.of (fun a b => ∑ r : Fin d₂, if (net₂ r).src = permComplex σ y then
                  β r * (reactionVec (net₂ r) a * reactionVec (net₂ r) b) else 0) *
                (linConjMatrix c σ).transpose) i j) := by
        intro y hy
        rcases hCone y hy with ⟨p, ⟨α, hα, hp1, hp2⟩, ⟨β, hβ, hq1, hq2⟩⟩
        refine ⟨α, β, hα, hβ, fun i => by rw [← congrFun hp1 i, hq1], fun i j => ?_⟩
        simpa using congrArg (fun M => M i j) (hp2.symm.trans hq2)
      classical
      let αLoc : Complex n → Fin d₁ → ℝ := fun y =>
        if hy : IsSource net₁ y then Classical.choose (hChoice y hy) else fun _ => 1
      let βLoc : Complex n → Fin d₂ → ℝ := fun y =>
        if hy : IsSource net₁ y then Classical.choose (Classical.choose_spec (hChoice y hy)) else fun _ => 1
      let κ₁ : Fin d₁ → ℝ := fun r => αLoc (net₁ r).src r
      let κ₂ : Fin d₂ → ℝ := fun r =>
        βLoc (permComplex σ.symm (net₂ r).src) r * monomialVal (permComplex σ.symm (net₂ r).src) c
      have hκ₁ : PosVec κ₁ := fun r => by
        have hy : IsSource net₁ (net₁ r).src := ⟨r, rfl⟩
        dsimp only [κ₁, αLoc]; rw [dif_pos hy]
        exact (Classical.choose_spec (Classical.choose_spec (hChoice _ hy))).1 r
      have hκ₂ : PosVec κ₂ := fun r => by
        have hy : IsSource net₁ (permComplex σ.symm (net₂ r).src) :=
          (hSrc _).mpr ⟨r, by rw [permComplex_apply_symm]⟩
        dsimp only [κ₂, βLoc]; rw [dif_pos hy]
        exact mul_pos ((Classical.choose_spec (Classical.choose_spec (hChoice _ hy))).2.1 r)
          (monomialVal_pos _ hc)
      refine ⟨κ₁, κ₂, hκ₁, hκ₂, ?_⟩
      rw [linConjRates_iff_G_form hc σ]
      intro z _
      constructor
      · ext i
        have hL : cleDrift net₁ κ₁ ((linConjMatrix c σ).mulVec z) i =
            ∑ yTilde ∈ Y, (∑ r : Fin d₁, if permComplex σ (net₁ r).src = yTilde then
              κ₁ r * monomialVal (net₁ r).src c * reactionVec (net₁ r) i else 0) *
              monomialVal yTilde z := by
          simp_rw [Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          simp only [cleDrift]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_ite_eq Y (permComplex σ (net₁ r).src)]
          simp only [hY₁ r, ↓reduceIte, monomialVal_linConj]
          ring
        have hR : (linConjMatrix c σ).mulVec (cleDrift net₂ κ₂ z) i =
            ∑ yTilde ∈ Y, (∑ r : Fin d₂, if (net₂ r).src = yTilde then
              c i * (κ₂ r * reactionVec (net₂ r) (σ i)) else 0) * monomialVal yTilde z := by
          rw [← sum_by_source net₂ Y hY₂ _ z, linConjMatrix_mulVec]
          simp only [cleDrift, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
        rw [hL, hR]
        refine Finset.sum_congr rfl fun yTilde _ => ?_
        congr 1
        obtain ⟨y, rfl⟩ : ∃ y, permComplex σ y = yTilde :=
          ⟨permComplex σ.symm yTilde, permComplex_apply_symm σ yTilde⟩
        by_cases hy : IsSource net₁ y
        · have hspec := (Classical.choose_spec (Classical.choose_spec (hChoice y hy))).2.2.1 i
          rw [linConjMatrix_mulVec] at hspec
          have h1 : (∑ r : Fin d₁, if permComplex σ (net₁ r).src = permComplex σ y then
                κ₁ r * monomialVal (net₁ r).src c * reactionVec (net₁ r) i else 0) =
              monomialVal y c *
                (∑ r : Fin d₁, if (net₁ r).src = y then αLoc y r * reactionVec (net₁ r) i else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hiff : permComplex σ (net₁ r).src = permComplex σ y ↔ (net₁ r).src = y :=
              ⟨fun h => permComplex_inj σ h, fun h => congrArg (permComplex σ) h⟩
            by_cases h : (net₁ r).src = y
            · simp [h, κ₁]; ring
            · simp [mt hiff.mp h, h]
          have h2 : (∑ r : Fin d₂, if (net₂ r).src = permComplex σ y then
                c i * (κ₂ r * reactionVec (net₂ r) (σ i)) else 0) =
              monomialVal y c * (c i * (∑ r : Fin d₂, if (net₂ r).src = permComplex σ y then
                βLoc y r * reactionVec (net₂ r) (σ i) else 0)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases h : (net₂ r).src = permComplex σ y
            · simp [h, κ₂, permComplex_symm_apply]; ring
            · simp [h]
          rw [h1, h2]
          congr 1
          simpa only [αLoc, βLoc, dif_pos hy] using hspec
        · have hy₂ : ¬ IsSource net₂ (permComplex σ y) := fun h => hy ((hSrc y).mpr h)
          have h1 : (∑ r : Fin d₁, if permComplex σ (net₁ r).src = permComplex σ y then
                κ₁ r * monomialVal (net₁ r).src c * reactionVec (net₁ r) i else 0) = 0 :=
            Finset.sum_eq_zero fun r _ => by
              have hne : permComplex σ (net₁ r).src ≠ permComplex σ y := fun h =>
                hy ⟨r, permComplex_inj σ h⟩
              simp [hne]
          have h2 : (∑ r : Fin d₂, if (net₂ r).src = permComplex σ y then
                c i * (κ₂ r * reactionVec (net₂ r) (σ i)) else 0) = 0 :=
            Finset.sum_eq_zero fun r _ => by
              have hne : (net₂ r).src ≠ permComplex σ y := fun h => hy₂ ⟨r, h⟩
              simp [hne]
          rw [h1, h2]
      · ext i j
        have hL : cleDiffusion net₁ κ₁ ((linConjMatrix c σ).mulVec z) i j =
            ∑ yTilde ∈ Y, (∑ r : Fin d₁, if permComplex σ (net₁ r).src = yTilde then
              κ₁ r * monomialVal (net₁ r).src c *
                (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) *
              monomialVal yTilde z := by
          simp_rw [Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          simp only [cleDiffusion, Matrix.of_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_ite_eq Y (permComplex σ (net₁ r).src)]
          simp only [hY₁ r, ↓reduceIte, monomialVal_linConj]
          ring
        have hR : (linConjMatrix c σ * cleDiffusion net₂ κ₂ z * (linConjMatrix c σ).transpose) i j =
            ∑ yTilde ∈ Y, (∑ r : Fin d₂, if (net₂ r).src = yTilde then
              c i * c j * (κ₂ r * (reactionVec (net₂ r) (σ i) * reactionVec (net₂ r) (σ j))) else 0) *
              monomialVal yTilde z := by
          rw [← sum_by_source net₂ Y hY₂ _ z, linConj_mul_mat_mul_transpose_entry]
          simp only [cleDiffusion, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
        rw [hL, hR]
        refine Finset.sum_congr rfl fun yTilde _ => ?_
        congr 1
        obtain ⟨y, rfl⟩ : ∃ y, permComplex σ y = yTilde :=
          ⟨permComplex σ.symm yTilde, permComplex_apply_symm σ yTilde⟩
        by_cases hy : IsSource net₁ y
        · have hspec := (Classical.choose_spec (Classical.choose_spec (hChoice y hy))).2.2.2 i j
          rw [linConj_mul_mat_mul_transpose_entry, Matrix.of_apply] at hspec
          have h1 : (∑ r : Fin d₁, if permComplex σ (net₁ r).src = permComplex σ y then
                κ₁ r * monomialVal (net₁ r).src c *
                  (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) =
              monomialVal y c *
                (∑ r : Fin d₁, if (net₁ r).src = y then
                  αLoc y r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hiff : permComplex σ (net₁ r).src = permComplex σ y ↔ (net₁ r).src = y :=
              ⟨fun h => permComplex_inj σ h, fun h => congrArg (permComplex σ) h⟩
            by_cases h : (net₁ r).src = y
            · simp [h, κ₁]; ring
            · simp [mt hiff.mp h, h]
          have h2 : (∑ r : Fin d₂, if (net₂ r).src = permComplex σ y then
                c i * c j * (κ₂ r * (reactionVec (net₂ r) (σ i) * reactionVec (net₂ r) (σ j))) else 0) =
              monomialVal y c * (c i * c j * (∑ r : Fin d₂, if (net₂ r).src = permComplex σ y then
                βLoc y r * (reactionVec (net₂ r) (σ i) * reactionVec (net₂ r) (σ j)) else 0)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases h : (net₂ r).src = permComplex σ y
            · simp [h, κ₂, permComplex_symm_apply]; ring
            · simp [h]
          rw [h1, h2]
          congr 1
          simpa only [αLoc, βLoc, dif_pos hy] using hspec
        · have hy₂ : ¬ IsSource net₂ (permComplex σ y) := fun h => hy ((hSrc y).mpr h)
          have h1 : (∑ r : Fin d₁, if permComplex σ (net₁ r).src = permComplex σ y then
                κ₁ r * monomialVal (net₁ r).src c *
                  (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) = 0 :=
            Finset.sum_eq_zero fun r _ => by
              have hne : permComplex σ (net₁ r).src ≠ permComplex σ y := fun h =>
                hy ⟨r, permComplex_inj σ h⟩
              simp [hne]
          have h2 : (∑ r : Fin d₂, if (net₂ r).src = permComplex σ y then
                c i * c j * (κ₂ r * (reactionVec (net₂ r) (σ i) * reactionVec (net₂ r) (σ j))) else 0) = 0 :=
            Finset.sum_eq_zero fun r _ => by
              have hne : (net₂ r).src ≠ permComplex σ y := fun h => hy₂ ⟨r, h⟩
              simp [hne]
          rw [h1, h2]
  · -- Part 2: Proposition 3.7 (`prop_linear-conj-rate`, L550-L564, Eq. 3.4-3.6)
    intro n d₁ d₂ net₁ net₂ c κ₁ β hc _ _ _ hEqs
    rw [linConjRates_iff_G_form hc 1]
    set Y : Finset (Complex n) :=
      (Finset.univ.image fun r => (net₁ r).src) ∪ (Finset.univ.image fun r => (net₂ r).src)
    have hY₁ : ∀ r : Fin d₁, (net₁ r).src ∈ Y := fun r =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    have hY₂ : ∀ r : Fin d₂, (net₂ r).src ∈ Y := fun r =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    intro z _
    constructor
    · ext i
      have hL : cleDrift net₁ κ₁ ((linConjMatrix c 1).mulVec z) i =
          ∑ y ∈ Y, (monomialVal y c *
            ∑ r : Fin d₁, if (net₁ r).src = y then κ₁ r * reactionVec (net₁ r) i else 0) *
            monomialVal y z := by
        have hrew : cleDrift net₁ κ₁ ((linConjMatrix c 1).mulVec z) i =
            ∑ r : Fin d₁, (monomialVal (net₁ r).src c * (κ₁ r * reactionVec (net₁ r) i)) *
              monomialVal (net₁ r).src z := by
          simp only [cleDrift]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [monomialVal_linConj]
          have hp1 : permComplex (1 : Equiv.Perm (Fin n)) (net₁ r).src = (net₁ r).src := rfl
          rw [hp1]; ring
        rw [hrew, sum_by_source net₁ Y hY₁ _ z]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with h <;> simp [h]
      have hR : (linConjMatrix c 1).mulVec (cleDrift net₂ (fun r => β r * monomialVal (net₂ r).src c) z) i =
          ∑ y ∈ Y, (monomialVal y c *
            (linConjMatrix c 1).mulVec
              (fun k => ∑ r : Fin d₂, if (net₂ r).src = y then β r * reactionVec (net₂ r) k else 0) i) *
            monomialVal y z := by
        rw [linConjMatrix_mulVec]
        simp only [cleDrift, Finset.mul_sum, Equiv.Perm.one_apply]
        have hrew :
            ∑ r : Fin d₂, c i * (reactionVec (net₂ r) i * (β r * monomialVal (net₂ r).src c) *
              monomialVal (net₂ r).src z) =
            ∑ r : Fin d₂, (monomialVal (net₂ r).src c * (c i * (β r * reactionVec (net₂ r) i))) *
              monomialVal (net₂ r).src z :=
          Finset.sum_congr rfl fun r _ => by ring
        rw [hrew, sum_by_source net₂ Y hY₂ _ z]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [linConjMatrix_mulVec, Equiv.Perm.one_apply, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with h <;> simp [h]
      rw [hL, hR]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [congrFun (hEqs y).1 i]
    · ext i j
      have hL : cleDiffusion net₁ κ₁ ((linConjMatrix c 1).mulVec z) i j =
          ∑ y ∈ Y, (monomialVal y c *
            ∑ r : Fin d₁, if (net₁ r).src = y then
              κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j) else 0) *
            monomialVal y z := by
        have hrew : cleDiffusion net₁ κ₁ ((linConjMatrix c 1).mulVec z) i j =
            ∑ r : Fin d₁, (monomialVal (net₁ r).src c *
              (κ₁ r * (reactionVec (net₁ r) i * reactionVec (net₁ r) j))) *
              monomialVal (net₁ r).src z := by
          simp only [cleDiffusion, Matrix.of_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [monomialVal_linConj]
          have hp1 : permComplex (1 : Equiv.Perm (Fin n)) (net₁ r).src = (net₁ r).src := rfl
          rw [hp1]; ring
        rw [hrew, sum_by_source net₁ Y hY₁ _ z]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with h <;> simp [h]
      have hR : (linConjMatrix c 1 *
            cleDiffusion net₂ (fun r => β r * monomialVal (net₂ r).src c) z *
            (linConjMatrix c 1).transpose) i j =
          ∑ y ∈ Y, (monomialVal y c *
            (linConjMatrix c 1 *
              Matrix.of (fun a b => ∑ r : Fin d₂, if (net₂ r).src = y then
                β r * (reactionVec (net₂ r) a * reactionVec (net₂ r) b) else 0) *
              (linConjMatrix c 1).transpose) i j) * monomialVal y z := by
        rw [linConj_mul_mat_mul_transpose_entry]
        simp only [cleDiffusion, Matrix.of_apply, Finset.mul_sum, Equiv.Perm.one_apply]
        have hrew :
            ∑ r : Fin d₂, c i * c j * (reactionVec (net₂ r) i * reactionVec (net₂ r) j *
              (β r * monomialVal (net₂ r).src c) * monomialVal (net₂ r).src z) =
            ∑ r : Fin d₂, (monomialVal (net₂ r).src c *
              (c i * c j * (β r * (reactionVec (net₂ r) i * reactionVec (net₂ r) j)))) *
              monomialVal (net₂ r).src z :=
          Finset.sum_congr rfl fun r _ => by ring
        rw [hrew, sum_by_source net₂ Y hY₂ _ z]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [linConj_mul_mat_mul_transpose_entry, Matrix.of_apply, Equiv.Perm.one_apply,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with h <;> simp [h]
      rw [hL, hR]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hij : (Matrix.of (fun a b => ∑ r : Fin d₁, if (net₁ r).src = y then
          κ₁ r * (reactionVec (net₁ r) a * reactionVec (net₁ r) b) else 0)) i j =
        (linConjMatrix c 1 *
          Matrix.of (fun a b => ∑ r : Fin d₂, if (net₂ r).src = y then
            β r * (reactionVec (net₂ r) a * reactionVec (net₂ r) b) else 0) *
          (linConjMatrix c 1).transpose) i j := by rw [(hEqs y).2]
      simp only [Matrix.of_apply] at hij
      rw [hij]
  · -- Part 3: Published Erratum #2 (exact necessary & sufficient condition `c₁ = 2 ∧ α' = 2 * α`)
    intro α α' c₁ hα _ hc₁
    have hc_pos : PosVec ![c₁] := fun i => by fin_cases i; exact hc₁
    rw [linConjRates_iff_G_form hc_pos 1]
    constructor
    · intro h
      have h1 := h ![1] (fun i => by fin_cases i; norm_num)
      have hd := congrFun h1.1 0
      have hb : cleDiffusion exLinConjNet1 ![α] ((linConjMatrix ![c₁] 1).mulVec ![1]) 0 0 =
          (linConjMatrix ![c₁] 1 * cleDiffusion exLinConjNet2 ![α'] ![1] *
            (linConjMatrix ![c₁] 1).transpose) 0 0 := by rw [h1.2]
      simp [cleDrift, cleDiffusion, exLinConjNet1, exLinConjNet2, reactionVec, monomialVal,
        linConjMatrix_mulVec, linConj_mul_mat_mul_transpose_entry] at hd hb
      have hα' : α' = 2 * α := by nlinarith
      have hmul : (c₁ - 2) * (2 * α * c₁) = 0 := by rw [hα'] at hb; linarith
      have hc2 : c₁ = 2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (ne_of_gt (by positivity)))
      exact ⟨hc2, hα'⟩
    · rintro ⟨rfl, rfl⟩ z _
      constructor
      · ext i; fin_cases i
        simp [cleDrift, exLinConjNet1, exLinConjNet2, reactionVec, monomialVal, linConjMatrix_mulVec]
        ring
      · ext i j; fin_cases i; fin_cases j
        simp [cleDiffusion, exLinConjNet1, exLinConjNet2, reactionVec, monomialVal,
          linConjMatrix_mulVec, linConj_mul_mat_mul_transpose_entry]
        ring
  · -- Part 4: Published Erratum #2 refutation of L585 (`α' = α` NEVER conjugates for any `c₁ > 0`)
    intro α c₁ hα hc₁ hConj
    have hc_pos : PosVec ![c₁] := fun i => by fin_cases i; exact hc₁
    rw [linConjRates_iff_G_form hc_pos 1] at hConj
    have hd := congrFun (hConj ![1] (fun i => by fin_cases i; norm_num)).1 0
    simp [cleDrift, exLinConjNet1, exLinConjNet2, reactionVec, monomialVal,
      linConjMatrix_mulVec] at hd
    nlinarith
  · -- Part 5: Published Erratum #3(a) refuting L537 ("same complexes up to permutation")
    refine ⟨⟨0, Or.inr rfl⟩, ?_⟩
    rintro ⟨r, hr | hr⟩
    · fin_cases r
      have h0 := congrFun hr 0
      simp [exLinConjNet2, permComplex] at h0
    · fin_cases r
      have h0 := congrFun hr 0
      simp [exLinConjNet2, permComplex] at h0
  · -- Part 6: Published Erratum #3(b) refuting L540/L544 (unpermuted `Cone^G_{R'}(y)`)
    refine ⟨?_, ?_⟩
    · have hc_pos : PosVec (![1, 1] : Fin 2 → ℝ) := fun i => by fin_cases i <;> norm_num
      rw [linConjRates_iff_G_form hc_pos (Equiv.swap 0 1)]
      intro z _
      constructor
      · ext i; fin_cases i <;>
        · simp [cleDrift, erratumSwapNet1, erratumSwapNet2, reactionVec, monomialVal,
            linConjMatrix_mulVec, Fin.prod_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;>
        · simp [cleDiffusion, erratumSwapNet1, erratumSwapNet2, reactionVec, monomialVal,
            linConjMatrix_mulVec, linConj_mul_mat_mul_transpose_entry, Fin.prod_univ_two]
    · ext p
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hp1 hp2
      rcases hp1 with ⟨α, hα, hp1_1, _⟩
      rcases hp2 with ⟨β, _, hp2_1, _⟩
      have h0 := congrFun (hp1_1.symm.trans hp2_1) 0
      have hne : (![0, 1] : Complex 2) ≠ ![1, 0] := by decide
      simp [erratumSwapNet1, erratumSwapNet2, reactionVec, linConjMatrix_mulVec, hne] at h0
      rcases h0 with h0 | h0 <;> linarith [hα 0]

/-! ### Solution 4: Special Identifiable Classes & Published Erratum #4 (Example 4.1, L647) -/

theorem solution_special_classes_and_ex41_erratum :
    StatementSpecialClassesAndEx41Erratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Section 4.1 Item 1 (arbitrary `n`-species `k`-unary RNs are ODE & SDE identifiable)
    intro n d k net hk hinj hku
    have hOde : OdeReactionIdentifiable net := by
      rw [odeIdent_iff_odeVecLinIndep]
      intro y
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hkb_ne_zero : ∀ i : Fin n, kBasisComplex k i ≠ zeroComplex n := by
        intro i hEq
        have hi := congrFun hEq i
        simp [kBasisComplex, zeroComplex] at hi
        exact Nat.ne_of_gt (hk i) hi
      have hkb_inj : Function.Injective (kBasisComplex k) := by
        intro i j hEq
        by_contra hne
        have hi := congrFun hEq i
        simp [kBasisComplex, hne] at hi
        exact Nat.ne_of_gt (hk i) hi
      by_cases hy0 : y = zeroComplex n
      · subst hy0
        intro r
        have hspec : ∃ i : Fin n, (net r.1).prod = kBasisComplex k i := by
          rcases hku r.1 with ⟨i, _, hp⟩ | ⟨i, hs, _⟩ | ⟨i, _, _, hs, _⟩
          · exact ⟨i, hp⟩
          · exact absurd (hs.symm.trans r.2) (hkb_ne_zero i)
          · exact absurd (hs.symm.trans r.2) (hkb_ne_zero i)
        rcases hspec with ⟨i₀, hi₀⟩
        have heval := congrFun hg i₀
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
        rw [Finset.sum_eq_single r] at heval
        · have hrv : reactionVec (net r.1) i₀ = (k i₀ : ℝ) := by
            simp [reactionVec, hi₀, r.2, kBasisComplex, zeroComplex]
          rw [hrv] at heval
          have hkpos : (k i₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hk i₀))
          exact (mul_eq_zero.mp heval).resolve_right hkpos
        · intro s _ hsne
          rcases hku s.1 with ⟨j, _, hps⟩ | ⟨j, hss, _⟩ | ⟨j, _, _, hss, _⟩
          · have hji : i₀ ≠ j := by
              intro hEq; subst hEq
              apply hsne
              apply Subtype.ext
              apply hinj
              cases hnr : net r.1
              cases hns : net s.1
              have hsrc : (net s.1).src = (net r.1).src := s.2.trans r.2.symm
              have hprd : (net s.1).prod = (net r.1).prod := hps.trans hi₀.symm
              rw [hnr, hns] at hsrc hprd
              cases hsrc; cases hprd; rfl
            have hrv : reactionVec (net s.1) i₀ = 0 := by
              simp [reactionVec, hps, s.2, kBasisComplex, zeroComplex, hji]
            rw [hrv, mul_zero]
          · exact absurd (hss.symm.trans s.2) (hkb_ne_zero j)
          · exact absurd (hss.symm.trans s.2) (hkb_ne_zero j)
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · by_cases hyb : ∃ i₀ : Fin n, y = kBasisComplex k i₀
        · rcases hyb with ⟨i₀, rfl⟩
          -- First show g r = 0 for all conversion reactions k_{i₀} S_{i₀} → k_j S_j (j ≠ i₀)
          have hconv : ∀ r : {r : Fin d // (net r).src = kBasisComplex k i₀},
              ∀ j : Fin n, j ≠ i₀ → (net r.1).prod = kBasisComplex k j → g r = 0 := by
            intro r j hji hpr
            have heval := congrFun hg j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
            rw [Finset.sum_eq_single r] at heval
            · have hrv : reactionVec (net r.1) j = (k j : ℝ) := by
                simp [reactionVec, hpr, r.2, kBasisComplex, hji]
              rw [hrv] at heval
              have hkpos : (k j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hk j))
              exact (mul_eq_zero.mp heval).resolve_right hkpos
            · intro s _ hsne
              rcases hku s.1 with ⟨_, hss, _⟩ | ⟨_, _, hps⟩ | ⟨a, b, _, hss, hps⟩
              · exact absurd (s.2.symm.trans hss) (hkb_ne_zero i₀)
              · have hrv : reactionVec (net s.1) j = 0 := by
                  simp [reactionVec, hps, s.2, kBasisComplex, zeroComplex, hji]
                rw [hrv, mul_zero]
              · have hjb : j ≠ b := by
                  intro hEq; subst hEq
                  apply hsne
                  apply Subtype.ext
                  apply hinj
                  have hsrc : (net s.1).src = (net r.1).src := s.2.trans r.2.symm
                  have hprd : (net s.1).prod = (net r.1).prod := hps.trans hpr.symm
                  cases hnr : net r.1
                  cases hns : net s.1
                  rw [hnr, hns] at hsrc hprd
                  cases hsrc; cases hprd; rfl
                have hrv : reactionVec (net s.1) j = 0 := by
                  simp [reactionVec, hps, s.2, kBasisComplex, hji, hjb]
                rw [hrv, mul_zero]
            · intro hr; exact absurd (Finset.mem_univ r) hr
          intro r
          rcases hku r.1 with ⟨_, hsr, _⟩ | ⟨_, _, hpr⟩ | ⟨a, b, hab, hsr, hpr⟩
          · exact absurd (r.2.symm.trans hsr) (hkb_ne_zero i₀)
          · -- Outflow reaction k_{i₀} S_{i₀} → ∅: evaluate sum at coordinate i₀
            have heval := congrFun hg i₀
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
            rw [Finset.sum_eq_single r] at heval
            · have hrv : reactionVec (net r.1) i₀ = -(k i₀ : ℝ) := by
                simp [reactionVec, hpr, r.2, kBasisComplex, zeroComplex]
              rw [hrv] at heval
              have hkpos : -(k i₀ : ℝ) ≠ 0 :=
                neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hk i₀)))
              exact (mul_eq_zero.mp heval).resolve_right hkpos
            · intro s _ hsne
              rcases hku s.1 with ⟨_, hss, _⟩ | ⟨_, _, hps⟩ | ⟨a, b, hab, hss, hps⟩
              · exact absurd (s.2.symm.trans hss) (hkb_ne_zero i₀)
              · exfalso
                apply hsne
                apply Subtype.ext
                apply hinj
                have hsrc : (net s.1).src = (net r.1).src := s.2.trans r.2.symm
                have hprd : (net s.1).prod = (net r.1).prod := hps.trans hpr.symm
                cases hnr : net r.1
                cases hns : net s.1
                rw [hnr, hns] at hsrc hprd
                cases hsrc; cases hprd; rfl
              · have hai : a = i₀ := hkb_inj (hss.symm.trans s.2)
                subst hai
                rw [hconv s b hab.symm hps, zero_mul]
            · intro hr; exact absurd (Finset.mem_univ r) hr
          · have hai : a = i₀ := hkb_inj (hsr.symm.trans r.2)
            subst hai
            exact hconv r b hab.symm hpr
        · intro r
          exfalso
          rcases hku r.1 with ⟨_, hsr, _⟩ | ⟨i, hsr, _⟩ | ⟨i, _, _, hsr, _⟩
          · exact hy0 (r.2.symm.trans hsr)
          · exact hyb ⟨i, r.2.symm.trans hsr⟩
          · exact hyb ⟨i, r.2.symm.trans hsr⟩
    exact ⟨hOde, fun κ κ' hκ hκ' hEq => hOde κ κ' hκ hκ' (fun x hx => (hEq x hx).1)⟩
  · -- Part 2: Section 4.1 Item 2 (simple 1-species RN is SDE-identifiable iff every source has ≤ 2 reactions)
    intro d net hinj hnt
    rw [genIdent_iff_linIndep]
    constructor
    · intro hLin y
      let φ : ((Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun p => ![p.1 0, p.2 0 0]
          map_add' := fun p q => by ext i; fin_cases i <;> simp
          map_smul' := fun c p => by ext i; fin_cases i <;> simp }
      have hφinj : Function.Injective φ := by
        intro p q h
        apply Prod.ext
        · ext i; fin_cases i; exact congrFun h 0
        · ext i j; fin_cases i; fin_cases j; exact congrFun h 1
      have hli2 : LinearIndependent ℝ (fun r : {r : Fin d // (net r).src = y} =>
          φ (genReactionVec (net r.1))) :=
        (hLin y).map' φ (LinearMap.ker_eq_bot.mpr hφinj)
      have hcard := hli2.fintype_card_le_finrank
      simpa using hcard
    · intro hCard y
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hle := hCard y
      by_cases h0 : Fintype.card {r : Fin d // (net r).src = y} = 0
      · intro r
        exact absurd (Fintype.card_pos_iff.mpr ⟨r⟩) (by omega)
      · by_cases h1 : Fintype.card {r : Fin d // (net r).src = y} = 1
        · intro r
          have hsub : Subsingleton {r : Fin d // (net r).src = y} :=
            Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
          have hfst := congrFun (congrArg Prod.fst hg) 0
          rw [prod_fst_sum_smul] at hfst
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Prod.fst_zero, Pi.zero_apply, genReactionVec] at hfst
          rw [Finset.sum_eq_single r] at hfst
          · rcases reactionVec_ne_zero_of_ne (hnt r.1) with ⟨i, hi⟩
            fin_cases i
            exact (mul_eq_zero.mp hfst).resolve_right hi
          · intro s _ hs; exact absurd (Subsingleton.elim s r) hs
          · intro hr; exact absurd (Finset.mem_univ r) hr
        · have h2 : (Finset.univ : Finset {r : Fin d // (net r).src = y}).card = 2 := by
            change Fintype.card {r : Fin d // (net r).src = y} = 2; omega
          rcases Finset.card_eq_two.mp h2 with ⟨r₁, r₂, hne, huniv⟩
          have hfst := congrFun (congrArg Prod.fst hg) 0
          have hsnd : (∑ r : {r : Fin d // (net r).src = y},
              g r • genReactionVec (net r.1)).2 0 0 = 0 := by rw [hg]; rfl
          rw [prod_fst_sum_smul] at hfst
          rw [prod_snd_sum_smul] at hsnd
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Prod.fst_zero, Pi.zero_apply, genReactionVec] at hfst
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            genReactionVec, reactionOuter, Matrix.of_apply] at hsnd
          rw [huniv, Finset.sum_pair hne] at hfst hsnd
          set l₁ := reactionVec (net r₁.1) 0
          set l₂ := reactionVec (net r₂.1) 0
          have hl₁ : l₁ ≠ 0 := by
            rcases reactionVec_ne_zero_of_ne (hnt r₁.1) with ⟨i, hi⟩
            fin_cases i; exact hi
          have hl₂ : l₂ ≠ 0 := by
            rcases reactionVec_ne_zero_of_ne (hnt r₂.1) with ⟨i, hi⟩
            fin_cases i; exact hi
          have hl12 : l₁ ≠ l₂ := by
            intro hEq
            apply hne
            apply Subtype.ext
            apply hinj
            have hsrc : (net r₁.1).src = (net r₂.1).src := r₁.2.trans r₂.2.symm
            have hprd : (net r₁.1).prod = (net r₂.1).prod := by
              ext i; fin_cases i
              have hEq' : ((net r₁.1).prod 0 : ℝ) - ((net r₁.1).src 0 : ℝ) =
                  ((net r₂.1).prod 0 : ℝ) - ((net r₂.1).src 0 : ℝ) := hEq
              rw [r₁.2, r₂.2] at hEq'
              change (net r₁.1).prod 0 = (net r₂.1).prod 0
              exact Nat.cast_injective (R := ℝ) (by linarith)
            cases hn1 : net r₁.1
            cases hn2 : net r₂.1
            rw [hn1, hn2] at hsrc hprd
            cases hsrc; cases hprd; rfl
          have hg1 : g r₁ = 0 := by
            have hdet : g r₁ * (l₁ * (l₁ - l₂)) = 0 := by
              linear_combination hsnd - l₂ * hfst
            exact (mul_eq_zero.mp hdet).resolve_right (mul_ne_zero hl₁ (sub_ne_zero.mpr hl12))
          have hg2 : g r₂ = 0 := by
            rw [hg1, zero_mul, zero_add] at hfst
            exact (mul_eq_zero.mp hfst).resolve_right hl₂
          intro r
          have hr : r ∈ ({r₁, r₂} : Finset _) := by rw [← huniv]; exact Finset.mem_univ r
          rcases Finset.mem_insert.mp hr with rfl | hr2
          · exact hg1
          · rw [Finset.mem_singleton.mp hr2]; exact hg2
  · -- Part 3: Section 4.1 Item 3 (distinct source complexes imply ODE & SDE identifiability)
    intro n d net hnt hsrcInj
    have hOde : OdeReactionIdentifiable net := by
      rw [odeIdent_iff_odeVecLinIndep]
      intro y
      rw [Fintype.linearIndependent_iff]
      intro g hg r
      have hsub : Subsingleton {r : Fin d // (net r).src = y} :=
        ⟨fun a b => Subtype.ext (hsrcInj (a.2.trans b.2.symm))⟩
      rcases reactionVec_ne_zero_of_ne (hnt r.1) with ⟨i, hi⟩
      have heval := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
      rw [Finset.sum_eq_single r] at heval
      · exact (mul_eq_zero.mp heval).resolve_right hi
      · intro s _ hs; exact absurd (Subsingleton.elim s r) hs
      · intro hr; exact absurd (Finset.mem_univ r) hr
    exact ⟨hOde, fun κ κ' hκ hκ' hEq => hOde κ κ' hκ hκ' (fun x hx => (hEq x hx).1)⟩
  · -- Part 4: Counterexample 4.1 (L623-L648)
    refine ⟨?_, ?_⟩
    · intro hId
      have hEq : ∀ x : Fin 2 → ℝ, PosVec x →
          cleDrift ex41Net ![2, 7, 5] x = cleDrift ex41Net ![5, 4, 6] x ∧
          cleDiffusion ex41Net ![2, 7, 5] x = cleDiffusion ex41Net ![5, 4, 6] x := by
        intro x _
        constructor
        · ext i; fin_cases i <;>
          · simp [cleDrift, ex41Net, reactionVec, monomialVal, Fin.sum_univ_three, Fin.prod_univ_two]
            ring
        · ext i j; fin_cases i <;> fin_cases j <;>
          · simp [cleDiffusion, ex41Net, reactionVec, monomialVal, Fin.sum_univ_three, Fin.prod_univ_two]
            ring
      have hSame := hId ![2, 7, 5] ![5, 4, 6]
        (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hEq
      have h0 := congrFun hSame 0
      norm_num at h0
    · intro x y _ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext i; fin_cases i <;>
        · simp [cleDrift, ex41Net, reactionVec, monomialVal, Fin.sum_univ_three, Fin.prod_univ_two]
          ring
      · ext i; fin_cases i <;>
        · simp [cleDrift, ex41Net, reactionVec, monomialVal, Fin.sum_univ_three, Fin.prod_univ_two]
          ring
      · ext i j; fin_cases i <;> fin_cases j <;>
        · simp [cleDiffusion, ex41Net, reactionVec, monomialVal, Fin.sum_univ_three, Fin.prod_univ_two]
          ring
      · ext i j; fin_cases i <;> fin_cases j <;>
        · simp [cleDiffusion, ex41Net, reactionVec, monomialVal, Fin.sum_univ_three, Fin.prod_univ_two]
          ring
  · -- Part 5: Published Erratum #4 (L647: reduced Example 4.1 is SDE-identifiable, NOT ODE-identifiable)
    refine ⟨?_, ?_, ?_⟩
    · intro κ κ' _ _ hEq
      have h1 := hEq ![1, 1] (fun i => by fin_cases i <;> norm_num)
      have hd := congrFun h1.1 0
      have hb : cleDiffusion ex41ReducedNet κ ![1, 1] 0 0 =
          cleDiffusion ex41ReducedNet κ' ![1, 1] 0 0 := by rw [h1.2]
      simp [cleDrift, cleDiffusion, ex41ReducedNet, reactionVec, monomialVal,
        Fin.sum_univ_two, Fin.prod_univ_two] at hd hb
      ext i
      fin_cases i
      · change κ 0 = κ' 0; linarith
      · change κ 1 = κ' 1; linarith
    · intro hOde
      have hEq : ∀ x : Fin 2 → ℝ, PosVec x →
          cleDrift ex41ReducedNet ![3, 1] x = cleDrift ex41ReducedNet ![1, 2] x := by
        intro x _
        ext i; fin_cases i <;>
        · simp [cleDrift, ex41ReducedNet, reactionVec, monomialVal, Fin.sum_univ_two, Fin.prod_univ_two]
          ring
      have hSame := hOde ![3, 1] ![1, 2]
        (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) hEq
      have h0 := congrFun hSame 0
      norm_num at h0
    · intro x y _ _
      constructor
      · ext i; fin_cases i <;>
        · simp [cleDrift, ex41ReducedNet, reactionVec, monomialVal, Fin.sum_univ_two, Fin.prod_univ_two]
          ring
      · ext i; fin_cases i <;>
        · simp [cleDrift, ex41ReducedNet, reactionVec, monomialVal, Fin.sum_univ_two, Fin.prod_univ_two]
          ring

/-! ### Solution 5: Example 3.4, Published Erratum #5 (Matrix Typos), & Gene-Expression Network -/

theorem solution_example34_unconfoundability_and_matrix_errata :
    StatementExample34ConfoundabilityAndMatrixErrata := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: ODE confoundability of Example 3.4 at paper rates (L424-L450)
    have hDrifts : ∀ x : Fin 4 → ℝ, PosVec x →
        cleDrift ex34Net1 ![2 / 9, 1 / 6, 11 / 18] x =
          ![-(x 0), (5 / 9) * x 0, (2 / 9) * x 0, (11 / 9) * x 0] ∧
        cleDrift ex34Net2 ![5 / 9, 1 / 9, 1 / 3] x =
          ![-(x 0), (5 / 9) * x 0, (2 / 9) * x 0, (11 / 9) * x 0] := by
      intro x _
      constructor
      · ext i; fin_cases i <;>
        · simp [cleDrift, ex34Net1, reactionVec, monomialVal, Fin.sum_univ_three, Fin.prod_univ_four,
            -mul_eq_mul_right_iff]
          try ring
      · ext i; fin_cases i <;>
        · simp [cleDrift, ex34Net2, reactionVec, monomialVal, Fin.sum_univ_three, Fin.prod_univ_four,
            -mul_eq_mul_right_iff]
          try ring
    refine ⟨⟨![2 / 9, 1 / 6, 11 / 18], ![5 / 9, 1 / 9, 1 / 3],
      fun i => by fin_cases i <;> norm_num,
      fun i => by fin_cases i <;> norm_num,
      fun x hx => (hDrifts x hx).1.trans (hDrifts x hx).2.symm⟩, hDrifts⟩
  · -- Part 2: SDE unconfoundability of Example 3.4 (L479-L480)
    rintro ⟨κ₁, κ₂, hκ₁, _, hEq⟩
    have h12 : cleDiffusion ex34Net1 κ₁ ![1, 1, 1, 1] 1 2 =
        cleDiffusion ex34Net2 κ₂ ![1, 1, 1, 1] 1 2 := by
      rw [(hEq ![1, 1, 1, 1] (fun i => by fin_cases i <;> norm_num)).2]
    simp [cleDiffusion, ex34Net1, ex34Net2, reactionVec, monomialVal,
      Fin.sum_univ_three, Fin.prod_univ_four] at h12
    linarith [hκ₁ 0]
  · -- Part 3: Published Erratum #5 (4 diffusion-matrix entry errors at L459, L473, L476)
    intro α₁ α₂ α₃ _ _ hα₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      simp only [cleDiffusion, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun r _ => by ring
    · simp [cleDiffusion, ex34Net1, reactionVec, monomialVal, Fin.sum_univ_three, Fin.prod_univ_four,
        -mul_eq_mul_right_iff]
      try ring
    · intro hSym
      have h03 := congrArg (fun M => M 0 3) hSym
      simp [ex34PrintedMat1] at h03
      linarith
    · simp [cleDiffusion, ex34Net1, ex34PrintedMat1, reactionVec, monomialVal,
        Fin.sum_univ_three, Fin.prod_univ_four, -mul_eq_mul_right_iff]
      try ring
    · ext i j
      simp only [cleDiffusion, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun r _ => by ring
    · simp [cleDiffusion, ex34Net2, reactionVec, monomialVal, Fin.sum_univ_three, Fin.prod_univ_four,
        -mul_eq_mul_right_iff]
      try ring
    · simp [cleDiffusion, ex34Net2, reactionVec, monomialVal, Fin.sum_univ_three, Fin.prod_univ_four,
        -mul_eq_mul_right_iff]
      try ring
    · simp [cleDiffusion, ex34Net2, reactionVec, monomialVal, Fin.sum_univ_three, Fin.prod_univ_four,
        -mul_eq_mul_right_iff]
      try ring
    · simp [cleDiffusion, ex34Net2, ex34PrintedMat2, reactionVec, monomialVal,
        Fin.sum_univ_three, Fin.prod_univ_four, -mul_eq_mul_right_iff]
      try ring
    · simp [cleDiffusion, ex34Net2, ex34PrintedMat2, reactionVec, monomialVal,
        Fin.sum_univ_three, Fin.prod_univ_four, -mul_eq_mul_right_iff]
      try ring
    · simp [cleDiffusion, ex34Net2, ex34PrintedMat2, reactionVec, monomialVal,
        Fin.sum_univ_three, Fin.prod_univ_four, -mul_eq_mul_right_iff]
      try ring
  · -- Part 4: Gene-expression network Eq. (1.1) (L245) is ODE & SDE reaction-identifiable
    have hOde : OdeReactionIdentifiable eqGeneNet := by
      intro κ κ' _ _ hEq
      have h11 := hEq ![1, 1] (fun i => by fin_cases i <;> norm_num)
      have h21 := hEq ![2, 1] (fun i => by fin_cases i <;> norm_num)
      have h12 := hEq ![1, 2] (fun i => by fin_cases i <;> norm_num)
      have e11_0 := congrFun h11 0; have e11_1 := congrFun h11 1
      have e21_0 := congrFun h21 0; have e21_1 := congrFun h21 1
      have e12_1 := congrFun h12 1
      simp [cleDrift, eqGeneNet, reactionVec, monomialVal,
        Fin.sum_univ_four, Fin.prod_univ_two] at e11_0 e11_1 e21_0 e21_1 e12_1
      ext i
      fin_cases i
      · change κ 0 = κ' 0; linarith
      · change κ 1 = κ' 1; linarith
      · change κ 2 = κ' 2; linarith
      · change κ 3 = κ' 3; linarith
    exact ⟨hOde, fun κ κ' hκ hκ' hEq => hOde κ κ' hκ hκ' (fun x hx => (hEq x hx).1)⟩

end BioProblems.ReactionNetworkSDEIdentifiability
