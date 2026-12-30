import BioProblems.Statements.CatalysisReactionNetworks

/-!
# Proofs for Catalysis in Reaction Networks

Complete machine-checked Lean 4 proofs for Manoj Gopalkrishnan (2011),
*Bulletin of Mathematical Biology* 73(12):2962-2982, arXiv:1006.3627.

All five `solution_*` theorems are proved in full generality from first principles with
zero `sorry`, zero warnings under `-DwarningAsError=true -DautoImplicit=false`, and strictly
standard axioms `{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.CatalysisReactionNetworks

/-! ### Part 1: Monomial, Event-Graph, and Component Coefficient-Sum Infrastructure -/

private lemma toExp_apply {s : ℕ} (v : Fin s → ℕ) (i : Fin s) : toExp v i = v i := by
  rfl

private lemma toExp_zero {s : ℕ} : toExp (0 : Fin s → ℕ) = 0 := by
  ext i
  rfl

private lemma toExp_add {s : ℕ} (u v : Fin s → ℕ) : toExp (u + v) = toExp u + toExp v := by
  ext i
  rfl

private lemma toExp_smul {s : ℕ} (k : ℕ) (v : Fin s → ℕ) : toExp (k • v) = k • toExp v := by
  ext i
  rfl

private lemma toExp_of_finsupp {s : ℕ} (e : Fin s →₀ ℕ) : toExp (fun i => e i) = e := by
  ext i
  rfl

private lemma monom_zero {s : ℕ} : monom (0 : Fin s → ℕ) = 1 := by
  unfold monom
  rw [toExp_zero]
  exact (congrArg (fun f => f (1 : ℝ)) (MvPolynomial.monomial_zero' (R := ℝ) (σ := Fin s))).trans
    (map_one _)

private lemma monom_add {s : ℕ} (u v : Fin s → ℕ) : monom (u + v) = monom u * monom v := by
  unfold monom
  rw [toExp_add, MvPolynomial.monomial_mul, mul_one]

private lemma monom_smul {s : ℕ} (k : ℕ) (v : Fin s → ℕ) : monom (k • v) = (monom v) ^ k := by
  induction k with
  | zero => simp [monom_zero]
  | succ k ih =>
    rw [succ_nsmul, monom_add, ih, pow_succ]

private lemma monom_single {s : ℕ} (i : Fin s) : monom (Pi.single i 1) = MvPolynomial.X i := by
  unfold monom
  rw [MvPolynomial.X]
  have h : toExp (Pi.single i 1) = Finsupp.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [toExp_apply]
    · simp [toExp_apply, Ne.symm hj]
  rw [h]

private lemma prod_X_eq_monom {s : ℕ} (S : Finset (Fin s)) :
    ∏ i ∈ S, MvPolynomial.X i = monom (fun j => if j ∈ S then 1 else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
    exact monom_zero.symm
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, ← monom_single, ← monom_add]
    congr 1
    funext j
    by_cases hj : j = a
    · subst hj
      simp [ha]
    · simp [hj]

private lemma prodAllVars_eq_monom (s : ℕ) :
    prodAllVars s = monom (fun _ => 1) := by
  unfold prodAllVars
  simpa using prod_X_eq_monom (Finset.univ : Finset (Fin s))

private lemma eval_monom {s : ℕ} (α : Fin s → ℝ) (v : Fin s → ℕ) :
    MvPolynomial.eval α (monom v) = ∏ i : Fin s, (α i) ^ (v i) := by
  unfold monom
  rw [MvPolynomial.eval_monomial, one_mul]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  rfl

private lemma eval_ones_monom {s : ℕ} (v : Fin s → ℕ) :
    MvPolynomial.eval (fun _ => (1 : ℝ)) (monom v) = 1 := by
  rw [eval_monom]
  simp

private lemma eval_mem_eventIdeal_eq_zero {s n : ℕ} (G : CRN s n) (α : Fin s → ℝ)
    (hα : ∀ i j : Fin n, G.edge i j →
      MvPolynomial.eval α (monom (G.Y i)) = MvPolynomial.eval α (monom (G.Y j)))
    {p : MvPolynomial (Fin s) ℝ} (hp : p ∈ eventIdeal G) :
    MvPolynomial.eval α p = 0 := by
  unfold eventIdeal at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨i, j, hij, rfl⟩
    rw [map_sub, hα i j hij, sub_self]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [smul_eq_mul, map_mul, hx, mul_zero]

private lemma eval_ones_mem_eventIdeal {s n : ℕ} (G : CRN s n)
    {p : MvPolynomial (Fin s) ℝ} (hp : p ∈ eventIdeal G) :
    MvPolynomial.eval (fun _ => (1 : ℝ)) p = 0 :=
  eval_mem_eventIdeal_eq_zero G (fun _ => 1)
    (fun i j _ => by rw [eval_ones_monom, eval_ones_monom]) hp

private lemma prodAllVars_not_mem_eventIdeal {s n : ℕ} (G : CRN s n) :
    prodAllVars s ∉ eventIdeal G := by
  intro hmem
  have h0 := eval_ones_mem_eventIdeal G hmem
  rw [prodAllVars_eq_monom, eval_ones_monom] at h0
  norm_num at h0

private lemma monomGcd_comm {s : ℕ} (u v : Fin s → ℕ) :
    monomGcd u v = monomGcd v u := by
  funext i
  exact min_comm (u i) (v i)

private lemma monomDivGcd_add_gcd {s : ℕ} (u v : Fin s → ℕ) :
    monomDivGcd u v + monomGcd u v = u := by
  funext i
  dsimp [monomDivGcd, monomGcd]
  omega

private lemma monomDivGcd_add_left {s : ℕ} (w u v : Fin s → ℕ) :
    monomDivGcd (w + u) (w + v) = monomDivGcd u v := by
  funext i
  dsimp [monomDivGcd]
  omega

private lemma eventEdge_add {s n : ℕ} {G : CRN s n} {u v : Fin s → ℕ} (w : Fin s → ℕ)
    (h : EventEdge G u v) : EventEdge G (w + u) (w + v) := by
  rcases h with ⟨r, i, j, hij, rfl, rfl⟩
  exact ⟨w + r, i, j, hij, (add_assoc w r _).symm, (add_assoc w r _).symm⟩

private lemma eventReach_add {s n : ℕ} {G : CRN s n} {u v : Fin s → ℕ} (w : Fin s → ℕ)
    (h : EventReach G u v) : EventReach G (w + u) (w + v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (eventEdge_add w hstep)

private lemma eventReach_add_right {s n : ℕ} {G : CRN s n} {u v : Fin s → ℕ} (w : Fin s → ℕ)
    (h : EventReach G u v) : EventReach G (u + w) (v + w) := by
  rw [add_comm u w, add_comm v w]
  exact eventReach_add w h

private lemma eventReach_add_add {s n : ℕ} {G : CRN s n} {u₁ v₁ u₂ v₂ : Fin s → ℕ}
    (h₁ : EventReach G u₁ v₁) (h₂ : EventReach G u₂ v₂) :
    EventReach G (u₁ + u₂) (v₁ + v₂) :=
  (eventReach_add_right u₂ h₁).trans (eventReach_add v₁ h₂)

private lemma eventReach_nsmul {s n : ℕ} {G : CRN s n} {u v : Fin s → ℕ} (k : ℕ)
    (h : EventReach G u v) : EventReach G (k • u) (k • v) := by
  induction k with
  | zero =>
    simp only [zero_smul]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul]
    exact eventReach_add_add ih h

private lemma eventReach_of_graphPath {s n : ℕ} {G : CRN s n} {i j : Fin n}
    (h : Relation.ReflTransGen G.edge i j) (r : Fin s → ℕ) :
    EventReach G (r + G.Y i) (r + G.Y j) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact ih.tail ⟨r, _, _, hstep, rfl, rfl⟩

private lemma eventReach_symm {s n : ℕ} {G : CRN s n} (hWR : IsWeaklyReversible G)
    {u v : Fin s → ℕ} (h : EventReach G u v) : EventReach G v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨r, i, j, hij, rfl, rfl⟩
    exact (eventReach_of_graphPath (hWR i j hij) r).trans ih

private lemma mem_eventIdeal_of_eventReach {s n : ℕ} {G : CRN s n} {u v : Fin s → ℕ}
    (h : EventReach G u v) : monom u - monom v ∈ eventIdeal G := by
  induction h with
  | refl =>
    rw [sub_self]
    exact (eventIdeal G).zero_mem
  | @tail b c _ hstep ih =>
    have hbc : monom b - monom c ∈ eventIdeal G := by
      rcases hstep with ⟨r, i, j, hij, rfl, rfl⟩
      rw [monom_add, monom_add, ← mul_sub]
      exact (eventIdeal G).mul_mem_left (monom r)
        (Ideal.subset_span ⟨i, j, hij, rfl⟩)
    have hsplit : monom u - monom c = (monom u - monom b) + (monom b - monom c) := by ring
    rw [hsplit]
    exact (eventIdeal G).add_mem ih hbc

/-- Sum of coefficients of `p` over the connected component of `u` in `G_bar`. -/
private noncomputable def compCoeffSum {s n : ℕ} (G : CRN s n) (u : Fin s → ℕ)
    (p : MvPolynomial (Fin s) ℝ) : ℝ :=
  open Classical in
  ∑ e ∈ p.support, if EventReach G u (fun i => e i) then MvPolynomial.coeff e p else 0

private lemma compCoeffSum_zero {s n : ℕ} (G : CRN s n) (u : Fin s → ℕ) :
    compCoeffSum G u 0 = 0 := by
  classical
  unfold compCoeffSum
  simp

private lemma compCoeffSum_eq_sum_of_subset {s n : ℕ} (G : CRN s n) (u : Fin s → ℕ)
    (p : MvPolynomial (Fin s) ℝ) {S : Finset (Fin s →₀ ℕ)} (hS : p.support ⊆ S) :
    compCoeffSum G u p =
      open Classical in
      ∑ e ∈ S, if EventReach G u (fun i => e i) then MvPolynomial.coeff e p else 0 := by
  classical
  unfold compCoeffSum
  refine Finset.sum_subset hS fun e _ henot => ?_
  have hc : MvPolynomial.coeff e p = 0 := MvPolynomial.notMem_support_iff.mp henot
  simp [hc]

private lemma compCoeffSum_add {s n : ℕ} (G : CRN s n) (u : Fin s → ℕ)
    (p q : MvPolynomial (Fin s) ℝ) :
    compCoeffSum G u (p + q) = compCoeffSum G u p + compCoeffSum G u q := by
  classical
  let S := p.support ∪ q.support
  have h1 : (p + q).support ⊆ S := MvPolynomial.support_add
  rw [compCoeffSum_eq_sum_of_subset G u (p + q) h1,
      compCoeffSum_eq_sum_of_subset G u p Finset.subset_union_left,
      compCoeffSum_eq_sum_of_subset G u q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.coeff_add]
  split_ifs <;> ring

private lemma compCoeffSum_sub {s n : ℕ} (G : CRN s n) (u : Fin s → ℕ)
    (p q : MvPolynomial (Fin s) ℝ) :
    compCoeffSum G u (p - q) = compCoeffSum G u p - compCoeffSum G u q := by
  have h := compCoeffSum_add G u (p - q) q
  rw [sub_add_cancel] at h
  linarith

private lemma compCoeffSum_monomial {s n : ℕ} (G : CRN s n) (u : Fin s → ℕ)
    (e : Fin s →₀ ℕ) (c : ℝ) :
    compCoeffSum G u (MvPolynomial.monomial e c) =
      open Classical in if EventReach G u (fun i => e i) then c else 0 := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [compCoeffSum_zero]
  · unfold compCoeffSum
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp

private lemma compCoeffSum_monom {s n : ℕ} (G : CRN s n) (u v : Fin s → ℕ) :
    compCoeffSum G u (monom v) =
      open Classical in if EventReach G u v then 1 else 0 := by
  unfold monom
  rw [compCoeffSum_monomial]
  rfl

private lemma compCoeffSum_mul_gen {s n : ℕ} (G : CRN s n) (hWR : IsWeaklyReversible G)
    (u : Fin s → ℕ) {i j : Fin n} (hij : G.edge i j) (q : MvPolynomial (Fin s) ℝ) :
    compCoeffSum G u (q * (monom (G.Y i) - monom (G.Y j))) = 0 := by
  classical
  refine MvPolynomial.induction_on' (p := q) ?_ ?_
  · intro e c
    rw [mul_sub]
    unfold monom
    rw [MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one]
    rw [compCoeffSum_sub, compCoeffSum_monomial, compCoeffSum_monomial]
    have hedge : EventEdge G ((fun k => e k) + G.Y i) ((fun k => e k) + G.Y j) :=
      ⟨fun k => e k, i, j, hij, rfl, rfl⟩
    have hiff :
        EventReach G u (fun k => (e + toExp (G.Y i)) k) ↔
        EventReach G u (fun k => (e + toExp (G.Y j)) k) := by
      have hi : (fun k => (e + toExp (G.Y i)) k) = (fun k => e k) + G.Y i := rfl
      have hj : (fun k => (e + toExp (G.Y j)) k) = (fun k => e k) + G.Y j := rfl
      rw [hi, hj]
      exact ⟨fun h => h.tail hedge,
             fun h => h.trans (eventReach_symm hWR (Relation.ReflTransGen.single hedge))⟩
    rw [if_congr hiff rfl rfl, sub_self]
  · intro p₁ p₂ hp₁ hp₂
    rw [add_mul, compCoeffSum_add, hp₁, hp₂, add_zero]

private lemma compCoeffSum_mul_mem_eventIdeal {s n : ℕ} (G : CRN s n) (hWR : IsWeaklyReversible G)
    (u : Fin s → ℕ) {p : MvPolynomial (Fin s) ℝ} (hp : p ∈ eventIdeal G) :
    ∀ q : MvPolynomial (Fin s) ℝ, compCoeffSum G u (q * p) = 0 := by
  unfold eventIdeal at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨i, j, hij, rfl⟩ q
    exact compCoeffSum_mul_gen G hWR u hij q
  · intro q
    rw [mul_zero]
    exact compCoeffSum_zero G u
  · intro x y _ _ hx hy q
    rw [mul_add, compCoeffSum_add, hx q, hy q, add_zero]
  · intro c x _ hx q
    rw [smul_eq_mul, ← mul_assoc]
    exact hx (q * c)

private lemma compCoeffSum_eq_zero_of_mem {s n : ℕ} (G : CRN s n) (hWR : IsWeaklyReversible G)
    (u : Fin s → ℕ) {p : MvPolynomial (Fin s) ℝ} (hp : p ∈ eventIdeal G) :
    compCoeffSum G u p = 0 := by
  simpa using compCoeffSum_mul_mem_eventIdeal G hWR u hp 1

/-- Lemma 3.1 (`lem:evtgraph`, L252-L264): `M - N ∈ (E_G) ↔ EventReach G M N`. -/
private theorem lem_evtgraph {s n : ℕ} (G : CRN s n) (hWR : IsWeaklyReversible G)
    (M N : Fin s → ℕ) : monom M - monom N ∈ eventIdeal G ↔ EventReach G M N := by
  constructor
  · intro hmem
    classical
    have h0 := compCoeffSum_eq_zero_of_mem G hWR M hmem
    rw [compCoeffSum_sub, compCoeffSum_monom, compCoeffSum_monom] at h0
    have hrefl : EventReach G M M := Relation.ReflTransGen.refl
    simp only [hrefl, ↓reduceIte] at h0
    by_contra hnr
    simp only [hnr, ↓reduceIte] at h0
    norm_num at h0
  · exact mem_eventIdeal_of_eventReach

private lemma compCoeffSum_eq_sum_support {s n : ℕ} (G : CRN s n) (u : Fin s → ℕ)
    (p : MvPolynomial (Fin s) ℝ) :
    compCoeffSum G u p =
      open Classical in
      ∑ e ∈ p.support, if EventReach G u (fun i => e i) then MvPolynomial.coeff e p else 0 :=
  rfl

private lemma mem_eventIdeal_of_compCoeffSum_zero {s n : ℕ} (G : CRN s n)
    (hWR : IsWeaklyReversible G) :
    ∀ (m : ℕ) (p : MvPolynomial (Fin s) ℝ), p.support.card ≤ m →
      (∀ u : Fin s → ℕ, compCoeffSum G u p = 0) → p ∈ eventIdeal G := by
  classical
  intro m
  induction m with
  | zero =>
    intro p hcard _
    have hempty : p.support = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hp0 : p = 0 := MvPolynomial.support_eq_empty.mp hempty
    rw [hp0]
    exact (eventIdeal G).zero_mem
  | succ m ih =>
    intro p hcard hzero
    by_cases hempty : p.support = ∅
    · rw [MvPolynomial.support_eq_empty.mp hempty]
      exact (eventIdeal G).zero_mem
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let u₀ : Fin s → ℕ := fun i => e₀ i
      let S₀ : Finset (Fin s →₀ ℕ) :=
        p.support.filter (fun e => EventReach G u₀ (fun i => e i))
      have he₀S₀ : e₀ ∈ S₀ := Finset.mem_filter.mpr ⟨he₀, Relation.ReflTransGen.refl⟩
      let p₀ : MvPolynomial (Fin s) ℝ :=
        ∑ e ∈ S₀, MvPolynomial.monomial e (MvPolynomial.coeff e p)
      let p₁ : MvPolynomial (Fin s) ℝ := p - p₀
      have hp₀_mem : p₀ ∈ eventIdeal G := by
        have hsum0 : ∑ e ∈ S₀, MvPolynomial.coeff e p = 0 := by
          have hz := hzero u₀
          rw [compCoeffSum_eq_sum_support] at hz
          rw [← Finset.sum_filter] at hz
          exact hz
        have hp₀_eq : p₀ = ∑ e ∈ S₀,
            MvPolynomial.C (MvPolynomial.coeff e p) *
              (monom (fun i => e i) - monom u₀) := by
          have hsub :
              (∑ e ∈ S₀, MvPolynomial.C (MvPolynomial.coeff e p) *
                (monom (fun i => e i) - monom u₀)) =
              (∑ e ∈ S₀, MvPolynomial.C (MvPolynomial.coeff e p) * monom (fun i => e i)) -
              (∑ e ∈ S₀, MvPolynomial.C (MvPolynomial.coeff e p) * monom u₀) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            ring
          rw [hsub, ← Finset.sum_mul, ← map_sum, hsum0, map_zero, zero_mul, sub_zero]
          refine Finset.sum_congr rfl fun e _ => ?_
          unfold monom
          rw [toExp_of_finsupp, MvPolynomial.C_mul_monomial, mul_one]
        rw [hp₀_eq]
        refine (eventIdeal G).sum_mem fun e he => ?_
        have hreach : EventReach G u₀ (fun i => e i) := (Finset.mem_filter.mp he).2
        exact (eventIdeal G).mul_mem_left _
          (mem_eventIdeal_of_eventReach (eventReach_symm hWR hreach))
      have hp₁_supp : p₁.support ⊆ p.support \ S₀ := by
        intro e he
        have hp₁_eq : p₁ = ∑ d ∈ p.support \ S₀,
            MvPolynomial.monomial d (MvPolynomial.coeff d p) := by
          have hfull : p = ∑ d ∈ p.support,
              MvPolynomial.monomial d (MvPolynomial.coeff d p) := MvPolynomial.as_sum p
          have hsplit : p = p₀ + ∑ d ∈ p.support \ S₀,
              MvPolynomial.monomial d (MvPolynomial.coeff d p) := by
            conv_lhs => rw [hfull]
            have hsubS : S₀ ⊆ p.support := Finset.filter_subset _ _
            rw [← Finset.sum_sdiff hsubS, add_comm]
          dsimp [p₁]
          exact sub_eq_of_eq_add' hsplit
        rw [hp₁_eq] at he
        have hcoeff : MvPolynomial.coeff e
            (∑ d ∈ p.support \ S₀, MvPolynomial.monomial d (MvPolynomial.coeff d p)) ≠ 0 :=
          MvPolynomial.mem_support_iff.mp he
        rw [MvPolynomial.coeff_sum] at hcoeff
        by_contra hnot
        apply hcoeff
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [MvPolynomial.coeff_monomial]
        have hne : d ≠ e := fun hde => hnot (hde ▸ hd)
        simp [hne]
      have hcard₁ : p₁.support.card ≤ m := by
        have hsub : p.support \ S₀ ⊂ p.support := by
          rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
          refine ⟨e₀, he₀, ?_⟩
          simp [he₀S₀]
        have hlt := Finset.card_lt_card hsub
        have hle := Finset.card_le_card hp₁_supp
        omega
      have hzero₁ : ∀ u, compCoeffSum G u p₁ = 0 := by
        intro u
        dsimp [p₁]
        rw [compCoeffSum_sub, hzero u, compCoeffSum_eq_zero_of_mem G hWR u hp₀_mem, sub_self]
      have hp₁_mem : p₁ ∈ eventIdeal G := ih p₁ hcard₁ hzero₁
      have hdecomp : p = p₀ + p₁ := by dsimp [p₁]; ring
      rw [hdecomp]
      exact (eventIdeal G).add_mem hp₀_mem hp₁_mem

private lemma eventIdeal_le_saturateByProd {s n : ℕ} (G : CRN s n) :
    eventIdeal G ≤ saturateByProd (eventIdeal G) := by
  intro g hg
  exact ⟨1, Nat.one_pos, (eventIdeal G).mul_mem_left _ hg⟩

private lemma compCoeffSum_mul_monom_cancellative {s n : ℕ} (G : CRN s n)
    (hcancel : ∀ a b : Fin s → ℕ, ∀ w : Fin s → ℕ,
      EventReach G (w + a) (w + b) → EventReach G a b)
    (w u : Fin s → ℕ) (f : MvPolynomial (Fin s) ℝ) :
    compCoeffSum G (w + u) (monom w * f) = compCoeffSum G u f := by
  classical
  refine MvPolynomial.induction_on' (p := f) ?_ ?_
  · intro e c
    unfold monom
    rw [MvPolynomial.monomial_mul, one_mul, compCoeffSum_monomial, compCoeffSum_monomial]
    have hiff : EventReach G (w + u) (fun i => (toExp w + e) i) ↔
        EventReach G u (fun i => e i) := by
      have heq : (fun i => (toExp w + e) i) = w + (fun i => e i) := rfl
      rw [heq]
      exact ⟨hcancel u (fun i => e i) w, eventReach_add w⟩
    exact if_congr hiff rfl rfl
  · intro p₁ p₂ hp₁ hp₂
    rw [mul_add, compCoeffSum_add, compCoeffSum_add, hp₁, hp₂]

/-- Lemma 3.2 (`lem:saturated`, L268-L275): `G` is catalytic iff `(E_G) < (E_G) : (x_1 ... x_s)^∞`. -/
private theorem lem_saturated {s n : ℕ} (G : CRN s n) (hWR : IsWeaklyReversible G) :
    IsCatalytic G ↔ eventIdeal G < saturateByProd (eventIdeal G) := by
  constructor
  · rintro ⟨M, N, hMN, hdiv⟩
    rw [lt_iff_le_and_ne]
    refine ⟨eventIdeal_le_saturateByProd G, ?_⟩
    intro heq
    let g := monomGcd M N
    let M' := monomDivGcd M N
    let N' := monomDivGcd N M
    let k : ℕ := (∑ i : Fin s, g i) + 1
    have hkpos : 0 < k := Nat.succ_pos _
    have hgle : ∀ i : Fin s, g i ≤ k := fun i =>
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        (Nat.le_succ _)
    let rem : Fin s → ℕ := fun i => k - g i
    have hrem : rem + g = k • (fun _ : Fin s => (1 : ℕ)) := by
      funext i
      dsimp [rem]
      have := hgle i
      omega
    have hsat : monom M' - monom N' ∈ saturateByProd (eventIdeal G) := by
      refine ⟨k, hkpos, ?_⟩
      rw [prodAllVars_eq_monom, ← monom_smul, ← hrem, monom_add, mul_assoc, mul_sub]
      rw [← monom_add, ← monom_add, add_comm g M', add_comm g N']
      rw [monomDivGcd_add_gcd M N, show g = monomGcd N M from monomGcd_comm M N,
          monomDivGcd_add_gcd N M]
      exact (eventIdeal G).mul_mem_left (monom rem)
        ((lem_evtgraph G hWR M N).mpr hMN)
    rw [← heq] at hsat
    exact hdiv ((lem_evtgraph G hWR M' N').mp hsat)
  · intro hlt
    by_contra hncat
    have hcancel : ∀ a b w : Fin s → ℕ, EventReach G (w + a) (w + b) → EventReach G a b := by
      intro a b w hreach
      have hdiv : EventReach G (monomDivGcd (w + a) (w + b)) (monomDivGcd (w + b) (w + a)) := by
        by_contra hnot
        exact hncat ⟨w + a, w + b, hreach, hnot⟩
      rw [monomDivGcd_add_left, monomDivGcd_add_left] at hdiv
      have hadd := eventReach_add_right (monomGcd a b) hdiv
      rw [monomDivGcd_add_gcd a b, show monomGcd a b = monomGcd b a from monomGcd_comm a b,
          monomDivGcd_add_gcd b a] at hadd
      exact hadd
    have hle : saturateByProd (eventIdeal G) ≤ eventIdeal G := by
      intro f ⟨k, _, hfk⟩
      rw [prodAllVars_eq_monom, ← monom_smul] at hfk
      refine mem_eventIdeal_of_compCoeffSum_zero G hWR f.support.card f le_rfl ?_
      intro u
      rw [← compCoeffSum_mul_monom_cancellative G hcancel (k • fun _ => 1) u f]
      exact compCoeffSum_eq_zero_of_mem G hWR _ hfk
    exact not_le_of_gt hlt hle

/-! ### Part 2: Example 3.2 Refutation of L272 Single-Edge Saturate Claim -/

private lemma ex32_weaklyReversible : IsWeaklyReversible ex32CRN := by
  intro i j hij
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact Relation.ReflTransGen.single (by simp [ex32CRN])

private lemma ex32_edgeSaturateIdeal_eq :
    edgeSaturateIdeal ex32CRN = eventIdeal ex32CRN := by
  apply le_antisymm
  · unfold edgeSaturateIdeal
    rw [Ideal.span_le]
    rintro _ ⟨u, v, ⟨r, i, j, hij, rfl, rfl⟩, rfl⟩
    rw [monomDivGcd_add_left, monomDivGcd_add_left]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 : monomDivGcd (ex32CRN.Y 1) (ex32CRN.Y 0) = ex32CRN.Y 1 := by
        funext k; fin_cases k <;> rfl
      have h0 : monomDivGcd (ex32CRN.Y 0) (ex32CRN.Y 1) = ex32CRN.Y 0 := by
        funext k; fin_cases k <;> rfl
      rw [h1, h0]
      exact Ideal.subset_span ⟨1, 0, by simp [ex32CRN], rfl⟩
    · have h0 : monomDivGcd (ex32CRN.Y 0) (ex32CRN.Y 1) = ex32CRN.Y 0 := by
        funext k; fin_cases k <;> rfl
      have h1 : monomDivGcd (ex32CRN.Y 1) (ex32CRN.Y 0) = ex32CRN.Y 1 := by
        funext k; fin_cases k <;> rfl
      rw [h0, h1]
      exact Ideal.subset_span ⟨0, 1, by simp [ex32CRN], rfl⟩
    · have h3 : monomDivGcd (ex32CRN.Y 3) (ex32CRN.Y 2) = ex32CRN.Y 3 := by
        funext k; fin_cases k <;> rfl
      have h2 : monomDivGcd (ex32CRN.Y 2) (ex32CRN.Y 3) = ex32CRN.Y 2 := by
        funext k; fin_cases k <;> rfl
      rw [h3, h2]
      exact Ideal.subset_span ⟨3, 2, by simp [ex32CRN], rfl⟩
    · have h2 : monomDivGcd (ex32CRN.Y 2) (ex32CRN.Y 3) = ex32CRN.Y 2 := by
        funext k; fin_cases k <;> rfl
      have h3 : monomDivGcd (ex32CRN.Y 3) (ex32CRN.Y 2) = ex32CRN.Y 3 := by
        funext k; fin_cases k <;> rfl
      rw [h2, h3]
      exact Ideal.subset_span ⟨2, 3, by simp [ex32CRN], rfl⟩
  · unfold eventIdeal
    rw [Ideal.span_le]
    rintro _ ⟨i, j, hij, rfl⟩
    have hedge : EventEdge ex32CRN (ex32CRN.Y j) (ex32CRN.Y i) := by
      refine ⟨0, j, i, ?_, by simp, by simp⟩
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ex32CRN]
    have hdiv :
        monom (monomDivGcd (ex32CRN.Y i) (ex32CRN.Y j)) -
        monom (monomDivGcd (ex32CRN.Y j) (ex32CRN.Y i)) =
        monom (ex32CRN.Y i) - monom (ex32CRN.Y j) := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · congr 2 <;> (funext k; fin_cases k <;> rfl)
    rw [← hdiv]
    exact Ideal.subset_span ⟨ex32CRN.Y j, ex32CRN.Y i, hedge, rfl⟩

theorem solution_event_graph_saturation_and_L272_erratum :
    StatementEventGraphAndSaturation := by
  refine ⟨fun G hWR M N => lem_evtgraph G hWR M N,
          fun G hWR => lem_saturated G hWR, ?_⟩
  refine ⟨ex32_weaklyReversible, ex32_edgeSaturateIdeal_eq, ?_, ?_⟩
  · -- Show `yq - z ∈ saturateByProd (eventIdeal ex32CRN)`
    refine ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one, prodAllVars_eq_monom]
    have hsplit : (fun _ : Fin 5 => (1 : ℕ)) =
        (![0, 1, 1, 1, 1] : Fin 5 → ℕ) + ![1, 0, 0, 0, 0] := by
      funext k; fin_cases k <;> rfl
    rw [hsplit, monom_add, mul_assoc, mul_sub, ← monom_add, ← monom_add]
    have hL : (![1, 0, 0, 0, 0] : Fin 5 → ℕ) + ![0, 1, 0, 1, 0] = ![1, 1, 0, 1, 0] := by
      funext k; fin_cases k <;> rfl
    have hR : (![1, 0, 0, 0, 0] : Fin 5 → ℕ) + ![0, 0, 0, 0, 1] = ![1, 0, 0, 0, 1] := by
      funext k; fin_cases k <;> rfl
    rw [hL, hR]
    apply (eventIdeal ex32CRN).mul_mem_left
    apply mem_eventIdeal_of_eventReach
    have e1 : EventEdge ex32CRN ![1, 1, 0, 1, 0] ![0, 0, 1, 1, 0] := by
      refine ⟨![0, 0, 0, 1, 0], 0, 1, by simp [ex32CRN], ?_, ?_⟩ <;>
        (funext k; fin_cases k <;> rfl)
    have e2 : EventEdge ex32CRN ![0, 0, 1, 1, 0] ![1, 0, 0, 0, 1] := by
      refine ⟨0, 2, 3, by simp [ex32CRN], ?_, ?_⟩ <;>
        (funext k; fin_cases k <;> rfl)
    exact (Relation.ReflTransGen.single e1).tail e2
  · -- Show `yq - z ∉ edgeSaturateIdeal ex32CRN` by evaluating at `(0, 1, 0, 1, 0)`
    rw [ex32_edgeSaturateIdeal_eq]
    intro hmem
    let α : Fin 5 → ℝ := ![0, 1, 0, 1, 0]
    have hα : ∀ i j : Fin 4, ex32CRN.edge i j →
        MvPolynomial.eval α (monom (ex32CRN.Y i)) =
        MvPolynomial.eval α (monom (ex32CRN.Y j)) := by
      intro i j hij
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [eval_monom, eval_monom]
        simp [α, ex32CRN, Fin.prod_univ_five]
    have h0 := eval_mem_eventIdeal_eq_zero ex32CRN α hα hmem
    rw [map_sub, eval_monom, eval_monom] at h0
    simp [α, Fin.prod_univ_five] at h0

/-! ### Part 3: Siphons, Weak-Reversibility Invariance, Lemma 4.4 (`lem:linal`) & Lemma 4.5 -/

private lemma stoichSubspace_undirected {s n : ℕ} (G : CRN s n) :
    stoichSubspace (undirectedCRN G) = stoichSubspace G := by
  apply le_antisymm
  · unfold stoichSubspace
    rw [Submodule.span_le]
    rintro _ ⟨i, j, hij | hji, rfl⟩
    · exact Submodule.subset_span ⟨i, j, hij, rfl⟩
    · have hneg : (fun k => (G.Y j k : ℝ) - (G.Y i k : ℝ)) =
          -(fun k => (G.Y i k : ℝ) - (G.Y j k : ℝ)) := by
        funext k; simp
      change (fun k => (G.Y j k : ℝ) - (G.Y i k : ℝ)) ∈ stoichSubspace G
      rw [hneg]
      exact (stoichSubspace G).neg_mem (Submodule.subset_span ⟨j, i, hji, rfl⟩)
  · unfold stoichSubspace
    apply Submodule.span_mono
    rintro _ ⟨i, j, hij, rfl⟩
    exact ⟨i, j, Or.inl hij, rfl⟩

private lemma siphon_backward_path {s n : ℕ} {G : CRN s n} {Z : Finset (Fin s)}
    (hS : IsSiphon G Z) {u v : Fin n} (hpath : Relation.ReflTransGen G.edge u v) :
    (∃ k ∈ Z, 0 < G.Y v k) → (∃ l ∈ Z, 0 < G.Y u l) := by
  induction hpath with
  | refl => exact id
  | tail _ hstep ih => exact fun hv => ih (hS.2 _ _ hstep hv)

private lemma lem_samesiphons {s n : ℕ} (G : CRN s n) (hWR : IsWeaklyReversible G)
    (Z : Finset (Fin s)) :
    (IsSiphon G Z ↔ IsSiphon (undirectedCRN G) Z) ∧
    (IsCriticalSiphon G Z ↔ IsCriticalSiphon (undirectedCRN G) Z) := by
  have hS : IsSiphon G Z ↔ IsSiphon (undirectedCRN G) Z := by
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      intro i j hij hprod
      rcases hij with hij | hji
      · exact h.2 i j hij hprod
      · exact siphon_backward_path h (hWR j i hji) hprod
    · intro h
      exact ⟨h.1, fun i j hij => h.2 i j (Or.inl hij)⟩
  refine ⟨hS, ?_⟩
  unfold IsCriticalSiphon
  rw [hS, stoichSubspace_undirected]

private lemma lem_linal {s : ℕ} (S : Submodule ℝ (Fin s → ℝ)) (b z : Fin s → ℝ)
    (hb : ∀ i, 0 < b i) (hz : ∀ i, 0 ≤ z i) (hzb : z - b ∈ S) :
    let α : Fin s → ℝ := fun i => if 0 < z i then 1 else 0
    IntersectsPosOrthant S α := by
  intro α
  let M : ℝ := ∑ i : Fin s, |b i - z i|
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  let lam : ℝ := 1 / (2 * (M + 1))
  have hlam_pos : 0 < lam := by positivity
  let d : Fin s → ℝ := fun i => α i + lam * (b i - z i)
  refine ⟨d, ?_, ?_⟩
  · intro i
    by_cases hzi : 0 < z i
    · have hαi : α i = 1 := if_pos hzi
      have habs : |b i - z i| ≤ M :=
        Finset.single_le_sum (fun j _ => abs_nonneg (b j - z j)) (Finset.mem_univ i)
      have hbound : |lam * (b i - z i)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hlam_pos]
        dsimp [lam]
        rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]
        linarith
      have hlow : -(1 / 2 : ℝ) ≤ lam * (b i - z i) := (abs_le.mp hbound).1
      dsimp [d]
      linarith
    · have hαi : α i = 0 := if_neg hzi
      have hzi0 : z i = 0 := le_antisymm (not_lt.mp hzi) (hz i)
      dsimp [d]
      rw [hαi, hzi0, zero_add, sub_zero]
      exact mul_pos hlam_pos (hb i)
  · have hd : d - α = (-lam) • (z - b) := by
      funext i
      dsimp [d]
      ring
    rw [hd]
    exact S.smul_mem (-lam) hzb

private lemma eval_indicator_monom {s : ℕ} (Z : Finset (Fin s)) (v : Fin s → ℕ) :
    let α : Fin s → ℝ := fun i => if i ∈ Z then 0 else 1
    MvPolynomial.eval α (monom v) =
      open Classical in if (∃ k ∈ Z, 0 < v k) then 0 else 1 := by
  classical
  intro α
  rw [eval_monom]
  by_cases h : ∃ k ∈ Z, 0 < v k
  · rw [if_pos h]
    rcases h with ⟨k, hkZ, hvk⟩
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp [α, hkZ, zero_pow (Nat.ne_of_gt hvk)]
  · rw [if_neg h]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hiZ : i ∈ Z
    · have hvi : v i = 0 := by
        by_contra hne
        exact h ⟨i, hiZ, Nat.pos_of_ne_zero hne⟩
      simp [hvi]
    · simp [α, hiZ]

private lemma lem_relsiph {s n : ℕ} (G : CRN s n) (hWR : IsWeaklyReversible G)
    (Z : Finset (Fin s)) :
    (IsSiphon G Z ↔ ∃ α, IsSiphonPoint G Z α) ∧
    (IsCriticalSiphon G Z ↔ ∃ α, IsCriticalSiphonPoint G Z α) := by
  have hS_iff : IsSiphon G Z ↔ ∃ α, IsSiphonPoint G Z α := by
    constructor
    · intro hS
      have hSU : IsSiphon (undirectedCRN G) Z := (lem_samesiphons G hWR Z).1.mp hS
      let α : Fin s → ℝ := fun i => if i ∈ Z then 0 else 1
      refine ⟨α, hS.1, fun k => by by_cases hk : k ∈ Z <;> simp [α, hk], ?_, ?_⟩
      · intro p hp
        refine eval_mem_eventIdeal_eq_zero G α ?_ hp
        intro i j hij
        rw [eval_indicator_monom Z (G.Y i), eval_indicator_monom Z (G.Y j)]
        have hiff : (∃ k ∈ Z, 0 < G.Y i k) ↔ (∃ k ∈ Z, 0 < G.Y j k) :=
          ⟨hSU.2 j i (Or.inr hij), hS.2 i j hij⟩
        simp [hiff]
      · intro k
        by_cases hk : k ∈ Z <;> simp [α, hk]
    · rintro ⟨α, hZne, _, hvar, hzero⟩
      refine ⟨hZne, fun i j hij ⟨k, hkZ, hjk⟩ => ?_⟩
      have hgen : monom (G.Y i) - monom (G.Y j) ∈ eventIdeal G :=
        Ideal.subset_span ⟨i, j, hij, rfl⟩
      have hev := hvar _ hgen
      rw [map_sub, sub_eq_zero, eval_monom, eval_monom] at hev
      have hαk : α k = 0 := (hzero k).mp hkZ
      have hprodj : (∏ r : Fin s, (α r) ^ (G.Y j r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hαk, zero_pow (Nat.ne_of_gt hjk)])
      rw [hprodj] at hev
      obtain ⟨l, _, hl0⟩ := Finset.prod_eq_zero_iff.mp hev
      have hαl : α l = 0 := by
        by_contra hne
        exact pow_ne_zero (G.Y i l) hne hl0
      have hyl : 0 < G.Y i l := by
        by_contra hle
        have hy0 : G.Y i l = 0 := Nat.eq_zero_of_not_pos hle
        rw [hy0, pow_zero] at hl0
        norm_num at hl0
      exact ⟨l, (hzero l).mpr hαl, hyl⟩
  refine ⟨hS_iff, ?_⟩
  constructor
  · rintro ⟨hS, z, hz0, hzZ, b, hb, hbz⟩
    have hSU : IsSiphon (undirectedCRN G) Z := (lem_samesiphons G hWR Z).1.mp hS
    let α : Fin s → ℝ := fun i => if 0 < z i then 1 else 0
    have hα_eq : α = fun i => if i ∈ Z then 0 else 1 := by
      funext i
      by_cases hiZ : i ∈ Z
      · have hzi : z i = 0 := (hzZ i).mp hiZ
        simp [α, hiZ, hzi]
      · have hzi : 0 < z i := lt_of_le_of_ne (hz0 i) (Ne.symm (mt (hzZ i).mpr hiZ))
        simp [α, hiZ, hzi]
    have hSP : IsSiphonPoint G Z α := by
      rw [hα_eq]
      refine ⟨hS.1, fun k => by by_cases hk : k ∈ Z <;> simp [hk], ?_, ?_⟩
      · intro p hp
        refine eval_mem_eventIdeal_eq_zero G (fun i => if i ∈ Z then 0 else 1) ?_ hp
        intro i j hij
        rw [eval_indicator_monom Z (G.Y i), eval_indicator_monom Z (G.Y j)]
        have hiff : (∃ k ∈ Z, 0 < G.Y i k) ↔ (∃ k ∈ Z, 0 < G.Y j k) :=
          ⟨hSU.2 j i (Or.inr hij), hS.2 i j hij⟩
        simp [hiff]
      · intro k
        by_cases hk : k ∈ Z <;> simp [hk]
    have hzb : z - b ∈ stoichSubspace G := by
      have : z - b = -(b - z) := by abel
      rw [this]
      exact (stoichSubspace G).neg_mem hbz
    exact ⟨α, hSP, lem_linal (stoichSubspace G) b z hb hz0 hzb⟩
  · rintro ⟨α, hSP, hpos⟩
    exact ⟨hS_iff.mpr ⟨α, hSP⟩, α, hSP.2.1, hSP.2.2.2, hpos⟩

theorem solution_siphon_equivalence_and_linal_audit :
    StatementSiphonEquivalenceAndLinalAudit := by
  refine ⟨fun G hWR Z => lem_samesiphons G hWR Z,
          fun S b z hb hz hzb => lem_linal S b z hb hz hzb, ?_,
          fun G hWR Z => lem_relsiph G hWR Z⟩
  dsimp only
  refine ⟨?_, ?_, by norm_num, ?_, by norm_num, by norm_num⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num

/-! ### Part 4: Main Theorem 4.1 (`thm:norelsiph`), Strict Catalysis, & Erratum #4 (L527) -/

private lemma mem_stoichSubspace_finset_sum {s n : ℕ} (G : CRN s n)
    {v : Fin s → ℝ} (hv : v ∈ stoichSubspace G) :
    open Classical in
    let E : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => G.edge p.1 p.2)
    ∃ c : Fin n × Fin n → ℝ,
      ∀ k : Fin s, v k = ∑ p ∈ E, c p * ((G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ)) := by
  classical
  intro E
  unfold stoichSubspace at hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, j, hij, rfl⟩
    refine ⟨fun p => if p = (i, j) then 1 else 0, fun k => ?_⟩
    have hmem : (i, j) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hpne
      simp [hpne]
    · intro hnot
      exact absurd hmem hnot
  · exact ⟨0, fun _ => by simp⟩
  · rintro x y _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, fun k => ?_⟩
    simp only [Pi.add_apply, hc₁ k, hc₂ k, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  · rintro r x _ ⟨c, hc⟩
    refine ⟨fun p => r * c p, fun k => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hc k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring

private lemma eventReach_of_int_stoich_sum {s n : ℕ} (G : CRN s n) (hWR : IsWeaklyReversible G) :
    ∀ (S : Finset (Fin n × Fin n)), (∀ p ∈ S, G.edge p.1 p.2) →
      ∀ (m : Fin n × Fin n → ℤ) (v₀ v₁ : Fin s → ℕ),
        (∀ k : Fin s, (v₁ k : ℤ) - (v₀ k : ℤ) =
          ∑ p ∈ S, m p * ((G.Y p.2 k : ℤ) - (G.Y p.1 k : ℤ))) →
        ∃ W : Fin s → ℕ, EventReach G (W + v₀) (W + v₁) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ v₀ v₁ hdiff
    have heq : v₀ = v₁ := by
      funext k
      have hk := hdiff k
      simp only [Finset.sum_empty] at hk
      omega
    subst heq
    exact ⟨0, Relation.ReflTransGen.refl⟩
  | @insert p S hpS ih =>
    intro hEdges m v₀ v₁ hdiff
    have hpEdge : G.edge p.1 p.2 := hEdges p (Finset.mem_insert_self p S)
    have hSEdges : ∀ q ∈ S, G.edge q.1 q.2 := fun q hq =>
      hEdges q (Finset.mem_insert_of_mem hq)
    let nPos : ℕ := (m p).toNat
    let nNeg : ℕ := (-m p).toNat
    have hm_split : (nPos : ℤ) - (nNeg : ℤ) = m p := by
      dsimp [nPos, nNeg]
      omega
    let v₀' : Fin s → ℕ := v₀ + nPos • G.Y p.2 + nNeg • G.Y p.1
    let v₁' : Fin s → ℕ := v₁ + nPos • G.Y p.1 + nNeg • G.Y p.2
    have hdiff' : ∀ k : Fin s, (v₁' k : ℤ) - (v₀' k : ℤ) =
        ∑ q ∈ S, m q * ((G.Y q.2 k : ℤ) - (G.Y q.1 k : ℤ)) := by
      intro k
      have hk := hdiff k
      rw [Finset.sum_insert hpS] at hk
      have hv1 : (v₁' k : ℤ) =
          (v₁ k : ℤ) + (nPos : ℤ) * (G.Y p.1 k : ℤ) + (nNeg : ℤ) * (G.Y p.2 k : ℤ) := by
        simp [v₁']
      have hv0 : (v₀' k : ℤ) =
          (v₀ k : ℤ) + (nPos : ℤ) * (G.Y p.2 k : ℤ) + (nNeg : ℤ) * (G.Y p.1 k : ℤ) := by
        simp [v₀']
      have hlin :
          ((v₁ k : ℤ) + (nPos : ℤ) * (G.Y p.1 k : ℤ) + (nNeg : ℤ) * (G.Y p.2 k : ℤ)) -
          ((v₀ k : ℤ) + (nPos : ℤ) * (G.Y p.2 k : ℤ) + (nNeg : ℤ) * (G.Y p.1 k : ℤ)) =
          ((v₁ k : ℤ) - (v₀ k : ℤ)) -
            ((nPos : ℤ) - (nNeg : ℤ)) * ((G.Y p.2 k : ℤ) - (G.Y p.1 k : ℤ)) := by ring
      rw [hv1, hv0, hlin, hm_split, hk]
      ring
    obtain ⟨W', hW'⟩ := ih hSEdges m v₀' v₁' hdiff'
    have hfwd : EventReach G (G.Y p.1) (G.Y p.2) :=
      Relation.ReflTransGen.single ⟨0, p.1, p.2, hpEdge, by simp, by simp⟩
    have hbwd : EventReach G (G.Y p.2) (G.Y p.1) := eventReach_symm hWR hfwd
    have hstep : EventReach G (nPos • G.Y p.1 + nNeg • G.Y p.2)
        (nPos • G.Y p.2 + nNeg • G.Y p.1) :=
      eventReach_add_add (eventReach_nsmul nPos hfwd) (eventReach_nsmul nNeg hbwd)
    let W : Fin s → ℕ := W' + nPos • G.Y p.1 + nNeg • G.Y p.2
    refine ⟨W, ?_⟩
    have hL : W + v₀ = (W' + v₀) + (nPos • G.Y p.1 + nNeg • G.Y p.2) := by
      funext k; dsimp [W]; omega
    have hM : (W' + v₀) + (nPos • G.Y p.2 + nNeg • G.Y p.1) = W' + v₀' := by
      funext k; dsimp [v₀']; omega
    have hR : W' + v₁' = W + v₁ := by
      funext k; dsimp [W, v₁']; omega
    rw [hL, ← hR]
    exact (hM ▸ eventReach_add (W' + v₀) hstep).trans hW'

private lemma siphon_support_invariant {s n : ℕ} {G : CRN s n} (hWR : IsWeaklyReversible G)
    {Z : Finset (Fin s)} (hS : IsSiphon G Z) {u v : Fin s → ℕ} (h : EventReach G u v) :
    (∃ k ∈ Z, 0 < u k) ↔ (∃ k ∈ Z, 0 < v k) := by
  have hSU : IsSiphon (undirectedCRN G) Z := (lem_samesiphons G hWR Z).1.mp hS
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with ⟨r, i, j, hij, rfl, rfl⟩
    constructor
    · rintro ⟨k, hkZ, hk⟩
      by_cases hr : 0 < r k
      · exact ⟨k, hkZ, by dsimp; omega⟩
      · have hyi : 0 < G.Y i k := by dsimp at hk; omega
        obtain ⟨l, hlZ, hyl⟩ := hSU.2 j i (Or.inr hij) ⟨k, hkZ, hyi⟩
        dsimp [undirectedCRN] at hyl
        exact ⟨l, hlZ, by dsimp; omega⟩
    · rintro ⟨k, hkZ, hk⟩
      by_cases hr : 0 < r k
      · exact ⟨k, hkZ, by dsimp; omega⟩
      · have hyj : 0 < G.Y j k := by dsimp at hk; omega
        obtain ⟨l, hlZ, hyl⟩ := hS.2 i j hij ⟨k, hkZ, hyj⟩
        exact ⟨l, hlZ, by dsimp; omega⟩

/-- Main Theorem 4.1 (`thm:norelsiph`) + Strict Catalysis Strengthening (L527):
    Every weakly-reversible CRN admitting a critical siphon is strictly catalytic (hence catalytic). -/
private theorem thm_norelsiph_strict {s n : ℕ} (G : CRN s n) (hWR : IsWeaklyReversible G)
    (Z : Finset (Fin s)) (hCS : IsCriticalSiphon G Z) :
    IsStrictlyCatalytic G := by
  classical
  rcases hCS with ⟨hS, z, _, hzZ, b, hb, hbz⟩
  let E : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => G.edge p.1 p.2)
  obtain ⟨c, hc⟩ := mem_stoichSubspace_finset_sum G hbz
  have hZne : Z.Nonempty := hS.1
  let m : ℝ := Z.inf' hZne b
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]
    intro k _
    exact hb k
  have hm_le : ∀ k ∈ Z, m ≤ b k := fun k hk => Finset.inf'_le b hk
  let B : ℝ := (∑ p ∈ E, ∑ k : Fin s, |(G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ)|) + 1
  have hB_pos : 0 < B := by
    have hsum0 : 0 ≤ ∑ p ∈ E, ∑ k : Fin s, |(G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ)| :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    linarith
  have hdelta_pos : 0 < m / (2 * B) := by positivity
  have hrat_ex : ∀ p : Fin n × Fin n, ∃ q : ℚ,
      c p - m / (2 * B) < (q : ℝ) ∧ (q : ℝ) < c p + m / (2 * B) :=
    fun p => exists_rat_btwn (by linarith)
  choose q hq_lo hq_hi using hrat_ex
  have hq_abs : ∀ p, |(q p : ℝ) - c p| < m / (2 * B) := by
    intro p
    rw [abs_lt]
    constructor <;> linarith [hq_lo p, hq_hi p]
  have hq_pos : ∀ k ∈ Z, 0 < ∑ p ∈ E, (q p : ℝ) * ((G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ)) := by
    intro k hkZ
    have hzk : z k = 0 := (hzZ k).mp hkZ
    have hck : ∑ p ∈ E, c p * ((G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ)) = b k := by
      have := hc k
      simp only [Pi.sub_apply, hzk, sub_zero] at this
      exact this.symm
    have herr :
        |∑ p ∈ E, ((q p : ℝ) - c p) * ((G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ))| ≤ m / 2 := by
      calc |∑ p ∈ E, ((q p : ℝ) - c p) * ((G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ))|
          ≤ ∑ p ∈ E, |((q p : ℝ) - c p) * ((G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ p ∈ E, |(q p : ℝ) - c p| * |(G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ)| := by
            refine Finset.sum_congr rfl fun p _ => abs_mul _ _
        _ ≤ ∑ p ∈ E, (m / (2 * B)) * |(G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ)| := by
            refine Finset.sum_le_sum fun p _ =>
              mul_le_mul_of_nonneg_right (le_of_lt (hq_abs p)) (abs_nonneg _)
        _ = (m / (2 * B)) * ∑ p ∈ E, |(G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ)| := by
            rw [← Finset.mul_sum]
        _ ≤ (m / (2 * B)) * B := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hdelta_pos)
            have hle1 : ∑ p ∈ E, |(G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ)| ≤
                ∑ p ∈ E, ∑ j : Fin s, |(G.Y p.2 j : ℝ) - (G.Y p.1 j : ℝ)| :=
              Finset.sum_le_sum fun p _ =>
                Finset.single_le_sum (f := fun j => |(G.Y p.2 j : ℝ) - (G.Y p.1 j : ℝ)|)
                  (fun j _ => abs_nonneg _) (Finset.mem_univ k)
            linarith
        _ = m / 2 := by
            field_simp [ne_of_gt hB_pos]
    have hdiff_eq :
        (∑ p ∈ E, (q p : ℝ) * ((G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ))) - b k =
        ∑ p ∈ E, ((q p : ℝ) - c p) * ((G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ)) := by
      rw [← hck, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hlow := (abs_le.mp herr).1
    have hbk := hm_le k hkZ
    linarith
  let D : ℕ := ∏ p ∈ E, (q p).den
  have hD_pos : 0 < D := Finset.prod_pos fun p _ => (q p).den_pos
  let qQuot : Fin n × Fin n → ℕ := fun p => D / (q p).den
  let mInt : Fin n × Fin n → ℤ := fun p => (q p).num * (qQuot p : ℤ)
  have hmInt_cast : ∀ p ∈ E, (mInt p : ℝ) = (D : ℝ) * (q p : ℝ) := by
    intro p hpE
    have hdvd : (q p).den ∣ D := Finset.dvd_prod_of_mem (fun x => (q x).den) hpE
    have hden_ne : ((q p).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (q p).den_pos)
    have hdiv_cast : (qQuot p : ℝ) * ((q p).den : ℝ) = (D : ℝ) := by
      dsimp [qQuot]
      exact_mod_cast Nat.div_mul_cancel hdvd
    dsimp [mInt]
    rw [Int.cast_mul, Int.cast_natCast, Rat.cast_def, ← mul_div_assoc, eq_div_iff hden_ne]
    calc ((q p).num : ℝ) * (qQuot p : ℝ) * ((q p).den : ℝ)
        = ((q p).num : ℝ) * ((qQuot p : ℝ) * ((q p).den : ℝ)) := by ring
      _ = ((q p).num : ℝ) * (D : ℝ) := by rw [hdiv_cast]
      _ = (D : ℝ) * ((q p).num : ℝ) := by ring
  let u : Fin s → ℤ := fun k => ∑ p ∈ E, mInt p * ((G.Y p.2 k : ℤ) - (G.Y p.1 k : ℤ))
  have hu_pos : ∀ k ∈ Z, 0 < u k := by
    intro k hkZ
    have hreal : (0 : ℝ) < (u k : ℝ) := by
      have hcast : (u k : ℝ) =
          (D : ℝ) * ∑ p ∈ E, (q p : ℝ) * ((G.Y p.2 k : ℝ) - (G.Y p.1 k : ℝ)) := by
        dsimp [u]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hpE => ?_
        rw [hmInt_cast p hpE]
        ring
      rw [hcast]
      exact mul_pos (Nat.cast_pos.mpr hD_pos) (hq_pos k hkZ)
    exact_mod_cast hreal
  let uPos : Fin s → ℕ := fun k => (u k).toNat
  let uNeg : Fin s → ℕ := fun k => (-u k).toNat
  have hu_split : ∀ k : Fin s, (uPos k : ℤ) - (uNeg k : ℤ) = u k := by
    intro k; dsimp [uPos, uNeg]; omega
  obtain ⟨W, hW⟩ := eventReach_of_int_stoich_sum G hWR E
    (fun p hp => (Finset.mem_filter.mp hp).2) mInt uNeg uPos hu_split
  refine ⟨W + uPos, W + uNeg, eventReach_symm hWR hW, ?_⟩
  have hdivP : monomDivGcd (W + uPos) (W + uNeg) = uPos := by
    funext k
    dsimp [monomDivGcd, uPos, uNeg]
    omega
  have hdivN : monomDivGcd (W + uNeg) (W + uPos) = uNeg := by
    funext k
    dsimp [monomDivGcd, uPos, uNeg]
    omega
  rw [hdivP, hdivN]
  intro k hkpos hreach
  have hinv := siphon_support_invariant hWR hS hreach
  obtain ⟨r₀, hr₀Z⟩ := hZne
  have hpos_r₀ : 0 < (k • uPos) r₀ := by
    have hur : 0 < u r₀ := hu_pos r₀ hr₀Z
    have hup : 0 < uPos r₀ := by dsimp [uPos]; omega
    exact Nat.mul_pos hkpos hup
  obtain ⟨r₁, hr₁Z, hneg_r₁⟩ := hinv.mp ⟨r₀, hr₀Z, hpos_r₀⟩
  have hur₁ : 0 < u r₁ := hu_pos r₁ hr₁Z
  have hun : uNeg r₁ = 0 := by dsimp [uNeg]; omega
  simp only [Pi.smul_apply, smul_eq_mul, hun, mul_zero] at hneg_r₁
  omega

private lemma strictlyCatalytic_imp_catalytic {s n : ℕ} {G : CRN s n}
    (h : IsStrictlyCatalytic G) : IsCatalytic G := by
  rcases h with ⟨M, N, hMN, hk⟩
  refine ⟨M, N, hMN, ?_⟩
  simpa using hk 1 Nat.one_pos

private lemma autocatalytic_imp_strictlyCatalytic {s n : ℕ} {G : CRN s n}
    (hWR : IsWeaklyReversible G) (hA : IsAutocatalytic G) :
    IsStrictlyCatalytic G := by
  rcases hA with ⟨i, a, M, N, _, hMi, hmem, hnot⟩
  let U : Fin s → ℕ := a • Pi.single i 1 + M
  let V : Fin s → ℕ := a • Pi.single i 1 + (Pi.single i 1 + N)
  have hUV : EventReach G U V := by
    rw [← lem_evtgraph G hWR U V]
    dsimp [U, V]
    rw [monom_add, monom_add, ← mul_sub]
    exact hmem
  refine ⟨U, V, hUV, ?_⟩
  let g : Fin s → ℕ := monomGcd M N
  have hgcdUV : monomGcd U V = a • Pi.single i 1 + g := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [monomGcd, U, V, g, hMi]
    · simp [monomGcd, U, V, g, Pi.single_eq_of_ne hj]
  have hdivU : monomDivGcd U V + g = M := by
    funext j
    have hg := congrFun hgcdUV j
    dsimp [monomDivGcd, monomGcd] at hg ⊢
    rw [hg]
    by_cases hj : j = i
    · subst hj
      simp [U, g, monomGcd, hMi]
    · simp only [U, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, zero_add]
      dsimp [g, monomGcd]
      omega
  have hdivV : monomDivGcd V U + g = Pi.single i 1 + N := by
    funext j
    have hg := congrFun hgcdUV j
    dsimp [monomDivGcd, monomGcd] at hg ⊢
    rw [min_comm, hg]
    by_cases hj : j = i
    · subst hj
      simp [V, g, monomGcd, hMi]
    · simp only [V, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, zero_add]
      dsimp [g, monomGcd]
      omega
  intro k hkpos hreach
  have hadd := eventReach_add_right (k • g) hreach
  rw [← smul_add, ← smul_add, hdivU, hdivV] at hadd
  exact hnot k hkpos ((lem_evtgraph G hWR _ _).mpr hadd)

/-! #### Example 6.1 (`example4`, L512-L519): Counterexample to L527 and Converse of Theorem 4.1 -/

private lemma ex61_weaklyReversible : IsWeaklyReversible ex61CRN := by
  intro i j hij
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact Relation.ReflTransGen.single (by simp [ex61CRN])

private lemma ex61_y_invariant {u v : Fin 2 → ℕ} (h : EventReach ex61CRN u v) :
    u 1 = v 1 := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rw [ih]
    rcases hstep with ⟨r, i, j, hij, rfl, rfl⟩
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [ex61CRN]

private lemma ex61_zero_y_parity_invariant {u v : Fin 2 → ℕ} (h : EventReach ex61CRN u v) :
    (u 1 = 0 ∧ u 0 % 2 = 0) ↔ (v 1 = 0 ∧ v 0 % 2 = 0) := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with ⟨r, i, j, hij, rfl, rfl⟩
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h00 : ex61CRN.Y 0 0 = 2 := rfl
      have h01 : ex61CRN.Y 0 1 = 0 := rfl
      have h10 : ex61CRN.Y 1 0 = 0 := rfl
      have h11 : ex61CRN.Y 1 1 = 0 := rfl
      simp only [Pi.add_apply, h00, h01, h10, h11]; omega
    · have h00 : ex61CRN.Y 0 0 = 2 := rfl
      have h01 : ex61CRN.Y 0 1 = 0 := rfl
      have h10 : ex61CRN.Y 1 0 = 0 := rfl
      have h11 : ex61CRN.Y 1 1 = 0 := rfl
      simp only [Pi.add_apply, h00, h01, h10, h11]; omega
    · have h20 : ex61CRN.Y 2 0 = 1 := rfl
      have h21 : ex61CRN.Y 2 1 = 1 := rfl
      have h30 : ex61CRN.Y 3 0 = 0 := rfl
      have h31 : ex61CRN.Y 3 1 = 1 := rfl
      simp only [Pi.add_apply, h20, h21, h30, h31]; omega
    · have h20 : ex61CRN.Y 2 0 = 1 := rfl
      have h21 : ex61CRN.Y 2 1 = 1 := rfl
      have h30 : ex61CRN.Y 3 0 = 0 := rfl
      have h31 : ex61CRN.Y 3 1 = 1 := rfl
      simp only [Pi.add_apply, h20, h21, h30, h31]; omega

private lemma ex61_even_to_zero : ∀ m : ℕ, EventReach ex61CRN ![2 * m, 0] ![0, 0] := by
  intro m
  induction m with
  | zero => exact Relation.ReflTransGen.refl
  | succ m ih =>
    have hstep : EventEdge ex61CRN ![2 * (m + 1), 0] ![2 * m, 0] := by
      refine ⟨![2 * m, 0], 0, 1, by simp [ex61CRN], ?_, ?_⟩ <;>
      · funext k; fin_cases k <;> simp [ex61CRN] <;> omega
    exact Relation.ReflTransGen.head hstep ih

theorem solution_main_theorem_strict_catalysis_and_L527_erratum :
    StatementCriticalSiphonCatalysisAndStrictHierarchy := by
  refine ⟨?_, fun _ h => strictlyCatalytic_imp_catalytic h,
          fun _ hWR hA => autocatalytic_imp_strictlyCatalytic hWR hA, ?_⟩
  · intro s n G hWR ⟨Z, hCS⟩
    have hsc := thm_norelsiph_strict G hWR Z hCS
    exact ⟨hsc, strictlyCatalytic_imp_catalytic hsc⟩
  · refine ⟨ex61_weaklyReversible, ?_, ?_, ?_⟩
    · -- Catalytic: `![1, 1] ~ ![0, 1]`, yet `![1, 0] !~ ![0, 0]`
      refine ⟨![1, 1], ![0, 1], ?_, ?_⟩
      · exact Relation.ReflTransGen.single ⟨0, 2, 3, by simp [ex61CRN],
          by funext k; fin_cases k <;> rfl, by funext k; fin_cases k <;> rfl⟩
      · have h1 : monomDivGcd ![1, 1] ![0, 1] = ![1, 0] := by
          funext k; fin_cases k <;> rfl
        have h0 : monomDivGcd ![0, 1] ![1, 1] = ![0, 0] := by
          funext k; fin_cases k <;> rfl
        rw [h1, h0]
        intro hreach
        have hinv := (ex61_zero_y_parity_invariant hreach).mpr ⟨rfl, rfl⟩
        simp at hinv
    · -- NOT strictly catalytic (refutes L527!): `k = 2` connects every `divGcd` pair!
      rintro ⟨M, N, hMN, hk⟩
      have hy : M 1 = N 1 := ex61_y_invariant hMN
      have hM1 : monomDivGcd M N 1 = 0 := by dsimp [monomDivGcd]; omega
      have hN1 : monomDivGcd N M 1 = 0 := by dsimp [monomDivGcd]; omega
      have h2M : 2 • monomDivGcd M N = ![2 * monomDivGcd M N 0, 0] := by
        funext i; fin_cases i <;> simp [hM1]
      have h2N : 2 • monomDivGcd N M = ![2 * monomDivGcd N M 0, 0] := by
        funext i; fin_cases i <;> simp [hN1]
      apply hk 2 (by norm_num)
      rw [h2M, h2N]
      exact (ex61_even_to_zero _).trans (eventReach_symm ex61_weaklyReversible (ex61_even_to_zero _))
    · -- No critical siphons in `ex61CRN`
      intro Z ⟨hS, z, _, hzZ, b, hb, hbz⟩
      have h0not : (0 : Fin 2) ∉ Z := by
        intro h0Z
        obtain ⟨l, _, hyl⟩ := hS.2 1 0 (by simp [ex61CRN]) ⟨0, h0Z, by decide⟩
        fin_cases l <;> simp [ex61CRN] at hyl
      have h1in : (1 : Fin 2) ∈ Z := by
        obtain ⟨k, hkZ⟩ := hS.1
        fin_cases k
        · exact absurd hkZ h0not
        · exact hkZ
      have hstoich1 : ∀ v ∈ stoichSubspace ex61CRN, v 1 = 0 := by
        intro v hv
        unfold stoichSubspace at hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨i, j, hij, rfl⟩
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [ex61CRN]
        · rfl
        · intro x y _ _ hx hy; simp [hx, hy]
        · intro c x _ hx; simp [hx]
      have hb1z1 := hstoich1 (b - z) hbz
      have hz1 : z 1 = 0 := (hzZ 1).mp h1in
      simp only [Pi.sub_apply, hz1, sub_zero] at hb1z1
      linarith [hb 1]

/-! ### Part 5: Section 5 — Atoms, Prime Ideals, Non-Catalysis, and Example 5.1 -/

private lemma lem_primesat {s : ℕ} (I : Ideal (MvPolynomial (Fin s) ℝ))
    (f : MvPolynomial (Fin s) ℝ) (hP : I.IsPrime) (hf : f ∉ I) :
    I = idealSaturation I f := by
  apply le_antisymm
  · intro g hg
    exact ⟨1, Nat.one_pos, I.mul_mem_left _ hg⟩
  · intro g ⟨k, _, hfk⟩
    have hpow : ∀ m : ℕ, f ^ m * g ∈ I → g ∈ I := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro h
        rw [pow_succ', mul_assoc] at h
        rcases hP.mem_or_mem h with hf' | hfg
        · exact absurd hf' hf
        · exact ih hfg
    exact hpow k hfk

private lemma thm_primesat {s n : ℕ} (G : CRN s n) (hWR : IsWeaklyReversible G)
    (hP : (eventIdeal G).IsPrime) :
    ¬ IsCatalytic G ∧ ∀ Z : Finset (Fin s), ¬ IsCriticalSiphon G Z := by
  have hsat : eventIdeal G = saturateByProd (eventIdeal G) :=
    lem_primesat (eventIdeal G) (prodAllVars s) hP (prodAllVars_not_mem_eventIdeal G)
  have hncat : ¬ IsCatalytic G := by
    rw [lem_saturated G hWR, ← hsat]
    exact lt_irrefl _
  refine ⟨hncat, fun Z hCS => hncat (strictlyCatalytic_imp_catalytic
    (thm_norelsiph_strict G hWR Z hCS))⟩

private lemma eventReach_sum {s n : ℕ} {G : CRN s n} {ι : Type*} (S : Finset ι)
    (f g : ι → Fin s → ℕ) (h : ∀ a ∈ S, EventReach G (f a) (g a)) :
    EventReach G (∑ a ∈ S, f a) (∑ a ∈ S, g a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Relation.ReflTransGen.refl
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact eventReach_add_add (h a (Finset.mem_insert_self a S))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma lem_atomicisprime {s n : ℕ} (G : CRN s n) (_hWR : IsWeaklyReversible G)
    (hAtom : IsAtomic G) : (eventIdeal G).IsPrime := by
  classical
  -- Choose for each species `i` the unique atomic monomial in the component of `x_i`
  choose atomRep hatomRep using fun i : Fin s => hAtom (Pi.single i 1)
  let decomp : (Fin s → ℕ) → (Fin s → ℕ) := fun u => ∑ i : Fin s, u i • atomRep i
  have hdecomp_atomic : ∀ u, IsAtomicMonomial G (decomp u) := by
    intro u j hj
    dsimp [decomp] at hj
    rw [Finset.sum_apply] at hj
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hj)
    have hpos : 0 < atomRep i j := by
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hi)
    exact (hatomRep i).1.1 j hpos
  have hdecomp_reach : ∀ u, EventReach G u (decomp u) := by
    intro u
    have hu_eq : u = ∑ i : Fin s, u i • Pi.single i 1 := by
      funext j
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    conv_lhs => rw [hu_eq]
    exact eventReach_sum Finset.univ _ _ fun i _ =>
      eventReach_nsmul (u i) (hatomRep i).1.2
  have hdecomp_eq : ∀ {u v}, EventReach G u v → decomp u = decomp v := by
    intro u v huv
    obtain ⟨a, _, ha_uniq⟩ := hAtom u
    have h1 : decomp u = a := ha_uniq (decomp u) ⟨hdecomp_atomic u, hdecomp_reach u⟩
    have h2 : decomp v = a := ha_uniq (decomp v) ⟨hdecomp_atomic v, huv.trans (hdecomp_reach v)⟩
    rw [h1, h2]
  let D : MvPolynomial (Fin s) ℝ →+* MvPolynomial (Fin s) ℝ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i => monom (atomRep i))
  have hD_monom : ∀ u : Fin s → ℕ, D (monom u) = monom (decomp u) := by
    intro u
    change MvPolynomial.eval₂ MvPolynomial.C (fun i => monom (atomRep i))
        (MvPolynomial.monomial (toExp u) 1) = monom (decomp u)
    rw [MvPolynomial.eval₂_monomial, map_one, one_mul]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    have hprod : ∀ S : Finset (Fin s),
        ∏ i ∈ S, (monom (atomRep i)) ^ (u i) = monom (∑ i ∈ S, u i • atomRep i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [monom_zero]
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, monom_add, ih, monom_smul]
    simpa [toExp_apply, decomp] using hprod Finset.univ
  have hker : eventIdeal G = RingHom.ker D := by
    apply le_antisymm
    · unfold eventIdeal
      rw [Ideal.span_le]
      rintro _ ⟨i, j, hij, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, hD_monom, hD_monom]
      have hreach : EventReach G (G.Y i) (G.Y j) :=
        Relation.ReflTransGen.single ⟨0, i, j, hij, by simp, by simp⟩
      rw [hdecomp_eq hreach, sub_self]
    · intro f hf
      rw [RingHom.mem_ker] at hf
      have hsum : f = ∑ e ∈ f.support,
          MvPolynomial.C (MvPolynomial.coeff e f) * monom (fun i => e i) := by
        conv_lhs => rw [MvPolynomial.as_sum f]
        refine Finset.sum_congr rfl fun e _ => ?_
        unfold monom
        rw [toExp_of_finsupp, MvPolynomial.C_mul_monomial, mul_one]
      have hDf : D f = ∑ e ∈ f.support,
          MvPolynomial.C (MvPolynomial.coeff e f) * monom (decomp (fun i => e i)) := by
        conv_lhs => rw [hsum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [map_mul, hD_monom]
        simp [D]
      have hf_diff : f = ∑ e ∈ f.support,
          MvPolynomial.C (MvPolynomial.coeff e f) *
            (monom (fun i => e i) - monom (decomp (fun i => e i))) := by
        calc f = f - D f := by rw [hf, sub_zero]
          _ = (∑ e ∈ f.support, MvPolynomial.C (MvPolynomial.coeff e f) * monom (fun i => e i)) -
              (∑ e ∈ f.support, MvPolynomial.C (MvPolynomial.coeff e f) *
                monom (decomp (fun i => e i))) := by
            rw [hDf]
            conv_lhs => arg 1; rw [hsum]
          _ = ∑ e ∈ f.support,
                MvPolynomial.C (MvPolynomial.coeff e f) *
                  (monom (fun i => e i) - monom (decomp (fun i => e i))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun e _ => by ring
      rw [hf_diff]
      refine (eventIdeal G).sum_mem fun e _ =>
        (eventIdeal G).mul_mem_left _ (mem_eventIdeal_of_eventReach (hdecomp_reach _))
  rw [hker]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Fin s) ℝ) ∈ RingHom.ker D := htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  · intro a b hab
    rw [RingHom.mem_ker, map_mul, mul_eq_zero] at hab
    exact hab

private lemma ex51_weaklyReversible : IsWeaklyReversible ex51ConstructiveCRN := by
  intro i j hij
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact Relation.ReflTransGen.single (by simp [ex51ConstructiveCRN])

theorem solution_atoms_prime_ideals_and_non_catalysis :
    StatementAtomsPrimeIdealsAndNonCatalysis := by
  refine ⟨fun I f hP hf => lem_primesat I f hP hf,
          fun G hWR hP => thm_primesat G hWR hP, ?_, ?_⟩
  · intro s n G hWR hAtom
    have hP := lem_atomicisprime G hWR hAtom
    exact ⟨hP, thm_primesat G hWR hP⟩
  · refine ⟨ex51_weaklyReversible, ?_, ?_, ?_⟩
    · -- `(E_G)` is NOT prime for `x <-> 2x`
      intro hP
      have hprod : MvPolynomial.X (0 : Fin 1) * (1 - MvPolynomial.X 0) ∈
          eventIdeal ex51ConstructiveCRN := by
        have hgen : monom (ex51ConstructiveCRN.Y 0) - monom (ex51ConstructiveCRN.Y 1) ∈
            eventIdeal ex51ConstructiveCRN :=
          Ideal.subset_span ⟨0, 1, by simp [ex51ConstructiveCRN], rfl⟩
        have heq : MvPolynomial.X (0 : Fin 1) * (1 - MvPolynomial.X 0) =
            monom (ex51ConstructiveCRN.Y 0) - monom (ex51ConstructiveCRN.Y 1) := by
          have hY0 : ex51ConstructiveCRN.Y 0 = Pi.single 0 1 := by
            funext k; fin_cases k; rfl
          have hY1 : ex51ConstructiveCRN.Y 1 = Pi.single 0 1 + Pi.single 0 1 := by
            funext k; fin_cases k; rfl
          rw [hY0, hY1, monom_add, monom_single]
          ring
        rw [heq]
        exact hgen
      rcases hP.mem_or_mem hprod with hx | h1x
      · have h0 := eval_ones_mem_eventIdeal ex51ConstructiveCRN hx
        simp at h0
      · have hα : ∀ i j : Fin 2, ex51ConstructiveCRN.edge i j →
            MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)) (monom (ex51ConstructiveCRN.Y i)) =
            MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)) (monom (ex51ConstructiveCRN.Y j)) := by
          intro i j hij
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · rw [eval_monom, eval_monom]
            simp [ex51ConstructiveCRN]
        have h0 := eval_mem_eventIdeal_eq_zero ex51ConstructiveCRN (fun _ => 0) hα h1x
        simp at h0
    · -- Autocatalytic witness for `x <-> 2x`: `i = 0, a = 1, M = 0, N = 0`
      refine ⟨0, 1, 0, 0, Nat.one_pos, rfl, ?_, ?_⟩
      · have h1 : monom (1 • Pi.single (0 : Fin 1) 1) *
            (monom (0 : Fin 1 → ℕ) - monom (Pi.single 0 1 + 0)) =
            monom (ex51ConstructiveCRN.Y 0) - monom (ex51ConstructiveCRN.Y 1) := by
          rw [mul_sub, ← monom_add, ← monom_add]
          congr 2 <;> (funext k; fin_cases k; rfl)
        rw [h1]
        exact Ideal.subset_span ⟨0, 1, by simp [ex51ConstructiveCRN], rfl⟩
      · intro k hkpos hmem
        have hα : ∀ i j : Fin 2, ex51ConstructiveCRN.edge i j →
            MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)) (monom (ex51ConstructiveCRN.Y i)) =
            MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)) (monom (ex51ConstructiveCRN.Y j)) := by
          intro i j hij
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · rw [eval_monom, eval_monom]
            simp [ex51ConstructiveCRN]
        have h0 := eval_mem_eventIdeal_eq_zero ex51ConstructiveCRN (fun _ => 0) hα hmem
        rw [map_sub, eval_monom, eval_monom] at h0
        simp [zero_pow (Nat.ne_of_gt hkpos)] at h0
    · -- `{0}` is a critical siphon of `x <-> 2x`
      refine ⟨⟨Finset.singleton_nonempty 0, ?_⟩, ![0], ?_, ?_, ![1], ?_, ?_⟩
      · intro i j hij _
        refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · intro k; fin_cases k; norm_num
      · intro k; fin_cases k; simp
      · intro k; fin_cases k; norm_num
      · have hvec : (![1] : Fin 1 → ℝ) - ![0] =
            fun k => (ex51ConstructiveCRN.Y 1 k : ℝ) - (ex51ConstructiveCRN.Y 0 k : ℝ) := by
          funext k; fin_cases k; norm_num [ex51ConstructiveCRN]
        rw [hvec]
        exact Submodule.subset_span ⟨0, 1, by simp [ex51ConstructiveCRN], rfl⟩

/-! ### Part 6: Biochemical Benchmarks & Example 2.1 Mass-Action ODE Erratum #1 (L182) -/

private lemma ex33_weaklyReversible : IsWeaklyReversible ex33CRN := by
  intro i j hij
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact Relation.ReflTransGen.single (by simp [ex33CRN])

private lemma ex33_invariants {u v : Fin 5 → ℕ} (h : EventReach ex33CRN u v) :
    u 0 + u 2 = v 0 + v 2 ∧ u 1 + u 3 = v 1 + v 3 ∧ u 4 = v 4 := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨h02, h13, h4⟩
    rcases hstep with ⟨r, i, j, hij, rfl, rfl⟩
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [ex33CRN, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h02 h13 h4 ⊢
      omega

private lemma ex33_reduce_x : ∀ (a b c d e : ℕ),
    EventReach ex33CRN ![a, b, c, d, e] ![0, b, a + c, d, e] := by
  intro a
  induction a with
  | zero =>
    intro b c d e
    simp only [Nat.zero_add]
    exact Relation.ReflTransGen.refl
  | succ a ih =>
    intro b c d e
    have hstep : EventEdge ex33CRN ![a + 1, b, c, d, e] ![a, b, c + 1, d, e] := by
      refine ⟨![a, b, c, d, e], 0, 1, by simp [ex33CRN], ?_, ?_⟩ <;>
      · funext k; fin_cases k <;> simp [ex33CRN]
    have hrest := ih b (c + 1) d e
    have heq : (![0, b, a + (c + 1), d, e] : Fin 5 → ℕ) = ![0, b, a + 1 + c, d, e] := by
      funext k
      fin_cases k
      · rfl
      · rfl
      · change a + (c + 1) = a + 1 + c; omega
      · rfl
      · rfl
    rw [← heq]
    exact Relation.ReflTransGen.head hstep hrest

private lemma ex33_reduce_y : ∀ (b c d e : ℕ),
    EventReach ex33CRN ![0, b, c, d, e] ![0, 0, c, b + d, e] := by
  intro b
  induction b with
  | zero =>
    intro c d e
    simp only [Nat.zero_add]
    exact Relation.ReflTransGen.refl
  | succ b ih =>
    intro c d e
    have hstep : EventEdge ex33CRN ![0, b + 1, c, d, e] ![0, b, c, d + 1, e] := by
      refine ⟨![0, b, c, d, e], 2, 3, by simp [ex33CRN], ?_, ?_⟩ <;>
      · funext k; fin_cases k <;> simp [ex33CRN]
    have hrest := ih c (d + 1) e
    have heq : (![0, 0, c, b + (d + 1), e] : Fin 5 → ℕ) = ![0, 0, c, b + 1 + d, e] := by
      funext k
      fin_cases k
      · rfl
      · rfl
      · rfl
      · change b + (d + 1) = b + 1 + d; omega
      · rfl
    rw [← heq]
    exact Relation.ReflTransGen.head hstep hrest

private lemma ex33_to_nf (u : Fin 5 → ℕ) :
    EventReach ex33CRN u ![0, 0, u 0 + u 2, u 1 + u 3, u 4] := by
  have hu : u = ![u 0, u 1, u 2, u 3, u 4] := by
    funext k; fin_cases k <;> rfl
  rw [hu]
  exact (ex33_reduce_x (u 0) (u 1) (u 2) (u 3) (u 4)).trans
    (ex33_reduce_y (u 1) (u 0 + u 2) (u 3) (u 4))

private lemma seesaw6_weaklyReversible : IsWeaklyReversible seesaw6CRN := by
  intro i j hij
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact Relation.ReflTransGen.single (by simp [seesaw6CRN])

private lemma seesawAuto5_weaklyReversible : IsWeaklyReversible seesawAuto5CRN := by
  intro i j hij
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact Relation.ReflTransGen.single (by simp [seesawAuto5CRN])

private lemma ex63_weaklyReversible : IsWeaklyReversible ex63CRN := by
  intro i j hij
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact Relation.ReflTransGen.single (by simp [ex63CRN])

theorem solution_biochemical_benchmarks_and_L182_ode_erratum :
    StatementBiochemicalBenchmarksAndODEAudit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Example 2.1 exact mass-action ODE vs printed L182 erratum
    intro k12 k23 k34 k41 x y
    have h0 : ex21ODE k12 k23 k34 k41 x y 0 0 =
        3 * k12 * x * y ^ 2 - 4 * k23 * x ^ 4 + k41 := by
      unfold ex21ODE ex21Psi ex21Ak ex21Y
      simp [Matrix.mul_apply, Fin.sum_univ_four]
      ring
    have h1 : ex21ODE k12 k23 k34 k41 x y 0 1 =
        -2 * k12 * x * y ^ 2 + 3 * k23 * x ^ 4 - 3 * k34 * y ^ 3 + 2 * k41 := by
      unfold ex21ODE ex21Psi ex21Ak ex21Y
      simp [Matrix.mul_apply, Fin.sum_univ_four]
      ring
    have hdiff : ex21ODE k12 k23 k34 k41 x y 0 1 -
        ex21PrintedYdot k12 k23 k34 k41 x y = -2 * k34 * y ^ 3 := by
      rw [h1]
      unfold ex21PrintedYdot
      ring
    refine ⟨h0, h1, hdiff, ?_⟩
    intro hk hy heq
    have hsub : ex21ODE k12 k23 k34 k41 x y 0 1 - ex21PrintedYdot k12 k23 k34 k41 x y = 0 :=
      sub_eq_zero.mpr heq
    rw [hdiff] at hsub
    have hpos : 0 < 2 * k34 * y ^ 3 := by positivity
    linarith
  · -- Example 3.3: weakly-reversible and non-catalytic
    refine ⟨ex33_weaklyReversible, ?_⟩
    rintro ⟨M, N, hMN, hnot⟩
    rcases ex33_invariants hMN with ⟨h02, h13, h4⟩
    have hnf : (![0, 0, monomDivGcd M N 0 + monomDivGcd M N 2,
                  monomDivGcd M N 1 + monomDivGcd M N 3, monomDivGcd M N 4] : Fin 5 → ℕ) =
               ![0, 0, monomDivGcd N M 0 + monomDivGcd N M 2,
                  monomDivGcd N M 1 + monomDivGcd N M 3, monomDivGcd N M 4] := by
      funext k
      fin_cases k <;> simp [monomDivGcd] <;> omega
    apply hnot
    exact (ex33_to_nf (monomDivGcd M N)).trans
      (hnf ▸ eventReach_symm ex33_weaklyReversible (ex33_to_nf (monomDivGcd N M)))
  · -- Example 4.2 (`Seesaw1`): 6-species DNA seesaw gate vs 5-species autocatalytic gate
    have hS6 : IsSiphon seesaw6CRN ({1, 2} : Finset (Fin 6)) := by
      refine ⟨⟨1, by simp⟩, ?_⟩
      intro i j hij _
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨1, by simp, by decide⟩
      · exact ⟨2, by simp, by decide⟩
      · exact ⟨2, by simp, by decide⟩
      · exact ⟨1, by simp, by decide⟩
    refine ⟨seesaw6_weaklyReversible, ?_, hS6, ?_, seesawAuto5_weaklyReversible, ?_, ?_⟩
    · -- `seesaw6CRN` is catalytic: `go*inp*fu -> gi*out*fu -> inp*out*gf`, dividing by `inp`
      refine ⟨![1, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 1], ?_, ?_⟩
      · have e1 : EventEdge seesaw6CRN ![1, 1, 0, 0, 1, 0] ![0, 0, 1, 1, 1, 0] := by
          refine ⟨![0, 0, 0, 0, 1, 0], 0, 1, by simp [seesaw6CRN], ?_, ?_⟩ <;>
            (funext k; fin_cases k <;> rfl)
        have e2 : EventEdge seesaw6CRN ![0, 0, 1, 1, 1, 0] ![0, 1, 0, 1, 0, 1] := by
          refine ⟨![0, 0, 0, 1, 0, 0], 2, 3, by simp [seesaw6CRN], ?_, ?_⟩ <;>
            (funext k; fin_cases k <;> rfl)
        exact (Relation.ReflTransGen.single e1).tail e2
      · have hL : monomDivGcd ![1, 1, 0, 0, 1, 0] ![0, 1, 0, 1, 0, 1] = ![1, 0, 0, 0, 1, 0] := by
          funext k; fin_cases k <;> rfl
        have hR : monomDivGcd ![0, 1, 0, 1, 0, 1] ![1, 1, 0, 0, 1, 0] = ![0, 0, 0, 1, 0, 1] := by
          funext k; fin_cases k <;> rfl
        rw [hL, hR]
        intro hreach
        -- Separated by total `gate:output + gate:input + gate:fuel` or directly by `go*fu` vs `out*gf`
        -- Actually `{1, 2}` has zero on BOTH! Use direct isolated vertex: no complex divides `![1, 0, 0, 0, 1, 0]`!
        rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨w, hedge, _⟩
        · have h0 := congrFun heq 0
          simp at h0
        · rcases hedge with ⟨r, i, j, hij, hu, _⟩
          have h1 := congrFun hu 1
          have h2 := congrFun hu 2
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · simp [seesaw6CRN] at h1 h2
    · -- `{1, 2}` is NOT critical in `seesaw6CRN` (`input + gate:input` conserved)
      rintro ⟨_, z, _, hzZ, b, hb, hbz⟩
      have hcons : ∀ v ∈ stoichSubspace seesaw6CRN, v 1 + v 2 = 0 := by
        intro v hv
        unfold stoichSubspace at hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨i, j, hij, rfl⟩
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · change ((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) = 0; norm_num
          · change ((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) + (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 0; norm_num
          · change ((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) + (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 0; norm_num
          · change ((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) = 0; norm_num
        · simp
        · intro x y _ _ hx hy; simp only [Pi.add_apply]; linarith
        · intro c x _ hx
          simp only [Pi.smul_apply, smul_eq_mul]
          calc c * x 1 + c * x 2 = c * (x 1 + x 2) := by ring
            _ = 0 := by rw [hx, mul_zero]
      have hsum := hcons (b - z) hbz
      have hz1 : z 1 = 0 := (hzZ 1).mp (by simp)
      have hz2 : z 2 = 0 := (hzZ 2).mp (by simp)
      simp only [Pi.sub_apply, hz1, hz2, sub_zero] at hsum
      linarith [hb 1, hb 2]
    · -- `{1, 2}` IS a critical siphon in `seesawAuto5CRN`
      refine ⟨⟨⟨1, by simp⟩, ?_⟩, ![1, 0, 0, 1, 1], ?_, ?_, ![1 / 2, 1 / 4, 1 / 4, 3 / 4, 5 / 4], ?_, ?_⟩
      · intro i j hij _
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨1, by simp, by decide⟩
        · exact ⟨1, by simp, by decide⟩
        · exact ⟨2, by simp, by decide⟩
        · exact ⟨1, by simp, by decide⟩
      · intro k; fin_cases k <;> norm_num
      · intro k; fin_cases k <;> simp
      · intro k; fin_cases k <;> norm_num
      · have hvec : (![1 / 2, 1 / 4, 1 / 4, 3 / 4, 5 / 4] : Fin 5 → ℝ) - ![1, 0, 0, 1, 1] =
            (1 / 2 : ℝ) • (fun k => (seesawAuto5CRN.Y 1 k : ℝ) - (seesawAuto5CRN.Y 0 k : ℝ)) +
            (1 / 4 : ℝ) • (fun k => (seesawAuto5CRN.Y 3 k : ℝ) - (seesawAuto5CRN.Y 2 k : ℝ)) := by
          funext k
          fin_cases k
          · change (1 / 2 : ℝ) - 1 = (1 / 2 : ℝ) * (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) + (1 / 4 : ℝ) * (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)); norm_num
          · change (1 / 4 : ℝ) - 0 = (1 / 2 : ℝ) * (((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) + (1 / 4 : ℝ) * (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)); norm_num
          · change (1 / 4 : ℝ) - 0 = (1 / 2 : ℝ) * (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) + (1 / 4 : ℝ) * (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)); norm_num
          · change (3 / 4 : ℝ) - 1 = (1 / 2 : ℝ) * (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) + (1 / 4 : ℝ) * (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)); norm_num
          · change (5 / 4 : ℝ) - 1 = (1 / 2 : ℝ) * (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) + (1 / 4 : ℝ) * (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)); norm_num
        rw [hvec]
        exact (stoichSubspace seesawAuto5CRN).add_mem
          ((stoichSubspace seesawAuto5CRN).smul_mem _
            (Submodule.subset_span ⟨0, 1, by simp [seesawAuto5CRN], rfl⟩))
          ((stoichSubspace seesawAuto5CRN).smul_mem _
            (Submodule.subset_span ⟨2, 3, by simp [seesawAuto5CRN], rfl⟩))
    · -- `seesawAuto5CRN` is autocatalytic: `i = 1, a = 1, M = ![1, 0, 0, 1, 0], N = ![0, 0, 0, 0, 1]`
      refine ⟨1, 1, ![1, 0, 0, 1, 0], ![0, 0, 0, 0, 1], Nat.one_pos, rfl, ?_, ?_⟩
      · rw [mul_sub, ← monom_add, ← monom_add]
        have hL : 1 • Pi.single (1 : Fin 5) (1 : ℕ) + ![1, 0, 0, 1, 0] = ![1, 1, 0, 1, 0] := by
          funext k; fin_cases k <;> rfl
        have hR : 1 • Pi.single (1 : Fin 5) (1 : ℕ) +
            (Pi.single (1 : Fin 5) (1 : ℕ) + ![0, 0, 0, 0, 1]) = ![0, 2, 0, 0, 1] := by
          funext k; fin_cases k <;> rfl
        rw [hL, hR]
        apply mem_eventIdeal_of_eventReach
        have e1 : EventEdge seesawAuto5CRN ![1, 1, 0, 1, 0] ![0, 1, 1, 1, 0] := by
          refine ⟨![0, 0, 0, 1, 0], 0, 1, by simp [seesawAuto5CRN], ?_, ?_⟩ <;>
            (funext k; fin_cases k <;> rfl)
        have e2 : EventEdge seesawAuto5CRN ![0, 1, 1, 1, 0] ![0, 2, 0, 0, 1] := by
          refine ⟨![0, 1, 0, 0, 0], 2, 3, by simp [seesawAuto5CRN], ?_, ?_⟩ <;>
            (funext k; fin_cases k <;> rfl)
        exact (Relation.ReflTransGen.single e1).tail e2
      · intro k hkpos hmem
        have hN : Pi.single (1 : Fin 5) (1 : ℕ) + ![0, 0, 0, 0, 1] = ![0, 1, 0, 0, 1] := by
          funext j; fin_cases j <;> rfl
        rw [hN] at hmem
        let α : Fin 5 → ℝ := ![1, 0, 0, 1, 1]
        have hα : ∀ i j : Fin 4, seesawAuto5CRN.edge i j →
            MvPolynomial.eval α (monom (seesawAuto5CRN.Y i)) =
            MvPolynomial.eval α (monom (seesawAuto5CRN.Y j)) := by
          intro i j hij
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · rw [eval_monom, eval_monom]
            simp [α, seesawAuto5CRN, Fin.prod_univ_five]
        have h0 := eval_mem_eventIdeal_eq_zero seesawAuto5CRN α hα hmem
        rw [map_sub, eval_monom, eval_monom] at h0
        simp [α, Fin.prod_univ_five, zero_pow (Nat.ne_of_gt hkpos)] at h0
  · -- Example 6.3 (`y <-> 2x, 2y <-> x`): weakly-reversible, critical siphon `{0, 1}`, autocatalytic
    refine ⟨ex63_weaklyReversible, ?_, ?_⟩
    · refine ⟨⟨⟨0, by simp⟩, ?_⟩, ![0, 0], ?_, ?_, ![1, 1], ?_, ?_⟩
      · intro i j hij _
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨1, by simp, by decide⟩
        · exact ⟨0, by simp, by decide⟩
        · exact ⟨1, by simp, by decide⟩
        · exact ⟨0, by simp, by decide⟩
      · intro k; fin_cases k <;> norm_num
      · intro k; fin_cases k <;> simp
      · intro k; fin_cases k <;> norm_num
      · have hvec : (![1, 1] : Fin 2 → ℝ) - ![0, 0] =
            (1 : ℝ) • (fun k => (ex63CRN.Y 1 k : ℝ) - (ex63CRN.Y 0 k : ℝ)) +
            (-1 : ℝ) • (fun k => (ex63CRN.Y 3 k : ℝ) - (ex63CRN.Y 2 k : ℝ)) := by
          funext k
          fin_cases k
          · change (1 : ℝ) - 0 = (1 : ℝ) * (((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) + (-1 : ℝ) * (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)); norm_num
          · change (1 : ℝ) - 0 = (1 : ℝ) * (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) + (-1 : ℝ) * (((0 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)); norm_num
        rw [hvec]
        exact (stoichSubspace ex63CRN).add_mem
          ((stoichSubspace ex63CRN).smul_mem _
            (Submodule.subset_span ⟨0, 1, by simp [ex63CRN], rfl⟩))
          ((stoichSubspace ex63CRN).smul_mem _
            (Submodule.subset_span ⟨2, 3, by simp [ex63CRN], rfl⟩))
    · -- Autocatalytic: `i = 1, a = 1, M = ![0, 0], N = ![0, 2]` (`y(1 - y^3) ∈ (E_G)`, `1 - y^(3k) ∉ (E_G)`)
      refine ⟨1, 1, ![0, 0], ![0, 2], Nat.one_pos, rfl, ?_, ?_⟩
      · rw [mul_sub, ← monom_add, ← monom_add]
        have hL : 1 • Pi.single (1 : Fin 2) (1 : ℕ) + ![0, 0] = ![0, 1] := by
          funext k; fin_cases k <;> rfl
        have hR : 1 • Pi.single (1 : Fin 2) (1 : ℕ) +
            (Pi.single (1 : Fin 2) (1 : ℕ) + ![0, 2]) = ![0, 4] := by
          funext k; fin_cases k <;> rfl
        rw [hL, hR]
        apply mem_eventIdeal_of_eventReach
        have e1 : EventEdge ex63CRN ![0, 1] ![2, 0] := by
          refine ⟨0, 0, 1, by simp [ex63CRN], ?_, ?_⟩ <;> (funext k; fin_cases k <;> rfl)
        have e2 : EventEdge ex63CRN ![2, 0] ![1, 2] := by
          refine ⟨![1, 0], 3, 2, by simp [ex63CRN], ?_, ?_⟩ <;> (funext k; fin_cases k <;> rfl)
        have e3 : EventEdge ex63CRN ![1, 2] ![0, 4] := by
          refine ⟨![0, 2], 3, 2, by simp [ex63CRN], ?_, ?_⟩ <;> (funext k; fin_cases k <;> rfl)
        exact ((Relation.ReflTransGen.single e1).tail e2).tail e3
      · intro k hkpos hmem
        have hN : Pi.single (1 : Fin 2) (1 : ℕ) + ![0, 2] = ![0, 3] := by
          funext j; fin_cases j <;> rfl
        rw [hN] at hmem
        have hα : ∀ i j : Fin 4, ex63CRN.edge i j →
            MvPolynomial.eval (fun _ : Fin 2 => (0 : ℝ)) (monom (ex63CRN.Y i)) =
            MvPolynomial.eval (fun _ : Fin 2 => (0 : ℝ)) (monom (ex63CRN.Y j)) := by
          intro i j hij
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · rw [eval_monom, eval_monom]
            simp [ex63CRN, Fin.prod_univ_two]
        have h0 := eval_mem_eventIdeal_eq_zero ex63CRN (fun _ => 0) hα hmem
        rw [map_sub, eval_monom, eval_monom] at h0
        have h3k : k * 3 ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hkpos) (by decide)
        simp [Fin.prod_univ_two, zero_pow h3k] at h0

end BioProblems.CatalysisReactionNetworks
