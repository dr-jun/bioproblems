import BioProblems.Statements.MassActionPowerLawPersistence

/-!
# Proofs for Persistence and Permanence of Mass-Action and Power-Law Dynamical Systems

Complete machine-checked Lean 4 proofs for Gheorghe Craciun, Fedor Nazarov, and
Casian Pantea (2013), *SIAM Journal on Applied Mathematics* 73(1):305-329
(DOI:10.1137/100812355, arXiv:1010.3050).
-/

namespace BioProblems.MassActionPowerLawPersistence

/-! ### Auxiliary geometric, graph-theoretic, and analytic lemmas -/

private lemma norm2_nonneg (u : ℝ × ℝ) : 0 ≤ norm2 u :=
  Real.sqrt_nonneg _

private lemma norm2_sq (u : ℝ × ℝ) : norm2 u ^ 2 = u.1 ^ 2 + u.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma abs_dot2_le (u v : ℝ × ℝ) : |dot2 u v| ≤ norm2 u * norm2 v := by
  have h1 : dot2 u v ^ 2 ≤ (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
    unfold dot2
    nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
  have h2 : |dot2 u v| ^ 2 ≤ (norm2 u * norm2 v) ^ 2 := by
    rw [sq_abs, mul_pow, norm2_sq, norm2_sq]
    exact h1
  have hnn : 0 ≤ norm2 u * norm2 v := mul_nonneg (norm2_nonneg u) (norm2_nonneg v)
  nlinarith [abs_nonneg (dot2 u v)]

private lemma dot2_le_norm2_mul (u v : ℝ × ℝ) : dot2 u v ≤ norm2 u * norm2 v :=
  le_trans (le_abs_self _) (abs_dot2_le u v)

private lemma neg_norm2_mul_le_dot2 (u v : ℝ × ℝ) : -(norm2 u * norm2 v) ≤ dot2 u v := by
  have h := abs_dot2_le u v
  rw [abs_le] at h
  exact h.1

private lemma mon2_pos {c : ℝ × ℝ} (hc1 : 0 < c.1) (hc2 : 0 < c.2) (p : ℝ × ℝ) :
    0 < mon2 c p := by
  unfold mon2
  exact mul_pos (Real.rpow_pos_of_pos hc1 p.1) (Real.rpow_pos_of_pos hc2 p.2)

private lemma list_sum_nonneg_of_mem {α : Type*} (L : List α) (f : α → ℝ)
    (hf : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf a (by simp)) (ih (fun x hx => hf x (by simp [hx])))

private lemma list_filter_sum_le {α : Type*} (L : List α) (pred : α → Bool) (f : α → ℝ)
    (hf : ∀ x ∈ L, 0 ≤ f x) :
    ((L.filter pred).map f).sum ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have htl : ((tl.filter pred).map f).sum ≤ (tl.map f).sum :=
      ih (fun x hx => hf x (by simp [hx]))
    have ha : 0 ≤ f a := hf a (by simp)
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases pred a <;> simp <;> linarith

private lemma list_filter_sum_add_mem_le {α : Type*} (L : List α) (pred : α → Bool)
    (f : α → ℝ) (x0 : α) (hx0 : x0 ∈ L) (hpred : pred x0 = false)
    (hf : ∀ x ∈ L, 0 ≤ f x) :
    ((L.filter pred).map f).sum + f x0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp at hx0
  | cons a tl ih =>
    simp only [List.mem_cons] at hx0
    rcases hx0 with rfl | hmem
    · simp only [List.filter_cons, hpred, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      have htl := list_filter_sum_le tl pred f (fun x hx => hf x (by simp [hx]))
      linarith
    · have htl := ih hmem (fun x hx => hf x (by simp [hx]))
      have ha : 0 ≤ f a := hf a (by simp)
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases pred a <;> simp <;> linarith

private lemma list_sum_le_sum_of_mem {α : Type*} (L : List α) (f g : α → ℝ)
    (hfg : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hfg a (by simp)) (ih (fun x hx => hfg x (by simp [hx])))

private lemma list_sum_split_filter {α : Type*} (L : List α) (pred : α → Bool) (f : α → ℝ) :
    (L.map f).sum = ((L.filter pred).map f).sum + ((L.filter (fun x => !pred x)).map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases pred a <;> simp <;> linarith

private lemma list_sum_split_mem_nodup {α : Type*} [DecidableEq α] (L : List α) (x0 : α)
    (f : α → ℝ) (hnd : L.Nodup) (hx0 : x0 ∈ L) :
    (L.map f).sum = f x0 + ((L.filter (fun x => decide (x ≠ x0))).map f).sum := by
  induction L with
  | nil => simp at hx0
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hx0
    rcases hx0 with rfl | hmem
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      have hfil : tl.filter (fun x => decide (x ≠ x0)) = tl := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp only [decide_eq_true_eq]
        intro hEq
        exact hnd.1 (hEq ▸ hx)
      rw [hfil]
    · have hne : a ≠ x0 := fun hEq => hnd.1 (hEq ▸ hmem)
      simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true hne, ↓reduceIte]
      have htl := ih hnd.2 hmem
      linarith

private lemma reachable2D_descent_step (R : List Reaction2D) (v a b : ℝ × ℝ)
    (hreach : Reachable2D R a b) (hlt : dot2 a v < dot2 b v) :
    ∃ r ∈ R, isEssential2 r v ∧ dot2 r.src v ≤ dot2 a v := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => linarith
  | head hstep _ ih =>
    rcases hstep with ⟨r, hrR, rfl, rfl⟩
    by_cases hgt : dot2 r.src v < dot2 r.tgt v
    · refine ⟨r, hrR, ?_, le_rfl⟩
      unfold isEssential2 Reaction2D.vec dot2
      intro h0
      unfold dot2 at hgt
      linarith
    · push Not at hgt
      have ⟨r', hr'R, hr'ess, hr'le⟩ := ih (lt_of_le_of_lt hgt hlt)
      exact ⟨r', hr'R, hr'ess, le_trans hr'le hgt⟩

/-! ### Solution 1: Lemma 4.2 (Weakly Reversible => Endotactic) & L688/L808 Audits -/

theorem solution_weakly_reversible_endotactic_and_audits :
    StatementEndotacticWeaklyReversibleAndCollinearAudit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Lemma 4.2 (L804-L809): every weakly reversible network is endotactic
    intro R hwr v _ r0 _ _ hmin r1 hr1 hsrc
    by_contra hneg
    push Not at hneg
    have hlt : dot2 r1.tgt v < dot2 r1.src v := by
      unfold Reaction2D.vec dot2 at hneg
      unfold dot2
      linarith
    have hreach : Reachable2D R r1.tgt r1.src := hwr r1 hr1
    rcases reachable2D_descent_step R v r1.tgt r1.src hreach hlt with ⟨r, hrR, hress, hrle⟩
    have hge : dot2 r0.src v ≤ dot2 r.src v := hmin r hrR hress
    linarith
  · -- Endotactic => Lower-endotactic
    intro R hendo v hv _ _
    exact hendo v hv
  · -- L688 collinear segment erratum audit
    constructor
    · intro v hv r0 hr0 _ hmin r1 hr1 hsrc
      simp only [collinearEndotacticNet, List.mem_cons, List.not_mem_nil, or_false] at hr0 hr1
      rcases hr1 with rfl | rfl
      · -- r1 = (0,0) -> (2,0), vec = (2, 0), dot = 2 * v.1
        by_contra hneg
        push Not at hneg
        have hv1 : v.1 < 0 := by
          unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
        have hess2 : isEssential2 ⟨(1, 0), (0, 0)⟩ v := by
          unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
        have hle := hmin ⟨(1, 0), (0, 0)⟩ (by simp [collinearEndotacticNet]) hess2
        unfold dot2 at hle hsrc; dsimp at hle hsrc
        linarith
      · -- r1 = (1,0) -> (0,0), vec = (-1, 0), dot = -v.1
        by_contra hneg
        push Not at hneg
        have hv1 : 0 < v.1 := by
          unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
        have hess1 : isEssential2 ⟨(0, 0), (2, 0)⟩ v := by
          unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
        have hle := hmin ⟨(0, 0), (2, 0)⟩ (by simp [collinearEndotacticNet]) hess1
        unfold dot2 at hle hsrc; dsimp at hle hsrc
        linarith
    · rintro ⟨t, _, ht1, hEq⟩
      linarith
  · -- L808 strict-interior erratum audit
    have hwr : IsWeaklyReversible parallelWRNet := by
      intro r hr
      simp only [parallelWRNet, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.single ⟨⟨(0, 1), (0, 0)⟩, by simp [parallelWRNet], rfl, rfl⟩
      · exact Relation.ReflTransGen.single ⟨⟨(0, 0), (0, 1)⟩, by simp [parallelWRNet], rfl, rfl⟩
      · exact Relation.ReflTransGen.single ⟨⟨(1, 0), (0, 0)⟩, by simp [parallelWRNet], rfl, rfl⟩
      · exact Relation.ReflTransGen.single ⟨⟨(0, 0), (1, 0)⟩, by simp [parallelWRNet], rfl, rfl⟩
    refine ⟨hwr, ?_, ?_⟩
    · intro v _ r0 _ _ hmin r1 hr1 hsrc
      by_contra hneg
      push Not at hneg
      have hlt : dot2 r1.tgt v < dot2 r1.src v := by
        unfold Reaction2D.vec dot2 at hneg; unfold dot2; linarith
      rcases reachable2D_descent_step parallelWRNet v r1.tgt r1.src (hwr r1 hr1) hlt with
        ⟨r, hrR, hress, hrle⟩
      have hge := hmin r hrR hress
      linarith
    · unfold Reaction2D.vec dot2; norm_num

/-! ### Solution 2: Lemma 5.1, Theorem 5.2 Drift, and L1090 / L1138-L1144 Errata Audits -/

private lemma lemma51_core (R : List Reaction2D) (r0 : Reaction2D) (v c : ℝ × ℝ) (eta : ℝ)
    (kappa : Reaction2D → ℝ) (pred : Reaction2D → Bool)
    (hr0 : r0 ∈ R) (hpred : pred r0 = false)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hc1 : 0 < c.1) (hc2 : 0 < c.2)
    (hdot : 0 < dot2 r0.vec v)
    (hkap : ∀ r ∈ R, eta < kappa r ∧ kappa r < 1 / eta)
    (hmon : ∀ r ∈ R.filter pred, mon2 c r.src < lemma51Delta R r0 v eta * mon2 c r0.src) :
    0 < lemma51Delta R r0 v eta ∧ lemma51Delta R r0 v eta < 1 ∧
    0 < kappa r0 * mon2 c r0.src * dot2 r0.vec v +
      ((R.filter pred).map (fun r => kappa r * mon2 c r.src * dot2 r.vec v)).sum := by
  have hcs0 : dot2 r0.vec v ≤ norm2 r0.vec * norm2 v := dot2_le_norm2_mul r0.vec v
  have hnorm_v_pos : 0 < norm2 v := by
    by_contra hle
    push Not at hle
    have hv0 : norm2 v = 0 := le_antisymm hle (norm2_nonneg v)
    rw [hv0, mul_zero] at hcs0
    linarith
  have hnorm_r0_pos : 0 < norm2 r0.vec := by
    by_contra hle
    push Not at hle
    have hr00 : norm2 r0.vec = 0 := le_antisymm hle (norm2_nonneg r0.vec)
    rw [hr00, zero_mul] at hcs0
    linarith
  have hsum_split :
      ((R.filter pred).map (fun r => norm2 r.vec)).sum + norm2 r0.vec ≤ reactionNormSum R :=
    list_filter_sum_add_mem_le R pred (fun r => norm2 r.vec) r0 hr0 hpred
      (fun r _ => norm2_nonneg r.vec)
  have hfil_nn : 0 ≤ ((R.filter pred).map (fun r => norm2 r.vec)).sum :=
    list_sum_nonneg_of_mem _ _ (fun r _ => norm2_nonneg r.vec)
  have hsum_pos : 0 < reactionNormSum R := by linarith
  have hden_pos : 0 < norm2 v * reactionNormSum R := mul_pos hnorm_v_pos hsum_pos
  have hdelta_pos : 0 < lemma51Delta R r0 v eta := by
    unfold lemma51Delta
    exact div_pos (mul_pos (sq_pos_of_pos heta0) hdot) hden_pos
  have hdelta_lt1 : lemma51Delta R r0 v eta < 1 := by
    unfold lemma51Delta
    rw [div_lt_one hden_pos]
    have h1 : dot2 r0.vec v ≤ norm2 v * reactionNormSum R := by
      have hle : norm2 r0.vec ≤ reactionNormSum R := by linarith
      nlinarith
    have heta_sq_lt1 : eta ^ 2 < 1 := by nlinarith
    nlinarith
  refine ⟨hdelta_pos, hdelta_lt1, ?_⟩
  set delta := lemma51Delta R r0 v eta
  have hm0_pos : 0 < mon2 c r0.src := mon2_pos hc1 hc2 r0.src
  have hterm_ge : ∀ r ∈ R.filter pred,
      -(delta * (norm2 v / eta) * mon2 c r0.src * norm2 r.vec) ≤
        kappa r * mon2 c r.src * dot2 r.vec v := by
    intro r hr
    have hrR : r ∈ R := (List.mem_filter.mp hr).1
    have hkr_lt : kappa r < 1 / eta := (hkap r hrR).2
    have hkr_pos : 0 < kappa r := lt_trans heta0 (hkap r hrR).1
    have hmr_pos : 0 < mon2 c r.src := mon2_pos hc1 hc2 r.src
    have hmr_lt : mon2 c r.src < delta * mon2 c r0.src := hmon r hr
    have hkm_le : kappa r * mon2 c r.src ≤ (1 / eta) * (delta * mon2 c r0.src) :=
      le_of_lt (mul_lt_mul'' hkr_lt hmr_lt (le_of_lt hkr_pos) (le_of_lt hmr_pos))
    have hdot_ge : -(norm2 r.vec * norm2 v) ≤ dot2 r.vec v := neg_norm2_mul_le_dot2 r.vec v
    have hprod_ge : -(kappa r * mon2 c r.src * (norm2 r.vec * norm2 v)) ≤
        kappa r * mon2 c r.src * dot2 r.vec v := by
      nlinarith [mul_pos hkr_pos hmr_pos]
    have hnn_nv : 0 ≤ norm2 r.vec * norm2 v := mul_nonneg (norm2_nonneg r.vec) (norm2_nonneg v)
    have hmul_le : kappa r * mon2 c r.src * (norm2 r.vec * norm2 v) ≤
        (1 / eta) * (delta * mon2 c r0.src) * (norm2 r.vec * norm2 v) :=
      mul_le_mul_of_nonneg_right hkm_le hnn_nv
    have heq : (1 / eta) * (delta * mon2 c r0.src) * (norm2 r.vec * norm2 v) =
        delta * (norm2 v / eta) * mon2 c r0.src * norm2 r.vec := by ring
    linarith
  have hsum_ge :
      ((R.filter pred).map (fun r => -(delta * (norm2 v / eta) * mon2 c r0.src * norm2 r.vec))).sum ≤
        ((R.filter pred).map (fun r => kappa r * mon2 c r.src * dot2 r.vec v)).sum :=
    list_sum_le_sum_of_mem _ _ _ hterm_ge
  have hfactor : ∀ (L : List Reaction2D) (C : ℝ),
      (L.map (fun r => -(C * norm2 r.vec))).sum = -C * (L.map (fun r => norm2 r.vec)).sum := by
    intro L C
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [hfactor] at hsum_ge
  have hC_pos : 0 < delta * (norm2 v / eta) * mon2 c r0.src :=
    mul_pos (mul_pos hdelta_pos (div_pos hnorm_v_pos heta0)) hm0_pos
  have hbound_le :
      delta * (norm2 v / eta) * mon2 c r0.src * ((R.filter pred).map (fun r => norm2 r.vec)).sum ≤
        delta * (norm2 v / eta) * mon2 c r0.src * reactionNormSum R := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hC_pos)
    linarith
  have hcancel :
      delta * (norm2 v / eta) * mon2 c r0.src * reactionNormSum R =
        eta * mon2 c r0.src * dot2 r0.vec v := by
    dsimp only [delta, lemma51Delta]
    have hne_eta : eta ≠ 0 := ne_of_gt heta0
    have hne_v : norm2 v ≠ 0 := ne_of_gt hnorm_v_pos
    have hne_sum : reactionNormSum R ≠ 0 := ne_of_gt hsum_pos
    field_simp [hne_eta, hne_v, hne_sum]
  have hlead : eta * mon2 c r0.src * dot2 r0.vec v < kappa r0 * mon2 c r0.src * dot2 r0.vec v := by
    have hk0 : eta < kappa r0 := (hkap r0 hr0).1
    nlinarith [mul_pos hm0_pos hdot]
  linarith

private lemma isEndotactic_diagErratumNet : IsEndotactic diagErratumNet := by
  intro v hv r0 _ _ hmin r1 hr1 hsrc
  simp only [diagErratumNet, List.mem_cons, List.not_mem_nil, or_false] at hr1
  rcases hr1 with rfl | rfl | rfl | rfl
  · -- r1 = (0,0) -> (1,0), vec = (1,0)
    by_contra hneg; push Not at hneg
    have hv1 : v.1 < 0 := by unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
    by_cases hv2 : v.2 ≤ 0
    · have hess : isEssential2 ⟨(10, 1), (9, 1)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(10, 1), (9, 1)⟩ (by simp [diagErratumNet]) hess
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
    · push Not at hv2
      have hess : isEssential2 ⟨(10, 0), (10, 1)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(10, 0), (10, 1)⟩ (by simp [diagErratumNet]) hess
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
  · -- r1 = (10,0) -> (10,1), vec = (0,1)
    by_contra hneg; push Not at hneg
    have hv2 : v.2 < 0 := by unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
    by_cases hv1 : 0 ≤ v.1
    · have hess : isEssential2 ⟨(0, 1), (0, 0)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(0, 1), (0, 0)⟩ (by simp [diagErratumNet]) hess
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
    · push Not at hv1
      have hess : isEssential2 ⟨(10, 1), (9, 1)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(10, 1), (9, 1)⟩ (by simp [diagErratumNet]) hess
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
  · -- r1 = (10,1) -> (9,1), vec = (-1,0)
    by_contra hneg; push Not at hneg
    have hv1 : 0 < v.1 := by unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
    by_cases hv2 : 0 ≤ v.2
    · have hess : isEssential2 ⟨(0, 0), (1, 0)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(0, 0), (1, 0)⟩ (by simp [diagErratumNet]) hess
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
    · push Not at hv2
      have hess : isEssential2 ⟨(0, 1), (0, 0)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(0, 1), (0, 0)⟩ (by simp [diagErratumNet]) hess
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
  · -- r1 = (0,1) -> (0,0), vec = (0,-1)
    by_contra hneg; push Not at hneg
    have hv2 : 0 < v.2 := by unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
    by_cases hv1 : v.1 ≤ 0
    · have hess : isEssential2 ⟨(10, 0), (10, 1)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(10, 0), (10, 1)⟩ (by simp [diagErratumNet]) hess
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
    · push Not at hv1
      have hess : isEssential2 ⟨(0, 0), (1, 0)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(0, 0), (1, 0)⟩ (by simp [diagErratumNet]) hess
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith

theorem solution_dominant_monomial_and_polygon_errata :
    StatementDominantMonomialAndPolygonErrataAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Lemma 5.1 (L1111-L1129)
    intro R r0 v c eta kappa pred hr0 hpred heta0 heta1 hc1 hc2 hdot hkap hmon
    exact lemma51_core R r0 v c eta kappa pred hr0 hpred heta0 heta1 hc1 hc2 hdot hkap hmon
  · -- Part 2: Theorem 5.2 boundary inward-drift inequality (L1161-L1185)
    classical
    intro R r0 v c eta kappa hnd hsweep hr0 hr0ess hmin heta0 heta1 hc1 hc2 hkap hmon
    have hdot0_ge : 0 ≤ dot2 r0.vec v := hsweep r0 hr0 hr0ess hmin r0 hr0 rfl
    have hdot0_pos : 0 < dot2 r0.vec v := lt_of_le_of_ne hdot0_ge (Ne.symm hr0ess)
    let pred : Reaction2D → Bool :=
      fun r => decide (isEssential2 r v ∧ dot2 r0.src v < dot2 r.src v)
    have hpred0 : pred r0 = false := by
      simp [pred]
    have hmon_fil : ∀ r ∈ R.filter pred, mon2 c r.src < lemma51Delta R r0 v eta * mon2 c r0.src := by
      intro r hr
      have ⟨hrR, hpr⟩ := List.mem_filter.mp hr
      simp only [pred, decide_eq_true_eq] at hpr
      exact hmon r hrR hpr.1 hpr.2
    have hcore := (lemma51_core R r0 v c eta kappa pred hr0 hpred0 heta0 heta1 hc1 hc2
      hdot0_pos hkap hmon_fil).2.2
    -- Split driftDot into r0, R.filter pred, and remaining non-negative reactions
    let f : Reaction2D → ℝ := fun r => kappa r * mon2 c r.src * dot2 r.vec v
    have hsplit1 : driftDot R kappa c v =
        f r0 + ((R.filter (fun r => decide (r ≠ r0))).map f).sum :=
      list_sum_split_mem_nodup R r0 f hnd hr0
    have hsplit2 := list_sum_split_filter (R.filter (fun r => decide (r ≠ r0))) pred f
    have hfil_eq : (R.filter (fun r => decide (r ≠ r0))).filter pred = R.filter pred := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro r _
      by_cases hpr : pred r = true
      · have hne : r ≠ r0 := by
          intro hEq; rw [hEq, hpred0] at hpr; cases hpr
        simp [hpr, hne]
      · simp [hpr]
    have hrest_nn :
        0 ≤ (((R.filter (fun r => decide (r ≠ r0))).filter (fun r => !pred r)).map f).sum := by
      apply list_sum_nonneg_of_mem
      intro r hr
      have ⟨hr1, hnotp⟩ := List.mem_filter.mp hr
      have hrR : r ∈ R := (List.mem_filter.mp hr1).1
      have hkr_pos : 0 < kappa r := lt_trans heta0 (hkap r hrR).1
      have hmr_pos : 0 < mon2 c r.src := mon2_pos hc1 hc2 r.src
      have hdv_nn : 0 ≤ dot2 r.vec v := by
        by_cases hess : isEssential2 r v
        · have hle : dot2 r0.src v ≤ dot2 r.src v := hmin r hrR hess
          have hnotlt : ¬ (dot2 r0.src v < dot2 r.src v) := by
            intro hlt
            have hpt : pred r = true := by simp [pred, hess, hlt]
            rw [hpt] at hnotp
            simp at hnotp
          have heq : dot2 r.src v = dot2 r0.src v := le_antisymm (le_of_not_gt hnotlt) hle
          exact hsweep r0 hr0 hr0ess hmin r hrR heq
        · unfold isEssential2 at hess
          push Not at hess
          linarith
      exact mul_nonneg (mul_nonneg (le_of_lt hkr_pos) (le_of_lt hmr_pos)) hdv_nn
    unfold driftDot at hsplit1 ⊢
    rw [hsplit1, hsplit2, hfil_eq]
    dsimp only [f] at hcore ⊢
    linarith
  · -- Part 3: L1090 erratum — negative s05 causes alpha^s05 > 1 > xi
    intro s05 xi alpha hs05 ha0 haxi hxi1
    have ha1 : alpha < 1 := lt_trans haxi hxi1
    have hgt1 : 1 < alpha ^ s05 := by
      have h := Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 hs05
      simpa using h
    exact ⟨hgt1, lt_trans hxi1 hgt1⟩
  · -- Part 4: L1090 repaired formula — positive r05 gives A_1 = (alpha, alpha^r05) in (0, xi)^2
    intro r05 xi hr05 hxi0 hxi1
    refine ⟨min xi (xi ^ (1 / r05)), lt_min hxi0 (Real.rpow_pos_of_pos hxi0 _), ?_⟩
    intro alpha ha0 hlt
    have haxi : alpha < xi := lt_of_lt_of_le hlt (min_le_left _ _)
    have har : alpha < xi ^ (1 / r05) := lt_of_lt_of_le hlt (min_le_right _ _)
    refine ⟨ha0, haxi, ?_⟩
    have hpow := Real.rpow_lt_rpow (le_of_lt ha0) har hr05
    rw [← Real.rpow_mul (le_of_lt hxi0), one_div_mul_cancel (ne_of_gt hr05), Real.rpow_one] at hpow
    exact hpow
  · -- Part 5: L1138-L1144 incomplete minimization counterexample on diagErratumNet
    have hsum4 : reactionNormSum diagErratumNet = 4 := by
      unfold reactionNormSum diagErratumNet norm2 Reaction2D.vec
      norm_num
    have hdelta_i : lemma51Delta diagErratumNet ⟨(0, 0), (1, 0)⟩ (1, 0) (1 / 2) = 1 / 16 := by
      unfold lemma51Delta
      rw [hsum4]
      unfold dot2 norm2 Reaction2D.vec
      norm_num
    have hdelta_diag : lemma51Delta diagErratumNet ⟨(0, 0), (1, 0)⟩ (1, 10) (1 / 2) < 1 / 16 := by
      unfold lemma51Delta
      rw [hsum4]
      unfold dot2 norm2 Reaction2D.vec
      dsimp
      have hsq : (1 : ℝ) < Real.sqrt ((1 : ℝ) ^ 2 + (10 : ℝ) ^ 2) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hpos : 0 < Real.sqrt ((1 : ℝ) ^ 2 + (10 : ℝ) ^ 2) * 4 := by positivity
      rw [div_lt_iff₀ hpos]
      calc (1 / 2 : ℝ) ^ 2 * ((1 - 0) * 1 + (0 - 0) * 10)
          = 1 / 4 * 1 := by norm_num
        _ < 1 / 4 * Real.sqrt ((1 : ℝ) ^ 2 + (10 : ℝ) ^ 2) :=
            mul_lt_mul_of_pos_left hsq (by norm_num)
        _ = 1 / 16 * (Real.sqrt ((1 : ℝ) ^ 2 + (10 : ℝ) ^ 2) * 4) := by ring
    refine ⟨isEndotactic_diagErratumNet, hsum4, hdelta_i, hdelta_diag, ?_, ?_, ?_⟩
    · intro r hr
      simp only [diagErratumNet, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> norm_num
    · intro r hr hne
      simp only [diagErratumNet, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · unfold mon2
        norm_num
      · unfold mon2
        norm_num
      · unfold mon2
        norm_num
    · unfold driftDot diagErratumNet mon2 Reaction2D.vec dot2
      norm_num

/-! ### Solution 3: Monomial Domination (Regions I–III) & Permanence Subgradient Barrier -/

theorem solution_monomial_domination_and_permanence_lyapunov :
    StatementMonomialDominationAndPermanenceLyapunov := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Region I (L1244-L1248): n < n0, rNext <= sigma = (m - m0)/(n0 - n)
    intro delta delta' x y m0 n0 m n rNext hd0 hd1 hdp0 hx0 hx1 hy0 hnn hsig hdp_le hy_gt
    set dn : ℝ := n0 - n
    have hdn_pos : 0 < dn := sub_pos.mpr hnn
    have hdn_ne : dn ≠ 0 := ne_of_gt hdn_pos
    have h1_le : (1 / delta) ^ (1 / dn) ≤ 1 / delta' := by
      have hinv : 1 / (delta ^ (1 / dn)) ≤ 1 / delta' :=
        one_div_le_one_div_of_le hdp0 hdp_le
      rw [one_div, Real.inv_rpow (le_of_lt hd0), ← one_div]
      exact hinv
    have hx_le : x ^ ((m - m0) / dn) ≤ x ^ rNext :=
      Real.rpow_le_rpow_of_exponent_ge hx0 (le_of_lt hx1) hsig
    have hprod_le : (1 / delta) ^ (1 / dn) * x ^ ((m - m0) / dn) ≤ (1 / delta') * x ^ rNext :=
      mul_le_mul h1_le hx_le (le_of_lt (Real.rpow_pos_of_pos hx0 _)) (by positivity)
    have hlt : (1 / delta) ^ (1 / dn) * x ^ ((m - m0) / dn) < y := lt_of_le_of_lt hprod_le hy_gt
    have hpow := Real.rpow_lt_rpow (by positivity) hlt hdn_pos
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (le_of_lt hx0),
      one_div_mul_cancel hdn_ne, Real.rpow_one, div_mul_cancel₀ _ hdn_ne] at hpow
    have hmul : x ^ (m - m0) < delta * y ^ dn := by
      have h1 : (1 / delta) * x ^ (m - m0) * delta < y ^ dn * delta :=
        mul_lt_mul_of_pos_right hpow hd0
      have h2 : (1 / delta) * x ^ (m - m0) * delta = x ^ (m - m0) := by
        field_simp [ne_of_gt hd0]
      linarith
    have hscale := mul_lt_mul_of_pos_right hmul (mul_pos (Real.rpow_pos_of_pos hx0 m0)
      (Real.rpow_pos_of_pos hy0 n))
    unfold mon2
    have hx_add : x ^ (m - m0) * x ^ m0 = x ^ m := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hy_add : y ^ dn * y ^ n = y ^ n0 := by
      rw [← Real.rpow_add hy0]; congr 1; dsimp only [dn]; ring
    calc x ^ m * y ^ n
        = x ^ (m - m0) * (x ^ m0 * y ^ n) := by rw [← mul_assoc, hx_add]
      _ < delta * y ^ dn * (x ^ m0 * y ^ n) := hscale
      _ = delta * (x ^ m0 * (y ^ dn * y ^ n)) := by ring
      _ = delta * (x ^ m0 * y ^ n0) := by rw [hy_add]
  · -- Region II (L1250-L1254)
    intro delta delta' xi x y m0 n0 m n hd0 hd1 hdp0 hx0 hxxi hy0 hyxi hxi1 hcase
    have hx1 : x < 1 := lt_trans hxxi hxi1
    have hy1 : y < 1 := lt_trans hyxi hxi1
    rcases hcase with ⟨_, hnn, hdp_le, hy_lt⟩ | ⟨rfl, hnn, hxi_lt⟩ | ⟨hmm, rfl, hxi_lt⟩
    · set dn : ℝ := n - n0
      have hdn_pos : 0 < dn := sub_pos.mpr hnn
      have hdn_ne : dn ≠ 0 := ne_of_gt hdn_pos
      have hlt : y < delta ^ (1 / dn) * x ^ ((m - m0) / (n0 - n)) :=
        lt_of_lt_of_le hy_lt (mul_le_mul_of_nonneg_right hdp_le
          (le_of_lt (Real.rpow_pos_of_pos hx0 _)))
      have hpow := Real.rpow_lt_rpow (le_of_lt hy0) hlt hdn_pos
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (le_of_lt hd0), ← Real.rpow_mul (le_of_lt hx0),
        one_div_mul_cancel hdn_ne, Real.rpow_one] at hpow
      have hexp : (m - m0) / (n0 - n) * dn = m0 - m := by
        dsimp only [dn]
        have hne : n0 - n ≠ 0 := by linarith
        field_simp [hne]
        ring
      rw [hexp] at hpow
      have hscale := mul_lt_mul_of_pos_right hpow
        (mul_pos (Real.rpow_pos_of_pos hx0 m) (Real.rpow_pos_of_pos hy0 n0))
      unfold mon2
      have hx_add : x ^ (m0 - m) * x ^ m = x ^ m0 := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      have hy_add : y ^ dn * y ^ n0 = y ^ n := by
        rw [← Real.rpow_add hy0]; congr 1; dsimp only [dn]; ring
      calc x ^ m * y ^ n
          = y ^ dn * (x ^ m * y ^ n0) := by rw [← hy_add]; ring
        _ < delta * x ^ (m0 - m) * (x ^ m * y ^ n0) := hscale
        _ = delta * ((x ^ (m0 - m) * x ^ m) * y ^ n0) := by ring
        _ = delta * (x ^ m0 * y ^ n0) := by rw [hx_add]
    · set dn : ℝ := n - n0
      have hdn_pos : 0 < dn := sub_pos.mpr hnn
      have hylt : y < delta ^ (1 / dn) := lt_trans hyxi hxi_lt
      have hpow := Real.rpow_lt_rpow (le_of_lt hy0) hylt hdn_pos
      rw [← Real.rpow_mul (le_of_lt hd0), one_div_mul_cancel (ne_of_gt hdn_pos),
        Real.rpow_one] at hpow
      have hy_add : y ^ dn * y ^ n0 = y ^ n := by
        rw [← Real.rpow_add hy0]; congr 1; dsimp only [dn]; ring
      unfold mon2
      have hpos : 0 < x ^ m * y ^ n0 :=
        mul_pos (Real.rpow_pos_of_pos hx0 m) (Real.rpow_pos_of_pos hy0 n0)
      calc x ^ m * y ^ n = y ^ dn * (x ^ m * y ^ n0) := by rw [← hy_add]; ring
        _ < delta * (x ^ m * y ^ n0) := mul_lt_mul_of_pos_right hpow hpos
    · set dm : ℝ := m - m0
      have hdm_pos : 0 < dm := sub_pos.mpr hmm
      have hxlt : x < delta ^ (1 / dm) := lt_trans hxxi hxi_lt
      have hpow := Real.rpow_lt_rpow (le_of_lt hx0) hxlt hdm_pos
      rw [← Real.rpow_mul (le_of_lt hd0), one_div_mul_cancel (ne_of_gt hdm_pos),
        Real.rpow_one] at hpow
      have hx_add : x ^ dm * x ^ m0 = x ^ m := by
        rw [← Real.rpow_add hx0]; congr 1; dsimp only [dm]; ring
      unfold mon2
      have hpos : 0 < x ^ m0 * y ^ n :=
        mul_pos (Real.rpow_pos_of_pos hx0 m0) (Real.rpow_pos_of_pos hy0 n)
      calc x ^ m * y ^ n = x ^ dm * (x ^ m0 * y ^ n) := by rw [← hx_add]; ring
        _ < delta * (x ^ m0 * y ^ n) := mul_lt_mul_of_pos_right hpow hpos
  · -- Region III (L1256-L1260): n0 < n, sigma <= rPrev
    intro delta delta' x y m0 n0 m n rPrev hd0 hd1 hdp0 hx0 hx1 hy0 hnn hsig hdp_le hy_lt
    set dn : ℝ := n - n0
    have hdn_pos : 0 < dn := sub_pos.mpr hnn
    have hdn_ne : dn ≠ 0 := ne_of_gt hdn_pos
    have hx_le : x ^ rPrev ≤ x ^ ((m - m0) / (n0 - n)) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 (le_of_lt hx1) hsig
    have hprod_le : delta' * x ^ rPrev ≤ delta ^ (1 / dn) * x ^ ((m - m0) / (n0 - n)) :=
      mul_le_mul hdp_le hx_le (le_of_lt (Real.rpow_pos_of_pos hx0 _)) (by positivity)
    have hlt : y < delta ^ (1 / dn) * x ^ ((m - m0) / (n0 - n)) := lt_of_lt_of_le hy_lt hprod_le
    have hpow := Real.rpow_lt_rpow (le_of_lt hy0) hlt hdn_pos
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (le_of_lt hd0), ← Real.rpow_mul (le_of_lt hx0),
      one_div_mul_cancel hdn_ne, Real.rpow_one] at hpow
    have hexp : (m - m0) / (n0 - n) * dn = m0 - m := by
      dsimp only [dn]
      have hne : n0 - n ≠ 0 := by linarith
      field_simp [hne]
      ring
    rw [hexp] at hpow
    have hscale := mul_lt_mul_of_pos_right hpow
      (mul_pos (Real.rpow_pos_of_pos hx0 m) (Real.rpow_pos_of_pos hy0 n0))
    unfold mon2
    have hx_add : x ^ (m0 - m) * x ^ m = x ^ m0 := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hy_add : y ^ dn * y ^ n0 = y ^ n := by
      rw [← Real.rpow_add hy0]; congr 1; dsimp only [dn]; ring
    calc x ^ m * y ^ n
        = y ^ dn * (x ^ m * y ^ n0) := by rw [← hy_add]; ring
      _ < delta * x ^ (m0 - m) * (x ^ m * y ^ n0) := hscale
      _ = delta * ((x ^ (m0 - m) * x ^ m) * y ^ n0) := by ring
      _ = delta * (x ^ m0 * y ^ n0) := by rw [hx_add]
  · -- Theorem 5.4 subgradient convex-combination lower bound (L1296, L1306-L1309)
    intro g1 g2 v zeta a h1 h2 ha0 ha1
    unfold dot2 at h1 h2 ⊢
    dsimp
    have hcomb : (a * g1.1 + (1 - a) * g2.1) * v.1 + (a * g1.2 + (1 - a) * g2.2) * v.2 =
        a * (g1.1 * v.1 + g1.2 * v.2) + (1 - a) * (g2.1 * v.1 + g2.2 * v.2) := by ring
    rw [hcomb]
    have h1a : a * zeta ≤ a * (g1.1 * v.1 + g1.2 * v.2) := mul_le_mul_of_nonneg_left (le_of_lt h1) ha0
    have h2a : (1 - a) * zeta ≤ (1 - a) * (g2.1 * v.1 + g2.2 * v.2) :=
      mul_le_mul_of_nonneg_left (le_of_lt h2) (by linarith)
    by_cases ha_pos : 0 < a
    · have h1s : a * zeta < a * (g1.1 * v.1 + g1.2 * v.2) := mul_lt_mul_of_pos_left h1 ha_pos
      linarith
    · have ha_eq : a = 0 := le_antisymm (le_of_not_gt ha_pos) ha0
      subst ha_eq
      linarith
  · -- Theorem 5.4 finite-time entry contradiction (L1301, L1311-L1313)
    intro phi alpha1 alpha0 zeta _ hzeta _ hphi0 hmvt
    refine ⟨(alpha0 - phi 0) / zeta + 1, by positivity, ?_⟩
    rcases hmvt ((alpha0 - phi 0) / zeta + 1) (by positivity) with ⟨s, hs, hEq⟩
    have hmul : zeta * ((alpha0 - phi 0) / zeta + 1) = alpha0 - phi 0 + zeta := by
      field_simp [ne_of_gt hzeta]
    have hge : zeta * ((alpha0 - phi 0) / zeta + 1) ≤ s * ((alpha0 - phi 0) / zeta + 1) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    linarith

/-! ### Solution 4: Section 7 Biomedical Networks (Thomas, S-System, Lotka-Volterra) -/

private lemma isEndotactic_thomasNet : IsEndotactic thomasNet := by
  intro v _ r0 _ _ hmin r1 hr1 hsrc
  simp only [thomasNet, List.mem_cons, List.not_mem_nil, or_false] at hr1
  rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl
  · by_contra hneg; push Not at hneg
    have hv1 : v.1 < 0 := by unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
    have hess : isEssential2 ⟨(1, 0), (0, 0)⟩ v := by
      unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
    have hle := hmin ⟨(1, 0), (0, 0)⟩ (by simp [thomasNet]) hess
    unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
  · by_contra hneg; push Not at hneg
    have hv1 : 0 < v.1 := by unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
    have hess : isEssential2 ⟨(0, 0), (1, 0)⟩ v := by
      unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
    have hle := hmin ⟨(0, 0), (1, 0)⟩ (by simp [thomasNet]) hess
    unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
  · by_contra hneg; push Not at hneg
    have hv2 : v.2 < 0 := by unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
    have hess : isEssential2 ⟨(0, 1), (0, 0)⟩ v := by
      unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
    have hle := hmin ⟨(0, 1), (0, 0)⟩ (by simp [thomasNet]) hess
    unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
  · by_contra hneg; push Not at hneg
    have hv2 : 0 < v.2 := by unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
    have hess : isEssential2 ⟨(0, 0), (0, 1)⟩ v := by
      unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
    have hle := hmin ⟨(0, 0), (0, 1)⟩ (by simp [thomasNet]) hess
    unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
  · by_contra hneg; push Not at hneg
    have hv1 : 0 < v.1 := by unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
    by_cases hv2 : 0 ≤ v.2
    · have hess : isEssential2 ⟨(0, 0), (1, 0)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(0, 0), (1, 0)⟩ (by simp [thomasNet]) hess
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
    · push Not at hv2
      have hess : isEssential2 ⟨(0, 1), (0, 0)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(0, 1), (0, 0)⟩ (by simp [thomasNet]) hess
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
  · by_contra hneg; push Not at hneg
    have hv2 : 0 < v.2 := by unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
    by_cases hv1 : 0 ≤ v.1
    · have hess : isEssential2 ⟨(0, 0), (0, 1)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(0, 0), (0, 1)⟩ (by simp [thomasNet]) hess
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
    · push Not at hv1
      have hess : isEssential2 ⟨(1, 0), (0, 0)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(1, 0), (0, 0)⟩ (by simp [thomasNet]) hess
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith

private lemma not_wr_thomasNet : ¬ IsWeaklyReversible thomasNet := by
  intro hwr
  have hreach : Reachable2D thomasNet (0, 1) (1, 1) :=
    hwr ⟨(1, 1), (0, 1)⟩ (by simp [thomasNet])
  have hinv : ∀ p q, Reachable2D thomasNet p q → p ≠ (1, 1) → q ≠ (1, 1) := by
    intro p q hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | head hstep _ ih =>
      intro _
      rcases hstep with ⟨r, hrR, _, rfl⟩
      apply ih
      simp only [thomasNet, List.mem_cons, List.not_mem_nil, or_false] at hrR
      rcases hrR with rfl | rfl | rfl | rfl | rfl | rfl <;> intro hEq <;>
        rcases Prod.mk.inj hEq with ⟨h1, h2⟩ <;> (try norm_num at h1) <;> (try norm_num at h2)
  exact hinv (0, 1) (1, 1) hreach (by intro hEq; have := (Prod.mk.inj hEq).1; norm_num at this) rfl

private lemma isEndotactic_sSystemNet : IsEndotactic sSystemNet := by
  have hsqrt5_gt : (7 / 5 : ℝ) < Real.sqrt 5 := by
    rw [show (7 / 5 : ℝ) = Real.sqrt (49 / 25) by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 7 := by
    rw [show (7 : ℝ) = Real.sqrt 49 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  intro v _ r0 _ _ hmin r1 hr1 hsrc
  simp only [sSystemNet, List.mem_cons, List.not_mem_nil, or_false] at hr1
  rcases hr1 with rfl | rfl | rfl
  · -- r1 = (-1, 3/2) -> (1, 3/2 - sqrt 5), vec = (2, -sqrt 5)
    by_contra hneg; push Not at hneg
    have hw1 : 2 * v.1 - Real.sqrt 5 * v.2 < 0 := by
      unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
    rcases lt_trichotomy v.2 0 with hv2_neg | hv2_zero | hv2_pos
    · have hv1_neg : v.1 < 0 := by nlinarith
      have hess2 : isEssential2 ⟨(0, 4 / 5), (-1, 4 / 5)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(0, 4 / 5), (-1, 4 / 5)⟩ (by simp [sSystemNet]) hess2
      unfold dot2 at hle hsrc; dsimp at hle hsrc
      nlinarith
    · have hv1_neg : v.1 < 0 := by nlinarith
      have hess2 : isEssential2 ⟨(0, 4 / 5), (-1, 4 / 5)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(0, 4 / 5), (-1, 4 / 5)⟩ (by simp [sSystemNet]) hess2
      unfold dot2 at hle hsrc; dsimp at hle hsrc
      nlinarith
    · have hess3 : isEssential2 ⟨(0, -2), (0, -1)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(0, -2), (0, -1)⟩ (by simp [sSystemNet]) hess3
      unfold dot2 at hle hsrc; dsimp at hle hsrc
      nlinarith
  · -- r1 = (0, 4/5) -> (-1, 4/5), vec = (-1, 0)
    by_contra hneg; push Not at hneg
    have hv1_pos : 0 < v.1 := by unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
    by_cases hv2 : v.2 ≤ 0
    · have hess1 : isEssential2 ⟨(-1, 3 / 2), (1, 3 / 2 - Real.sqrt 5)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; nlinarith
      have hle := hmin ⟨(-1, 3 / 2), (1, 3 / 2 - Real.sqrt 5)⟩ (by simp [sSystemNet]) hess1
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
    · push Not at hv2
      have hess3 : isEssential2 ⟨(0, -2), (0, -1)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; linarith
      have hle := hmin ⟨(0, -2), (0, -1)⟩ (by simp [sSystemNet]) hess3
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith
  · -- r1 = (0, -2) -> (0, -1), vec = (0, 1)
    by_contra hneg; push Not at hneg
    have hv2_neg : v.2 < 0 := by unfold Reaction2D.vec dot2 at hneg; dsimp at hneg; linarith
    by_cases hv1 : v.1 = 0
    · have hess1 : isEssential2 ⟨(-1, 3 / 2), (1, 3 / 2 - Real.sqrt 5)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; rw [hv1]; nlinarith
      have hle := hmin ⟨(-1, 3 / 2), (1, 3 / 2 - Real.sqrt 5)⟩ (by simp [sSystemNet]) hess1
      unfold dot2 at hle hsrc; dsimp at hle hsrc; rw [hv1] at hle hsrc; linarith
    · have hess2 : isEssential2 ⟨(0, 4 / 5), (-1, 4 / 5)⟩ v := by
        unfold isEssential2 Reaction2D.vec dot2; dsimp; intro h0; apply hv1; linarith
      have hle := hmin ⟨(0, 4 / 5), (-1, 4 / 5)⟩ (by simp [sSystemNet]) hess2
      unfold dot2 at hle hsrc; dsimp at hle hsrc; linarith

theorem solution_biomedical_thomas_ssystem_lotka_volterra :
    StatementBiomedicalNetworksThomasSSystemAndLotkaVolterra := by
  refine ⟨⟨isEndotactic_thomasNet, not_wr_thomasNet⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- Thomas rate bounds and trapping rectangle
    intro a b alpha rho K U u v ha hb halpha hrho hK hU hu0 huU hv0
    have hden1 : 1 ≤ 1 + u + K * u ^ 2 := by nlinarith [sq_nonneg u]
    have hden2 : 1 + u + K * u ^ 2 ≤ 1 + U + K * U ^ 2 := by
      have husq : u ^ 2 ≤ U ^ 2 := by nlinarith
      nlinarith
    have hden_pos : 0 < 1 + u + K * u ^ 2 := by linarith
    have hU_pos : 0 < 1 + U + K * U ^ 2 := by linarith
    have htr_pos : 0 ≤ thomasRate rho K u := by
      unfold thomasRate; exact le_of_lt (div_pos hrho hden_pos)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold thomasRate
      exact div_le_div_of_nonneg_left (le_of_lt hrho) hden_pos hden2
    · unfold thomasRate
      exact div_le_self (le_of_lt hrho) hden1
    · intro hau
      unfold thomasRHS
      dsimp
      have hprod : 0 ≤ thomasRate rho K u * u * v := by positivity
      linarith
    · intro hbv
      unfold thomasRHS
      dsimp
      have hprod : 0 ≤ thomasRate rho K u * u * v := by positivity
      nlinarith
  · -- S-system endotacticity & exact unique positive steady state
    refine ⟨isEndotactic_sSystemNet, ?_⟩
    set r : ℝ := 2 / Real.sqrt 5
    have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hr_pos : 0 < r := div_pos (by norm_num) hsqrt5_pos
    have hy_pos : 0 < r ^ (5 / 14 : ℝ) := Real.rpow_pos_of_pos hr_pos _
    have hx_pos : 0 < 2 * r ^ (1 / 4 : ℝ) := mul_pos (by norm_num) (Real.rpow_pos_of_pos hr_pos _)
    refine ⟨hx_pos, hy_pos, ?_⟩
    unfold sSystemRHS
    apply Prod.ext
    · dsimp
      rw [Real.mul_rpow (by norm_num) (le_of_lt (Real.rpow_pos_of_pos hr_pos _)),
        ← Real.rpow_mul (le_of_lt hr_pos), ← Real.rpow_mul (le_of_lt hr_pos),
        ← Real.rpow_mul (le_of_lt hr_pos)]
      have h1 : (2 : ℝ) * (2 : ℝ) ^ (-1 : ℝ) = 1 := by
        rw [Real.rpow_neg_one]; norm_num
      have h2 : (1 / 4 : ℝ) * (-1 : ℝ) + (5 / 14 : ℝ) * (3 / 2 : ℝ) = (5 / 14 : ℝ) * (4 / 5 : ℝ) := by
        norm_num
      calc 2 * ((2 : ℝ) ^ (-1 : ℝ) * r ^ ((1 / 4 : ℝ) * (-1 : ℝ))) *
              r ^ ((5 / 14 : ℝ) * (3 / 2 : ℝ)) -
            r ^ ((5 / 14 : ℝ) * (4 / 5 : ℝ))
          = (2 * (2 : ℝ) ^ (-1 : ℝ)) *
              (r ^ ((1 / 4 : ℝ) * (-1 : ℝ)) * r ^ ((5 / 14 : ℝ) * (3 / 2 : ℝ))) -
            r ^ ((5 / 14 : ℝ) * (4 / 5 : ℝ)) := by ring
        _ = 1 * r ^ ((1 / 4 : ℝ) * (-1 : ℝ) + (5 / 14 : ℝ) * (3 / 2 : ℝ)) -
            r ^ ((5 / 14 : ℝ) * (4 / 5 : ℝ)) := by rw [h1, ← Real.rpow_add hr_pos]
        _ = 0 := by rw [h2]; ring
    · dsimp
      rw [Real.mul_rpow (by norm_num) (le_of_lt (Real.rpow_pos_of_pos hr_pos _)),
        ← Real.rpow_mul (le_of_lt hr_pos), ← Real.rpow_mul (le_of_lt hr_pos),
        ← Real.rpow_mul (le_of_lt hr_pos)]
      have hsr : Real.sqrt 5 * (2 : ℝ) ^ (-1 : ℝ) = r ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, Real.rpow_neg_one]
        dsimp only [r]
        field_simp [ne_of_gt hsqrt5_pos]
      have h3 : (-1 : ℝ) + ((1 / 4 : ℝ) * (-1 : ℝ) + (5 / 14 : ℝ) * (3 / 2 : ℝ)) =
          (5 / 14 : ℝ) * (-2 : ℝ) := by norm_num
      calc r ^ ((5 / 14 : ℝ) * (-2 : ℝ)) -
            Real.sqrt 5 * ((2 : ℝ) ^ (-1 : ℝ) * r ^ ((1 / 4 : ℝ) * (-1 : ℝ))) *
              r ^ ((5 / 14 : ℝ) * (3 / 2 : ℝ))
          = r ^ ((5 / 14 : ℝ) * (-2 : ℝ)) -
            (Real.sqrt 5 * (2 : ℝ) ^ (-1 : ℝ)) *
              (r ^ ((1 / 4 : ℝ) * (-1 : ℝ)) * r ^ ((5 / 14 : ℝ) * (3 / 2 : ℝ))) := by ring
        _ = r ^ ((5 / 14 : ℝ) * (-2 : ℝ)) -
            r ^ (-1 : ℝ) * r ^ ((1 / 4 : ℝ) * (-1 : ℝ) + (5 / 14 : ℝ) * (3 / 2 : ℝ)) := by
              rw [hsr, ← Real.rpow_add hr_pos]
        _ = r ^ ((5 / 14 : ℝ) * (-2 : ℝ)) -
            r ^ ((-1 : ℝ) + ((1 / 4 : ℝ) * (-1 : ℝ) + (5 / 14 : ℝ) * (3 / 2 : ℝ))) := by
              rw [← Real.rpow_add hr_pos]
        _ = 0 := by rw [h3]; ring
  · -- Lotka-Volterra is neither lower-endotactic nor endotactic (witness v = (1, 0))
    have hnot_low : ¬ IsLowerEndotactic lotkaVolterraNet := by
      intro hlow
      have hpass := hlow (1, 0) (by intro h; have := (Prod.mk.inj h).1; norm_num at this)
        (by norm_num) (by norm_num)
      have hmin : ∀ r ∈ lotkaVolterraNet, isEssential2 r (1, 0) →
          dot2 (⟨(1, 0), (2, 0)⟩ : Reaction2D).src (1, 0) ≤ dot2 r.src (1, 0) := by
        intro r hr hess
        simp only [lotkaVolterraNet, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · unfold dot2; norm_num
        · unfold dot2; norm_num
        · exfalso; apply hess; unfold Reaction2D.vec dot2; norm_num
      have hge := hpass ⟨(1, 0), (2, 0)⟩ (by simp [lotkaVolterraNet])
        (by unfold isEssential2 Reaction2D.vec dot2; norm_num) hmin
        ⟨(1, 1), (0, 2)⟩ (by simp [lotkaVolterraNet]) (by unfold dot2; norm_num)
      unfold Reaction2D.vec dot2 at hge
      norm_num at hge
    exact ⟨hnot_low, fun hendo => hnot_low (fun v hv _ _ => hendo v hv)⟩
  · -- Exact Hamiltonian / Volterra rate identity
    intro x y k1 k2 k3 hx hy
    field_simp [ne_of_gt hx, ne_of_gt hy]
    ring
  · -- Destabilizing kappa-variable Lotka-Volterra energy pumping
    intro eta x y heta0 heta1 hx0 hy0 hne
    set dk : ℝ := (1 - eta) / 2 with hdk_def
    have hdk_pos : 0 < dk := by rw [hdk_def]; linarith
    have h1_lt_inv : 1 + dk < 1 / eta := by
      rw [lt_div_iff₀ heta0, hdk_def]
      nlinarith [sq_pos_of_pos (sub_pos.mpr heta1)]
    have heta_lt_sub : eta < 1 - dk := by rw [hdk_def]; linarith
    have hsub_lt_inv : 1 - dk < 1 / eta := by linarith
    have heta_lt_add : eta < 1 + dk := by rw [hdk_def]; linarith
    have hid : (1 - 1 / x) * ((if 1 ≤ x then 1 + dk else 1 - dk) * x - x * y) +
        (1 - 1 / y) * (x * y - (if 1 ≤ y then 1 - dk else 1 + dk) * y) =
        ((if 1 ≤ x then 1 + dk else 1 - dk) - 1) * (x - 1) +
        (1 - (if 1 ≤ y then 1 - dk else 1 + dk)) * (y - 1) := by
      field_simp [ne_of_gt hx0, ne_of_gt hy0]
      ring
    have hx_term : ((if 1 ≤ x then 1 + dk else 1 - dk) - 1) * (x - 1) = dk * |x - 1| := by
      split_ifs with h
      · rw [abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    have hy_term : (1 - (if 1 ≤ y then 1 - dk else 1 + dk)) * (y - 1) = dk * |y - 1| := by
      split_ifs with h
      · rw [abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    have habs_pos : 0 < |x - 1| + |y - 1| := by
      by_contra hle
      push Not at hle
      have hx1 : x - 1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (y - 1)]) (abs_nonneg _))
      have hy1 : y - 1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (x - 1)]) (abs_nonneg _))
      exact hne (Prod.ext (by linarith) (by linarith))
    refine ⟨?_, ?_, ?_, ?_, ?_, mul_pos hdk_pos habs_pos⟩
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · rw [hid, hx_term, hy_term]; ring

/-! ### Solution 5: Theorem 6.1 (3-Species GAC Projection & Section 7.4 Examples) -/

private lemma reachable3D_map_projXY (R : List Reaction3D) (p q : ℝ × ℝ × ℝ)
    (hr : Reachable3D R p q) :
    Reachable2D (R.map projXY) (p.1, p.2.1) (q.1, q.2.1) := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hstep _ ih =>
    rcases hstep with ⟨r, hrR, rfl, rfl⟩
    exact Relation.ReflTransGen.head
      ⟨projXY r, List.mem_map_of_mem hrR, rfl, rfl⟩ ih

private lemma log_div_mul_le_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log (b / a) ≤ b - a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hmul := mul_le_mul_of_nonneg_left h (le_of_lt ha)
  have heq : a * (b / a - 1) = b - a := by field_simp [ne_of_gt ha]
  linarith

private lemma log_div_mul_eq_sub_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log (b / a) = b - a ↔ b = a := by
  constructor
  · intro hEq
    have hlog : Real.log (b / a) = b / a - 1 := by
      have ha_ne : a ≠ 0 := ne_of_gt ha
      apply mul_left_cancel₀ ha_ne
      rw [hEq]
      field_simp [ha_ne]
    have hba1 : b / a = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hb ha) hne
      linarith
    exact (div_eq_one_iff_eq (ne_of_gt ha)).mp hba1
  · intro hEq
    subst hEq
    rw [div_self (ne_of_gt ha), Real.log_one]
    ring

private lemma gacExB_lyapunov_nonpos_and_eq (c1 c2 u v w : ℝ)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    c1 * (u * Real.log (v / u) + v * Real.log (u ^ 2 / v) + u ^ 2 * Real.log (u / u ^ 2)) +
      c2 * u * ((v - w) * (Real.log w - Real.log v)) ≤ 0 ∧
    (c1 * (u * Real.log (v / u) + v * Real.log (u ^ 2 / v) + u ^ 2 * Real.log (u / u ^ 2)) +
      c2 * u * ((v - w) * (Real.log w - Real.log v)) = 0 ↔ u = 1 ∧ v = 1 ∧ w = 1) := by
  have h1 : u * Real.log (v / u) ≤ v - u := log_div_mul_le_sub hu hv
  have h2 : v * Real.log (u ^ 2 / v) ≤ u ^ 2 - v := log_div_mul_le_sub hv (sq_pos_of_pos hu)
  have h3 : u ^ 2 * Real.log (u / u ^ 2) ≤ u - u ^ 2 := log_div_mul_le_sub (sq_pos_of_pos hu) hu
  have hcyc_le : u * Real.log (v / u) + v * Real.log (u ^ 2 / v) +
      u ^ 2 * Real.log (u / u ^ 2) ≤ 0 := by linarith
  have hrev_le : (v - w) * (Real.log w - Real.log v) ≤ 0 := by
    rcases le_total v w with hvw | hwv
    · have hlog := Real.log_le_log hv hvw
      nlinarith
    · have hlog := Real.log_le_log hw hwv
      nlinarith
  have ht1 : c1 * (u * Real.log (v / u) + v * Real.log (u ^ 2 / v) +
      u ^ 2 * Real.log (u / u ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc1) hcyc_le
  have ht2 : c2 * u * ((v - w) * (Real.log w - Real.log v)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hc2 hu)) hrev_le
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h0
    have hcyc_eq : u * Real.log (v / u) + v * Real.log (u ^ 2 / v) +
        u ^ 2 * Real.log (u / u ^ 2) = 0 := by
      have : c1 * (u * Real.log (v / u) + v * Real.log (u ^ 2 / v) +
          u ^ 2 * Real.log (u / u ^ 2)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hc1)
    have hrev_eq : (v - w) * (Real.log w - Real.log v) = 0 := by
      have : c2 * u * ((v - w) * (Real.log w - Real.log v)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt (mul_pos hc2 hu))
    have heq1 : u * Real.log (v / u) = v - u := by linarith
    have heq3 : u ^ 2 * Real.log (u / u ^ 2) = u - u ^ 2 := by linarith
    have hvu : v = u := (log_div_mul_eq_sub_iff hu hv).mp heq1
    have huu2 : u = u ^ 2 := (log_div_mul_eq_sub_iff (sq_pos_of_pos hu) hu).mp heq3
    have hu1 : u = 1 := by nlinarith
    have hv1 : v = 1 := by linarith
    have hvw : v = w := by
      rcases mul_eq_zero.mp hrev_eq with hsub | hlog
      · linarith
      · exact (Real.log_injOn_pos (Set.mem_Ioi.mpr hw) (Set.mem_Ioi.mpr hv)
          (by linarith)).symm
    exact ⟨hu1, hv1, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

theorem solution_three_species_gac_projection_and_examples :
    StatementThreeSpeciesGACProjectionAndExamples := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 3D weak reversibility => 2D projected weak reversibility & endotacticity
    intro R hwr3
    have hwr2 : IsWeaklyReversible (R.map projXY) := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨r3, hr3, rfl⟩
      exact reachable3D_map_projXY R r3.tgt r3.src (hwr3 r3 hr3)
    refine ⟨hwr2, ?_⟩
    exact solution_weakly_reversible_endotactic_and_audits.1 (R.map projXY) hwr2
  · -- Exact projected rate containment kappa * z^p in (eta, 1/eta) (eq. (21), L1375, L1479)
    intro eps kMin k z sMax p heps0 heps1 hkMin0 hkMin1 hsMax hp hkl hku hzl hzu
    have heps_pow_pos : 0 < eps ^ sMax := pow_pos heps0 sMax
    have heps_pow_lt1 : eps ^ sMax < 1 := pow_lt_one₀ (le_of_lt heps0) heps1 (by omega)
    have heta_pos : 0 < kMin * eps ^ sMax := mul_pos hkMin0 heps_pow_pos
    have heta_lt1 : kMin * eps ^ sMax < 1 := by nlinarith
    have hk_pos : 0 < k := lt_of_lt_of_le hkMin0 hkl
    have hz_pos : 0 < z := lt_trans heps0 hzl
    refine ⟨heta_pos, heta_lt1, ?_, ?_⟩
    · -- Lower bound: kMin * eps^sMax < k * z^p
      by_cases hp0 : p = 0
      · subst hp0
        simp only [pow_zero, mul_one]
        nlinarith
      · have hzp_gt : eps ^ p < z ^ p := pow_lt_pow_left₀ hzl (le_of_lt heps0) hp0
        have heps_mono : eps ^ sMax ≤ eps ^ p :=
          pow_le_pow_of_le_one (le_of_lt heps0) (le_of_lt heps1) hp
        have hlt : eps ^ sMax < z ^ p := lt_of_le_of_lt heps_mono hzp_gt
        have h1 : kMin * eps ^ sMax < kMin * z ^ p := mul_lt_mul_of_pos_left hlt hkMin0
        have h2 : kMin * z ^ p ≤ k * z ^ p :=
          mul_le_mul_of_nonneg_right hkl (le_of_lt (pow_pos hz_pos p))
        linarith
    · -- Upper bound: k * z^p < 1 / (kMin * eps^sMax)
      have hinv_eq : 1 / (kMin * eps ^ sMax) = (1 / kMin) * (1 / eps) ^ sMax := by
        rw [one_div_pow]
        field_simp [ne_of_gt hkMin0, ne_of_gt heps_pow_pos]
      rw [hinv_eq]
      have hinv_eps_gt1 : 1 < 1 / eps := (one_lt_div heps0).mpr heps1
      by_cases hp0 : p = 0
      · subst hp0
        simp only [pow_zero, mul_one]
        have hpow_gt1 : 1 < (1 / eps) ^ sMax := one_lt_pow₀ hinv_eps_gt1 (by omega)
        have hinv_k_pos : 0 < 1 / kMin := div_pos one_pos hkMin0
        nlinarith
      · have hzp_lt : z ^ p < (1 / eps) ^ p := pow_lt_pow_left₀ hzu (le_of_lt hz_pos) hp0
        have hmono : (1 / eps) ^ p ≤ (1 / eps) ^ sMax :=
          pow_le_pow_right₀ (le_of_lt hinv_eps_gt1) hp
        have hlt : z ^ p < (1 / eps) ^ sMax := lt_of_lt_of_le hzp_lt hmono
        have h1 : k * z ^ p < k * (1 / eps) ^ sMax := mul_lt_mul_of_pos_left hlt hk_pos
        have h2 : k * (1 / eps) ^ sMax ≤ (1 / kMin) * (1 / eps) ^ sMax :=
          mul_le_mul_of_nonneg_right hku (by positivity)
        linarith
  · -- Active-projection trichotomy (L1467)
    intro eps x y z hsum
    by_contra h
    push Not at h
    linarith
  · -- Full 3D stoichiometric rank 3 for Section 7.4 GAC Examples (a) and (b)
    intro u v w
    exact ⟨v + w, u + v + w, w, by ring, by ring, by ring⟩
  · -- GAC Example (a): complex-balanced positive equilibrium & z-axis boundary equilibria
    intro k1 km1 k2 km2 k3 km3 hk1 hkm1 hk2 hkm2 hk3 hkm3
    have hxs : 0 < k2 / km2 := div_pos hk2 hkm2
    have hys : 0 < (k1 / km1) * (k2 / km2) := mul_pos (div_pos hk1 hkm1) hxs
    have hzs : 0 < (k3 / km3) * ((k1 / km1) * (k2 / km2)) := mul_pos (div_pos hk3 hkm3) hys
    refine ⟨hxs, hys, hzs, ?_, ?_⟩
    · unfold gacExARHS
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · field_simp [ne_of_gt hkm1, ne_of_gt hkm2, ne_of_gt hkm3]; ring
      · field_simp [ne_of_gt hkm1, ne_of_gt hkm2, ne_of_gt hkm3]; ring
      · field_simp [ne_of_gt hkm1, ne_of_gt hkm2, ne_of_gt hkm3]; ring
    · intro z
      unfold gacExARHS
      simp
  · -- GAC Example (b) is weakly reversible and NOT reversible
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [gacExBNet3D, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.head
          ⟨⟨(0, 1, 0), (2, 0, 0)⟩, by simp [gacExBNet3D], rfl, rfl⟩
          (Relation.ReflTransGen.single
            ⟨⟨(2, 0, 0), (1, 0, 0)⟩, by simp [gacExBNet3D], rfl, rfl⟩)
      · exact Relation.ReflTransGen.head
          ⟨⟨(2, 0, 0), (1, 0, 0)⟩, by simp [gacExBNet3D], rfl, rfl⟩
          (Relation.ReflTransGen.single
            ⟨⟨(1, 0, 0), (0, 1, 0)⟩, by simp [gacExBNet3D], rfl, rfl⟩)
      · exact Relation.ReflTransGen.head
          ⟨⟨(1, 0, 0), (0, 1, 0)⟩, by simp [gacExBNet3D], rfl, rfl⟩
          (Relation.ReflTransGen.single
            ⟨⟨(0, 1, 0), (2, 0, 0)⟩, by simp [gacExBNet3D], rfl, rfl⟩)
      · exact Relation.ReflTransGen.single
          ⟨⟨(1, 0, 1), (1, 1, 0)⟩, by simp [gacExBNet3D], rfl, rfl⟩
      · exact Relation.ReflTransGen.single
          ⟨⟨(1, 1, 0), (1, 0, 1)⟩, by simp [gacExBNet3D], rfl, rfl⟩
    · simp [gacExBNet3D]
  · -- GAC Example (b): complex-balanced equilibrium, z-axis boundary equilibria, and strict Lyapunov dissipation
    intro k1 k2 k3 k4 k5 hk1 hk2 hk3 hk4 hk5
    set xs : ℝ := k1 / k3
    set ys : ℝ := k1 ^ 2 / (k2 * k3)
    set zs : ℝ := k4 * k1 ^ 2 / (k5 * k2 * k3)
    have hxs : 0 < xs := div_pos hk1 hk3
    have hys : 0 < ys := div_pos (sq_pos_of_pos hk1) (mul_pos hk2 hk3)
    have hzs : 0 < zs := div_pos (mul_pos hk4 (sq_pos_of_pos hk1)) (mul_pos (mul_pos hk5 hk2) hk3)
    refine ⟨hxs, hys, hzs, ?_, ?_, ?_⟩
    · unfold gacExBRHS
      dsimp only [xs, ys, zs]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · field_simp [ne_of_gt hk2, ne_of_gt hk3, ne_of_gt hk5]; ring
      · field_simp [ne_of_gt hk2, ne_of_gt hk3, ne_of_gt hk5]; ring
      · field_simp [ne_of_gt hk2, ne_of_gt hk3, ne_of_gt hk5]; ring
    · intro z
      unfold gacExBRHS
      simp
    · intro x y z hx hy hz
      set u : ℝ := x / xs
      set v : ℝ := y / ys
      set w : ℝ := z / zs
      have hu : 0 < u := div_pos hx hxs
      have hv : 0 < v := div_pos hy hys
      have hw : 0 < w := div_pos hz hzs
      set c1 : ℝ := k1 * xs
      set c2 : ℝ := k4 * xs * ys
      have hc1 : 0 < c1 := mul_pos hk1 hxs
      have hc2 : 0 < c2 := mul_pos (mul_pos hk4 hxs) hys
      have hx_eq : x = u * xs := by dsimp only [u]; field_simp [ne_of_gt hxs]
      have hy_eq : y = v * ys := by dsimp only [v]; field_simp [ne_of_gt hys]
      have hz_eq : z = w * zs := by dsimp only [w]; field_simp [ne_of_gt hzs]
      have hbal_k2 : k2 * ys = c1 := by
        dsimp only [c1, xs, ys]; field_simp [ne_of_gt hk2, ne_of_gt hk3]
      have hbal_k3 : k3 * xs ^ 2 = c1 := by
        dsimp only [c1, xs]; field_simp [ne_of_gt hk3]
      have hbal_k5 : k5 * xs * zs = c2 := by
        dsimp only [c2, xs, ys, zs]; field_simp [ne_of_gt hk2, ne_of_gt hk3, ne_of_gt hk5]
      -- Exact decomposition of dV/dt into cycle entropy dissipation + reversible pair dissipation
      have hdecomp :
          gacExBLyapunovDeriv k1 k2 k3 k4 k5 xs ys zs x y z =
            c1 * (u * Real.log (v / u) + v * Real.log (u ^ 2 / v) + u ^ 2 * Real.log (u / u ^ 2)) +
            c2 * u * ((v - w) * (Real.log w - Real.log v)) := by
        unfold gacExBLyapunovDeriv gacExBRHS
        dsimp only
        rw [show x / xs = u from rfl, show y / ys = v from rfl, show z / zs = w from rfl]
        have hrhs1 : -k1 * x + 2 * k2 * y - k3 * x ^ 2 = c1 * (-u + 2 * v - u ^ 2) := by
          rw [hx_eq, hy_eq]
          have : k1 * (u * xs) = c1 * u := by dsimp only [c1]; ring
          have : k2 * (v * ys) = c1 * v := by rw [← hbal_k2]; ring
          have : k3 * (u * xs) ^ 2 = c1 * u ^ 2 := by rw [← hbal_k3]; ring
          linarith
        have hrhs2 : k1 * x - k2 * y - k4 * x * y + k5 * x * z =
            c1 * (u - v) + c2 * u * (w - v) := by
          rw [hx_eq, hy_eq, hz_eq]
          have : k1 * (u * xs) = c1 * u := by dsimp only [c1]; ring
          have : k2 * (v * ys) = c1 * v := by rw [← hbal_k2]; ring
          have : k4 * (u * xs) * (v * ys) = c2 * u * v := by dsimp only [c2]; ring
          have : k5 * (u * xs) * (w * zs) = c2 * u * w := by rw [← hbal_k5]; ring
          linarith
        have hrhs3 : k4 * x * y - k5 * x * z = c2 * u * (v - w) := by
          rw [hx_eq, hy_eq, hz_eq]
          have : k4 * (u * xs) * (v * ys) = c2 * u * v := by dsimp only [c2]; ring
          have : k5 * (u * xs) * (w * zs) = c2 * u * w := by rw [← hbal_k5]; ring
          linarith
        rw [hrhs1, hrhs2, hrhs3]
        rw [Real.log_div (ne_of_gt hv) (ne_of_gt hu),
          Real.log_div (ne_of_gt (sq_pos_of_pos hu)) (ne_of_gt hv),
          Real.log_div (ne_of_gt hu) (ne_of_gt (sq_pos_of_pos hu)),
          Real.log_pow]
        push_cast
        ring
      rw [hdecomp]
      have hlyap := gacExB_lyapunov_nonpos_and_eq c1 c2 u v w hc1 hc2 hu hv hw
      refine ⟨hlyap.1, ?_⟩
      rw [hlyap.2]
      constructor
      · rintro ⟨hu1, hv1, hw1⟩
        exact ⟨by rw [hx_eq, hu1, one_mul], by rw [hy_eq, hv1, one_mul],
          by rw [hz_eq, hw1, one_mul]⟩
      · rintro ⟨hxe, hye, hze⟩
        exact ⟨by dsimp only [u]; rw [hxe, div_self (ne_of_gt hxs)],
          by dsimp only [v]; rw [hye, div_self (ne_of_gt hys)],
          by dsimp only [w]; rw [hze, div_self (ne_of_gt hzs)]⟩

end BioProblems.MassActionPowerLawPersistence
