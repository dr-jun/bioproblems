import BioProblems.Statements.FewSpeciesCRNIdentifiability

/-!
# Proofs for Identifiability from a Few Species for a Class of Biochemical Reaction Networks

Complete machine-checked Lean 4 proofs for Gabriela Jeronimo, Mercedes Pérez Millán,
and Pablo Solernó (2019), *Bulletin of Mathematical Biology* 81(7):2133–2175,
`arXiv:1811.08336` (`q-bio.MN`), including:
- General `L`-site stoichiometric conservation laws, futile-cycle Lie identifiability,
  Craciun–Pantea non-identifiability vs identifiable combination `psi`, and arbitrary-`L`
  Table 1 & Table 2 global injectivity;
- Direct mass-action ODE Lie-derivative structural identifiability of the 9-species,
  12-parameter 2-site phosphorylation network from `s_2^{(1..3)}`;
- Exact higher-order intermediate-species Leibniz-convolution formula (`L1153`),
  cumulative `K_m` cascade coefficient recursion (`L1555, L1641-L1642`), sharp Theorem 5.2
  derivative-order bound (`L908-L911`), and arbitrary `N`-layer Table 3 backward induction;
- Rigorous resolution of the Section 5.2 30-point binary-probe open conjecture (`L998`)
  for the full 22-species, 30-parameter 3-layer MAPK cascade;
- Formal counterexamples and corrected formulas for 3 verbatim published errata
  (`L551, L679, L1572, L1583, L1603, L1657, L1661`).
-/

namespace BioProblems.FewSpeciesCRNIdentifiability

/-! ### Shared Leibniz & Jet Unfolding Helpers -/

private lemma leibnizMul_congr {f f' g g' : ℕ → ℝ} {n : ℕ}
    (hf : ∀ j ≤ n, f j = f' j) (hg : ∀ j ≤ n, g j = g' j) :
    leibnizMul f g n = leibnizMul f' g' n := by
  unfold leibnizMul
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hf j hjn, hg (n - j) (Nat.sub_le n j)]

private lemma leibnizMul_zero_left {f g : ℕ → ℝ} {n : ℕ} (hf : ∀ j ≤ n, f j = 0) :
    leibnizMul f g n = 0 := by
  unfold leibnizMul
  apply Finset.sum_eq_zero
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hf j hjn]
  ring

private lemma leibnizMul_zero_right {f g : ℕ → ℝ} {n : ℕ} (hg : ∀ j ≤ n, g j = 0) :
    leibnizMul f g n = 0 := by
  unfold leibnizMul
  apply Finset.sum_eq_zero
  intro j hj
  rw [hg (n - j) (Nat.sub_le n j)]
  ring

private lemma leibnizMul_top_left {f g : ℕ → ℝ} {r : ℕ} (hf : ∀ j < r, f j = 0) :
    leibnizMul f g r = f r * g 0 := by
  unfold leibnizMul
  rw [Finset.sum_range_succ]
  have hsum : ∑ j ∈ Finset.range r, (Nat.choose r j : ℝ) * f j * g (r - j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hf j (Finset.mem_range.mp hj)]
    ring
  rw [hsum, zero_add, Nat.choose_self, Nat.sub_self]
  simp

private lemma leibnizMul_top_two_left {f g : ℕ → ℝ} {r : ℕ}
    (hf : ∀ j < r, f j = 0) (hg1 : g 1 = 0) :
    leibnizMul f g (r + 1) = f (r + 1) * g 0 := by
  unfold leibnizMul
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum : ∑ j ∈ Finset.range r, (Nat.choose (r + 1) j : ℝ) * f j * g (r + 1 - j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hf j (Finset.mem_range.mp hj)]
    ring
  rw [hsum, zero_add, show r + 1 - r = 1 by omega, hg1, Nat.choose_self, Nat.sub_self]
  simp

private lemma leibnizMul_zero (f g : ℕ → ℝ) : leibnizMul f g 0 = f 0 * g 0 := by
  unfold leibnizMul
  simp

private lemma leibnizMul_one (f g : ℕ → ℝ) : leibnizMul f g 1 = f 0 * g 1 + f 1 * g 0 := by
  unfold leibnizMul
  simp [Finset.sum_range_succ]

private lemma leibnizMul_two (f g : ℕ → ℝ) :
    leibnizMul f g 2 = f 0 * g 2 + 2 * f 1 * g 1 + f 2 * g 0 := by
  unfold leibnizMul
  simp [Finset.sum_range_succ, Nat.choose]

private lemma leibnizMul_three (f g : ℕ → ℝ) :
    leibnizMul f g 3 = f 0 * g 3 + 3 * f 1 * g 2 + 3 * f 2 * g 1 + f 3 * g 0 := by
  unfold leibnizMul
  simp [Finset.sum_range_succ, Nat.choose]

private lemma twoSiteJetFn_eq (k : TwoSiteParams) (x0 : TwoSiteState) :
    ∀ (n m : ℕ), m ≤ n → twoSiteJetFn k x0 n m = twoSiteJet k x0 m
  | 0, m, hm => by
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    rfl
  | n + 1, m, hm => by
    by_cases hmn : m ≤ n
    · dsimp only [twoSiteJetFn]
      rw [if_pos hmn]
      exact twoSiteJetFn_eq k x0 n m hmn
    · have hmeq : m = n + 1 := by omega
      subst hmeq
      rfl

private lemma twoSiteJet_zero (k : TwoSiteParams) (x0 : TwoSiteState) :
    twoSiteJet k x0 0 = x0 := rfl

private lemma twoSiteJet_succ (k : TwoSiteParams) (x0 : TwoSiteState) (n : ℕ) :
    twoSiteJet k x0 (n + 1) = twoSiteNext k (twoSiteJet k x0) n := by
  change (if n + 1 ≤ n then twoSiteJetFn k x0 n (n + 1)
    else twoSiteNext k (twoSiteJetFn k x0 n) n) = twoSiteNext k (twoSiteJet k x0) n
  rw [if_neg (by omega)]
  have hfn : ∀ j ≤ n, twoSiteJetFn k x0 n j = twoSiteJet k x0 j :=
    twoSiteJetFn_eq k x0 n
  have hfn_n : twoSiteJetFn k x0 n n = twoSiteJet k x0 n := hfn n le_rfl
  unfold twoSiteNext
  have h1 : leibnizMul (fun j => (twoSiteJetFn k x0 n j).y) (fun j => (twoSiteJetFn k x0 n j).s0) n =
      leibnizMul (fun j => (twoSiteJet k x0 j).y) (fun j => (twoSiteJet k x0 j).s0) n :=
    leibnizMul_congr (fun j hj => by rw [hfn j hj]) (fun j hj => by rw [hfn j hj])
  have h2 : leibnizMul (fun j => (twoSiteJetFn k x0 n j).y) (fun j => (twoSiteJetFn k x0 n j).s1) n =
      leibnizMul (fun j => (twoSiteJet k x0 j).y) (fun j => (twoSiteJet k x0 j).s1) n :=
    leibnizMul_congr (fun j hj => by rw [hfn j hj]) (fun j hj => by rw [hfn j hj])
  have h3 : leibnizMul (fun j => (twoSiteJetFn k x0 n j).ty) (fun j => (twoSiteJetFn k x0 n j).s1) n =
      leibnizMul (fun j => (twoSiteJet k x0 j).ty) (fun j => (twoSiteJet k x0 j).s1) n :=
    leibnizMul_congr (fun j hj => by rw [hfn j hj]) (fun j hj => by rw [hfn j hj])
  have h4 : leibnizMul (fun j => (twoSiteJetFn k x0 n j).ty) (fun j => (twoSiteJetFn k x0 n j).s2) n =
      leibnizMul (fun j => (twoSiteJet k x0 j).ty) (fun j => (twoSiteJet k x0 j).s2) n :=
    leibnizMul_congr (fun j hj => by rw [hfn j hj]) (fun j hj => by rw [hfn j hj])
  simp only [h1, h2, h3, h4, hfn_n]

private lemma mapk3JetFn_eq (k : MAPK3Params) (x0 : MAPK3State) :
    ∀ (n m : ℕ), m ≤ n → mapk3JetFn k x0 n m = mapk3Jet k x0 m
  | 0, m, hm => by
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    rfl
  | n + 1, m, hm => by
    by_cases hmn : m ≤ n
    · dsimp only [mapk3JetFn]
      rw [if_pos hmn]
      exact mapk3JetFn_eq k x0 n m hmn
    · have hmeq : m = n + 1 := by omega
      subst hmeq
      rfl

private lemma mapk3Jet_zero (k : MAPK3Params) (x0 : MAPK3State) :
    mapk3Jet k x0 0 = x0 := rfl

private lemma mapk3Jet_succ (k : MAPK3Params) (x0 : MAPK3State) (n : ℕ) :
    mapk3Jet k x0 (n + 1) = mapk3Next k (mapk3Jet k x0) n := by
  change (if n + 1 ≤ n then mapk3JetFn k x0 n (n + 1)
    else mapk3Next k (mapk3JetFn k x0 n) n) = mapk3Next k (mapk3Jet k x0) n
  rw [if_neg (by omega)]
  have hfn : ∀ j ≤ n, mapk3JetFn k x0 n j = mapk3Jet k x0 j :=
    mapk3JetFn_eq k x0 n
  have hfn_n : mapk3JetFn k x0 n n = mapk3Jet k x0 n := hfn n le_rfl
  unfold mapk3Next
  have h1 : leibnizMul (fun j => (mapk3JetFn k x0 n j).e) (fun j => (mapk3JetFn k x0 n j).s10) n =
      leibnizMul (fun j => (mapk3Jet k x0 j).e) (fun j => (mapk3Jet k x0 j).s10) n :=
    leibnizMul_congr (fun j hj => by rw [hfn j hj]) (fun j hj => by rw [hfn j hj])
  have h2 : leibnizMul (fun j => (mapk3JetFn k x0 n j).f1) (fun j => (mapk3JetFn k x0 n j).s11) n =
      leibnizMul (fun j => (mapk3Jet k x0 j).f1) (fun j => (mapk3Jet k x0 j).s11) n :=
    leibnizMul_congr (fun j hj => by rw [hfn j hj]) (fun j hj => by rw [hfn j hj])
  have h3 : leibnizMul (fun j => (mapk3JetFn k x0 n j).s11) (fun j => (mapk3JetFn k x0 n j).s20) n =
      leibnizMul (fun j => (mapk3Jet k x0 j).s11) (fun j => (mapk3Jet k x0 j).s20) n :=
    leibnizMul_congr (fun j hj => by rw [hfn j hj]) (fun j hj => by rw [hfn j hj])
  have h4 : leibnizMul (fun j => (mapk3JetFn k x0 n j).s11) (fun j => (mapk3JetFn k x0 n j).s21) n =
      leibnizMul (fun j => (mapk3Jet k x0 j).s11) (fun j => (mapk3Jet k x0 j).s21) n :=
    leibnizMul_congr (fun j hj => by rw [hfn j hj]) (fun j hj => by rw [hfn j hj])
  have h5 : leibnizMul (fun j => (mapk3JetFn k x0 n j).f2) (fun j => (mapk3JetFn k x0 n j).s22) n =
      leibnizMul (fun j => (mapk3Jet k x0 j).f2) (fun j => (mapk3Jet k x0 j).s22) n :=
    leibnizMul_congr (fun j hj => by rw [hfn j hj]) (fun j hj => by rw [hfn j hj])
  have h6 : leibnizMul (fun j => (mapk3JetFn k x0 n j).f2) (fun j => (mapk3JetFn k x0 n j).s21) n =
      leibnizMul (fun j => (mapk3Jet k x0 j).f2) (fun j => (mapk3Jet k x0 j).s21) n :=
    leibnizMul_congr (fun j hj => by rw [hfn j hj]) (fun j hj => by rw [hfn j hj])
  have h7 : leibnizMul (fun j => (mapk3JetFn k x0 n j).s22) (fun j => (mapk3JetFn k x0 n j).s30) n =
      leibnizMul (fun j => (mapk3Jet k x0 j).s22) (fun j => (mapk3Jet k x0 j).s30) n :=
    leibnizMul_congr (fun j hj => by rw [hfn j hj]) (fun j hj => by rw [hfn j hj])
  have h8 : leibnizMul (fun j => (mapk3JetFn k x0 n j).s22) (fun j => (mapk3JetFn k x0 n j).s31) n =
      leibnizMul (fun j => (mapk3Jet k x0 j).s22) (fun j => (mapk3Jet k x0 j).s31) n :=
    leibnizMul_congr (fun j hj => by rw [hfn j hj]) (fun j hj => by rw [hfn j hj])
  have h9 : leibnizMul (fun j => (mapk3JetFn k x0 n j).f3) (fun j => (mapk3JetFn k x0 n j).s32) n =
      leibnizMul (fun j => (mapk3Jet k x0 j).f3) (fun j => (mapk3Jet k x0 j).s32) n :=
    leibnizMul_congr (fun j hj => by rw [hfn j hj]) (fun j hj => by rw [hfn j hj])
  have h10 : leibnizMul (fun j => (mapk3JetFn k x0 n j).f3) (fun j => (mapk3JetFn k x0 n j).s31) n =
      leibnizMul (fun j => (mapk3Jet k x0 j).f3) (fun j => (mapk3Jet k x0 j).s31) n :=
    leibnizMul_congr (fun j hj => by rw [hfn j hj]) (fun j hj => by rw [hfn j hj])
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfn_n]

/-! ### Proof 1: Multisite Conservation, Futile Cycle, Craciun–Pantea & Arbitrary-`L` Table 2 Injectivity -/

private lemma multisiteChainProd_pos {n : ℕ} (p : MultisiteParams (n + 1)) (hp : p.Pos) (k : ℕ) :
    0 < multisiteChainProd p k := by
  unfold multisiteChainProd
  apply Finset.prod_pos
  intro j _
  split_ifs with h
  · exact mul_pos (hp _).2.2.1 (hp _).1
  · norm_num

private lemma table2CoeffMap_injective {n : ℕ} (p q : MultisiteParams (n + 1))
    (hp : p.Pos) (hq : q.Pos) (heq : table2CoeffMap p = table2CoeffMap q) : p = q := by
  have hcTop : p.c (Fin.last n) = q.c (Fin.last n) := congrArg Table2Coeffs.cTop heq
  have htaTop : p.ta (Fin.last n) = q.ta (Fin.last n) := by
    have h := congrArg Table2Coeffs.negTaTop heq
    dsimp [table2CoeffMap] at h
    linarith
  have htbTop : p.tb (Fin.last n) = q.tb (Fin.last n) := congrArg Table2Coeffs.tbTop heq
  have haTop : p.a (Fin.last n) = q.a (Fin.last n) := by
    have h := congrArg Table2Coeffs.caTop heq
    dsimp [table2CoeffMap] at h
    rw [hcTop] at h
    exact mul_left_cancel₀ (ne_of_gt (hq (Fin.last n)).2.2.1) h
  have hbTop : p.b (Fin.last n) = q.b (Fin.last n) := by
    have h := congrArg Table2Coeffs.negCKTop heq
    dsimp [table2CoeffMap] at h
    rw [hcTop] at h
    have hqne : q.c (Fin.last n) ≠ 0 := ne_of_gt (hq (Fin.last n)).2.2.1
    have hK : p.b (Fin.last n) + q.c (Fin.last n) = q.b (Fin.last n) + q.c (Fin.last n) := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr hqne)
      simpa [neg_mul] using h
    linarith
  have htcTop : p.tc (Fin.last n) = q.tc (Fin.last n) := by
    have h := congrArg Table2Coeffs.negTbTKTop heq
    dsimp [table2CoeffMap] at h
    rw [htbTop] at h
    have hqne : q.tb (Fin.last n) ≠ 0 := ne_of_gt (hq (Fin.last n)).2.2.2.2.1
    have hK : q.tb (Fin.last n) + p.tc (Fin.last n) = q.tb (Fin.last n) + q.tc (Fin.last n) := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr hqne)
      simpa [neg_mul] using h
    linarith
  have ha_all : ∀ i : Fin (n + 1), p.a i = q.a i := by
    intro i
    refine Fin.lastCases haTop ?_ i
    intro j
    have h := congrFun (congrArg Table2Coeffs.negCAA heq) j
    dsimp [table2CoeffMap] at h
    rw [hcTop, haTop] at h
    have hne : -(q.c (Fin.last n) * q.a (Fin.last n)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (ne_of_gt (hq _).2.2.1) (ne_of_gt (hq _).1))
    apply mul_left_cancel₀ hne
    linarith
  have hta_all : ∀ i : Fin (n + 1), p.ta i = q.ta i := by
    intro i
    refine Fin.lastCases htaTop ?_ i
    intro j
    have h := congrFun (congrArg Table2Coeffs.taProd heq) j
    dsimp [table2CoeffMap] at h
    rw [htaTop] at h
    exact mul_left_cancel₀ (ne_of_gt (hq _).2.2.2.1) h
  have hK_all : ∀ i : Fin (n + 1), p.b i + p.c i = q.b i + q.c i := by
    intro i
    refine Fin.lastCases (by rw [hbTop, hcTop]) ?_ i
    intro j
    have h := congrFun (congrArg Table2Coeffs.caK heq) j
    dsimp [table2CoeffMap] at h
    rw [hcTop, haTop] at h
    have hne : q.c (Fin.last n) * q.a (Fin.last n) ≠ 0 :=
      mul_ne_zero (ne_of_gt (hq _).2.2.1) (ne_of_gt (hq _).1)
    exact mul_left_cancel₀ hne h
  have htK_all : ∀ i : Fin (n + 1), p.tb i + p.tc i = q.tb i + q.tc i := by
    intro i
    refine Fin.lastCases (by rw [htbTop, htcTop]) ?_ i
    intro j
    have h := congrFun (congrArg Table2Coeffs.negTaTK heq) j
    dsimp [table2CoeffMap] at h
    rw [htaTop] at h
    have hne : -q.ta (Fin.last n) ≠ 0 := neg_ne_zero.mpr (ne_of_gt (hq _).2.2.2.1)
    apply mul_left_cancel₀ hne
    linarith
  have hback : ∀ m : ℕ, m ≤ n →
      p.c ⟨n - m, by omega⟩ = q.c ⟨n - m, by omega⟩ ∧
      p.tb ⟨n - m, by omega⟩ = q.tb ⟨n - m, by omega⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hmn
      have hprod : multisiteChainProd p m = multisiteChainProd q m := by
        unfold multisiteChainProd
        apply Finset.prod_congr rfl
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        have hjn : j ≤ n := by omega
        have hlt : n - j < n + 1 := by omega
        rw [dif_pos hlt, dif_pos hlt, (ih j hjm hjn).1, ha_all]
      have hprod_pos : 0 < multisiteChainProd q m := multisiteChainProd_pos q hq m
      have hprod_ne : multisiteChainProd q m ≠ 0 := ne_of_gt hprod_pos
      have hcu := congrFun (congrArg Table2Coeffs.ykU heq) ⟨m, by omega⟩
      have htv := congrFun (congrArg Table2Coeffs.ykV heq) ⟨m, by omega⟩
      dsimp [table2CoeffMap] at hcu htv
      rw [hprod] at hcu htv
      exact ⟨mul_right_cancel₀ hprod_ne hcu, mul_right_cancel₀ hprod_ne htv⟩
  have hc_all : ∀ i : Fin (n + 1), p.c i = q.c i := by
    intro i
    have hm : n - i.val ≤ n := Nat.sub_le n i.val
    have h := (hback (n - i.val) hm).1
    have hidx : (⟨n - (n - i.val), by omega⟩ : Fin (n + 1)) = i := by
      ext; dsimp; omega
    rwa [hidx] at h
  have htb_all : ∀ i : Fin (n + 1), p.tb i = q.tb i := by
    intro i
    have hm : n - i.val ≤ n := Nat.sub_le n i.val
    have h := (hback (n - i.val) hm).2
    have hidx : (⟨n - (n - i.val), by omega⟩ : Fin (n + 1)) = i := by
      ext; dsimp; omega
    rwa [hidx] at h
  have hb_all : ∀ i : Fin (n + 1), p.b i = q.b i := by
    intro i
    have h1 := hK_all i
    have h2 := hc_all i
    linarith
  have htc_all : ∀ i : Fin (n + 1), p.tc i = q.tc i := by
    intro i
    have h1 := htK_all i
    have h2 := htb_all i
    linarith
  cases p; cases q
  congr 1 <;> funext i
  · exact ha_all i
  · exact hb_all i
  · exact hc_all i
  · exact hta_all i
  · exact htb_all i
  · exact htc_all i

theorem solution_multisite_conservation_and_single_component_identifiability :
    StatementMultisiteConservationAndSingleComponentIdentifiability := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L p x
    refine ⟨?_, ?_, ?_⟩
    · unfold multisiteDotY multisiteDotU
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      ring
    · unfold multisiteDotTY multisiteDotV
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      ring
    · unfold multisiteDotS multisiteDotU multisiteDotV
      rw [Finset.sum_add_distrib]
      have h1 : ∑ k : Fin (L + 1), ∑ i : Fin L,
          (if i.castSucc = k then -p.a i * x.y * x.s i.castSucc + p.b i * x.u i + p.tc i * x.v i else 0) =
          ∑ i : Fin L, (-p.a i * x.y * x.s i.castSucc + p.b i * x.u i + p.tc i * x.v i) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        simp
      have h2 : ∑ k : Fin (L + 1), ∑ i : Fin L,
          (if i.succ = k then p.c i * x.u i - p.ta i * x.ty * x.s i.succ + p.tb i * x.v i else 0) =
          ∑ i : Fin L, (p.c i * x.u i - p.ta i * x.ty * x.s i.succ + p.tb i * x.v i) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        simp
      rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      ring
  · intro a b c ta tb tc a' b' c' ta' tb' tc' _ _ hc _ htb _ _ _ _ _ _ _ hEq
    have h_u := hEq 1 0 0 0 0 0
    have h_v := hEq 0 1 0 0 0 0
    have h_fs := hEq 0 0 0 1 0 1
    have h_es := hEq 0 0 1 0 1 0
    unfold futileDotS1 futileDdotS1 at h_u h_v h_fs h_es
    have hc_eq : c = c' := by linarith [h_u.1]
    have htb_eq : tb = tb' := by linarith [h_v.1]
    have hta_eq : ta = ta' := by linarith [h_fs.1]
    have ha_eq : a = a' := by
      have h : c * a = c' * a' := by linarith [h_es.2]
      rw [hc_eq] at h
      exact mul_left_cancel₀ (by linarith) h
    have hb_eq : b = b' := by
      have h : -(c * (b + c)) = -(c' * (b' + c')) := by linarith [h_u.2]
      rw [hc_eq] at h
      have hK : b + c' = b' + c' := mul_left_cancel₀ (by linarith : c' ≠ 0) (by linarith)
      linarith
    have htc_eq : tc = tc' := by
      have h : -(tb * (tb + tc)) = -(tb' * (tb' + tc')) := by linarith [h_v.2]
      rw [htb_eq] at h
      have hK : tb' + tc = tb' + tc' := mul_left_cancel₀ (by linarith : tb' ≠ 0) (by linarith)
      linarith
    exact ⟨ha_eq, hb_eq, hc_eq, hta_eq, htb_eq, htc_eq⟩
  · refine ⟨?_, ?_⟩
    · intro x1 x2
      unfold cpDotX1 cpDotX2
      constructor <;> ring
    · intro k1 k2 k3 k4 k5 k6 k1' k2' k3' k4' k5' k6' hEq
      have h10 := hEq 1 0
      have h01 := hEq 0 1
      have h11 := hEq 1 1
      unfold cpDotX1 at h10 h01 h11
      unfold cpIdentComb
      refine Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
  · intro n p q hp hq heq
    exact table2CoeffMap_injective p q hp hq heq

/-! ### Proof 2: Direct ODE Lie-Derivative Identifiability of 2-Site Phosphorylation (`L654-L684`) -/

private lemma twoSiteEval12_values (k : TwoSiteParams) :
    twoSiteEval12 k ⟨0, by omega⟩ = k.c2 ∧
    twoSiteEval12 k ⟨1, by omega⟩ = -k.ta2 ∧
    twoSiteEval12 k ⟨2, by omega⟩ = k.tb2 ∧
    twoSiteEval12 k ⟨3, by omega⟩ = k.a2 * k.c2 ∧
    twoSiteEval12 k ⟨4, by omega⟩ = -k.c2 * (k.b2 + k.c2) ∧
    twoSiteEval12 k ⟨5, by omega⟩ = -k.tb2 * (k.tb2 + k.tc2) ∧
    twoSiteEval12 k ⟨6, by omega⟩ = k.ta2 * (k.ta1 + 2 * k.ta2 + k.tb2) ∧
    twoSiteEval12 k ⟨7, by omega⟩ = -k.ta2 * (k.tb1 + k.tc1) ∧
    twoSiteEval12 k ⟨8, by omega⟩ = -k.a2 * k.c2 * (k.a1 + 2 * k.a2 + k.b2 + k.c2) ∧
    twoSiteEval12 k ⟨9, by omega⟩ = k.a2 * k.c2 * (k.b1 + k.c1) ∧
    twoSiteEval12 k ⟨10, by omega⟩ = k.a2 * k.c1 * k.c2 ∧
    twoSiteEval12 k ⟨11, by omega⟩ = k.a2 * k.c2 * k.tb1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [twoSiteEval12, twoSiteProbe, twoSiteProbeOrder, twoSiteJet_succ, twoSiteJet_zero,
      twoSiteNext, leibnizMul_zero]
  · simp [twoSiteEval12, twoSiteProbe, twoSiteProbeOrder, twoSiteJet_succ, twoSiteJet_zero,
      twoSiteNext, leibnizMul_zero]
  · simp [twoSiteEval12, twoSiteProbe, twoSiteProbeOrder, twoSiteJet_succ, twoSiteJet_zero,
      twoSiteNext, leibnizMul_zero]
  · simp [twoSiteEval12, twoSiteProbe, twoSiteProbeOrder, twoSiteJet_succ, twoSiteJet_zero,
      twoSiteNext, leibnizMul_zero, leibnizMul_one]; ring
  · simp [twoSiteEval12, twoSiteProbe, twoSiteProbeOrder, twoSiteJet_succ, twoSiteJet_zero,
      twoSiteNext, leibnizMul_zero, leibnizMul_one]; ring
  · simp [twoSiteEval12, twoSiteProbe, twoSiteProbeOrder, twoSiteJet_succ, twoSiteJet_zero,
      twoSiteNext, leibnizMul_zero, leibnizMul_one]; ring
  · simp [twoSiteEval12, twoSiteProbe, twoSiteProbeOrder, twoSiteJet_succ, twoSiteJet_zero,
      twoSiteNext, leibnizMul_zero, leibnizMul_one]; ring
  · simp [twoSiteEval12, twoSiteProbe, twoSiteProbeOrder, twoSiteJet_succ, twoSiteJet_zero,
      twoSiteNext, leibnizMul_zero, leibnizMul_one]
  · simp only [twoSiteEval12, twoSiteProbe, twoSiteProbeOrder]
    set x0 : TwoSiteState := { s0 := 1, s1 := 1, y := 1 }
    have h0 : twoSiteJet k x0 0 = x0 := rfl
    have h1 : twoSiteJet k x0 1 =
        { s0 := -k.a1, s1 := -k.a2, s2 := 0, u1 := k.a1, u2 := k.a2,
          v1 := 0, v2 := 0, y := -k.a1 - k.a2, ty := 0 } := by
      rw [twoSiteJet_succ]
      simp [twoSiteNext, leibnizMul_zero, h0, x0]
    have h2 : (twoSiteJet k x0 2).u2 = -k.a2 * (k.a1 + 2 * k.a2 + k.b2 + k.c2) ∧
        (twoSiteJet k x0 2).v2 = 0 ∧ (twoSiteJet k x0 2).ty = 0 := by
      rw [twoSiteJet_succ]
      simp [twoSiteNext, leibnizMul_one, h0, h1, x0]; ring
    rw [twoSiteJet_succ]
    simp [twoSiteNext, leibnizMul_two, h0, h1, h2.1, h2.2.1, h2.2.2, x0]; ring
  · simp only [twoSiteEval12, twoSiteProbe, twoSiteProbeOrder]
    set x0 : TwoSiteState := { s1 := 1, u1 := 1 }
    have h0 : twoSiteJet k x0 0 = x0 := rfl
    have h1 : twoSiteJet k x0 1 =
        { s0 := k.b1, s1 := k.c1, s2 := 0, u1 := -(k.b1 + k.c1), u2 := 0,
          v1 := 0, v2 := 0, y := k.b1 + k.c1, ty := 0 } := by
      rw [twoSiteJet_succ]
      simp [twoSiteNext, leibnizMul_zero, h0, x0]
    have h2 : (twoSiteJet k x0 2).u2 = k.a2 * (k.b1 + k.c1) ∧
        (twoSiteJet k x0 2).v2 = 0 ∧ (twoSiteJet k x0 2).ty = 0 := by
      rw [twoSiteJet_succ]
      simp [twoSiteNext, leibnizMul_one, h0, h1, x0]
    rw [twoSiteJet_succ]
    simp [twoSiteNext, leibnizMul_two, h0, h1, h2.1, h2.2.1, h2.2.2, x0]; ring
  · simp only [twoSiteEval12, twoSiteProbe, twoSiteProbeOrder]
    set x0 : TwoSiteState := { y := 1, u1 := 1 }
    have h0 : twoSiteJet k x0 0 = x0 := rfl
    have h1 : twoSiteJet k x0 1 =
        { s0 := k.b1, s1 := k.c1, s2 := 0, u1 := -(k.b1 + k.c1), u2 := 0,
          v1 := 0, v2 := 0, y := k.b1 + k.c1, ty := 0 } := by
      rw [twoSiteJet_succ]
      simp [twoSiteNext, leibnizMul_zero, h0, x0]
    have h2 : (twoSiteJet k x0 2).u2 = k.a2 * k.c1 ∧
        (twoSiteJet k x0 2).v2 = 0 ∧ (twoSiteJet k x0 2).ty = 0 := by
      rw [twoSiteJet_succ]
      simp [twoSiteNext, leibnizMul_one, h0, h1, x0]
    rw [twoSiteJet_succ]
    simp [twoSiteNext, leibnizMul_two, h0, h1, h2.1, h2.2.1, h2.2.2, x0]; ring
  · simp only [twoSiteEval12, twoSiteProbe, twoSiteProbeOrder]
    set x0 : TwoSiteState := { y := 1, v1 := 1 }
    have h0 : twoSiteJet k x0 0 = x0 := rfl
    have h1 : twoSiteJet k x0 1 =
        { s0 := k.tc1, s1 := k.tb1, s2 := 0, u1 := 0, u2 := 0,
          v1 := -(k.tb1 + k.tc1), v2 := 0, y := 0, ty := k.tb1 + k.tc1 } := by
      rw [twoSiteJet_succ]
      simp [twoSiteNext, leibnizMul_zero, h0, x0]
    have h2 : (twoSiteJet k x0 2).u2 = k.a2 * k.tb1 ∧
        (twoSiteJet k x0 2).v2 = 0 ∧ (twoSiteJet k x0 2).s2 = 0 := by
      rw [twoSiteJet_succ]
      simp [twoSiteNext, leibnizMul_one, h0, h1, x0]
    rw [twoSiteJet_succ]
    simp [twoSiteNext, leibnizMul_two, h0, h1, h2.1, h2.2.1, h2.2.2, x0]; ring

theorem solution_two_site_multisite_lie_identifiability :
    StatementTwoSiteMultisiteLieIdentifiability := by
  have hrec : ∀ k : TwoSiteParams, k.Pos → twoSiteRecover12 (twoSiteEval12 k) = k := by
    intro k hk
    rcases hk with ⟨_, _, _, ha2, _, hc2, _, _, _, hta2, htb2, _⟩
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := twoSiteEval12_values k
    have ha2ne : k.a2 ≠ 0 := ne_of_gt ha2
    have hc2ne : k.c2 ≠ 0 := ne_of_gt hc2
    have hta2ne : k.ta2 ≠ 0 := ne_of_gt hta2
    have htb2ne : k.tb2 ≠ 0 := ne_of_gt htb2
    cases k
    unfold twoSiteRecover12
    dsimp only at *
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    congr 1 <;> (field_simp [ha2ne, hc2ne, hta2ne, htb2ne]; try ring)
  refine ⟨hrec, ?_⟩
  intro k1 k2 hk1 hk2 hEq
  have heval : twoSiteEval12 k1 = twoSiteEval12 k2 := by
    funext i
    unfold twoSiteEval12
    have hord : 1 ≤ twoSiteProbeOrder i ∧ twoSiteProbeOrder i ≤ 3 := by
      fin_cases i <;> simp [twoSiteProbeOrder]
    exact hEq (twoSiteProbe i) (twoSiteProbeOrder i) hord.1 hord.2
  rw [← hrec k1 hk1, ← hrec k2 hk2, heval]

/-! ### Proof 3: General `N`-Layer Cascade Theory (`L908-L949`, `L1153`, `L1555-L1643`) -/

private lemma cascadeCumProd_pos {N : ℕ} {L' : Fin N → ℕ}
    (P : CascadeParams N L') (hP : CascadeParamsPos P) (m : Fin N) :
    0 < cascadeCumProd P m := by
  unfold cascadeCumProd
  apply Finset.prod_pos
  intro i _
  exact mul_pos (hP i _).2.2.1 (hP i _).1

theorem solution_general_cascade_order_bound_and_coefficient_recursion :
    StatementGeneralCascadeOrderBoundAndCoefficientRecursion := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a K w z1 z2 hrec ell
    induction ell with
    | zero => simp
    | succ n ih =>
      rw [hrec n, ih, Finset.sum_range_succ]
      have hterm : ∑ j ∈ Finset.range n, (-K) ^ (n - j) * a * leibnizMul z1 z2 j =
          -K * ∑ j ∈ Finset.range n, (-K) ^ (n - 1 - j) * a * leibnizMul z1 z2 j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hjn : j < n := Finset.mem_range.mp hj
        have hexp : n - j = (n - 1 - j) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      rw [hterm, pow_succ]
      ring
  · intro c a K alpha K0 r
    induction r with
    | zero =>
      simp [cascadeCseq, cascadeCtilde]
    | succ n ih =>
      rw [cascadeCseq, cascadeCtilde, ih.1, ih.2, Finset.prod_range_succ, Finset.sum_range_succ]
      constructor <;> ring
  · refine ⟨?_, ?_, ?_⟩
    · intro N L hN hL
      have hbound : ∀ m : Fin N,
          2 * (N - (m.val + 1)) + 1 ≤ cascadeMaxOrder N L ∧
          2 * (N - (m.val + 1)) + 2 ≤ cascadeMaxOrder N L ∧
          ∀ k : ℕ, k ≤ L m - 1 → 2 * (N - (m.val + 1)) + 2 * k + 1 ≤ cascadeMaxOrder N L := by
        intro m
        have hsup : 2 * (N - (m.val + 1) + L m) - 1 ≤ cascadeMaxOrder N L :=
          le_trans (Finset.le_sup (f := fun j : Fin N => 2 * (N - (j.val + 1) + L j) - 1)
            (Finset.mem_univ m)) (le_max_right _ _)
        have h2N : 2 * N ≤ cascadeMaxOrder N L := le_max_left _ _
        have hLm : 1 ≤ L m := hL m
        refine ⟨by omega, by omega, ?_⟩
        intro k hk
        omega
      refine ⟨hbound, ?_⟩
      by_cases hcase : Finset.univ.sup (fun m : Fin N => 2 * (N - (m.val + 1) + L m) - 1) ≤ 2 * N
      · left
        refine ⟨⟨0, hN⟩, ?_⟩
        unfold cascadeMaxOrder
        rw [max_eq_left hcase]
        dsimp
        omega
      · right
        push Not at hcase
        have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup Finset.univ hne
          (fun j : Fin N => 2 * (N - (j.val + 1) + L j) - 1)
        refine ⟨m, L m - 1, le_rfl, ?_⟩
        have hLm : 1 ≤ L m := hL m
        unfold cascadeMaxOrder
        rw [max_eq_right (le_of_lt hcase), hm]
        omega
    · unfold cascadeMaxOrder; decide
    · unfold cascadeMaxOrder; decide
  · intro N L' P Q hP hQ hTab
    have hback : ∀ d : ℕ, ∀ m : Fin N, N - 1 - m.val = d → P m = Q m := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro m hd
        have hgt : ∀ i : Fin N, m.val < i.val → P i = Q i := by
          intro i hmi
          exact ih (N - 1 - i.val) (by omega) i rfl
        have hCm : cascadeCumProd P m = cascadeCumProd Q m := by
          unfold cascadeCumProd
          apply Finset.prod_congr rfl
          intro i hi
          rw [hgt i (Finset.mem_filter.mp hi).2]
        have hKm : cascadeCumK P m = cascadeCumK Q m := by
          unfold cascadeCumK
          apply Finset.sum_congr rfl
          intro i hi
          rw [hgt i (Finset.mem_filter.mp hi).2]
        have hCm_ne : cascadeCumProd Q m ≠ 0 := ne_of_gt (cascadeCumProd_pos Q hQ m)
        have htm := hTab m
        have ht2 : table2CoeffMap (P m) = table2CoeffMap (Q m) := by
          have hcTop : (P m).c (Fin.last (L' m)) = (Q m).c (Fin.last (L' m)) := by
            have h := congrArg Table3LayerCoeffs.cTop htm
            dsimp [table3CascadeMap] at h
            rw [hCm] at h
            exact mul_right_cancel₀ hCm_ne h
          have hnegTaTop : -(P m).ta (Fin.last (L' m)) = -(Q m).ta (Fin.last (L' m)) := by
            have h := congrArg Table3LayerCoeffs.negTaTop htm
            dsimp [table3CascadeMap] at h
            rw [hCm] at h
            exact mul_right_cancel₀ hCm_ne h
          have htbTop : (P m).tb (Fin.last (L' m)) = (Q m).tb (Fin.last (L' m)) := by
            have h := congrArg Table3LayerCoeffs.tbTop htm
            dsimp [table3CascadeMap] at h
            rw [hCm] at h
            exact mul_right_cancel₀ hCm_ne h
          have hcaTop : (P m).c (Fin.last (L' m)) * (P m).a (Fin.last (L' m)) =
              (Q m).c (Fin.last (L' m)) * (Q m).a (Fin.last (L' m)) := by
            have h := congrArg Table3LayerCoeffs.caTop htm
            dsimp [table3CascadeMap] at h
            rw [hCm] at h
            exact mul_right_cancel₀ hCm_ne h
          have hnegCKTop : -(P m).c (Fin.last (L' m)) * ((P m).b (Fin.last (L' m)) + (P m).c (Fin.last (L' m))) =
              -(Q m).c (Fin.last (L' m)) * ((Q m).b (Fin.last (L' m)) + (Q m).c (Fin.last (L' m))) := by
            have h := congrArg Table3LayerCoeffs.negCKSumTop htm
            dsimp [table3CascadeMap] at h
            rw [hCm, hKm] at h
            have h' := mul_right_cancel₀ hCm_ne h
            rw [hcTop] at h' ⊢
            linarith
          have hnegTbTKTop : -(P m).tb (Fin.last (L' m)) * ((P m).tb (Fin.last (L' m)) + (P m).tc (Fin.last (L' m))) =
              -(Q m).tb (Fin.last (L' m)) * ((Q m).tb (Fin.last (L' m)) + (Q m).tc (Fin.last (L' m))) := by
            have h := congrArg Table3LayerCoeffs.negTbTKSumTop htm
            dsimp [table3CascadeMap] at h
            rw [hCm, hKm] at h
            have h' := mul_right_cancel₀ hCm_ne h
            rw [htbTop] at h' ⊢
            linarith
          have htaProd : (fun j : Fin (L' m) => (P m).ta (Fin.last (L' m)) * (P m).ta j.castSucc) =
              (fun j : Fin (L' m) => (Q m).ta (Fin.last (L' m)) * (Q m).ta j.castSucc) := by
            funext j
            have h := congrFun (congrArg Table3LayerCoeffs.taProd htm) j
            dsimp [table3CascadeMap] at h
            rw [hCm] at h
            exact mul_right_cancel₀ hCm_ne h
          have hnegTaTK : (fun j : Fin (L' m) => -(P m).ta (Fin.last (L' m)) * ((P m).tb j.castSucc + (P m).tc j.castSucc)) =
              (fun j : Fin (L' m) => -(Q m).ta (Fin.last (L' m)) * ((Q m).tb j.castSucc + (Q m).tc j.castSucc)) := by
            funext j
            have h := congrFun (congrArg Table3LayerCoeffs.negTaTK htm) j
            dsimp [table3CascadeMap] at h
            rw [hCm] at h
            exact mul_right_cancel₀ hCm_ne h
          have hnegCAA : (fun j : Fin (L' m) => -(P m).c (Fin.last (L' m)) * (P m).a (Fin.last (L' m)) * (P m).a j.castSucc) =
              (fun j : Fin (L' m) => -(Q m).c (Fin.last (L' m)) * (Q m).a (Fin.last (L' m)) * (Q m).a j.castSucc) := by
            funext j
            have h := congrFun (congrArg Table3LayerCoeffs.negCAA htm) j
            dsimp [table3CascadeMap] at h
            rw [hCm] at h
            exact mul_right_cancel₀ hCm_ne h
          have hcaK : (fun j : Fin (L' m) => (P m).c (Fin.last (L' m)) * (P m).a (Fin.last (L' m)) * ((P m).b j.castSucc + (P m).c j.castSucc)) =
              (fun j : Fin (L' m) => (Q m).c (Fin.last (L' m)) * (Q m).a (Fin.last (L' m)) * ((Q m).b j.castSucc + (Q m).c j.castSucc)) := by
            funext j
            have h := congrFun (congrArg Table3LayerCoeffs.caK htm) j
            dsimp [table3CascadeMap] at h
            rw [hCm] at h
            exact mul_right_cancel₀ hCm_ne h
          have hykU : (fun k : Fin (L' m + 1) =>
                (P m).c ⟨L' m - k.val, Nat.lt_succ_of_le (Nat.sub_le (L' m) k.val)⟩ * multisiteChainProd (P m) k.val) =
              (fun k : Fin (L' m + 1) =>
                (Q m).c ⟨L' m - k.val, Nat.lt_succ_of_le (Nat.sub_le (L' m) k.val)⟩ * multisiteChainProd (Q m) k.val) := by
            funext k
            have h := congrFun (congrArg Table3LayerCoeffs.ykU htm) k
            dsimp [table3CascadeMap] at h
            rw [hCm] at h
            exact mul_right_cancel₀ hCm_ne h
          have hykV : (fun k : Fin (L' m + 1) =>
                (P m).tb ⟨L' m - k.val, Nat.lt_succ_of_le (Nat.sub_le (L' m) k.val)⟩ * multisiteChainProd (P m) k.val) =
              (fun k : Fin (L' m + 1) =>
                (Q m).tb ⟨L' m - k.val, Nat.lt_succ_of_le (Nat.sub_le (L' m) k.val)⟩ * multisiteChainProd (Q m) k.val) := by
            funext k
            have h := congrFun (congrArg Table3LayerCoeffs.ykV htm) k
            dsimp [table3CascadeMap] at h
            rw [hCm] at h
            exact mul_right_cancel₀ hCm_ne h
          unfold table2CoeffMap
          congr 1
        exact table2CoeffMap_injective (P m) (Q m) (hP m) (hQ m) ht2
    funext m
    exact hback (N - 1 - m.val) m rfl

/-! ### Proof 4: Full 22-Species, 30-Parameter 3-Layer MAPK Cascade & Section 5.2 Conjecture (`L998`) -/

private lemma mapk3_zero_f3 (k : MAPK3Params) (x0 : MAPK3State)
    (hf3 : x0.f3 = 0) (hv31 : x0.v31 = 0) (hv32 : x0.v32 = 0) :
    ∀ n : ℕ, (mapk3Jet k x0 n).f3 = 0 ∧ (mapk3Jet k x0 n).v31 = 0 ∧ (mapk3Jet k x0 n).v32 = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨hf3, hv31, hv32⟩
    | succ m =>
      have hfm : ∀ j ≤ m, (mapk3Jet k x0 j).f3 = 0 := fun j hj => (ih j (by omega)).1
      have hv31m : (mapk3Jet k x0 m).v31 = 0 := (ih m (by omega)).2.1
      have hv32m : (mapk3Jet k x0 m).v32 = 0 := (ih m (by omega)).2.2
      rw [mapk3Jet_succ]
      unfold mapk3Next
      simp only [leibnizMul_zero_left hfm, hv31m, hv32m]
      refine ⟨by ring, by ring, by ring⟩

private lemma mapk3_s32_of_zero_f3 (k : MAPK3Params) (x0 : MAPK3State)
    (hf3 : x0.f3 = 0) (hv31 : x0.v31 = 0) (hv32 : x0.v32 = 0) (n : ℕ) :
    (mapk3Jet k x0 (n + 1)).s32 = k.c32 * (mapk3Jet k x0 n).u32 := by
  have hz := mapk3_zero_f3 k x0 hf3 hv31 hv32
  rw [mapk3Jet_succ]
  unfold mapk3Next
  simp only [leibnizMul_zero_left (fun j _ => (hz j).1), (hz n).2.2]
  ring

private lemma mapk3_zero_s30 (k : MAPK3Params) (x0 : MAPK3State)
    (hf3 : x0.f3 = 0) (hv31 : x0.v31 = 0) (hv32 : x0.v32 = 0)
    (hs30 : x0.s30 = 0) (hu31 : x0.u31 = 0) :
    ∀ n : ℕ, (mapk3Jet k x0 n).s30 = 0 ∧ (mapk3Jet k x0 n).u31 = 0 := by
  have hz3 := mapk3_zero_f3 k x0 hf3 hv31 hv32
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨hs30, hu31⟩
    | succ m =>
      have hs30m : ∀ j ≤ m, (mapk3Jet k x0 j).s30 = 0 := fun j hj => (ih j (by omega)).1
      have hu31m : (mapk3Jet k x0 m).u31 = 0 := (ih m (by omega)).2
      rw [mapk3Jet_succ]
      unfold mapk3Next
      simp only [leibnizMul_zero_right hs30m, hu31m, (hz3 m).2.1]
      exact ⟨by ring, by ring⟩

private lemma mapk3_zero_f2 (k : MAPK3Params) (x0 : MAPK3State)
    (hf2 : x0.f2 = 0) (hv21 : x0.v21 = 0) (hv22 : x0.v22 = 0) :
    ∀ n : ℕ, (mapk3Jet k x0 n).f2 = 0 ∧ (mapk3Jet k x0 n).v21 = 0 ∧ (mapk3Jet k x0 n).v22 = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨hf2, hv21, hv22⟩
    | succ m =>
      have hfm : ∀ j ≤ m, (mapk3Jet k x0 j).f2 = 0 := fun j hj => (ih j (by omega)).1
      have hv21m : (mapk3Jet k x0 m).v21 = 0 := (ih m (by omega)).2.1
      have hv22m : (mapk3Jet k x0 m).v22 = 0 := (ih m (by omega)).2.2
      rw [mapk3Jet_succ]
      unfold mapk3Next
      simp only [leibnizMul_zero_left hfm, hv21m, hv22m]
      refine ⟨by ring, by ring, by ring⟩

private lemma mapk3_zero_s20 (k : MAPK3Params) (x0 : MAPK3State)
    (hf2 : x0.f2 = 0) (hv21 : x0.v21 = 0) (hv22 : x0.v22 = 0)
    (hs20 : x0.s20 = 0) (hu21 : x0.u21 = 0) :
    ∀ n : ℕ, (mapk3Jet k x0 n).s20 = 0 ∧ (mapk3Jet k x0 n).u21 = 0 := by
  have hz2 := mapk3_zero_f2 k x0 hf2 hv21 hv22
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨hs20, hu21⟩
    | succ m =>
      have hs20m : ∀ j ≤ m, (mapk3Jet k x0 j).s20 = 0 := fun j hj => (ih j (by omega)).1
      have hu21m : (mapk3Jet k x0 m).u21 = 0 := (ih m (by omega)).2
      rw [mapk3Jet_succ]
      unfold mapk3Next
      simp only [leibnizMul_zero_right hs20m, hu21m, (hz2 m).2.1]
      exact ⟨by ring, by ring⟩

private lemma mapk3_zero_f1 (k : MAPK3Params) (x0 : MAPK3State)
    (hf1 : x0.f1 = 0) (hv11 : x0.v11 = 0) :
    ∀ n : ℕ, (mapk3Jet k x0 n).f1 = 0 ∧ (mapk3Jet k x0 n).v11 = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨hf1, hv11⟩
    | succ m =>
      have hfm : ∀ j ≤ m, (mapk3Jet k x0 j).f1 = 0 := fun j hj => (ih j (by omega)).1
      have hv11m : (mapk3Jet k x0 m).v11 = 0 := (ih m (by omega)).2
      rw [mapk3Jet_succ]
      unfold mapk3Next
      simp only [leibnizMul_zero_left hfm, hv11m]
      exact ⟨by ring, by ring⟩

/-- Layer-3 jump lemma (`Lemma A.10 / A.11` specialized to layer 3 of MAPK):
    if `f3 = v31 = v32 = s30 = u31 = u32 = 0` at `t=0` and `s22^{(j)} = 0` for `j < r`, then
    (1) `u32^{(j)} = 0` for `j ≤ r`;
    (2) `s32^{(r+2)} = c32 * a32 * s22^{(r)} * s31^{(0)}`;
    (3) if moreover `1 ≤ r`, then `s32^{(r+3)} = c32 * a32 * (s22^{(r+1)} - (b32+c32) * s22^{(r)}) * s31^{(0)}`. -/
private lemma mapk3_layer3_jump (k : MAPK3Params) (x0 : MAPK3State) (r : ℕ)
    (hf3 : x0.f3 = 0) (hv31 : x0.v31 = 0) (hv32 : x0.v32 = 0)
    (_hs30 : x0.s30 = 0) (hu31 : x0.u31 = 0) (hu32 : x0.u32 = 0)
    (hr : ∀ j < r, (mapk3Jet k x0 j).s22 = 0) :
    (∀ j ≤ r, (mapk3Jet k x0 j).u32 = 0) ∧
    (mapk3Jet k x0 (r + 1)).u32 = k.a32 * (mapk3Jet k x0 r).s22 * x0.s31 ∧
    (mapk3Jet k x0 (r + 2)).s32 = k.c32 * k.a32 * (mapk3Jet k x0 r).s22 * x0.s31 ∧
    (1 ≤ r → (mapk3Jet k x0 (r + 3)).s32 =
      k.c32 * k.a32 * ((mapk3Jet k x0 (r + 1)).s22 - (k.b32 + k.c32) * (mapk3Jet k x0 r).s22) * x0.s31) := by
  have hz3 := mapk3_zero_f3 k x0 hf3 hv31 hv32
  have hu32_zero : ∀ j ≤ r, (mapk3Jet k x0 j).u32 = 0 := by
    intro j
    induction j with
    | zero => intro _; exact hu32
    | succ m ih =>
      intro hmr
      rw [mapk3Jet_succ]
      unfold mapk3Next
      simp only [leibnizMul_zero_left (n := m) (fun t ht => hr t (by omega)), ih (by omega)]
      ring
  have hu32_r1 : (mapk3Jet k x0 (r + 1)).u32 = k.a32 * (mapk3Jet k x0 r).s22 * x0.s31 := by
    rw [mapk3Jet_succ]
    unfold mapk3Next
    simp only [leibnizMul_top_left hr, hu32_zero r le_rfl, mapk3Jet_zero]
    ring
  have hs32_r2 : (mapk3Jet k x0 (r + 2)).s32 = k.c32 * k.a32 * (mapk3Jet k x0 r).s22 * x0.s31 := by
    rw [show r + 2 = (r + 1) + 1 by omega, mapk3_s32_of_zero_f3 k x0 hf3 hv31 hv32, hu32_r1]
    ring
  refine ⟨hu32_zero, hu32_r1, hs32_r2, ?_⟩
  intro hr1
  have hs22_0 : x0.s22 = 0 := hr 0 hr1
  have hs31_1 : (mapk3Jet k x0 1).s31 = 0 := by
    rw [mapk3Jet_succ]
    unfold mapk3Next
    simp only [leibnizMul_zero, mapk3Jet_zero, hu31, hs22_0, hu32, hv32, hf3, hv31]
    ring
  have hu32_r2 : (mapk3Jet k x0 (r + 2)).u32 =
      k.a32 * ((mapk3Jet k x0 (r + 1)).s22 - (k.b32 + k.c32) * (mapk3Jet k x0 r).s22) * x0.s31 := by
    rw [show r + 2 = (r + 1) + 1 by omega, mapk3Jet_succ]
    unfold mapk3Next
    simp only [leibnizMul_top_two_left (g := fun j => (mapk3Jet k x0 j).s31) hr hs31_1,
      hu32_r1, mapk3Jet_zero]
    ring
  rw [show r + 3 = (r + 2) + 1 by omega, mapk3_s32_of_zero_f3 k x0 hf3 hv31 hv32, hu32_r2]
  ring

/-- Layer-2 jump lemma (`Lemma A.10 / A.11` specialized to layer 2 of MAPK):
    if layers 2-3 phosphatase/secondary intermediates and `u22, s22, u32` start at `0`,
    and `s11^{(j)} = 0` for `j < q` (`1 ≤ q`), then:
    (1) `s22^{(j)} = 0` for `j < q + 2`;
    (2) `s22^{(q+2)} = c22 * a22 * s11^{(q)} * s21^{(0)}`;
    (3) `s22^{(q+3)} = c22 * a22 * (s11^{(q+1)} - (b22 + c22 + a32 * s31^{(0)}) * s11^{(q)}) * s21^{(0)}`. -/
private lemma mapk3_layer2_jump (k : MAPK3Params) (x0 : MAPK3State) (q : ℕ) (hq1 : 1 ≤ q)
    (hf3 : x0.f3 = 0) (hv31 : x0.v31 = 0) (hv32 : x0.v32 = 0)
    (hs30 : x0.s30 = 0) (hu31 : x0.u31 = 0) (hu32 : x0.u32 = 0)
    (hf2 : x0.f2 = 0) (hv21 : x0.v21 = 0) (hv22 : x0.v22 = 0)
    (_hs20 : x0.s20 = 0) (hu21 : x0.u21 = 0) (hu22 : x0.u22 = 0) (hs22 : x0.s22 = 0)
    (hq : ∀ j < q, (mapk3Jet k x0 j).s11 = 0) :
    (∀ j < q + 2, (mapk3Jet k x0 j).s22 = 0) ∧
    (mapk3Jet k x0 (q + 2)).s22 = k.c22 * k.a22 * (mapk3Jet k x0 q).s11 * x0.s21 ∧
    (mapk3Jet k x0 (q + 3)).s22 =
      k.c22 * k.a22 * ((mapk3Jet k x0 (q + 1)).s11 -
        (k.b22 + k.c22 + k.a32 * x0.s31) * (mapk3Jet k x0 q).s11) * x0.s21 := by
  have hz2 := mapk3_zero_f2 k x0 hf2 hv21 hv22
  have hz30 := mapk3_zero_s30 k x0 hf3 hv31 hv32 hs30 hu31
  have hu22_zero : ∀ j ≤ q, (mapk3Jet k x0 j).u22 = 0 := by
    intro j
    induction j with
    | zero => intro _; exact hu22
    | succ m ih =>
      intro hmq
      rw [mapk3Jet_succ]
      unfold mapk3Next
      simp only [leibnizMul_zero_left (n := m) (fun t ht => hq t (by omega)), ih (by omega)]
      ring
  have hs22_and_u32_zero : ∀ j < q + 2, (mapk3Jet k x0 j).s22 = 0 ∧ (mapk3Jet k x0 j).u32 = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hjq
      cases j with
      | zero => exact ⟨hs22, hu32⟩
      | succ m =>
        have hs22m : ∀ t ≤ m, (mapk3Jet k x0 t).s22 = 0 := fun t ht => (ih t (by omega) (by omega)).1
        have hu32m : (mapk3Jet k x0 m).u32 = 0 := (ih m (by omega) (by omega)).2
        have hu22m : (mapk3Jet k x0 m).u22 = 0 := hu22_zero m (by omega)
        rw [mapk3Jet_succ]
        unfold mapk3Next
        simp only [hu22m, leibnizMul_zero_left (fun t _ => (hz2 t).1), (hz2 m).2.2,
          leibnizMul_zero_left hs22m, (hz30 m).2, hu32m]
        exact ⟨by ring, by ring⟩
  have hs22_zero : ∀ j < q + 2, (mapk3Jet k x0 j).s22 = 0 := fun j hj => (hs22_and_u32_zero j hj).1
  have hu32_zero : ∀ j ≤ q + 2, (mapk3Jet k x0 j).u32 = 0 :=
    (mapk3_layer3_jump k x0 (q + 2) hf3 hv31 hv32 hs30 hu31 hu32 hs22_zero).1
  have hu22_q1 : (mapk3Jet k x0 (q + 1)).u22 = k.a22 * (mapk3Jet k x0 q).s11 * x0.s21 := by
    rw [mapk3Jet_succ]
    unfold mapk3Next
    simp only [leibnizMul_top_left hq, hu22_zero q le_rfl, mapk3Jet_zero]
    ring
  have hs22_q2 : (mapk3Jet k x0 (q + 2)).s22 = k.c22 * k.a22 * (mapk3Jet k x0 q).s11 * x0.s21 := by
    rw [show q + 2 = (q + 1) + 1 by omega, mapk3Jet_succ]
    unfold mapk3Next
    simp only [hu22_q1, leibnizMul_zero_left (fun t _ => (hz2 t).1), (hz2 (q + 1)).2.2,
      leibnizMul_zero_left (n := q + 1) (fun t ht => hs22_zero t (by omega)), (hz30 (q + 1)).2,
      hu32_zero (q + 1) (by omega)]
    ring
  have hs11_0 : x0.s11 = 0 := hq 0 hq1
  have hs21_1 : (mapk3Jet k x0 1).s21 = 0 := by
    rw [mapk3Jet_succ]
    unfold mapk3Next
    simp only [leibnizMul_zero, mapk3Jet_zero, hu21, hs11_0, hu22, hv22, hf2, hv21]
    ring
  have hu22_q2 : (mapk3Jet k x0 (q + 2)).u22 =
      k.a22 * ((mapk3Jet k x0 (q + 1)).s11 - (k.b22 + k.c22) * (mapk3Jet k x0 q).s11) * x0.s21 := by
    rw [show q + 2 = (q + 1) + 1 by omega, mapk3Jet_succ]
    unfold mapk3Next
    simp only [leibnizMul_top_two_left (g := fun j => (mapk3Jet k x0 j).s21) hq hs21_1,
      hu22_q1, mapk3Jet_zero]
    ring
  have hs22_q3 : (mapk3Jet k x0 (q + 3)).s22 =
      k.c22 * k.a22 * ((mapk3Jet k x0 (q + 1)).s11 -
        (k.b22 + k.c22 + k.a32 * x0.s31) * (mapk3Jet k x0 q).s11) * x0.s21 := by
    rw [show q + 3 = (q + 2) + 1 by omega, mapk3Jet_succ]
    unfold mapk3Next
    simp only [hu22_q2, leibnizMul_zero_left (fun t _ => (hz2 t).1), (hz2 (q + 2)).2.2,
      leibnizMul_zero_right (fun t _ => (hz30 t).1), (hz30 (q + 2)).2,
      leibnizMul_top_left hs22_zero, hu32_zero (q + 2) le_rfl, hs22_q2, mapk3Jet_zero]
    ring
  exact ⟨hs22_zero, hs22_q2, hs22_q3⟩

/-- All 30 exact polynomial values of `mapk3Eval30 k` directly from the 22-species mass-action ODE. -/
private lemma mapk3Eval30_values (k : MAPK3Params) :
    mapk3Eval30 k ⟨0, by omega⟩ = k.c32 ∧
    mapk3Eval30 k ⟨1, by omega⟩ = -k.ta32 ∧
    mapk3Eval30 k ⟨2, by omega⟩ = k.tb32 ∧
    mapk3Eval30 k ⟨3, by omega⟩ = k.a32 * k.c32 ∧
    mapk3Eval30 k ⟨4, by omega⟩ = -k.c32 * (k.b32 + k.c32) ∧
    mapk3Eval30 k ⟨5, by omega⟩ = -k.tb32 * (k.tb32 + k.tc32) ∧
    mapk3Eval30 k ⟨6, by omega⟩ = k.ta32 * (k.ta31 + 2 * k.ta32 + k.tb32) ∧
    mapk3Eval30 k ⟨7, by omega⟩ = -k.ta32 * (k.tb31 + k.tc31) ∧
    mapk3Eval30 k ⟨8, by omega⟩ = -k.a32 * k.c32 * (k.a31 + 2 * k.a32 + k.b32 + k.c32) ∧
    mapk3Eval30 k ⟨9, by omega⟩ = k.a32 * k.c32 * (k.b31 + k.c31) ∧
    mapk3Eval30 k ⟨10, by omega⟩ = k.a32 * k.c31 * k.c32 ∧
    mapk3Eval30 k ⟨11, by omega⟩ = k.a32 * k.c32 * k.tb31 ∧
    mapk3Eval30 k ⟨12, by omega⟩ = k.a32 * k.c22 * k.c32 ∧
    mapk3Eval30 k ⟨13, by omega⟩ = -k.a32 * k.c32 * (2 * k.a32 + k.b32 + k.c32 + k.ta22) ∧
    mapk3Eval30 k ⟨14, by omega⟩ = k.a32 * k.c32 * k.tb22 ∧
    mapk3Eval30 k ⟨15, by omega⟩ = k.a22 * k.a32 * k.c22 * k.c32 ∧
    mapk3Eval30 k ⟨16, by omega⟩ = -k.a32 * k.c22 * k.c32 * (k.a32 + k.b22 + k.b32 + k.c22 + k.c32) ∧
    mapk3Eval30 k ⟨17, by omega⟩ = -k.a32 * k.c32 * k.tb22 * (k.a32 + k.b32 + k.c32 + k.tb22 + k.tc22) ∧
    mapk3Eval30 k ⟨18, by omega⟩ = k.a32 * k.c32 *
      (6 * k.a32 ^ 2 + 4 * k.a32 * k.b32 + 3 * k.a32 * k.c32 + 5 * k.a32 * k.ta22 +
        k.b32 ^ 2 + 2 * k.b32 * k.c32 + k.b32 * k.ta22 + k.c32 ^ 2 + k.c32 * k.ta22 +
        k.ta21 * k.ta22 + 2 * k.ta22 ^ 2 + k.ta22 * k.tb22) ∧
    mapk3Eval30 k ⟨19, by omega⟩ = k.a32 * k.c32 *
      (6 * k.a32 ^ 2 + 4 * k.a32 * k.b32 + 3 * k.a32 * k.c32 +
        k.b32 ^ 2 + 2 * k.b32 * k.c32 + k.c32 ^ 2 - k.ta22 * k.tb21 - k.ta22 * k.tc21) ∧
    mapk3Eval30 k ⟨20, by omega⟩ = k.a22 * k.a32 * k.c11 * k.c22 * k.c32 ∧
    mapk3Eval30 k ⟨21, by omega⟩ =
      -k.a22 * k.a32 * k.c22 * k.c32 * (2 * k.a22 + k.a32 + k.b22 + k.b32 + k.c22 + k.c32 + k.ta11) ∧
    mapk3Eval30 k ⟨22, by omega⟩ = k.a22 * k.a32 * k.c22 * k.c32 * k.tb11 ∧
    mapk3Eval30 k ⟨23, by omega⟩ =
      -k.a22 * k.a32 * k.c22 * k.c32 * (k.a21 + 2 * k.a22 + k.a32 + k.b22 + k.b32 + k.c22 + k.c32) ∧
    mapk3Eval30 k ⟨24, by omega⟩ = k.a22 * k.a32 * k.c22 * k.c32 * (k.b21 + k.c21) ∧
    mapk3Eval30 k ⟨25, by omega⟩ = k.a22 * k.a32 * k.c21 * k.c22 * k.c32 ∧
    mapk3Eval30 k ⟨26, by omega⟩ = k.a22 * k.a32 * k.c22 * k.c32 * k.tb21 ∧
    mapk3Eval30 k ⟨27, by omega⟩ = k.a11 * k.a22 * k.a32 * k.c11 * k.c22 * k.c32 ∧
    mapk3Eval30 k ⟨28, by omega⟩ =
      -k.a22 * k.a32 * k.c11 * k.c22 * k.c32 * (k.a22 + k.a32 + k.b11 + k.b22 + k.b32 + k.c11 + k.c22 + k.c32) ∧
    mapk3Eval30 k ⟨29, by omega⟩ =
      -k.a22 * k.a32 * k.c22 * k.c32 * k.tb11 * (k.a22 + k.a32 + k.b22 + k.b32 + k.c22 + k.c32 + k.tb11 + k.tc11) := by
  -- Pre-prove rows 20 & 28 (shared probe {u11:=1, s21:=1, s31:=1}) and 22 & 29 (shared probe {v11:=1, s21:=1, s31:=1})
  have hprobe_u11 :
      (mapk3Jet k { u11 := 1, s21 := 1, s31 := 1 } 5).s32 = k.a22 * k.a32 * k.c11 * k.c22 * k.c32 ∧
      (mapk3Jet k { u11 := 1, s21 := 1, s31 := 1 } 6).s32 =
        -k.a22 * k.a32 * k.c11 * k.c22 * k.c32 *
          (k.a22 + k.a32 + k.b11 + k.b22 + k.b32 + k.c11 + k.c22 + k.c32) := by
    set x0 : MAPK3State := { u11 := 1, s21 := 1, s31 := 1 }
    have hs11_0 : ∀ j < 1, (mapk3Jet k x0 j).s11 = 0 := by intro j hj; interval_cases j; rfl
    have hl2 := mapk3_layer2_jump k x0 1 le_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs11_0
    have hl3 := mapk3_layer3_jump k x0 3 rfl rfl rfl rfl rfl rfl hl2.1
    have h1_u11 : (mapk3Jet k x0 1).u11 = -(k.b11 + k.c11) := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s11 : (mapk3Jet k x0 1).s11 = k.c11 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u22 : (mapk3Jet k x0 1).u22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s21 : (mapk3Jet k x0 1).s21 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have hz1 := mapk3_zero_f1 k x0 rfl rfl
    have hz20 := mapk3_zero_s20 k x0 rfl rfl rfl rfl rfl
    have h2_s11 : (mapk3Jet k x0 2).s11 = -k.c11 * (k.b11 + k.c11 + k.a22) := by
      rw [mapk3Jet_succ]
      unfold mapk3Next
      simp only [h1_u11, leibnizMul_zero_left (fun t _ => (hz1 t).1), (hz1 1).2,
        leibnizMul_zero_right (fun t _ => (hz20 t).1), (hz20 1).2,
        leibnizMul_one, mapk3Jet_zero, h1_s11, h1_s21, h1_u22, x0]
      ring
    refine ⟨?_, ?_⟩
    · rw [hl3.2.2.1, hl2.2.1, h1_s11]; dsimp [x0]; ring
    · rw [hl3.2.2.2 (by omega), hl2.2.2, hl2.2.1, h2_s11, h1_s11]; dsimp [x0]; ring
  have hprobe_v11 :
      (mapk3Jet k { v11 := 1, s21 := 1, s31 := 1 } 5).s32 = k.a22 * k.a32 * k.c22 * k.c32 * k.tb11 ∧
      (mapk3Jet k { v11 := 1, s21 := 1, s31 := 1 } 6).s32 =
        -k.a22 * k.a32 * k.c22 * k.c32 * k.tb11 *
          (k.a22 + k.a32 + k.b22 + k.b32 + k.c22 + k.c32 + k.tb11 + k.tc11) := by
    set x0 : MAPK3State := { v11 := 1, s21 := 1, s31 := 1 }
    have hs11_0 : ∀ j < 1, (mapk3Jet k x0 j).s11 = 0 := by intro j hj; interval_cases j; rfl
    have hl2 := mapk3_layer2_jump k x0 1 le_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs11_0
    have hl3 := mapk3_layer3_jump k x0 3 rfl rfl rfl rfl rfl rfl hl2.1
    have h1_u11 : (mapk3Jet k x0 1).u11 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_v11 : (mapk3Jet k x0 1).v11 = -(k.tb11 + k.tc11) := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_f1 : (mapk3Jet k x0 1).f1 = k.tb11 + k.tc11 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s11 : (mapk3Jet k x0 1).s11 = k.tb11 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u22 : (mapk3Jet k x0 1).u22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s21 : (mapk3Jet k x0 1).s21 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have hz20 := mapk3_zero_s20 k x0 rfl rfl rfl rfl rfl
    have h2_s11 : (mapk3Jet k x0 2).s11 = -k.tb11 * (k.tb11 + k.tc11 + k.a22) := by
      rw [mapk3Jet_succ]
      unfold mapk3Next
      simp only [h1_u11, h1_v11, leibnizMul_one, mapk3Jet_zero, h1_f1, h1_s11, h1_s21, h1_u22,
        leibnizMul_zero_right (fun t _ => (hz20 t).1), (hz20 1).2, x0]
      ring
    refine ⟨?_, ?_⟩
    · rw [hl3.2.2.1, hl2.2.1, h1_s11]; dsimp [x0]; ring
    · rw [hl3.2.2.2 (by omega), hl2.2.2, hl2.2.1, h2_s11, h1_s11]; dsimp [x0]; ring
  -- Now prove all 30 rows cleanly
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- Row 0..7 (orders 1 & 2)
  · simp [mapk3Eval30, mapk3Probe, mapk3ProbeOrder, mapk3Jet_succ, mapk3Jet_zero, mapk3Next, leibnizMul_zero]
  · simp [mapk3Eval30, mapk3Probe, mapk3ProbeOrder, mapk3Jet_succ, mapk3Jet_zero, mapk3Next, leibnizMul_zero]
  · simp [mapk3Eval30, mapk3Probe, mapk3ProbeOrder, mapk3Jet_succ, mapk3Jet_zero, mapk3Next, leibnizMul_zero]
  · simp [mapk3Eval30, mapk3Probe, mapk3ProbeOrder, mapk3Jet_succ, mapk3Jet_zero, mapk3Next, leibnizMul_zero, leibnizMul_one]; ring
  · simp [mapk3Eval30, mapk3Probe, mapk3ProbeOrder, mapk3Jet_succ, mapk3Jet_zero, mapk3Next, leibnizMul_zero, leibnizMul_one]; ring
  · simp [mapk3Eval30, mapk3Probe, mapk3ProbeOrder, mapk3Jet_succ, mapk3Jet_zero, mapk3Next, leibnizMul_zero, leibnizMul_one]; ring
  · simp [mapk3Eval30, mapk3Probe, mapk3ProbeOrder, mapk3Jet_succ, mapk3Jet_zero, mapk3Next, leibnizMul_zero, leibnizMul_one]; ring
  · simp [mapk3Eval30, mapk3Probe, mapk3ProbeOrder, mapk3Jet_succ, mapk3Jet_zero, mapk3Next, leibnizMul_zero, leibnizMul_one]
  -- Row 8: d3 [s22, s30, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { s22 := 1, s30 := 1, s31 := 1 }
    rw [mapk3_s32_of_zero_f3 k x0 rfl rfl rfl 2]
    have h1_s22 : (mapk3Jet k x0 1).s22 = -k.a31 - k.a32 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s31 : (mapk3Jet k x0 1).s31 = -k.a32 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = k.a32 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    rw [mapk3Jet_succ]; unfold mapk3Next
    simp only [leibnizMul_one, mapk3Jet_zero, h1_s22, h1_s31, h1_u32, x0]; ring
  -- Row 9: d3 [u31, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { u31 := 1, s31 := 1 }
    rw [mapk3_s32_of_zero_f3 k x0 rfl rfl rfl 2]
    have h1_s22 : (mapk3Jet k x0 1).s22 = k.b31 + k.c31 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s31 : (mapk3Jet k x0 1).s31 = k.c31 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    rw [mapk3Jet_succ]; unfold mapk3Next
    simp only [leibnizMul_one, mapk3Jet_zero, h1_s22, h1_s31, h1_u32, x0]; ring
  -- Row 10: d3 [s22, u31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { s22 := 1, u31 := 1 }
    rw [mapk3_s32_of_zero_f3 k x0 rfl rfl rfl 2]
    have h1_s22 : (mapk3Jet k x0 1).s22 = k.b31 + k.c31 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s31 : (mapk3Jet k x0 1).s31 = k.c31 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    rw [mapk3Jet_succ]; unfold mapk3Next
    simp only [leibnizMul_one, mapk3Jet_zero, h1_s22, h1_s31, h1_u32, x0]; ring
  -- Row 11: d3 [v31, s22]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { v31 := 1, s22 := 1 }
    have h1_f3 : (mapk3Jet k x0 1).f3 = k.tb31 + k.tc31 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s32 : (mapk3Jet k x0 1).s32 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_v32 : (mapk3Jet k x0 1).v32 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s31 : (mapk3Jet k x0 1).s31 = k.tb31 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s22 : (mapk3Jet k x0 1).s22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h2_u32 : (mapk3Jet k x0 2).u32 = k.a32 * k.tb31 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [leibnizMul_one, mapk3Jet_zero, h1_s22, h1_s31, h1_u32, x0]; ring
    have h2_s32 : (mapk3Jet k x0 2).s32 = 0 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [leibnizMul_one, mapk3Jet_zero, h1_u32, h1_f3, h1_s32, h1_v32, x0]; ring
    have h2_v32 : (mapk3Jet k x0 2).v32 = 0 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [leibnizMul_one, mapk3Jet_zero, h1_f3, h1_s32, h1_v32, x0]; ring
    rw [mapk3Jet_succ]; unfold mapk3Next
    simp only [leibnizMul_two, mapk3Jet_zero, h2_u32, h2_s32, h2_v32, h1_s32, x0]; ring
  -- Row 12: d3 [u22, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { u22 := 1, s31 := 1 }
    have hs22_0 : ∀ j < 1, (mapk3Jet k x0 j).s22 = 0 := by intro j hj; interval_cases j; rfl
    have hl3 := mapk3_layer3_jump k x0 1 rfl rfl rfl rfl rfl rfl hs22_0
    have h1_s22 : (mapk3Jet k x0 1).s22 = k.c22 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    rw [hl3.2.2.1, h1_s22]; dsimp [x0]; ring
  -- Row 13: d3 [f2, s22, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { f2 := 1, s22 := 1, s31 := 1 }
    rw [mapk3_s32_of_zero_f3 k x0 rfl rfl rfl 2]
    have h1_s22 : (mapk3Jet k x0 1).s22 = -k.ta22 - k.a32 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s31 : (mapk3Jet k x0 1).s31 = -k.a32 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = k.a32 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    rw [mapk3Jet_succ]; unfold mapk3Next
    simp only [leibnizMul_one, mapk3Jet_zero, h1_s22, h1_s31, h1_u32, x0]; ring
  -- Row 14: d3 [v22, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { v22 := 1, s31 := 1 }
    have hs22_0 : ∀ j < 1, (mapk3Jet k x0 j).s22 = 0 := by intro j hj; interval_cases j; rfl
    have hl3 := mapk3_layer3_jump k x0 1 rfl rfl rfl rfl rfl rfl hs22_0
    have h1_s22 : (mapk3Jet k x0 1).s22 = k.tb22 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    rw [hl3.2.2.1, h1_s22]; dsimp [x0]; ring
  -- Row 15: d4 [s11, s21, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { s11 := 1, s21 := 1, s31 := 1 }
    have hz2 := mapk3_zero_f2 k x0 rfl rfl rfl
    have hz30 := mapk3_zero_s30 k x0 rfl rfl rfl rfl rfl
    have h1_s22 : (mapk3Jet k x0 1).s22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u22 : (mapk3Jet k x0 1).u22 = k.a22 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have hs22_0 : ∀ j < 2, (mapk3Jet k x0 j).s22 = 0 := by
      intro j hj; interval_cases j; rfl; exact h1_s22
    have hl3 := mapk3_layer3_jump k x0 2 rfl rfl rfl rfl rfl rfl hs22_0
    have h2_s22 : (mapk3Jet k x0 2).s22 = k.c22 * k.a22 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h1_u22, leibnizMul_zero_left (fun t _ => (hz2 t).1), (hz2 1).2.2,
        leibnizMul_zero_left (n := 1) (fun t ht => hs22_0 t (by omega)), (hz30 1).2, h1_u32]
      ring
    rw [hl3.2.2.1, h2_s22]; dsimp [x0]; ring
  -- Row 16: d4 [u22, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { u22 := 1, s31 := 1 }
    have hz2 := mapk3_zero_f2 k x0 rfl rfl rfl
    have hz30 := mapk3_zero_s30 k x0 rfl rfl rfl rfl rfl
    have hs22_0 : ∀ j < 1, (mapk3Jet k x0 j).s22 = 0 := by intro j hj; interval_cases j; rfl
    have hl3 := mapk3_layer3_jump k x0 1 rfl rfl rfl rfl rfl rfl hs22_0
    have h1_u22 : (mapk3Jet k x0 1).u22 = -(k.b22 + k.c22) := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s22 : (mapk3Jet k x0 1).s22 = k.c22 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h2_s22 : (mapk3Jet k x0 2).s22 = -k.c22 * (k.b22 + k.c22 + k.a32) := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h1_u22, leibnizMul_zero_left (fun t _ => (hz2 t).1), (hz2 1).2.2,
        leibnizMul_zero_right (fun t _ => (hz30 t).1), (hz30 1).2,
        leibnizMul_top_left hs22_0, h1_s22, h1_u32, mapk3Jet_zero, x0]
      ring
    rw [hl3.2.2.2 le_rfl, h2_s22, h1_s22]; dsimp [x0]; ring
  -- Row 17: d4 [v22, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { v22 := 1, s31 := 1 }
    have hz30 := mapk3_zero_s30 k x0 rfl rfl rfl rfl rfl
    have hs22_0 : ∀ j < 1, (mapk3Jet k x0 j).s22 = 0 := by intro j hj; interval_cases j; rfl
    have hl3 := mapk3_layer3_jump k x0 1 rfl rfl rfl rfl rfl rfl hs22_0
    have h1_u22 : (mapk3Jet k x0 1).u22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_f2 : (mapk3Jet k x0 1).f2 = k.tb22 + k.tc22 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_v22 : (mapk3Jet k x0 1).v22 = -(k.tb22 + k.tc22) := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s22 : (mapk3Jet k x0 1).s22 = k.tb22 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h2_s22 : (mapk3Jet k x0 2).s22 = -k.tb22 * (k.tb22 + k.tc22 + k.a32) := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h1_u22, leibnizMul_one, mapk3Jet_zero, h1_f2, h1_s22, h1_v22,
        leibnizMul_zero_right (fun t _ => (hz30 t).1), (hz30 1).2, h1_u32, x0]
      ring
    rw [hl3.2.2.2 le_rfl, h2_s22, h1_s22]; dsimp [x0]; ring
  -- Row 18: d4 [f2, s21, s22, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { f2 := 1, s21 := 1, s22 := 1, s31 := 1 }
    have hz3 := mapk3_zero_f3 k x0 rfl rfl rfl
    have hz30 := mapk3_zero_s30 k x0 rfl rfl rfl rfl rfl
    rw [mapk3_s32_of_zero_f3 k x0 rfl rfl rfl 3]
    have h1_s11 : (mapk3Jet k x0 1).s11 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u22 : (mapk3Jet k x0 1).u22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_f2 : (mapk3Jet k x0 1).f2 = -k.ta22 - k.ta21 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_v22 : (mapk3Jet k x0 1).v22 = k.ta22 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s22 : (mapk3Jet k x0 1).s22 = -k.ta22 - k.a32 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s31 : (mapk3Jet k x0 1).s31 = -k.a32 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = k.a32 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h2_u32 : (mapk3Jet k x0 2).u32 = k.a32 * (-k.ta22 - 2 * k.a32 - (k.b32 + k.c32)) := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [leibnizMul_one, mapk3Jet_zero, h1_s22, h1_s31, h1_u32, x0]; ring
    have h2_s31 : (mapk3Jet k x0 2).s31 = k.a32 * (k.ta22 + 2 * k.a32 + k.b32) := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [(hz30 1).2, leibnizMul_one, mapk3Jet_zero, h1_s22, h1_s31, h1_u32,
        (hz3 1).2.2, leibnizMul_zero_left (fun t _ => (hz3 t).1), (hz3 1).2.1, x0]; ring
    have h2_s22 : (mapk3Jet k x0 2).s22 =
        -k.ta22 * (-k.ta22 - k.a32 + (-k.ta22 - k.ta21)) + k.tb22 * k.ta22 -
        k.a32 * (-k.a32 + (-k.ta22 - k.a32)) + (k.b32 + k.c32) * k.a32 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h1_u22, leibnizMul_one, mapk3Jet_zero, h1_f2, h1_s22, h1_v22,
        leibnizMul_zero_right (fun t _ => (hz30 t).1), (hz30 1).2, h1_s31, h1_u32, x0]; ring
    rw [mapk3Jet_succ]; unfold mapk3Next
    simp only [leibnizMul_two, mapk3Jet_zero, h2_s22, h1_s22, h1_s31, h2_s31, h2_u32, x0]; ring
  -- Row 19: d4 [v21, s22, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { v21 := 1, s22 := 1, s31 := 1 }
    have hz3 := mapk3_zero_f3 k x0 rfl rfl rfl
    have hz30 := mapk3_zero_s30 k x0 rfl rfl rfl rfl rfl
    rw [mapk3_s32_of_zero_f3 k x0 rfl rfl rfl 3]
    have h1_u22 : (mapk3Jet k x0 1).u22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_f2 : (mapk3Jet k x0 1).f2 = k.tb21 + k.tc21 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_v22 : (mapk3Jet k x0 1).v22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s22 : (mapk3Jet k x0 1).s22 = -k.a32 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s31 : (mapk3Jet k x0 1).s31 = -k.a32 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = k.a32 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h2_u32 : (mapk3Jet k x0 2).u32 = k.a32 * (-2 * k.a32 - (k.b32 + k.c32)) := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [leibnizMul_one, mapk3Jet_zero, h1_s22, h1_s31, h1_u32, x0]; ring
    have h2_s31 : (mapk3Jet k x0 2).s31 = k.a32 * (2 * k.a32 + k.b32) := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [(hz30 1).2, leibnizMul_one, mapk3Jet_zero, h1_s22, h1_s31, h1_u32,
        (hz3 1).2.2, leibnizMul_zero_left (fun t _ => (hz3 t).1), (hz3 1).2.1, x0]; ring
    have h2_s22 : (mapk3Jet k x0 2).s22 =
        -k.ta22 * (k.tb21 + k.tc21) + 2 * k.a32 ^ 2 + (k.b32 + k.c32) * k.a32 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h1_u22, leibnizMul_one, mapk3Jet_zero, h1_f2, h1_s22, h1_v22,
        leibnizMul_zero_right (fun t _ => (hz30 t).1), (hz30 1).2, h1_s31, h1_u32, x0]; ring
    rw [mapk3Jet_succ]; unfold mapk3Next
    simp only [leibnizMul_two, mapk3Jet_zero, h2_s22, h1_s22, h1_s31, h2_s31, h2_u32, x0]; ring
  -- Row 20: d5 [u11, s21, s31]
  · exact hprobe_u11.1
  -- Row 21: d5 [f1, s11, s21, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { f1 := 1, s11 := 1, s21 := 1, s31 := 1 }
    have hz2 := mapk3_zero_f2 k x0 rfl rfl rfl
    have hz30 := mapk3_zero_s30 k x0 rfl rfl rfl rfl rfl
    have h1_s22 : (mapk3Jet k x0 1).s22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s11 : (mapk3Jet k x0 1).s11 = -k.ta11 - k.a22 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s21 : (mapk3Jet k x0 1).s21 = -k.a22 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u22 : (mapk3Jet k x0 1).u22 = k.a22 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have hs22_0 : ∀ j < 2, (mapk3Jet k x0 j).s22 = 0 := by
      intro j hj; interval_cases j; rfl; exact h1_s22
    have hl3 := mapk3_layer3_jump k x0 2 rfl rfl rfl rfl rfl rfl hs22_0
    have h2_s22 : (mapk3Jet k x0 2).s22 = k.c22 * k.a22 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h1_u22, leibnizMul_zero_left (fun t _ => (hz2 t).1), (hz2 1).2.2,
        leibnizMul_zero_left (n := 1) (fun t ht => hs22_0 t (by omega)), (hz30 1).2, h1_u32]; ring
    have h2_u22 : (mapk3Jet k x0 2).u22 = k.a22 * (-k.ta11 - 2 * k.a22 - (k.b22 + k.c22)) := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [leibnizMul_one, mapk3Jet_zero, h1_s11, h1_s21, h1_u22, x0]; ring
    have h3_s22 : (mapk3Jet k x0 3).s22 =
        k.c22 * k.a22 * (-k.ta11 - 2 * k.a22 - k.b22 - k.c22 - k.a32) := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h2_u22, leibnizMul_zero_left (fun t _ => (hz2 t).1), (hz2 2).2.2,
        leibnizMul_zero_right (fun t _ => (hz30 t).1), (hz30 2).2,
        leibnizMul_top_left hs22_0, h2_s22, hl3.1 2 le_rfl, mapk3Jet_zero, x0]; ring
    rw [hl3.2.2.2 (by omega), h3_s22, h2_s22]; dsimp [x0]; ring
  -- Row 22: d5 [v11, s21, s31]
  · exact hprobe_v11.1
  -- Row 23: d5 [s11, s20, s21, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { s11 := 1, s20 := 1, s21 := 1, s31 := 1 }
    have hz2 := mapk3_zero_f2 k x0 rfl rfl rfl
    have hz30 := mapk3_zero_s30 k x0 rfl rfl rfl rfl rfl
    have h1_s22 : (mapk3Jet k x0 1).s22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s11 : (mapk3Jet k x0 1).s11 = -k.a21 - k.a22 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s21 : (mapk3Jet k x0 1).s21 = -k.a22 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u22 : (mapk3Jet k x0 1).u22 = k.a22 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have hs22_0 : ∀ j < 2, (mapk3Jet k x0 j).s22 = 0 := by
      intro j hj; interval_cases j; rfl; exact h1_s22
    have hl3 := mapk3_layer3_jump k x0 2 rfl rfl rfl rfl rfl rfl hs22_0
    have h2_s22 : (mapk3Jet k x0 2).s22 = k.c22 * k.a22 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h1_u22, leibnizMul_zero_left (fun t _ => (hz2 t).1), (hz2 1).2.2,
        leibnizMul_zero_left (n := 1) (fun t ht => hs22_0 t (by omega)), (hz30 1).2, h1_u32]; ring
    have h2_u22 : (mapk3Jet k x0 2).u22 = k.a22 * (-k.a21 - 2 * k.a22 - (k.b22 + k.c22)) := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [leibnizMul_one, mapk3Jet_zero, h1_s11, h1_s21, h1_u22, x0]; ring
    have h3_s22 : (mapk3Jet k x0 3).s22 =
        k.c22 * k.a22 * (-k.a21 - 2 * k.a22 - k.b22 - k.c22 - k.a32) := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h2_u22, leibnizMul_zero_left (fun t _ => (hz2 t).1), (hz2 2).2.2,
        leibnizMul_zero_right (fun t _ => (hz30 t).1), (hz30 2).2,
        leibnizMul_top_left hs22_0, h2_s22, hl3.1 2 le_rfl, mapk3Jet_zero, x0]; ring
    rw [hl3.2.2.2 (by omega), h3_s22, h2_s22]; dsimp [x0]; ring
  -- Row 24: d5 [u21, s21, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { u21 := 1, s21 := 1, s31 := 1 }
    have hz2 := mapk3_zero_f2 k x0 rfl rfl rfl
    have hz30 := mapk3_zero_s30 k x0 rfl rfl rfl rfl rfl
    have h1_u22 : (mapk3Jet k x0 1).u22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s11 : (mapk3Jet k x0 1).s11 = k.b21 + k.c21 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s21 : (mapk3Jet k x0 1).s21 = k.c21 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s22 : (mapk3Jet k x0 1).s22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h2_u22 : (mapk3Jet k x0 2).u22 = k.a22 * (k.b21 + k.c21) := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [leibnizMul_one, mapk3Jet_zero, h1_s11, h1_s21, h1_u22, x0]; ring
    have h2_s22 : (mapk3Jet k x0 2).s22 = 0 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h1_u22, leibnizMul_zero_left (fun t _ => (hz2 t).1), (hz2 1).2.2,
        leibnizMul_one, mapk3Jet_zero, h1_s22, (hz30 1).2, h1_u32, x0]; ring
    have hs22_0 : ∀ j < 3, (mapk3Jet k x0 j).s22 = 0 := by
      intro j hj; interval_cases j; rfl; exact h1_s22; exact h2_s22
    have hl3 := mapk3_layer3_jump k x0 3 rfl rfl rfl rfl rfl rfl hs22_0
    have h3_s22 : (mapk3Jet k x0 3).s22 = k.c22 * k.a22 * (k.b21 + k.c21) := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h2_u22, leibnizMul_zero_left (fun t _ => (hz2 t).1), (hz2 2).2.2,
        leibnizMul_zero_left (n := 2) (fun t ht => hs22_0 t (by omega)), (hz30 2).2, hl3.1 2 (by omega)]; ring
    rw [hl3.2.2.1, h3_s22]; dsimp [x0]; ring
  -- Row 25: d5 [s11, u21, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { s11 := 1, u21 := 1, s31 := 1 }
    have hz2 := mapk3_zero_f2 k x0 rfl rfl rfl
    have hz30 := mapk3_zero_s30 k x0 rfl rfl rfl rfl rfl
    have h1_u22 : (mapk3Jet k x0 1).u22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s11 : (mapk3Jet k x0 1).s11 = k.b21 + k.c21 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s21 : (mapk3Jet k x0 1).s21 = k.c21 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s22 : (mapk3Jet k x0 1).s22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h2_u22 : (mapk3Jet k x0 2).u22 = k.a22 * k.c21 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [leibnizMul_one, mapk3Jet_zero, h1_s11, h1_s21, h1_u22, x0]; ring
    have h2_s22 : (mapk3Jet k x0 2).s22 = 0 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h1_u22, leibnizMul_zero_left (fun t _ => (hz2 t).1), (hz2 1).2.2,
        leibnizMul_one, mapk3Jet_zero, h1_s22, (hz30 1).2, h1_u32, x0]; ring
    have hs22_0 : ∀ j < 3, (mapk3Jet k x0 j).s22 = 0 := by
      intro j hj; interval_cases j; rfl; exact h1_s22; exact h2_s22
    have hl3 := mapk3_layer3_jump k x0 3 rfl rfl rfl rfl rfl rfl hs22_0
    have h3_s22 : (mapk3Jet k x0 3).s22 = k.c22 * k.a22 * k.c21 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h2_u22, leibnizMul_zero_left (fun t _ => (hz2 t).1), (hz2 2).2.2,
        leibnizMul_zero_left (n := 2) (fun t ht => hs22_0 t (by omega)), (hz30 2).2, hl3.1 2 (by omega)]; ring
    rw [hl3.2.2.1, h3_s22]; dsimp [x0]; ring
  -- Row 26: d5 [s11, v21, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { s11 := 1, v21 := 1, s31 := 1 }
    have hz30 := mapk3_zero_s30 k x0 rfl rfl rfl rfl rfl
    have h1_u22 : (mapk3Jet k x0 1).u22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_f2 : (mapk3Jet k x0 1).f2 = k.tb21 + k.tc21 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_v22 : (mapk3Jet k x0 1).v22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s11 : (mapk3Jet k x0 1).s11 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s21 : (mapk3Jet k x0 1).s21 = k.tb21 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s22 : (mapk3Jet k x0 1).s22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u32 : (mapk3Jet k x0 1).u32 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h2_u22 : (mapk3Jet k x0 2).u22 = k.a22 * k.tb21 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [leibnizMul_one, mapk3Jet_zero, h1_s11, h1_s21, h1_u22, x0]; ring
    have h2_v22 : (mapk3Jet k x0 2).v22 = 0 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [leibnizMul_one, mapk3Jet_zero, h1_f2, h1_s22, h1_v22, x0]; ring
    have h2_s22 : (mapk3Jet k x0 2).s22 = 0 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h1_u22, leibnizMul_one, mapk3Jet_zero, h1_f2, h1_s22, h1_v22,
        (hz30 1).2, h1_u32, x0]; ring
    have hs22_0 : ∀ j < 3, (mapk3Jet k x0 j).s22 = 0 := by
      intro j hj; interval_cases j; rfl; exact h1_s22; exact h2_s22
    have hl3 := mapk3_layer3_jump k x0 3 rfl rfl rfl rfl rfl rfl hs22_0
    have h3_s22 : (mapk3Jet k x0 3).s22 = k.c22 * k.a22 * k.tb21 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h2_u22, leibnizMul_zero_right (n := 2) (fun t ht => hs22_0 t (by omega)), h2_v22,
        leibnizMul_zero_left (n := 2) (fun t ht => hs22_0 t (by omega)), (hz30 2).2, hl3.1 2 (by omega)]; ring
    rw [hl3.2.2.1, h3_s22]; dsimp [x0]; ring
  -- Row 27: d6 [e, s10, s21, s31]
  · simp only [mapk3Eval30, mapk3Probe, mapk3ProbeOrder]
    set x0 : MAPK3State := { e := 1, s10 := 1, s21 := 1, s31 := 1 }
    have hz1 := mapk3_zero_f1 k x0 rfl rfl
    have hz20 := mapk3_zero_s20 k x0 rfl rfl rfl rfl rfl
    have h1_u11 : (mapk3Jet k x0 1).u11 = k.a11 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_s11 : (mapk3Jet k x0 1).s11 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have h1_u22 : (mapk3Jet k x0 1).u22 = 0 := by
      rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
    have hs11_0 : ∀ j < 2, (mapk3Jet k x0 j).s11 = 0 := by
      intro j hj; interval_cases j; rfl; exact h1_s11
    have hl2 := mapk3_layer2_jump k x0 2 (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs11_0
    have hl3 := mapk3_layer3_jump k x0 4 rfl rfl rfl rfl rfl rfl hl2.1
    have h2_s11 : (mapk3Jet k x0 2).s11 = k.c11 * k.a11 := by
      rw [mapk3Jet_succ]; unfold mapk3Next
      simp only [h1_u11, leibnizMul_zero_left (fun t _ => (hz1 t).1), (hz1 1).2,
        leibnizMul_zero_right (fun t _ => (hz20 t).1), (hz20 1).2,
        leibnizMul_zero_left (n := 1) (fun t ht => hs11_0 t (by omega)), h1_u22]; ring
    rw [hl3.2.2.1, hl2.2.1, h2_s11]; dsimp [x0]; ring
  -- Row 28 & 29: d6 [u11, s21, s31] and d6 [v11, s21, s31]
  · exact hprobe_u11.2
  · exact hprobe_v11.2

theorem solution_three_layer_mapk_30_point_conjecture_resolved :
    StatementThreeLayerMAPK30PointConjectureResolved := by
  have hrec : ∀ k : MAPK3Params, k.Pos → mapk3Recover30 (mapk3Eval30 k) = k := by
    intro k hk
    rcases hk with ⟨_, _, hc11, _, htb11, _, _, _, _, ha22, _, hc22, _, _, _, hta22, htb22, _,
      _, _, _, ha32, _, hc32, _, _, _, hta32, htb32, _⟩
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
            h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
            h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩ := mapk3Eval30_values k
    have hc11ne : k.c11 ≠ 0 := ne_of_gt hc11
    have htb11ne : k.tb11 ≠ 0 := ne_of_gt htb11
    have ha22ne : k.a22 ≠ 0 := ne_of_gt ha22
    have hc22ne : k.c22 ≠ 0 := ne_of_gt hc22
    have hta22ne : k.ta22 ≠ 0 := ne_of_gt hta22
    have htb22ne : k.tb22 ≠ 0 := ne_of_gt htb22
    have ha32ne : k.a32 ≠ 0 := ne_of_gt ha32
    have hc32ne : k.c32 ≠ 0 := ne_of_gt hc32
    have hta32ne : k.ta32 ≠ 0 := ne_of_gt hta32
    have htb32ne : k.tb32 ≠ 0 := ne_of_gt htb32
    unfold mapk3Recover30
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
        h20, h21, h22, h23, h24, h25, h26, h27, h28, h29]
    dsimp only
    have e_ta32 : - -k.ta32 = k.ta32 := by ring
    have e_a32 : k.a32 * k.c32 / k.c32 = k.a32 := by field_simp [hc32ne]
    have e_b32 : -(-k.c32 * (k.b32 + k.c32)) / k.c32 - k.c32 = k.b32 := by
      field_simp [hc32ne]; ring
    have e_tc32 : -(-k.tb32 * (k.tb32 + k.tc32)) / k.tb32 - k.tb32 = k.tc32 := by
      field_simp [htb32ne]; ring
    rw [e_ta32, e_a32, e_b32, e_tc32]
    have e_ta31 : k.ta32 * (k.ta31 + 2 * k.ta32 + k.tb32) / k.ta32 - 2 * k.ta32 - k.tb32 = k.ta31 := by
      field_simp [hta32ne]; ring
    have e_tK31 : -(-k.ta32 * (k.tb31 + k.tc31)) / k.ta32 = k.tb31 + k.tc31 := by
      field_simp [hta32ne]
    have e_a31 : -(-k.a32 * k.c32 * (k.a31 + 2 * k.a32 + k.b32 + k.c32)) / (k.c32 * k.a32) -
        2 * k.a32 - (k.b32 + k.c32) = k.a31 := by
      field_simp [hc32ne, ha32ne]; ring
    have e_K31 : k.a32 * k.c32 * (k.b31 + k.c31) / (k.c32 * k.a32) = k.b31 + k.c31 := by
      field_simp [hc32ne, ha32ne]
    have e_c31 : k.a32 * k.c31 * k.c32 / (k.c32 * k.a32) = k.c31 := by
      field_simp [hc32ne, ha32ne]
    have e_tb31 : k.a32 * k.c32 * k.tb31 / (k.c32 * k.a32) = k.tb31 := by
      field_simp [hc32ne, ha32ne]
    have e_c22 : k.a32 * k.c22 * k.c32 / (k.c32 * k.a32) = k.c22 := by
      field_simp [hc32ne, ha32ne]
    have e_ta22 : -(-k.a32 * k.c32 * (2 * k.a32 + k.b32 + k.c32 + k.ta22)) / (k.c32 * k.a32) -
        2 * k.a32 - (k.b32 + k.c32) = k.ta22 := by
      field_simp [hc32ne, ha32ne]; ring
    have e_tb22 : k.a32 * k.c32 * k.tb22 / (k.c32 * k.a32) = k.tb22 := by
      field_simp [hc32ne, ha32ne]
    rw [e_ta31, e_tK31, e_a31, e_K31, e_c31, e_tb31, e_c22, e_ta22, e_tb22]
    have e_b31 : k.b31 + k.c31 - k.c31 = k.b31 := by ring
    have e_tc31 : k.tb31 + k.tc31 - k.tb31 = k.tc31 := by ring
    have e_a22 : k.a22 * k.a32 * k.c22 * k.c32 / (k.c22 * (k.c32 * k.a32)) = k.a22 := by
      field_simp [hc22ne, hc32ne, ha32ne]
    have e_b22 : -(-k.a32 * k.c22 * k.c32 * (k.a32 + k.b22 + k.b32 + k.c22 + k.c32)) /
        (k.c22 * (k.c32 * k.a32)) - k.a32 - (k.b32 + k.c32) - k.c22 = k.b22 := by
      field_simp [hc22ne, hc32ne, ha32ne]; ring
    have e_tc22 : -(-k.a32 * k.c32 * k.tb22 * (k.a32 + k.b32 + k.c32 + k.tb22 + k.tc22)) /
        (k.tb22 * (k.c32 * k.a32)) - k.a32 - (k.b32 + k.c32) - k.tb22 = k.tc22 := by
      field_simp [htb22ne, hc32ne, ha32ne]; ring
    have e_ta21 : (k.a32 * k.c32 *
        (6 * k.a32 ^ 2 + 4 * k.a32 * k.b32 + 3 * k.a32 * k.c32 + 5 * k.a32 * k.ta22 +
          k.b32 ^ 2 + 2 * k.b32 * k.c32 + k.b32 * k.ta22 + k.c32 ^ 2 + k.c32 * k.ta22 +
          k.ta21 * k.ta22 + 2 * k.ta22 ^ 2 + k.ta22 * k.tb22) / (k.c32 * k.a32) -
        (6 * k.a32 ^ 2 + 4 * k.a32 * k.b32 + 3 * k.a32 * k.c32 + 5 * k.a32 * k.ta22 +
          k.b32 ^ 2 + 2 * k.b32 * k.c32 + k.b32 * k.ta22 + k.c32 ^ 2 + k.c32 * k.ta22 +
          2 * k.ta22 ^ 2 + k.ta22 * k.tb22)) / k.ta22 = k.ta21 := by
      field_simp [hc32ne, ha32ne, hta22ne]; ring
    have e_tK21 : ((6 * k.a32 ^ 2 + 4 * k.a32 * k.b32 + 3 * k.a32 * k.c32 +
          k.b32 ^ 2 + 2 * k.b32 * k.c32 + k.c32 ^ 2) -
        k.a32 * k.c32 * (6 * k.a32 ^ 2 + 4 * k.a32 * k.b32 + 3 * k.a32 * k.c32 +
          k.b32 ^ 2 + 2 * k.b32 * k.c32 + k.c32 ^ 2 - k.ta22 * k.tb21 - k.ta22 * k.tc21) /
          (k.c32 * k.a32)) / k.ta22 = k.tb21 + k.tc21 := by
      field_simp [hc32ne, ha32ne, hta22ne]; ring
    rw [e_b31, e_tc31, e_a22, e_b22, e_tc22, e_ta21, e_tK21]
    have e_c11 : k.a22 * k.a32 * k.c11 * k.c22 * k.c32 / (k.c22 * k.a22 * (k.c32 * k.a32)) = k.c11 := by
      field_simp [hc22ne, ha22ne, hc32ne, ha32ne]
    have e_ta11 : -(-k.a22 * k.a32 * k.c22 * k.c32 *
        (2 * k.a22 + k.a32 + k.b22 + k.b32 + k.c22 + k.c32 + k.ta11)) /
        (k.c22 * k.a22 * (k.c32 * k.a32)) - 2 * k.a22 - k.a32 - (k.b22 + k.c22) - (k.b32 + k.c32) = k.ta11 := by
      field_simp [hc22ne, ha22ne, hc32ne, ha32ne]; ring
    have e_tb11 : k.a22 * k.a32 * k.c22 * k.c32 * k.tb11 / (k.c22 * k.a22 * (k.c32 * k.a32)) = k.tb11 := by
      field_simp [hc22ne, ha22ne, hc32ne, ha32ne]
    have e_a21 : -(-k.a22 * k.a32 * k.c22 * k.c32 *
        (k.a21 + 2 * k.a22 + k.a32 + k.b22 + k.b32 + k.c22 + k.c32)) /
        (k.c22 * k.a22 * (k.c32 * k.a32)) - 2 * k.a22 - k.a32 - (k.b22 + k.c22) - (k.b32 + k.c32) = k.a21 := by
      field_simp [hc22ne, ha22ne, hc32ne, ha32ne]; ring
    have e_K21 : k.a22 * k.a32 * k.c22 * k.c32 * (k.b21 + k.c21) /
        (k.c22 * k.a22 * (k.c32 * k.a32)) = k.b21 + k.c21 := by
      field_simp [hc22ne, ha22ne, hc32ne, ha32ne]
    have e_c21 : k.a22 * k.a32 * k.c21 * k.c22 * k.c32 / (k.c22 * k.a22 * (k.c32 * k.a32)) = k.c21 := by
      field_simp [hc22ne, ha22ne, hc32ne, ha32ne]
    have e_tb21 : k.a22 * k.a32 * k.c22 * k.c32 * k.tb21 / (k.c22 * k.a22 * (k.c32 * k.a32)) = k.tb21 := by
      field_simp [hc22ne, ha22ne, hc32ne, ha32ne]
    rw [e_c11, e_ta11, e_tb11, e_a21, e_K21, e_c21, e_tb21]
    have e_b21 : k.b21 + k.c21 - k.c21 = k.b21 := by ring
    have e_tc21 : k.tb21 + k.tc21 - k.tb21 = k.tc21 := by ring
    have e_a11 : k.a11 * k.a22 * k.a32 * k.c11 * k.c22 * k.c32 /
        (k.c11 * (k.c22 * k.a22 * (k.c32 * k.a32))) = k.a11 := by
      field_simp [hc11ne, hc22ne, ha22ne, hc32ne, ha32ne]
    have e_b11 : -(-k.a22 * k.a32 * k.c11 * k.c22 * k.c32 *
        (k.a22 + k.a32 + k.b11 + k.b22 + k.b32 + k.c11 + k.c22 + k.c32)) /
        (k.c11 * (k.c22 * k.a22 * (k.c32 * k.a32))) -
        k.a22 - k.a32 - (k.b22 + k.c22) - (k.b32 + k.c32) - k.c11 = k.b11 := by
      field_simp [hc11ne, hc22ne, ha22ne, hc32ne, ha32ne]; ring
    have e_tc11 : -(-k.a22 * k.a32 * k.c22 * k.c32 * k.tb11 *
        (k.a22 + k.a32 + k.b22 + k.b32 + k.c22 + k.c32 + k.tb11 + k.tc11)) /
        (k.tb11 * (k.c22 * k.a22 * (k.c32 * k.a32))) -
        k.a22 - k.a32 - (k.b22 + k.c22) - (k.b32 + k.c32) - k.tb11 = k.tc11 := by
      field_simp [htb11ne, hc22ne, ha22ne, hc32ne, ha32ne]; ring
    rw [e_b21, e_tc21, e_a11, e_b11, e_tc11]
  refine ⟨?_, hrec, ?_⟩
  · intro k x
    rw [mapk3Jet_succ]
    unfold mapk3Next
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  · intro k1 k2 hk1 hk2 hEq
    have heval : mapk3Eval30 k1 = mapk3Eval30 k2 := by
      funext i
      unfold mapk3Eval30
      have hord : 1 ≤ mapk3ProbeOrder i ∧ mapk3ProbeOrder i ≤ 6 := by
        fin_cases i <;> simp [mapk3ProbeOrder]
      exact hEq (mapk3Probe i) (mapk3ProbeOrder i) hord.1 hord.2
    rw [← hrec k1 hk1, ← hrec k2 hk2, heval]

/-! ### Proof 5: Verbatim Published Errata Audit & Corrections -/

theorem solution_published_errata_audit_and_corrections :
    StatementPublishedErrataAuditAndCorrections := by
  refine ⟨?_, ?_, ?_⟩
  · intro k z1 z2 z3
    have hv21_diff :
        (mapk3Jet k { v21 := z1, s22 := z2, s31 := z3 } 4).s32 -
          (mapk3Jet k { s22 := z2, s31 := z3 } 4).s32 =
          -((k.tb21 + k.tc21) * k.ta22 * k.c32 * k.a32) * z1 * z2 * z3 := by
      -- Compute exact d4.s32 for parametric {v21:=z1, s22:=z2, s31:=z3} directly!
      have hparam : ∀ w1 : ℝ,
          (mapk3Jet k { v21 := w1, s22 := z2, s31 := z3 } 4).s32 =
          k.c32 * k.a32 * z2 * z3 *
            (k.a32 ^ 2 * z2 ^ 2 + 4 * k.a32 ^ 2 * z2 * z3 + k.a32 ^ 2 * z3 ^ 2 +
             2 * k.a32 * k.b32 * z2 + 2 * k.a32 * k.b32 * z3 +
             k.a32 * k.c32 * z2 + 2 * k.a32 * k.c32 * z3 +
             (k.b32 + k.c32) ^ 2 - k.ta22 * (k.tb21 + k.tc21) * w1) := by
        intro w1
        set x0 : MAPK3State := { v21 := w1, s22 := z2, s31 := z3 }
        have hz3 := mapk3_zero_f3 k x0 rfl rfl rfl
        have hz30 := mapk3_zero_s30 k x0 rfl rfl rfl rfl rfl
        rw [mapk3_s32_of_zero_f3 k x0 rfl rfl rfl 3]
        have h1_u22 : (mapk3Jet k x0 1).u22 = 0 := by
          rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
        have h1_f2 : (mapk3Jet k x0 1).f2 = (k.tb21 + k.tc21) * w1 := by
          rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
        have h1_v22 : (mapk3Jet k x0 1).v22 = 0 := by
          rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]
        have h1_s22 : (mapk3Jet k x0 1).s22 = -k.a32 * z2 * z3 := by
          rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]; ring
        have h1_s31 : (mapk3Jet k x0 1).s31 = -k.a32 * z2 * z3 := by
          rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]; ring
        have h1_u32 : (mapk3Jet k x0 1).u32 = k.a32 * z2 * z3 := by
          rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]; ring
        have h2_u32 : (mapk3Jet k x0 2).u32 =
            k.a32 * z2 * z3 * (-k.a32 * z2 - k.a32 * z3 - (k.b32 + k.c32)) := by
          rw [mapk3Jet_succ]; unfold mapk3Next
          simp only [leibnizMul_one, mapk3Jet_zero, h1_s22, h1_s31, h1_u32, x0]; ring
        have h2_s31 : (mapk3Jet k x0 2).s31 =
            k.a32 * z2 * z3 * (k.a32 * z2 + k.a32 * z3 + k.b32) := by
          rw [mapk3Jet_succ]; unfold mapk3Next
          simp only [(hz30 1).2, leibnizMul_one, mapk3Jet_zero, h1_s22, h1_s31, h1_u32,
            (hz3 1).2.2, leibnizMul_zero_left (fun t _ => (hz3 t).1), (hz3 1).2.1, x0]; ring
        have h2_s22 : (mapk3Jet k x0 2).s22 =
            -k.ta22 * (k.tb21 + k.tc21) * w1 * z2 +
            k.a32 * z2 * z3 * (k.a32 * z2 + k.a32 * z3 + k.b32 + k.c32) := by
          rw [mapk3Jet_succ]; unfold mapk3Next
          simp only [h1_u22, leibnizMul_one, mapk3Jet_zero, h1_f2, h1_s22, h1_v22,
            leibnizMul_zero_right (fun t _ => (hz30 t).1), (hz30 1).2, h1_s31, h1_u32, x0]; ring
        rw [mapk3Jet_succ]; unfold mapk3Next
        simp only [leibnizMul_two, mapk3Jet_zero, h2_s22, h1_s22, h1_s31, h2_s31, h2_u32, x0]; ring
      have h0eq : ({ v21 := 0, s22 := z2, s31 := z3 } : MAPK3State) = { s22 := z2, s31 := z3 } := rfl
      rw [hparam z1, ← h0eq, hparam 0]
      ring
    have hf2_diff :
        (mapk3Jet k { f2 := z1, s22 := z2, s31 := z3 } 3).s32 -
          (mapk3Jet k { s22 := z2, s31 := z3 } 3).s32 =
          -(k.ta22 * k.c32 * k.a32) * z1 * z2 * z3 := by
      have hparam : ∀ w1 : ℝ,
          (mapk3Jet k { f2 := w1, s22 := z2, s31 := z3 } 3).s32 =
          -k.c32 * k.a32 * z2 * z3 * (k.a32 * z2 + k.a32 * z3 + k.b32 + k.c32 + k.ta22 * w1) := by
        intro w1
        set x0 : MAPK3State := { f2 := w1, s22 := z2, s31 := z3 }
        rw [mapk3_s32_of_zero_f3 k x0 rfl rfl rfl 2]
        have h1_s22 : (mapk3Jet k x0 1).s22 = -k.ta22 * w1 * z2 - k.a32 * z2 * z3 := by
          rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]; ring
        have h1_s31 : (mapk3Jet k x0 1).s31 = -k.a32 * z2 * z3 := by
          rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]; ring
        have h1_u32 : (mapk3Jet k x0 1).u32 = k.a32 * z2 * z3 := by
          rw [mapk3Jet_succ]; simp [mapk3Next, leibnizMul_zero, mapk3Jet_zero, x0]; ring
        rw [mapk3Jet_succ]; unfold mapk3Next
        simp only [leibnizMul_one, mapk3Jet_zero, h1_s22, h1_s31, h1_u32, x0]; ring
      have h0eq : ({ f2 := 0, s22 := z2, s31 := z3 } : MAPK3State) = { s22 := z2, s31 := z3 } := rfl
      rw [hparam z1, ← h0eq, hparam 0]
      ring
    refine ⟨hv21_diff, hf2_diff, ?_⟩
    intro hk
    rcases hk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, htb21, htc21, hta22, _, _,
      _, _, _, ha32, _, hc32, _, _, _, _, _, _⟩
    have hpos1 : 0 < (k.tb21 + k.tc21) * k.ta22 * k.c32 * k.a32 := by positivity
    have hpos2 : 0 < k.ta22 * k.c32 * k.a32 := by positivity
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro a1 b1 c1 a2 b2 c2 s0 s1 s2 u1 u2 y
    unfold trueDotYL160 printedDotYL551
    refine ⟨by ring, by ring, by ring, ?_⟩
    intro hc2 ha2 hs1 hy hne
    have hsub : s1 - s2 ≠ 0 := sub_ne_zero.mpr hne
    have h1 : a2 * y * (s1 - s2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (ne_of_gt ha2) (ne_of_gt hy)) hsub
    refine ⟨by intro h0; apply h1; linarith, ?_⟩
    intro heq
    apply h1
    linarith
  · intro ell0 c a K C Ctilde hell0
    unfold gammaCascadeL1507
    have h1 : ell0 + 3 - 2 - (ell0 + 1) = 0 := by omega
    have h2 : ell0 + 3 - 2 - ell0 = 1 := by omega
    have h3 : ell0 + 3 - 2 - (ell0 - 1) = 2 := by omega
    have h4 : ell0 + 3 - 2 - (ell0 - 2) = 3 := by omega
    rw [h1, h2, h3, h4]
    refine ⟨by ring, by ring, by norm_num, by norm_num⟩

end BioProblems.FewSpeciesCRNIdentifiability
