import BioProblems.Statements.HSCDormantActiveBrdUKinetics

/-!
# Verified Proofs for Dormant and Active HSC BrdU Label-Retaining Kinetics

Machine-checked Lean 4 proofs for van der Wath RC, Wilson A, Laurenti E, Trumpp A & Liò P (2009),
*PLoS ONE* 4(9):e6972 (`PMC2745578`):
1. Exact total population conservation and two-population homeostasis equilibrium
   (`solution_homeostasis_population_conservation`).
2. Exact closed-form Erlang/Poisson chase cascade `HasDerivAt` solution, infinite-series
   normalization, and strict monotone BrdU dilution (`solution_analytic_chase_cascade_poisson`).
3. Coupled two-population zero-division bi-exponential chase solution and asymptotic dormant
   dominance (`solution_two_pop_biexponential_dormant_dominance`).
-/

namespace BioProblems.Proofs.HSCDormantActiveBrdUKinetics

open BioProblems.Statements.HSCDormantActiveBrdUKinetics

private lemma sum_uptake_block (σ δ γ : ℝ) (n : ℕ) (hn : 1 ≤ n) (X : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1),
      (if h0 : i.val = 0 then -(σ + δ + γ) * X i
       else if hlast : i.val = n then 2 * σ * X ⟨i.val - 1, by omega⟩ + (σ - δ - γ) * X i
       else 2 * σ * X ⟨i.val - 1, by omega⟩ - (σ + δ + γ) * X i) =
    (σ - δ - γ) * ∑ i : Fin (n + 1), X i := by
  have hsplit : ∀ i : Fin (n + 1),
      (if h0 : i.val = 0 then -(σ + δ + γ) * X i
       else if hlast : i.val = n then 2 * σ * X ⟨i.val - 1, by omega⟩ + (σ - δ - γ) * X i
       else 2 * σ * X ⟨i.val - 1, by omega⟩ - (σ + δ + γ) * X i) =
      (if h0 : i.val = 0 then (0 : ℝ) else 2 * σ * X ⟨i.val - 1, by omega⟩) +
      (if i.val = n then (σ - δ - γ) * X i else -(σ + δ + γ) * X i) := by
    intro i
    have hn0 : n ≠ 0 := by omega
    by_cases h0 : i.val = 0
    · simp [h0, hn0.symm]
    · by_cases hlast : i.val = n
      · simp [hlast, hn0]
      · simp [h0, hlast]; ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hshift :
      ∑ i : Fin (n + 1), (if h0 : i.val = 0 then (0 : ℝ) else 2 * σ * X ⟨i.val - 1, by omega⟩) =
      ∑ j : Fin n, 2 * σ * X j.castSucc := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hne : j.succ.val ≠ 0 := Nat.succ_ne_zero j.val
    simp only [hne, ↓reduceDIte]
    congr 1
  have hdiag :
      ∑ i : Fin (n + 1), (if i.val = n then (σ - δ - γ) * X i else -(σ + δ + γ) * X i) =
      (∑ j : Fin n, -(σ + δ + γ) * X j.castSucc) + (σ - δ - γ) * X (Fin.last n) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro j _
      have hne : j.val ≠ n := Nat.ne_of_lt j.isLt
      simp [hne]
    · simp
  rw [hshift, hdiag, ← add_assoc, ← Finset.sum_add_distrib]
  have hcomb :
      ∑ j : Fin n, (2 * σ * X j.castSucc + -(σ + δ + γ) * X j.castSucc) =
      ∑ j : Fin n, (σ - δ - γ) * X j.castSucc := by
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [hcomb, ← Finset.mul_sum, ← mul_add, ← Fin.sum_univ_castSucc]

theorem solution_homeostasis_population_conservation : TargetHomeostasisPopulationConservation := by
  refine ⟨?_, ?_, ?_⟩
  · intro p n hn A
    exact sum_uptake_block p.σa p.δa p.γa n hn A
  · intro p n hn D A
    constructor
    · exact sum_uptake_block p.σd p.δd p.γd n hn D
    · unfold twoPopActiveRHS
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_uptake_block p.σa p.δa p.γa n hn A]
  · intro p Dtot Atot hD hA hδd hDeq hAeq
    have hsd : p.σd = p.δd + p.γd := by
      have h0 : p.σd - p.δd - p.γd = 0 := by
        rcases mul_eq_zero.mp hDeq with h | h
        · exact h
        · linarith
      linarith
    have hdef_pos : 0 < p.δa + p.γa - p.σa := by
      have hprod : (p.δa + p.γa - p.σa) * Atot = p.δd * Dtot := by linarith
      have hpos : 0 < p.δd * Dtot := mul_pos hδd hD
      nlinarith
    have hdef_lt : p.σa < p.δa + p.γa := by linarith
    have hden_pos : 0 < p.δd + (p.δa + p.γa - p.σa) := by linarith
    have hfrac : Dtot / (Dtot + Atot) = dormantEquilibriumFraction p := by
      unfold dormantEquilibriumFraction
      have hDA_ne : Dtot + Atot ≠ 0 := ne_of_gt (by linarith)
      have hden_ne : p.δd + (p.δa + p.γa - p.σa) ≠ 0 := ne_of_gt hden_pos
      rw [div_eq_div_iff hDA_ne hden_ne]
      linarith
    refine ⟨hsd, hdef_lt, hfrac, ?_, ?_⟩
    · unfold dormantEquilibriumFraction
      exact div_pos hdef_pos hden_pos
    · unfold dormantEquilibriumFraction
      rw [div_lt_one hden_pos]
      linarith

private lemma hasDerivAt_chaseBin_zero (A0 σ lam t : ℝ) :
    HasDerivAt (chaseBin A0 σ lam 0) (-lam * chaseBin A0 σ lam 0 t) t := by
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t := by
    have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id' t).const_mul (-lam)
    exact hlin.exp
  have hmul := hexp.const_mul A0
  have hfn : (fun s : ℝ => A0 * Real.exp (-lam * s)) = chaseBin A0 σ lam 0 := by
    funext s
    unfold chaseBin
    simp
  have hval : A0 * (Real.exp (-lam * t) * -lam) = -lam * chaseBin A0 σ lam 0 t := by
    unfold chaseBin
    simp
    ring
  rw [hfn, hval] at hmul
  exact hmul

private lemma hasDerivAt_chaseBin_succ (A0 σ lam : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (chaseBin A0 σ lam (j + 1))
      (2 * σ * chaseBin A0 σ lam j t - lam * chaseBin A0 σ lam (j + 1) t) t := by
  have hlin : HasDerivAt (fun s : ℝ => 2 * σ * s) (2 * σ) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * σ)
  have hpow : HasDerivAt (fun s : ℝ => (2 * σ * s) ^ (j + 1))
      (((j + 1 : ℕ) : ℝ) * (2 * σ * t) ^ j * (2 * σ)) t := by
    simpa [Function.comp_def] using (hasDerivAt_pow (j + 1) (2 * σ * t)).comp t hlin
  have hpoly : HasDerivAt (fun s : ℝ => A0 * ((2 * σ * s) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)))
      (A0 * ((((j + 1 : ℕ) : ℝ) * (2 * σ * t) ^ j * (2 * σ)) / (Nat.factorial (j + 1) : ℝ))) t :=
    (hpow.div_const (Nat.factorial (j + 1) : ℝ)).const_mul A0
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t := by
    have hl : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id' t).const_mul (-lam)
    exact hl.exp
  have hprod : HasDerivAt (chaseBin A0 σ lam (j + 1))
      (A0 * ((((j + 1 : ℕ) : ℝ) * (2 * σ * t) ^ j * (2 * σ)) / (Nat.factorial (j + 1) : ℝ)) *
          Real.exp (-lam * t) +
        A0 * ((2 * σ * t) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) * (Real.exp (-lam * t) * -lam)) t :=
    hpoly.mul hexp
  have hfac_ne : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hval :
      A0 * ((((j + 1 : ℕ) : ℝ) * (2 * σ * t) ^ j * (2 * σ)) / (Nat.factorial (j + 1) : ℝ)) *
          Real.exp (-lam * t) +
        A0 * ((2 * σ * t) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) * (Real.exp (-lam * t) * -lam) =
      2 * σ * chaseBin A0 σ lam j t - lam * chaseBin A0 σ lam (j + 1) t := by
    unfold chaseBin
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hfac_ne, hj1_ne]
    ring
  rw [hval] at hprod
  exact hprod

private lemma hasDerivAt_lrcFraction_succ (σ : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (lrcFraction σ (m + 1))
      (-2 * σ * ((2 * σ * t) ^ m / (Nat.factorial m : ℝ)) * Real.exp (-(2 * σ) * t)) t := by
  induction m with
  | zero =>
    have h0 := hasDerivAt_chaseBin_zero 1 σ (2 * σ) t
    have hfn : chaseBin 1 σ (2 * σ) 0 = lrcFraction σ 1 := by
      funext s
      unfold chaseBin lrcFraction
      simp
    have hval : -(2 * σ) * chaseBin 1 σ (2 * σ) 0 t =
        -2 * σ * ((2 * σ * t) ^ 0 / (Nat.factorial 0 : ℝ)) * Real.exp (-(2 * σ) * t) := by
      unfold chaseBin
      simp
    rw [hval, hfn] at h0
    exact h0
  | succ m ih =>
    have hterm := hasDerivAt_chaseBin_succ 1 σ (2 * σ) m t
    have hsum : HasDerivAt (fun s : ℝ => lrcFraction σ (m + 1) s + chaseBin 1 σ (2 * σ) (m + 1) s)
        (-2 * σ * ((2 * σ * t) ^ m / (Nat.factorial m : ℝ)) * Real.exp (-(2 * σ) * t) +
          (2 * σ * chaseBin 1 σ (2 * σ) m t - 2 * σ * chaseBin 1 σ (2 * σ) (m + 1) t)) t :=
      ih.add hterm
    have hfn : (fun s : ℝ => lrcFraction σ (m + 1) s + chaseBin 1 σ (2 * σ) (m + 1) s) =
        lrcFraction σ (m + 2) := by
      funext s
      unfold lrcFraction chaseBin
      symm
      rw [Finset.sum_range_succ]
      simp
    have hval :
        -2 * σ * ((2 * σ * t) ^ m / (Nat.factorial m : ℝ)) * Real.exp (-(2 * σ) * t) +
          (2 * σ * chaseBin 1 σ (2 * σ) m t - 2 * σ * chaseBin 1 σ (2 * σ) (m + 1) t) =
        -2 * σ * ((2 * σ * t) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) * Real.exp (-(2 * σ) * t) := by
      unfold chaseBin
      ring
    rw [hfn, hval] at hsum
    exact hsum

private lemma hasDerivAt_lrcFraction (σ : ℝ) (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (lrcFraction σ n)
      (-2 * σ * ((2 * σ * t) ^ (n - 1) / (Nat.factorial (n - 1) : ℝ)) * Real.exp (-(2 * σ) * t)) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using hasDerivAt_lrcFraction_succ σ m t

private lemma poisson_hasSum_one (σ t : ℝ) :
    HasSum (fun j : ℕ => ((2 * σ * t) ^ j / (Nat.factorial j : ℝ)) * Real.exp (-(2 * σ) * t)) 1 := by
  have hexp : HasSum (fun j : ℕ => (2 * σ * t) ^ j / (Nat.factorial j : ℝ)) (Real.exp (2 * σ * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (2 * σ * t)
  have hmul := hexp.mul_right (Real.exp (-(2 * σ) * t))
  have h1 : Real.exp (2 * σ * t) * Real.exp (-(2 * σ) * t) = 1 := by
    rw [← Real.exp_add]
    have hz : 2 * σ * t + -(2 * σ) * t = 0 := by ring
    rw [hz, Real.exp_zero]
  rw [h1] at hmul
  exact hmul

theorem solution_analytic_chase_cascade_poisson : TargetAnalyticChaseCascadePoisson := by
  refine ⟨?_, ?_, ?_⟩
  · intro A0 σ lam t
    refine ⟨hasDerivAt_chaseBin_zero A0 σ lam t, fun j => hasDerivAt_chaseBin_succ A0 σ lam j t,
      ?_, ?_⟩
    · unfold chaseBin; simp
    · intro j; unfold chaseBin; simp
  · intro σ t _ _
    exact poisson_hasSum_one σ t
  · intro σ n hσ hn
    have hzero : lrcFraction σ n 0 = 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      unfold lrcFraction
      rw [Finset.sum_range_succ']
      have htail : ∑ k ∈ Finset.range m,
          ((2 * σ * (0 : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * Real.exp (-(2 * σ) * 0) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro k _
        simp
      rw [htail]
      simp
    refine ⟨hzero, fun t => hasDerivAt_lrcFraction σ n hn t, ?_, ?_⟩
    · intro t ht
      have hterm_nonneg : ∀ j : ℕ,
          0 ≤ ((2 * σ * t) ^ j / (Nat.factorial j : ℝ)) * Real.exp (-(2 * σ) * t) := by
        intro j
        exact mul_nonneg
          (div_nonneg (pow_nonneg (by nlinarith) j) (Nat.cast_nonneg _))
          (le_of_lt (Real.exp_pos _))
      constructor
      · unfold lrcFraction
        have hmem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        have h0_pos : 0 < ((2 * σ * t) ^ 0 / (Nat.factorial 0 : ℝ)) * Real.exp (-(2 * σ) * t) := by
          simpa using Real.exp_pos (-(2 * σ) * t)
        have hle := Finset.single_le_sum (fun j _ => hterm_nonneg j) hmem
        linarith
      · unfold lrcFraction
        exact sum_le_hasSum (Finset.range n) (fun j _ => hterm_nonneg j) (poisson_hasSum_one σ t)
    · intro t1 t2 ht1 ht12
      have hanti : StrictAntiOn (lrcFraction σ n) (Set.Icc t1 t2) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc t1 t2) ?_ ?_
        · exact fun x _ => (hasDerivAt_lrcFraction σ n hn x).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hasDerivAt_lrcFraction σ n hn x).deriv]
          have hx_pos : 0 < x := by linarith [hx.1]
          have hpow_pos : 0 < (2 * σ * x) ^ (n - 1) := pow_pos (by nlinarith) (n - 1)
          have hfac_pos : (0 : ℝ) < (Nat.factorial (n - 1) : ℝ) :=
            Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
          have hdiv_pos : 0 < (2 * σ * x) ^ (n - 1) / (Nat.factorial (n - 1) : ℝ) :=
            div_pos hpow_pos hfac_pos
          have hexp_pos : 0 < Real.exp (-(2 * σ) * x) := Real.exp_pos _
          have hpos3 : 0 < 2 * σ * ((2 * σ * x) ^ (n - 1) / (Nat.factorial (n - 1) : ℝ)) *
              Real.exp (-(2 * σ) * x) :=
            mul_pos (mul_pos (by linarith) hdiv_pos) hexp_pos
          linarith
      exact hanti (Set.left_mem_Icc.mpr (le_of_lt ht12)) (Set.right_mem_Icc.mpr (le_of_lt ht12)) ht12

theorem solution_two_pop_biexponential_dormant_dominance :
    TargetTwoPopBiexponentialDormantDominance := by
  refine ⟨?_, ?_, ?_⟩
  · intro A0 D0 δd lamD lamA t hne
    have hdiff_ne : lamA - lamD ≠ 0 := sub_ne_zero.mpr hne
    have hexpD : HasDerivAt (fun s : ℝ => Real.exp (-lamD * s)) (Real.exp (-lamD * t) * (-lamD)) t := by
      have hl : HasDerivAt (fun s : ℝ => -lamD * s) (-lamD) t := by
        simpa using (hasDerivAt_id' t).const_mul (-lamD)
      exact hl.exp
    have hexpA : HasDerivAt (fun s : ℝ => Real.exp (-lamA * s)) (Real.exp (-lamA * t) * (-lamA)) t := by
      have hl : HasDerivAt (fun s : ℝ => -lamA * s) (-lamA) t := by
        simpa using (hasDerivAt_id' t).const_mul (-lamA)
      exact hl.exp
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hD := hexpD.const_mul D0
      have hval : D0 * (Real.exp (-lamD * t) * -lamD) = -lamD * dormantZero D0 lamD t := by
        unfold dormantZero; ring
      rw [hval] at hD
      exact hD
    · have hA1 := hexpA.const_mul A0
      have hA2 := (hexpD.sub hexpA).const_mul (δd * D0 / (lamA - lamD))
      have hA := hA1.add hA2
      have hval :
          A0 * (Real.exp (-lamA * t) * -lamA) +
            δd * D0 / (lamA - lamD) *
              (Real.exp (-lamD * t) * -lamD - Real.exp (-lamA * t) * -lamA) =
          δd * dormantZero D0 lamD t - lamA * activeZero A0 D0 δd lamD lamA t := by
        unfold dormantZero activeZero
        field_simp [hdiff_ne]
        ring
      rw [hval] at hA
      exact hA
    · unfold dormantZero; simp
    · unfold activeZero; simp
  · intro A0 D0 δd lamD lamA t hA0 hD0 hδd hlt ht
    constructor
    · unfold dormantZero
      exact mul_pos hD0 (Real.exp_pos _)
    · unfold activeZero
      have h1 : 0 < A0 * Real.exp (-lamA * t) := mul_pos hA0 (Real.exp_pos _)
      have h2 : 0 ≤ (δd * D0 / (lamA - lamD)) * (Real.exp (-lamD * t) - Real.exp (-lamA * t)) := by
        refine mul_nonneg (le_of_lt (div_pos (mul_pos hδd hD0) (by linarith))) ?_
        have hle : -lamA * t ≤ -lamD * t := by nlinarith
        linarith [Real.exp_le_exp.mpr hle]
      linarith
  · intro A0 D0 δd lamD lamA hD0 hlt
    have hD0_ne : D0 ≠ 0 := ne_of_gt hD0
    have hdiff_pos : 0 < lamA - lamD := by linarith
    have hdiff_ne : lamA - lamD ≠ 0 := ne_of_gt hdiff_pos
    have hratio_eq :
        (fun t : ℝ => Real.exp (-lamA * t) / Real.exp (-lamD * t)) =
        (fun t : ℝ => Real.exp (-(lamA - lamD) * t)) := by
      funext t
      rw [← Real.exp_sub]
      congr 1
      ring
    have htend_exp : Filter.Tendsto (fun t : ℝ => Real.exp (-(lamA - lamD) * t)) Filter.atTop (nhds 0) := by
      have hneg : Filter.Tendsto (fun t : ℝ => -(lamA - lamD) * t) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
      exact Real.tendsto_exp_atBot.comp hneg
    have htend_ratio : Filter.Tendsto (fun t : ℝ => Real.exp (-lamA * t) / Real.exp (-lamD * t))
        Filter.atTop (nhds 0) := by
      rw [hratio_eq]
      exact htend_exp
    constructor
    · have hrew :
          (fun t : ℝ => (activeZero A0 D0 δd lamD lamA t + dormantZero D0 lamD t) /
            dormantZero D0 lamD t) =
          (fun t : ℝ => (1 + δd / (lamA - lamD)) +
            (A0 / D0 - δd / (lamA - lamD)) * (Real.exp (-lamA * t) / Real.exp (-lamD * t))) := by
        funext t
        unfold activeZero dormantZero
        have hexp_ne : Real.exp (-lamD * t) ≠ 0 := ne_of_gt (Real.exp_pos _)
        field_simp [hD0_ne, hdiff_ne, hexp_ne]
        ring
      rw [hrew]
      have hlim := (tendsto_const_nhds (x := 1 + δd / (lamA - lamD))).add
        (htend_ratio.const_mul (A0 / D0 - δd / (lamA - lamD)))
      simpa using hlim
    · exact htend_ratio

/- PMC2745578, Methods (1)–(4), XML graphics e102, e104, e110, e112 and Discussion
   https://pmc-oa-opendata.s3.amazonaws.com/PMC2745578.1/PMC2745578.1.xml -/

theorem solution_two_barcodes (d a e b f g u v : ℝ)
    (hr : d * b - a * e ≠ 0)
    (h₁ : transferFlux d a f g = transferFlux d a u v)
    (h₂ : transferFlux e b f g = transferFlux e b u v) :
    f = u ∧ g = v := by
  unfold transferFlux at *
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (d*b-a*e)*(f-u) = 0 by
      linear_combination b * h₁ - a * h₂)).resolve_left hr
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (d*b-a*e)*(g-v) = 0 by
      linear_combination e * h₁ - d * h₂)).resolve_left hr

theorem solution_niche_gain (z : ℝ → ℝ) (t b input k d a f : ℝ)
    (h : HasDerivAt z (b * input - z t) t) :
    HasDerivAt (fun s => 2 * z s) ((2*b) * input - 2 * z t) t ∧
    transferFlux d a f (returnRate (4*k) (z t)) =
    transferFlux d a f (returnRate k (2*z t)) := by
  constructor
  · rw [show 2*b*input-2*z t = 2*(b*input-z t) by ring]
    exact h.const_mul 2
  · unfold transferFlux returnRate
    ring

theorem solution_identifiable_product (u v w p q : ℝ)
    (h : w ≠ 0) :
    returnRate u (p*w) = returnRate v (q*w) ↔ u*p^2 = v*q^2 := by
  unfold returnRate
  simp only [mul_pow, ← mul_assoc, add_right_inj, mul_left_inj' (pow_ne_zero 2 h)]

theorem solution_rank_defect (d a f g t : ℝ) :
    transferFlux d a (f+t*a) (g+t*d) = transferFlux d a f g := by
  unfold transferFlux
  ring

theorem solution_scaled_family (r k z : ℝ) (hr : 0 < r) :
    returnRate (k/r^2) (r*z) = returnRate k z := by
  unfold returnRate
  field_simp

end BioProblems.Proofs.HSCDormantActiveBrdUKinetics
