import BioProblems.Statements.GISTImatinibSunitinibResistance

/-!
# Verified Proofs: Therapy Failure & Drug Resistance in GIST Liver Metastasis (Cumsille et al. 2019)

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.GISTImatinibSunitinibResistance` for Cumsille et al. (2019),
*PLoS ONE* 14(5):e0217332 (`PMC6542538`).
-/

namespace BioProblems.Proofs.GISTImatinibSunitinibResistance

open BioProblems.Statements.GISTImatinibSunitinibResistance

private lemma tanh_bounds (x : ℝ) : -1 < Real.tanh x ∧ Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have h1 : Real.sinh x < Real.cosh x := by
    rw [Real.sinh_eq, Real.cosh_eq]
    have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
    linarith
  have h2 : -Real.cosh x < Real.sinh x := by
    rw [Real.sinh_eq, Real.cosh_eq]
    have hexp : 0 < Real.exp x := Real.exp_pos x
    linarith
  constructor
  · rw [lt_div_iff₀ hc]; linarith
  · rw [div_lt_iff₀ hc]; linarith

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / (Real.cosh x) ^ 2) x := by
  have h1 : HasDerivAt Real.sinh (Real.cosh x) x := Real.hasDerivAt_sinh x
  have h2 : HasDerivAt Real.cosh (Real.sinh x) x := Real.hasDerivAt_cosh x
  have hc : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  have hq := h1.div h2 hc
  have hident : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / (Real.cosh x) ^ 2 =
      1 / (Real.cosh x) ^ 2 := by
    have hcs : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    have hsq : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
      simpa [sq] using hcs
    rw [hsq]
  rw [hident] at hq
  exact hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => Real.tanh_eq_sinh_div_cosh t)

private lemma tanh_strictMono {x y : ℝ} (hxy : x < y) : Real.tanh x < Real.tanh y := by
  have hderiv : ∀ t ∈ Set.Icc x y, HasDerivAt Real.tanh (1 / (Real.cosh t) ^ 2) t :=
    fun t _ => hasDerivAt_tanh t
  have hpos : ∀ t ∈ interior (Set.Icc x y), (0 : ℝ) < 1 / (Real.cosh t) ^ 2 := by
    intro t _
    have hc : 0 < Real.cosh t := Real.cosh_pos t
    positivity
  have hcont : ContinuousOn Real.tanh (Set.Icc x y) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hsm := strictMonoOn_of_deriv_pos (convex_Icc x y) hcont (by
    intro t ht
    rw [(hderiv t (interior_subset ht)).deriv]
    exact hpos t ht)
  exact hsm (Set.left_mem_Icc.mpr (le_of_lt hxy)) (Set.right_mem_Icc.mpr (le_of_lt hxy)) hxy

private lemma muRate_hasDeriv (p : GISTParams) (M : ℝ) :
    HasDerivAt (muRate p) (muDeriv p M) M := by
  unfold muRate muDeriv
  have hin : HasDerivAt (fun x : ℝ => p.R * (x - p.Mhyp)) p.R M := by
    simpa using ((hasDerivAt_id M).sub_const p.Mhyp).const_mul p.R
  have ht := (hasDerivAt_tanh (p.R * (M - p.Mhyp))).comp M hin
  have hadd := ht.const_add (1 : ℝ)
  have hmul := hadd.const_mul p.muMax
  have hdiv := hmul.div_const (2 : ℝ)
  exact (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

private lemma deltaRate_hasDeriv (p : GISTParams) (M : ℝ) :
    HasDerivAt (deltaRate p) (deltaDeriv p M) M := by
  unfold deltaRate deltaDeriv
  have hin : HasDerivAt (fun x : ℝ => p.R * (x - p.Mhyp)) p.R M := by
    simpa using ((hasDerivAt_id M).sub_const p.Mhyp).const_mul p.R
  have ht := (hasDerivAt_tanh (p.R * (M - p.Mhyp))).comp M hin
  have hsub := (hasDerivAt_const M (1 : ℝ)).sub ht
  have hmul := hsub.const_mul p.deltaMax
  have hdiv := hmul.div_const (2 : ℝ)
  exact (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

private lemma tanh_at_mEq (p : GISTParams) (hp : p.IsAdmissible) :
    Real.tanh (p.R * (mEq p - p.Mhyp)) = (p.deltaMax - p.muMax) / (p.deltaMax + p.muMax) := by
  rcases hp with ⟨hmu, hdel, hR, _, _, _, _, _, _⟩
  have hRne : p.R ≠ 0 := ne_of_gt hR
  have harg : p.R * (mEq p - p.Mhyp) = Real.log (p.deltaMax / p.muMax) / 2 := by
    unfold mEq
    field_simp [hRne]
    ring
  rw [harg, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  set u := Real.log (p.deltaMax / p.muMax) / 2
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have hne : Real.exp u ≠ 0 := ne_of_gt hpos
  have hexp_sq : Real.exp u * Real.exp u = p.deltaMax / p.muMax := by
    rw [← Real.exp_add]
    have h2u : u + u = Real.log (p.deltaMax / p.muMax) := by simp [u]
    rw [h2u, Real.exp_log (div_pos hdel hmu)]
  have hexp_neg : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
  rw [hexp_neg]
  have hden_ne : Real.exp u + (Real.exp u)⁻¹ ≠ 0 := by positivity
  have hnum_eq : ((Real.exp u - (Real.exp u)⁻¹) / 2) / ((Real.exp u + (Real.exp u)⁻¹) / 2) =
      (Real.exp u * Real.exp u - 1) / (Real.exp u * Real.exp u + 1) := by
    field_simp [hne, hden_ne]
  rw [hnum_eq, hexp_sq]
  have hmune : p.muMax ≠ 0 := ne_of_gt hmu
  have hsumne : p.deltaMax + p.muMax ≠ 0 := by linarith
  field_simp [hmune, hsumne]

/-- Proof of Target 1: Tanh hypoxia switch complement, derivatives, monotonicity, and unique
threshold `M_eq`. -/
theorem solution_tanh_hypoxia_switch_and_complement :
    TargetTanhHypoxiaSwitchAndComplement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp M
    rcases hp with ⟨hmu, hdel, hR, _, _, _, _, _, _⟩
    have hmune : p.muMax ≠ 0 := ne_of_gt hmu
    have hdelne : p.deltaMax ≠ 0 := ne_of_gt hdel
    have ⟨htl, htu⟩ := tanh_bounds (p.R * (M - p.Mhyp))
    have hcpos : 0 < Real.cosh (p.R * (M - p.Mhyp)) := Real.cosh_pos _
    refine ⟨?_, ?_, ?_, ?_, ?_, muRate_hasDeriv p M, ?_, deltaRate_hasDeriv p M, ?_⟩
    · unfold muRate deltaRate
      field_simp [hmune, hdelne]
      ring
    · unfold muRate; nlinarith
    · unfold muRate; nlinarith
    · unfold deltaRate; nlinarith
    · unfold deltaRate; nlinarith
    · unfold muDeriv; positivity
    · unfold deltaDeriv
      have : 0 < p.deltaMax * p.R / (2 * Real.cosh (p.R * (M - p.Mhyp)) ^ 2) := by positivity
      linarith
  · intro p hp M1 M2 hM
    rcases hp with ⟨hmu, hdel, hR, _, _, _, _, _, _⟩
    have ht : Real.tanh (p.R * (M1 - p.Mhyp)) < Real.tanh (p.R * (M2 - p.Mhyp)) :=
      tanh_strictMono (by nlinarith)
    constructor
    · unfold muRate; nlinarith
    · unfold deltaRate; nlinarith
  · intro p hp M
    have ht_eq := tanh_at_mEq p hp
    rcases hp with ⟨hmu, hdel, hR, _, _, _, _, _, _⟩
    have hsum_pos : 0 < p.deltaMax + p.muMax := by linarith
    have hsum_ne : p.deltaMax + p.muMax ≠ 0 := ne_of_gt hsum_pos
    have hg_rewrite : g3Rate p M =
        ((p.muMax + p.deltaMax) / 2) *
          (Real.tanh (p.R * (M - p.Mhyp)) - (p.deltaMax - p.muMax) / (p.deltaMax + p.muMax)) := by
      unfold g3Rate muRate deltaRate
      field_simp [hsum_ne]
      ring
    rw [hg_rewrite, ← ht_eq]
    have hfac : 0 < (p.muMax + p.deltaMax) / 2 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro hz
        have hteq : Real.tanh (p.R * (M - p.Mhyp)) = Real.tanh (p.R * (mEq p - p.Mhyp)) := by
          nlinarith
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (tanh_strictMono (by nlinarith : p.R * (M - p.Mhyp) < p.R * (mEq p - p.Mhyp))) hteq
        · exact ne_of_gt (tanh_strictMono (by nlinarith : p.R * (mEq p - p.Mhyp) < p.R * (M - p.Mhyp))) hteq
      · intro hM; rw [hM]; ring
    · constructor
      · intro hpos
        have htgt : Real.tanh (p.R * (mEq p - p.Mhyp)) < Real.tanh (p.R * (M - p.Mhyp)) := by
          nlinarith
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at htgt; exact lt_irrefl _ htgt
        · exact lt_asymm htgt (tanh_strictMono (by nlinarith))
      · intro hgt
        have htgt : Real.tanh (p.R * (mEq p - p.Mhyp)) < Real.tanh (p.R * (M - p.Mhyp)) :=
          tanh_strictMono (by nlinarith)
        nlinarith
    · constructor
      · intro hneg
        have htlt : Real.tanh (p.R * (M - p.Mhyp)) < Real.tanh (p.R * (mEq p - p.Mhyp)) := by
          nlinarith
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · rw [heq] at htlt; exact lt_irrefl _ htlt
        · exact lt_asymm htlt (tanh_strictMono (by nlinarith))
      · intro hlt
        have htlt : Real.tanh (p.R * (M - p.Mhyp)) < Real.tanh (p.R * (mEq p - p.Mhyp)) :=
          tanh_strictMono (by nlinarith)
        nlinarith
  · intro p hp
    have ht_eq := tanh_at_mEq p hp
    rcases hp with ⟨hmu, hdel, _, _, _, _, _, _, _⟩
    have hmune : p.muMax ≠ 0 := ne_of_gt hmu
    have hdelne : p.deltaMax ≠ 0 := ne_of_gt hdel
    have hsumne : p.deltaMax + p.muMax ≠ 0 := by linarith
    constructor
    · unfold deltaRate
      rw [ht_eq]
      field_simp [hdelne, hsumne]
      ring
    · unfold muRate
      rw [ht_eq]
      field_simp [hmune, hsumne]
      ring

/-- Proof of Target 2: Sequential TKI selection order, exact clonal-ratio conservation/decay,
and no coexistence steady state with sensitive + resistant clones under Imatinib. -/
theorem solution_sequential_tki_clonal_invariants_and_selection :
    TargetSequentialTKIClonalInvariantsAndSelection := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp M hM
    rcases hp with ⟨_, _, _, hd1, hd2, _, _, _, _⟩
    unfold g1Rate g2Rate g3Rate delta1Treat delta2Treat
    refine ⟨by nlinarith, by ring, by ring, by nlinarith⟩
  · intro p _hp P1 P2 P3 M t hP2 hP3 hd1 hd2 hd3
    constructor
    · have hq := hd2.div hd3 hP3
      refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      unfold g2Rate g3Rate delta2Treat; ring
    · have hq := hd1.div hd2 hP2
      refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      unfold g1Rate g2Rate delta1Treat delta2Treat
      field_simp [hP2]
      ring
  · intro p _hp P1 P2 P3 M t hP2 hP3 hd1 hd2 hd3
    refine ⟨?_, ?_, ?_⟩
    · have hq := hd1.div hd2 hP2
      refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      unfold g1Rate g2Rate delta1Treat delta2Treat; ring
    · have hq := hd1.div hd3 hP3
      refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      unfold g1Rate g3Rate delta1Treat
      field_simp [hP3]
      ring
    · have hq := hd2.div hd3 hP3
      refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      unfold g2Rate g3Rate delta2Treat
      field_simp [hP3]
      ring
  · intro p hp P1 P2 P3 M hP1 hP2 hP3 hsum hM hg1
    rcases hp with ⟨_, _, _, hd1, _, _, _, _, _⟩
    have hP1ne : P1 ≠ 0 := ne_of_gt hP1
    have hg1z : g1Rate p 1 0 M = 0 := (mul_eq_zero.mp hg1).resolve_right hP1ne
    have hg3pos : 0 < g3Rate p M := by
      unfold g1Rate g3Rate delta1Treat at *
      nlinarith
    have hg2eq : g2Rate p 0 M = g3Rate p M := by
      unfold g2Rate g3Rate delta2Treat; ring
    rw [hg2eq]
    nlinarith

private lemma rpow_two_thirds_cube (x : ℝ) (hx : 0 ≤ x) :
    (Real.rpow x ((2 : ℝ) / 3)) ^ 3 = x ^ 2 := by
  change (x ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = x ^ (2 : ℕ)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma p3Star_pos (p : GISTParams) (hp : p.IsAdmissible) (hmEq : 0 < mEq p) :
    0 < p3Star p := by
  rcases hp with ⟨hmu, hdel, _, _, _, _, hgam, hbet, hzet⟩
  unfold p3Star
  positivity

private lemma mDriftResistant_zero_iff (p : GISTParams) (hp : p.IsAdmissible)
    (hmEq : 0 < mEq p) (P3 : ℝ) (hP3 : 0 < P3) :
    mDriftResistant p P3 (mEq p) = 0 ↔ P3 = p3Star p := by
  have hdel_eq := (solution_tanh_hypoxia_switch_and_complement.2.2.2 p hp).1
  rcases hp with ⟨hmu, hdel, _, _, _, _, hgam, hbet, hzet⟩
  unfold mDriftResistant p3Star
  rw [hdel_eq]
  set A : ℝ := p.gamma * (p.muMax / (p.muMax + p.deltaMax)) with hA_def
  set B : ℝ := p.beta * mEq p with hB_def
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hBne : B ≠ 0 := ne_of_gt hB_pos
  have hsumne : p.muMax + p.deltaMax ≠ 0 := by linarith
  have hAB_eq : p.gamma * p.muMax / ((p.muMax + p.deltaMax) * p.beta * mEq p) = A / B := by
    rw [hA_def, hB_def]
    field_simp [hsumne, ne_of_gt hbet, ne_of_gt hmEq]
  rw [hAB_eq]
  have hP3_ge : 0 ≤ p.zeta * P3 := by positivity
  have hrp_pos : 0 < Real.rpow (p.zeta * P3) ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by positivity) _
  constructor
  · intro hz
    have hEq : A * Real.rpow (p.zeta * P3) ((2 : ℝ) / 3) = B * P3 := by linarith
    have hcube : A ^ 3 * (p.zeta ^ 2 * P3 ^ 2) = B ^ 3 * P3 ^ 3 := by
      have hc : (A * Real.rpow (p.zeta * P3) ((2 : ℝ) / 3)) ^ 3 = (B * P3) ^ 3 :=
        congrArg (fun x : ℝ => x ^ 3) hEq
      have hL : (A * Real.rpow (p.zeta * P3) ((2 : ℝ) / 3)) ^ 3 = A ^ 3 * (p.zeta ^ 2 * P3 ^ 2) := by
        rw [mul_pow A, rpow_two_thirds_cube (p.zeta * P3) hP3_ge, mul_pow p.zeta]
      have hR : (B * P3) ^ 3 = B ^ 3 * P3 ^ 3 := mul_pow B P3 3
      linarith
    have hP3ne : P3 ≠ 0 := ne_of_gt hP3
    have hP3sq : P3 ^ 2 ≠ 0 := pow_ne_zero 2 hP3ne
    have hsol : B ^ 3 * P3 = A ^ 3 * p.zeta ^ 2 := by
      apply mul_right_cancel₀ hP3sq
      calc
        B ^ 3 * P3 * P3 ^ 2 = B ^ 3 * P3 ^ 3 := by ring
        _ = A ^ 3 * (p.zeta ^ 2 * P3 ^ 2) := hcube.symm
        _ = A ^ 3 * p.zeta ^ 2 * P3 ^ 2 := by ring
    field_simp [hBne]
    linarith
  · intro hP3eq
    have hLHS_pos : 0 < A * Real.rpow (p.zeta * P3) ((2 : ℝ) / 3) := by positivity
    have hRHS_pos : 0 < B * P3 := by positivity
    have hcube : (A * Real.rpow (p.zeta * P3) ((2 : ℝ) / 3)) ^ 3 = (B * P3) ^ 3 := by
      have hL : (A * Real.rpow (p.zeta * P3) ((2 : ℝ) / 3)) ^ 3 = A ^ 3 * (p.zeta ^ 2 * P3 ^ 2) := by
        rw [mul_pow A, rpow_two_thirds_cube (p.zeta * P3) hP3_ge, mul_pow p.zeta]
      rw [hL, mul_pow B, hP3eq]
      field_simp [hBne]
    have hEq : A * Real.rpow (p.zeta * P3) ((2 : ℝ) / 3) = B * P3 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (A * Real.rpow (p.zeta * P3) ((2 : ℝ) / 3)) ^ 3 < (B * P3) ^ 3 := by
          exact pow_lt_pow_left₀ hlt (le_of_lt hLHS_pos) (by norm_num)
        linarith
      · have : (B * P3) ^ 3 < (A * Real.rpow (p.zeta * P3) ((2 : ℝ) / 3)) ^ 3 := by
          exact pow_lt_pow_left₀ hgt (le_of_lt hRHS_pos) (by norm_num)
        linarith
    linarith

/-- Proof of Target 3: Unique dual-resistant carrying capacity, unconditional Hurwitz stability,
Table 2 Variant 5 audit, and angiogenic sign-boundary audit. -/
theorem solution_dual_resistant_carrying_capacity_hurwitz_and_variant_audit :
    TargetDualResistantCarryingCapacityHurwitzAndVariantAudit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hmEq
    refine ⟨p3Star_pos p hp hmEq, ?_⟩
    intro P1 P2 P3 M hP1 hP2 hP3 hM
    have hT1 := solution_tanh_hypoxia_switch_and_complement
    constructor
    · rintro ⟨hz1, hz2, hz3, hzM⟩
      have hP3ne : P3 ≠ 0 := ne_of_gt hP3
      have hg3z : g3Rate p M = 0 := (mul_eq_zero.mp hz3).resolve_right hP3ne
      have hMeq : M = mEq p := (hT1.2.2.1 p hp M).1.mp hg3z
      rw [hMeq] at hz1 hz2 hzM
      have hg3z' : g3Rate p (mEq p) = 0 := (hT1.2.2.1 p hp (mEq p)).1.mpr rfl
      have hM' : 0 < p.alpha + mEq p := by rwa [hMeq] at hM
      have hd2 : 0 < p.delta2 := hp.2.2.2.2.1
      have hg1neg : g1Rate p 0 1 (mEq p) < 0 := by
        unfold g1Rate delta1Treat g3Rate at *
        nlinarith
      have hg2neg : g2Rate p 1 (mEq p) < 0 := by
        unfold g2Rate delta2Treat g3Rate at *
        nlinarith
      have hP1z : P1 = 0 := (mul_eq_zero.mp hz1).resolve_left (ne_of_lt hg1neg)
      have hP2z : P2 = 0 := (mul_eq_zero.mp hz2).resolve_left (ne_of_lt hg2neg)
      have hP3eq : P3 = p3Star p := (mDriftResistant_zero_iff p hp hmEq P3 hP3).mp hzM
      exact ⟨hP1z, hP2z, hMeq, hP3eq⟩
    · rintro ⟨hP1z, hP2z, hMeq, hP3eq⟩
      rw [hP1z, hP2z, hMeq, hP3eq]
      have hg3z : g3Rate p (mEq p) = 0 := (hT1.2.2.1 p hp (mEq p)).1.mpr rfl
      have hzM : mDriftResistant p (p3Star p) (mEq p) = 0 :=
        (mDriftResistant_zero_iff p hp hmEq (p3Star p) (p3Star_pos p hp hmEq)).mpr rfl
      exact ⟨by simp, by simp, by simp [hg3z], hzM⟩
  · intro p hp hmEq
    have hT1 := solution_tanh_hypoxia_switch_and_complement
    have hP3pos : 0 < p3Star p := p3Star_pos p hp hmEq
    have hEqM : mDriftResistant p (p3Star p) (mEq p) = 0 :=
      (mDriftResistant_zero_iff p hp hmEq (p3Star p) hP3pos).mpr rfl
    have hg3z : g3Rate p (mEq p) = 0 := (hT1.2.2.1 p hp (mEq p)).1.mpr rfl
    have hmuD : 0 < muDeriv p (mEq p) := (hT1.1 p hp (mEq p)).2.2.2.2.2.2.1
    have hdelD : deltaDeriv p (mEq p) < 0 := (hT1.1 p hp (mEq p)).2.2.2.2.2.2.2.2
    rcases hp with ⟨hmu, hdel, hR, hd1, hd2, hal, hgam, hbet, hzet⟩
    have hzp_pos : 0 < p.zeta * p3Star p := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := (hasDerivAt_id (p3Star p)).const_mul (g3Rate p (mEq p))
      simpa [hg3z] using h
    · have hmu_d := muRate_hasDeriv p (mEq p)
      have hdel_d := deltaRate_hasDeriv p (mEq p)
      have hsub := hmu_d.sub hdel_d
      exact hsub.mul_const (p3Star p)
    · -- ∂(mDriftResistant)/∂P3 at (p3Star, mEq) = -β M_eq / 3
      unfold mDriftResistant
      have hin : HasDerivAt (fun x : ℝ => p.zeta * x) (p.zeta * 1) (p3Star p) :=
        (hasDerivAt_id (p3Star p)).const_mul p.zeta
      simp only [mul_one] at hin
      have hrp := (Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl (ne_of_gt hzp_pos))).comp
        (p3Star p) hin
      have hterm1 := hrp.const_mul (p.gamma * (deltaRate p (mEq p) / p.deltaMax))
      have hterm2 : HasDerivAt (fun x : ℝ => p.beta * mEq p * x) (p.beta * mEq p * 1) (p3Star p) :=
        (hasDerivAt_id (p3Star p)).const_mul (p.beta * mEq p)
      simp only [mul_one] at hterm2
      have hsub := hterm1.sub hterm2
      -- Simplify using equilibrium `gamma * (delta/deltaMax) * (zeta*P3)^(2/3) = beta * mEq * P3`
      have hbal : p.gamma * (deltaRate p (mEq p) / p.deltaMax) *
          (p.zeta * p3Star p) ^ ((2 : ℝ) / 3) = p.beta * mEq p * p3Star p := by
        unfold mDriftResistant at hEqM; exact sub_eq_zero.mp hEqM
      have hrp_shift : (p.zeta * p3Star p) ^ ((2 : ℝ) / 3 - 1) * (p.zeta * p3Star p) =
          (p.zeta * p3Star p) ^ ((2 : ℝ) / 3) := by
        have h1 : (p.zeta * p3Star p) ^ ((2 : ℝ) / 3 - 1) * (p.zeta * p3Star p) ^ (1 : ℝ) =
            (p.zeta * p3Star p) ^ (((2 : ℝ) / 3 - 1) + 1) :=
          (Real.rpow_add hzp_pos ((2 : ℝ) / 3 - 1) 1).symm
        rw [Real.rpow_one] at h1
        simpa using h1
      have hP3ne : p3Star p ≠ 0 := ne_of_gt hP3pos
      have hder_eq : p.gamma * (deltaRate p (mEq p) / p.deltaMax) *
          ((2 : ℝ) / 3 * (p.zeta * p3Star p) ^ ((2 : ℝ) / 3 - 1) * p.zeta) -
          p.beta * mEq p = -(p.beta * mEq p / 3) := by
        have hmul : (p.gamma * (deltaRate p (mEq p) / p.deltaMax) *
            ((2 : ℝ) / 3 * (p.zeta * p3Star p) ^ ((2 : ℝ) / 3 - 1) * p.zeta)) * p3Star p =
            (2 : ℝ) / 3 * (p.beta * mEq p * p3Star p) := by
          calc
            p.gamma * (deltaRate p (mEq p) / p.deltaMax) *
              ((2 : ℝ) / 3 * (p.zeta * p3Star p) ^ ((2 : ℝ) / 3 - 1) * p.zeta) * p3Star p
              = (2 : ℝ) / 3 * (p.gamma * (deltaRate p (mEq p) / p.deltaMax) *
                  ((p.zeta * p3Star p) ^ ((2 : ℝ) / 3 - 1) * (p.zeta * p3Star p))) := by ring
            _ = (2 : ℝ) / 3 * (p.gamma * (deltaRate p (mEq p) / p.deltaMax) *
                  (p.zeta * p3Star p) ^ ((2 : ℝ) / 3)) := by rw [hrp_shift]
            _ = (2 : ℝ) / 3 * (p.beta * mEq p * p3Star p) := by rw [hbal]
        have hterm_val : p.gamma * (deltaRate p (mEq p) / p.deltaMax) *
            ((2 : ℝ) / 3 * (p.zeta * p3Star p) ^ ((2 : ℝ) / 3 - 1) * p.zeta) =
            (2 : ℝ) / 3 * (p.beta * mEq p) := by
          apply mul_right_cancel₀ hP3ne
          linarith
        linarith
      exact (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv hder_eq
    · -- ∂(mDriftResistant)/∂M at (p3Star, mEq) = J22
      unfold mDriftResistant
      have hd1 := ((deltaRate_hasDeriv p (mEq p)).div_const p.deltaMax).const_mul p.gamma
      have hd1' := hd1.mul_const (Real.rpow (p.zeta * p3Star p) ((2 : ℝ) / 3))
      have hd2 := ((hasDerivAt_id (mEq p)).const_mul p.beta).mul_const (p3Star p)
      have hsub := hd1'.sub hd2
      exact (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    · -- Trace J22 < 0
      have hrp_pos : 0 < Real.rpow (p.zeta * p3Star p) ((2 : ℝ) / 3) :=
        Real.rpow_pos_of_pos hzp_pos _
      have hneg1 : p.gamma * (deltaDeriv p (mEq p) / p.deltaMax) *
          Real.rpow (p.zeta * p3Star p) ((2 : ℝ) / 3) < 0 := by
        have hdiv : deltaDeriv p (mEq p) / p.deltaMax < 0 := div_neg_of_neg_of_pos hdelD hdel
        have hm1 : p.gamma * (deltaDeriv p (mEq p) / p.deltaMax) < 0 :=
          mul_neg_of_pos_of_neg hgam hdiv
        exact mul_neg_of_neg_of_pos hm1 hrp_pos
      have hpos2 : 0 < p.beta * p3Star p := by positivity
      linarith
    · -- Determinant -(J12 * J21) > 0
      have hJ12 : 0 < (muDeriv p (mEq p) - deltaDeriv p (mEq p)) * p3Star p := by nlinarith
      have hJ21_neg : -(p.beta * mEq p / 3) < 0 := by
        have : 0 < p.beta * mEq p / 3 := by positivity
        linarith
      nlinarith
  · intro p hp
    rcases hp with ⟨_, _, _, hd1, _, _, _, _, _⟩
    unfold delta1Treat
    constructor
    · constructor
      · intro hz
        have : p.delta1 * p.alpha = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hd1)
      · intro ha; simp [ha]
    · intro ha
      rw [ha]
      constructor
      · ring
      · linarith
  · intro nu zeta P1 P2 _hzet hsum
    unfold angioSourceArg
    constructor
    · ring
    · intro hnu; nlinarith

end BioProblems.Proofs.GISTImatinibSunitinibResistance
