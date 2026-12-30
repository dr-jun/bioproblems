import BioProblems.Statements.StochasticFitzHughNagumoExcitable

/-!
# Proofs for The Stochastic FitzHugh-Nagumo Neuron Model in the Excitable Regime Embeds a Leaky Integrate-and-Fire Model

Complete machine-checked Lean 4 proofs for Marius E. Yamakou, Tat Dat Tran, Luu Hoang Duc,
and Jürgen Jost (2019), *Journal of Mathematical Biology* 79:509-532
(DOI:10.1007/s00285-019-01366-z, PMC6647150, PMID:31049662).
-/

namespace BioProblems.StochasticFitzHughNagumoExcitable

/-! ## Elementary calculus, algebra, and integral helpers -/

private lemma eq_of_cube_eq {a b : ℝ} (h : a ^ 3 = b ^ 3) : a = b := by
  have hfac : (a - b) * ((a + b / 2) ^ 2 + 3 * b ^ 2 / 4) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith
  · have hb : b = 0 := by nlinarith [sq_nonneg (a + b / 2)]
    subst hb
    nlinarith [sq_nonneg a]

private lemma realCbrt_cube (x : ℝ) : (realCbrt x) ^ 3 = x := by
  unfold realCbrt
  split_ifs with hx
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  · have hneg : 0 ≤ -x := by linarith
    have hpow : ((-x) ^ ((1 : ℝ) / 3)) ^ 3 = -x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hneg]
      norm_num
    calc
      (-((-x) ^ ((1 : ℝ) / 3))) ^ 3 = -(((-x) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
      _ = -(-x) := by rw [hpow]
      _ = x := by ring

private lemma realCbrt_mul (x y : ℝ) : realCbrt (x * y) = realCbrt x * realCbrt y := by
  apply eq_of_cube_eq
  rw [mul_pow, realCbrt_cube, realCbrt_cube, realCbrt_cube]

private lemma realCbrt_neg_cube (c : ℝ) : realCbrt (-(c ^ 3)) = -c := by
  apply eq_of_cube_eq
  rw [realCbrt_cube]
  ring

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * x)) x :=
  ((Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id' x).const_mul c)).congr_deriv (by ring)

private lemma hasDerivAt_exp_neg_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-(c * t))) ((-c) * Real.exp (-(c * x))) x := by
  have hneg : HasDerivAt (fun t : ℝ => -(c * t)) (-c) x := by
    have h := ((hasDerivAt_id' x).const_mul c).neg
    exact h.congr_deriv (by ring)
  exact (hneg.exp).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (nu x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (nu * t)) (nu * Real.cos (nu * x)) x :=
  ((Real.hasDerivAt_sin (nu * x)).comp x ((hasDerivAt_id' x).const_mul nu)).congr_deriv (by ring)

private lemma hasDerivAt_cos_mul (nu x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (nu * t)) (-nu * Real.sin (nu * x)) x :=
  ((Real.hasDerivAt_cos (nu * x)).comp x ((hasDerivAt_id' x).const_mul nu)).congr_deriv (by ring)

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-(a * t))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ => -(a * t)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id)
  exact Real.tendsto_exp_atBot.comp h1

private lemma tendsto_pow_mul_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Filter.Tendsto (fun t : ℝ => t ^ n * Real.exp (-(a * t))) Filter.atTop (nhds 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id)
  have h2 := h.const_mul (1 / a ^ n)
  simp only [mul_zero] at h2
  refine h2.congr (fun t => ?_)
  dsimp [Function.comp_def]
  have ha0 : a ≠ 0 := ne_of_gt ha
  rw [mul_pow]
  field_simp [ha0]

private lemma tendsto_exp_neg_sq_mul_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun r : ℝ => Real.exp (-(a * r ^ 2))) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun r : ℝ => r ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hneg : Filter.Tendsto (fun r : ℝ => -(a * r ^ 2)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop ha hsq)
  exact Real.tendsto_exp_atBot.comp hneg

private lemma tendsto_sq_mul_exp_neg_sq_mul_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun r : ℝ => r ^ 2 * Real.exp (-(a * r ^ 2))) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun r : ℝ => r ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have h := (tendsto_pow_mul_exp_neg_mul_atTop ha 1).comp hsq
  refine h.congr (fun r => ?_)
  simp

/-! ## Theorem 1: Deterministic FHN excitable geometry, Cardano uniqueness, and Erratum 1 -/

private lemma paper_ve_enclosure :
    let I0 : ℝ := 53 / 200
    let al0 : ℝ := 7 / 10
    let be0 : ℝ := 3 / 4
    let ep0 : ℝ := 2 / 25
    let ve := cardanoRootV I0 al0 be0
    let we := cardanoRootW I0 al0 be0
    let mu := focusMu ep0 be0 ve
    let nu := focusNu ep0 be0 ve
    cubicP be0 = 1 ∧
    cubicQ I0 al0 be0 = 401 / 200 ∧
    1 < cardanoDiscriminant I0 al0 be0 ∧
    -(100125 / 100000 : ℝ) < ve ∧ ve < -(1001248 / 1000000 : ℝ) ∧
    -(401667 / 1000000 : ℝ) < we ∧ we < -(401664 / 1000000 : ℝ) ∧
    (3124 / 100000 : ℝ) < mu ∧ mu < (3126 / 100000 : ℝ) ∧
    (2813 / 10000 : ℝ) < nu ∧ nu < (2815 / 10000 : ℝ) ∧
    mu / nu < 112 / 1000 ∧
    (2 * mu < (730077 / 10000000 : ℝ) ∧
     nu < (31615 / 100000 : ℝ) ∧
     fhnJacDet ep0 be0 ve < (1 / 10 : ℝ) ∧
     (1 / 10 : ℝ) < (730077 / 10000000 : ℝ) ^ 2 + (31615 / 100000 : ℝ) ^ 2) := by
  dsimp only
  set I0 : ℝ := 53 / 200
  set al0 : ℝ := 7 / 10
  set be0 : ℝ := 3 / 4
  set ep0 : ℝ := 2 / 25
  set ve := cardanoRootV I0 al0 be0
  set we := cardanoRootW I0 al0 be0
  set mu := focusMu ep0 be0 ve
  set nu := focusNu ep0 be0 ve
  have hp : cubicP be0 = 1 := by unfold cubicP; norm_num [be0]
  have hq : cubicQ I0 al0 be0 = 401 / 200 := by unfold cubicQ; norm_num [I0, al0, be0]
  have hD : 1 < cardanoDiscriminant I0 al0 be0 := by
    unfold cardanoDiscriminant; norm_num [I0, al0, be0]
  have hDpos : 0 < cardanoDiscriminant I0 al0 be0 := by linarith
  -- Cardano root satisfies ve^3 + ve + 401/200 = 0
  have hroot : ve ^ 3 + ve + 401 / 200 = 0 := by
    have hu : (realCbrt (-(cubicQ I0 al0 be0) / 2 - Real.sqrt (cardanoDiscriminant I0 al0 be0))) ^ 3 =
        -(cubicQ I0 al0 be0) / 2 - Real.sqrt (cardanoDiscriminant I0 al0 be0) := realCbrt_cube _
    have hv : (realCbrt (-(cubicQ I0 al0 be0) / 2 + Real.sqrt (cardanoDiscriminant I0 al0 be0))) ^ 3 =
        -(cubicQ I0 al0 be0) / 2 + Real.sqrt (cardanoDiscriminant I0 al0 be0) := realCbrt_cube _
    have huv : realCbrt (-(cubicQ I0 al0 be0) / 2 - Real.sqrt (cardanoDiscriminant I0 al0 be0)) *
        realCbrt (-(cubicQ I0 al0 be0) / 2 + Real.sqrt (cardanoDiscriminant I0 al0 be0)) =
        -(1 / 3 : ℝ) := by
      rw [← realCbrt_mul]
      have hprod : (-(cubicQ I0 al0 be0) / 2 - Real.sqrt (cardanoDiscriminant I0 al0 be0)) *
          (-(cubicQ I0 al0 be0) / 2 + Real.sqrt (cardanoDiscriminant I0 al0 be0)) =
          -((1 / 3 : ℝ) ^ 3) := by
        have hsq : (Real.sqrt (cardanoDiscriminant I0 al0 be0)) ^ 2 =
            cardanoDiscriminant I0 al0 be0 := Real.sq_sqrt (le_of_lt hDpos)
        have hDeq : cardanoDiscriminant I0 al0 be0 =
            (1 / 3 : ℝ) ^ 3 + (401 / 400 : ℝ) ^ 2 := by
          unfold cardanoDiscriminant; norm_num [I0, al0, be0]
        rw [hq]
        nlinarith [hsq, hDeq]
      rw [hprod, realCbrt_neg_cube]
    change (realCbrt (-(cubicQ I0 al0 be0) / 2 - Real.sqrt (cardanoDiscriminant I0 al0 be0)) +
        realCbrt (-(cubicQ I0 al0 be0) / 2 + Real.sqrt (cardanoDiscriminant I0 al0 be0))) ^ 3 +
      (realCbrt (-(cubicQ I0 al0 be0) / 2 - Real.sqrt (cardanoDiscriminant I0 al0 be0)) +
        realCbrt (-(cubicQ I0 al0 be0) / 2 + Real.sqrt (cardanoDiscriminant I0 al0 be0))) +
      401 / 200 = 0
    set u := realCbrt (-(cubicQ I0 al0 be0) / 2 - Real.sqrt (cardanoDiscriminant I0 al0 be0))
    set v := realCbrt (-(cubicQ I0 al0 be0) / 2 + Real.sqrt (cardanoDiscriminant I0 al0 be0))
    have hsum : u ^ 3 + v ^ 3 = -(401 / 200 : ℝ) := by rw [hu, hv, hq]; ring
    linear_combination hsum + 3 * (u + v) * huv
  have hve_lo : -(100125 / 100000 : ℝ) < ve := by
    by_contra hle
    push Not at hle
    have hval : (-(100125 / 100000 : ℝ)) ^ 3 + (-(100125 / 100000 : ℝ)) + 401 / 200 < 0 := by
      norm_num
    have hdiff : (ve ^ 3 + ve + 401 / 200) -
        ((-(100125 / 100000 : ℝ)) ^ 3 + (-(100125 / 100000 : ℝ)) + 401 / 200) =
        (ve - (-(100125 / 100000 : ℝ))) *
          ((ve + (-(100125 / 100000 : ℝ)) / 2) ^ 2 +
            3 * (-(100125 / 100000 : ℝ)) ^ 2 / 4 + 1) := by ring
    have hpos : 0 < (ve + (-(100125 / 100000 : ℝ)) / 2) ^ 2 +
        3 * (-(100125 / 100000 : ℝ)) ^ 2 / 4 + 1 := by
      nlinarith [sq_nonneg (ve + (-(100125 / 100000 : ℝ)) / 2)]
    nlinarith
  have hve_hi : ve < -(1001248 / 1000000 : ℝ) := by
    by_contra hge
    push Not at hge
    have hval : 0 < (-(1001248 / 1000000 : ℝ)) ^ 3 + (-(1001248 / 1000000 : ℝ)) + 401 / 200 := by
      norm_num
    have hdiff : (ve ^ 3 + ve + 401 / 200) -
        ((-(1001248 / 1000000 : ℝ)) ^ 3 + (-(1001248 / 1000000 : ℝ)) + 401 / 200) =
        (ve - (-(1001248 / 1000000 : ℝ))) *
          ((ve + (-(1001248 / 1000000 : ℝ)) / 2) ^ 2 +
            3 * (-(1001248 / 1000000 : ℝ)) ^ 2 / 4 + 1) := by ring
    have hpos : 0 < (ve + (-(1001248 / 1000000 : ℝ)) / 2) ^ 2 +
        3 * (-(1001248 / 1000000 : ℝ)) ^ 2 / 4 + 1 := by
      nlinarith [sq_nonneg (ve + (-(1001248 / 1000000 : ℝ)) / 2)]
    nlinarith
  have hwe_lo : -(401667 / 1000000 : ℝ) < we := by
    change -(401667 / 1000000 : ℝ) < (ve + al0) / be0; norm_num [al0, be0]; linarith
  have hwe_hi : we < -(401664 / 1000000 : ℝ) := by
    change (ve + al0) / be0 < -(401664 / 1000000 : ℝ); norm_num [al0, be0]; linarith
  have hve2_lo : (1001248 / 1000000 : ℝ) ^ 2 < ve ^ 2 := by nlinarith
  have hve2_hi : ve ^ 2 < (100125 / 100000 : ℝ) ^ 2 := by nlinarith
  have hmu_lo : (3124 / 100000 : ℝ) < mu := by
    change (3124 / 100000 : ℝ) < -(1 / 2 : ℝ) * (1 - ve ^ 2 - ep0 * be0)
    norm_num [ep0, be0] at *; linarith
  have hmu_hi : mu < (3126 / 100000 : ℝ) := by
    change -(1 / 2 : ℝ) * (1 - ve ^ 2 - ep0 * be0) < (3126 / 100000 : ℝ)
    norm_num [ep0, be0] at *; linarith
  have hdisc_lo : (2 * (2813 / 10000 : ℝ)) ^ 2 < fhnJacDisc ep0 be0 ve := by
    unfold fhnJacDisc; norm_num [ep0, be0] at *; nlinarith
  have hdisc_hi : fhnJacDisc ep0 be0 ve < (2 * (2815 / 10000 : ℝ)) ^ 2 := by
    unfold fhnJacDisc; norm_num [ep0, be0] at *; nlinarith
  have hnu_lo : (2813 / 10000 : ℝ) < nu := by
    change (2813 / 10000 : ℝ) < (1 / 2 : ℝ) * Real.sqrt (fhnJacDisc ep0 be0 ve)
    have hsq : 2 * (2813 / 10000 : ℝ) < Real.sqrt (fhnJacDisc ep0 be0 ve) :=
      (Real.lt_sqrt (by norm_num)).mpr hdisc_lo
    linarith
  have hnu_hi : nu < (2815 / 10000 : ℝ) := by
    change (1 / 2 : ℝ) * Real.sqrt (fhnJacDisc ep0 be0 ve) < (2815 / 10000 : ℝ)
    have hsq : Real.sqrt (fhnJacDisc ep0 be0 ve) < 2 * (2815 / 10000 : ℝ) :=
      (Real.sqrt_lt' (by norm_num)).mpr hdisc_hi
    linarith
  have hratio : mu / nu < 112 / 1000 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hdet_hi : fhnJacDet ep0 be0 ve < 1 / 10 := by
    unfold fhnJacDet; norm_num [ep0, be0] at *; linarith
  refine ⟨hp, hq, hD, hve_lo, hve_hi, hwe_lo, hwe_hi, hmu_lo, hmu_hi, hnu_lo, hnu_hi, hratio, ?_⟩
  refine ⟨by linarith, by linarith, hdet_hi, by norm_num⟩

theorem solution_deterministic_fhn_excitable_geometry_and_eigenvalues :
    StatementDeterministicFHNExcitableGeometryAndEigenvalues := by
  refine ⟨?_, ?_, ?_, ?_, paper_ve_enclosure⟩
  · -- Part 1: Critical manifold, layer derivative, stability branches, and fold knees
    intro I v w
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold fhnDriftV criticalManifold; ring
    · unfold fhnDriftV
      have h1 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 3) (1 - 3 * v ^ 2 / 3) v :=
        (hasDerivAt_id' v).fun_sub ((hasDerivAt_pow 3 v).div_const 3)
      have h2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 3 - w + I) (1 - 3 * v ^ 2 / 3) v :=
        ((h1.sub_const w).add_const I)
      exact h2.congr_deriv (by ring)
    · constructor
      · intro h
        have h1 : 1 < v ^ 2 := by linarith
        have h2 : (1 : ℝ) ^ 2 < |v| ^ 2 := by simpa [sq_abs] using h1
        nlinarith [abs_nonneg v]
      · intro h
        have h1 : (1 : ℝ) ^ 2 < |v| ^ 2 := by nlinarith [abs_nonneg v]
        rw [sq_abs] at h1
        linarith
    · constructor
      · intro h
        have h1 : |v| ^ 2 < (1 : ℝ) ^ 2 := by rw [sq_abs]; linarith
        nlinarith [abs_nonneg v]
      · intro h
        have h1 : |v| ^ 2 < (1 : ℝ) ^ 2 := by nlinarith [abs_nonneg v]
        rw [sq_abs] at h1
        linarith
    · unfold criticalManifold; ring
    · unfold criticalManifold; ring
  · -- Part 2: Equilibrium equivalence with depressed cubic
    intro I alpha beta eps v w hbe hep
    unfold fhnDriftV fhnDriftW cubicP cubicQ
    constructor
    · rintro ⟨hf, hg⟩
      have hw : w = (v + alpha) / beta := by
        have h0 : v + alpha - beta * w = 0 := (mul_eq_zero.mp hg).resolve_left hep
        field_simp [hbe]
        linarith
      refine ⟨hw, ?_⟩
      rw [hw] at hf
      field_simp [hbe] at hf ⊢
      linarith
    · rintro ⟨hw, hcub⟩
      constructor
      · rw [hw]
        field_simp [hbe] at hcub ⊢
        linarith
      · rw [hw]
        field_simp [hbe]
        ring
  · -- Part 3: Discriminant identity, Cardano root, and algebraic uniqueness for Delta > 0
    intro I alpha beta hbe
    have hD_eq : cardanoDiscriminant I alpha beta =
        (cubicP beta / 3) ^ 3 + (cubicQ I alpha beta / 2) ^ 2 := by
      unfold cardanoDiscriminant cubicP cubicQ
      ring
    refine ⟨hD_eq, ?_⟩
    intro hDpos
    set p := cubicP beta
    set q := cubicQ I alpha beta
    set d := cardanoDiscriminant I alpha beta
    set u := realCbrt (-q / 2 - Real.sqrt d)
    set v := realCbrt (-q / 2 + Real.sqrt d)
    have hu3 : u ^ 3 = -q / 2 - Real.sqrt d := realCbrt_cube _
    have hv3 : v ^ 3 = -q / 2 + Real.sqrt d := realCbrt_cube _
    have huv : u * v = -(p / 3) := by
      change realCbrt (-q / 2 - Real.sqrt d) * realCbrt (-q / 2 + Real.sqrt d) = -(p / 3)
      rw [← realCbrt_mul]
      have hprod : (-q / 2 - Real.sqrt d) * (-q / 2 + Real.sqrt d) = -((p / 3) ^ 3) := by
        have hsq : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt (le_of_lt hDpos)
        nlinarith [hsq, hD_eq]
      rw [hprod, realCbrt_neg_cube]
    have hcub_ve : (u + v) ^ 3 + p * (u + v) + q = 0 := by
      have hsum : u ^ 3 + v ^ 3 + q = 0 := by rw [hu3, hv3]; ring
      linear_combination hsum + 3 * (u + v) * huv
    refine ⟨?_, ?_⟩
    · intro eps
      change fhnDriftV I (u + v) ((u + v + alpha) / beta) = 0 ∧
        fhnDriftW eps alpha beta (u + v) ((u + v + alpha) / beta) = 0
      unfold fhnDriftV fhnDriftW
      constructor
      · dsimp only [p, q] at hcub_ve
        unfold cubicP cubicQ at hcub_ve
        field_simp [hbe] at hcub_ve ⊢
        linarith
      · field_simp [hbe]; ring
    · intro v1 hv1
      change v1 = u + v
      by_contra hne
      have hsub : (v1 - (u + v)) * (v1 ^ 2 + v1 * (u + v) + (u + v) ^ 2 + p) = 0 := by
        linear_combination hv1 - hcub_ve
      have hp_eq : p = -(v1 ^ 2 + v1 * (u + v) + (u + v) ^ 2) := by
        have h0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
        linarith
      have hq_eq : q = v1 * (u + v) * (v1 + (u + v)) := by
        linear_combination hv1 - v1 * hp_eq
      have hdisc_neg : 108 * d = -((v1 - (u + v)) * (2 * v1 + (u + v)) * (v1 + 2 * (u + v))) ^ 2 := by
        rw [hD_eq, hp_eq, hq_eq]
        ring
      nlinarith [sq_nonneg ((v1 - (u + v)) * (2 * v1 + (u + v)) * (v1 + 2 * (u + v)))]
  · -- Part 4: Jacobian trace, determinant, discriminant, and complex-conjugate eigenvalues
    intro eps beta ve
    have hdisc : 4 * fhnJacDet eps beta ve - (fhnJacTrace eps beta ve) ^ 2 = fhnJacDisc eps beta ve := by
      unfold fhnJacDet fhnJacTrace fhnJacDisc; ring
    refine ⟨hdisc, ?_⟩
    intro hpos
    dsimp only
    have hnu_pos : 0 < focusNu eps beta ve := by
      unfold focusNu
      have := Real.sqrt_pos.mpr hpos
      linarith
    have htr : fhnJacTrace eps beta ve = -(2 * focusMu eps beta ve) := by
      unfold fhnJacTrace focusMu; ring
    have hdet : fhnJacDet eps beta ve = (focusMu eps beta ve) ^ 2 + (focusNu eps beta ve) ^ 2 := by
      unfold focusMu focusNu
      have hsq : (Real.sqrt (fhnJacDisc eps beta ve)) ^ 2 = fhnJacDisc eps beta ve :=
        Real.sq_sqrt (le_of_lt hpos)
      unfold fhnJacDet fhnJacDisc at *
      nlinarith
    refine ⟨hnu_pos, htr, hdet, ?_⟩
    rw [htr, hdet]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-! ## Theorem 2: Weak dissipativity, pullback barriers, and Theorem 3.1 errata -/

theorem solution_weak_dissipativity_pullback_barrier_and_thm31_errata :
    StatementWeakDissipativityPullbackBarrierAndThm31Errata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Eq. (3.3)-(3.4) global weak dissipativity via exact sum of squares
    intro I eps alpha beta v1 w1 v2 w2 hep hbe
    unfold fhnDriftV fhnDriftW dissA dissB
    have h2 : 0 < 2 * eps * beta := by positivity
    set dv := v1 - v2
    set dw := w1 - w2
    set c := 1 + eps * beta / 2 + (1 - eps) ^ 2 / (2 * eps * beta)
    have hgap : (3 * c ^ 2 - eps * beta / 2 * (dv ^ 2 + dw ^ 2)) -
        (dv * ((v1 - v1 ^ 3 / 3 - w1 + I) - (v2 - v2 ^ 3 / 3 - w2 + I)) +
          dw * (eps * (v1 + alpha - beta * w1) - eps * (v2 + alpha - beta * w2))) =
        (1 / 4 : ℝ) * dv ^ 2 * (v1 + v2) ^ 2 +
        ((1 - eps) * dv + eps * beta * dw) ^ 2 / (2 * eps * beta) +
        (1 / 12 : ℝ) * (dv ^ 2 - 6 * c) ^ 2 := by
      have hne : 2 * eps * beta ≠ 0 := ne_of_gt h2
      dsimp only [dv, dw, c]
      field_simp [hne]
      ring
    have hnn : 0 ≤ (1 / 4 : ℝ) * dv ^ 2 * (v1 + v2) ^ 2 +
        ((1 - eps) * dv + eps * beta * dw) ^ 2 / (2 * eps * beta) +
        (1 / 12 : ℝ) * (dv ^ 2 - 6 * c) ^ 2 := by
      have h1 : 0 ≤ (1 / 4 : ℝ) * dv ^ 2 * (v1 + v2) ^ 2 := by positivity
      have h2' : 0 ≤ ((1 - eps) * dv + eps * beta * dw) ^ 2 / (2 * eps * beta) :=
        div_nonneg (sq_nonneg _) (le_of_lt h2)
      have h3 : 0 ≤ (1 / 12 : ℝ) * (dv ^ 2 - 6 * c) ^ 2 := by positivity
      linarith
    linarith
  · -- Part 2: Eq. (3.5) global Lipschitz diffusion
    intro sig0 v1 w1 v2 w2
    nlinarith [sq_nonneg (sig0 * (v1 - v2))]
  · -- Part 3: Eq. (3.6) Wiener shift group property
    intro m t s
    constructor
    · funext u
      unfold wienerShift
      have harg : s + (t + u) = t + s + u := by ring
      have harg2 : s + t = t + s := by ring
      rw [harg, harg2]
      ring
    · intro hm0
      funext u
      unfold wienerShift
      simp [hm0]
  · -- Part 4: Additive-noise Lyapunov derivative inequality (Eqs. 5.1-5.2)
    intro I eps alpha beta y1 y2 e1 e2 hep hbe
    have hbpos : 0 < dissB eps beta := by unfold dissB; positivity
    have hdiss : (y1 + e1 - e1) * (fhnDriftV I (y1 + e1) (y2 + e2) - fhnDriftV I e1 e2) +
        (y2 + e2 - e2) * (fhnDriftW eps alpha beta (y1 + e1) (y2 + e2) -
          fhnDriftW eps alpha beta e1 e2) ≤
        dissA eps beta - dissB eps beta * ((y1 + e1 - e1) ^ 2 + (y2 + e2 - e2) ^ 2) := by
      -- Reuse the same weak-dissipativity sum of squares
      unfold fhnDriftV fhnDriftW dissA dissB
      have h2 : 0 < 2 * eps * beta := by positivity
      set dv := y1 + e1 - e1
      set dw := y2 + e2 - e2
      set c := 1 + eps * beta / 2 + (1 - eps) ^ 2 / (2 * eps * beta)
      have hgap : (3 * c ^ 2 - eps * beta / 2 * (dv ^ 2 + dw ^ 2)) -
          (dv * ((y1 + e1 - (y1 + e1) ^ 3 / 3 - (y2 + e2) + I) - (e1 - e1 ^ 3 / 3 - e2 + I)) +
            dw * (eps * (y1 + e1 + alpha - beta * (y2 + e2)) - eps * (e1 + alpha - beta * e2))) =
          (1 / 4 : ℝ) * dv ^ 2 * (y1 + e1 + e1) ^ 2 +
          ((1 - eps) * dv + eps * beta * dw) ^ 2 / (2 * eps * beta) +
          (1 / 12 : ℝ) * (dv ^ 2 - 6 * c) ^ 2 := by
        have hne : 2 * eps * beta ≠ 0 := ne_of_gt h2
        dsimp only [dv, dw, c]
        field_simp [hne]
        ring
      have hnn : 0 ≤ (1 / 4 : ℝ) * dv ^ 2 * (y1 + e1 + e1) ^ 2 +
          ((1 - eps) * dv + eps * beta * dw) ^ 2 / (2 * eps * beta) +
          (1 / 12 : ℝ) * (dv ^ 2 - 6 * c) ^ 2 := by
        have h1 : 0 ≤ (1 / 4 : ℝ) * dv ^ 2 * (y1 + e1 + e1) ^ 2 := by positivity
        have h2' : 0 ≤ ((1 - eps) * dv + eps * beta * dw) ^ 2 / (2 * eps * beta) :=
          div_nonneg (sq_nonneg _) (le_of_lt h2)
        have h3 : 0 ≤ (1 / 12 : ℝ) * (dv ^ 2 - 6 * c) ^ 2 := by positivity
        linarith
      linarith
    simp only [add_sub_cancel_right] at hdiss
    set u1 := fhnDriftV I e1 e2 + e1
    set u2 := fhnDriftW eps alpha beta e1 e2 + e2
    have hyoung : 2 * (y1 * u1 + y2 * u2) ≤
        dissB eps beta * (y1 ^ 2 + y2 ^ 2) + (u1 ^ 2 + u2 ^ 2) / dissB eps beta := by
      have hne : dissB eps beta ≠ 0 := ne_of_gt hbpos
      have hsq : 0 ≤ (dissB eps beta * y1 - u1) ^ 2 + (dissB eps beta * y2 - u2) ^ 2 := by
        positivity
      have hdiv : 0 ≤ ((dissB eps beta * y1 - u1) ^ 2 + (dissB eps beta * y2 - u2) ^ 2) /
          dissB eps beta := div_nonneg hsq (le_of_lt hbpos)
      have hid : dissB eps beta * (y1 ^ 2 + y2 ^ 2) + (u1 ^ 2 + u2 ^ 2) / dissB eps beta -
          2 * (y1 * u1 + y2 * u2) =
          ((dissB eps beta * y1 - u1) ^ 2 + (dissB eps beta * y2 - u2) ^ 2) / dissB eps beta := by
        field_simp [hne]; ring
      linarith
    have hsplit : 2 * (y1 * (fhnDriftV I (y1 + e1) (y2 + e2) + e1) +
        y2 * (fhnDriftW eps alpha beta (y1 + e1) (y2 + e2) + e2)) =
        2 * (y1 * (fhnDriftV I (y1 + e1) (y2 + e2) - fhnDriftV I e1 e2) +
          y2 * (fhnDriftW eps alpha beta (y1 + e1) (y2 + e2) - fhnDriftW eps alpha beta e1 e2)) +
        2 * (y1 * u1 + y2 * u2) := by
      dsimp only [u1, u2]; ring
    linarith
  · -- Part 5: ODE comparison principle via integrating factor exp(b t)
    intro u R phi b T hT h0 hode t ht
    set h : ℝ → ℝ := fun x => Real.exp (b * x) * (u x - R x)
    have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) T, ∃ d : ℝ, HasDerivAt h d x ∧ d ≤ 0 := by
      intro x hx
      rcases hode x hx with ⟨u', R', hu', hR', hule, hReq⟩
      refine ⟨Real.exp (b * x) * (b * (u x - R x) + (u' - R')), ?_, ?_⟩
      · exact ((hasDerivAt_exp_mul b x).fun_mul (hu'.fun_sub hR')).congr_deriv (by ring)
      · have hle : b * (u x - R x) + (u' - R') ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hle
    have hanti : AntitoneOn h (Set.Icc (0 : ℝ) T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun x hx => by
          rcases hderiv x hx with ⟨_, hd, _⟩
          exact hd.continuousAt.continuousWithinAt)
        (fun x hx => by
          rcases hderiv x (interior_subset hx) with ⟨_, hd, _⟩
          exact hd.differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rcases hderiv x (interior_subset hx) with ⟨d, hd, hdle⟩
          rw [hd.deriv]; exact hdle)
    have hle0 : h t ≤ h 0 := hanti (Set.left_mem_Icc.mpr hT) ht ht.1
    have h0le : h 0 ≤ 0 := by
      dsimp only [h]; simp only [mul_zero, Real.exp_zero, one_mul]; linarith
    have ht_le : Real.exp (b * t) * (u t - R t) ≤ 0 := le_trans hle0 h0le
    have hsub : u t - R t ≤ 0 := nonpos_of_mul_nonpos_right ht_le (Real.exp_pos _)
    linarith
  · -- Part 6: Additive-noise typo counterexample (||Y_0||^2 <= R_0 does not imply ||Y_0|| <= R_0)
    exact ⟨1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num⟩
  · -- Part 7: Corrected multiplicative-noise RDE inner-product bound (fixing Erratum 2)
    intro I eps alpha beta sig0 z v1 w1 v2 w2 hep hbe
    unfold multRdeV multRdeW multCoeffC
    have h2 : 0 < 2 * eps * beta := by positivity
    set dv := v1 - v2
    set dw := w1 - w2
    set ke := eps * Real.exp (-(sig0 * z)) - Real.exp (sig0 * z)
    set c := 1 + ke ^ 2 / (2 * eps * beta) - sig0 * z + eps * beta / 2
    have hgap : (3 * c ^ 2 + (sig0 * z - eps * beta / 2) * (dv ^ 2 + dw ^ 2)) -
        (dv * ((v1 - v1 ^ 3 / 3 - Real.exp (sig0 * z) * w1 + I) -
            (v2 - v2 ^ 3 / 3 - Real.exp (sig0 * z) * w2 + I)) +
          dw * ((Real.exp (-(sig0 * z)) * eps * v1 + (sig0 * z - eps * beta) * w1 +
              eps * alpha * Real.exp (-(sig0 * z))) -
            (Real.exp (-(sig0 * z)) * eps * v2 + (sig0 * z - eps * beta) * w2 +
              eps * alpha * Real.exp (-(sig0 * z))))) =
        (1 / 4 : ℝ) * dv ^ 2 * (v1 + v2) ^ 2 +
        (ke * dv - eps * beta * dw) ^ 2 / (2 * eps * beta) +
        (1 / 12 : ℝ) * (dv ^ 2 - 6 * c) ^ 2 := by
      have hne : 2 * eps * beta ≠ 0 := ne_of_gt h2
      dsimp only [dv, dw, ke, c]
      field_simp [hne]
      ring
    have hnn : 0 ≤ (1 / 4 : ℝ) * dv ^ 2 * (v1 + v2) ^ 2 +
        (ke * dv - eps * beta * dw) ^ 2 / (2 * eps * beta) +
        (1 / 12 : ℝ) * (dv ^ 2 - 6 * c) ^ 2 := by
      have h1 : 0 ≤ (1 / 4 : ℝ) * dv ^ 2 * (v1 + v2) ^ 2 := by positivity
      have h2' : 0 ≤ (ke * dv - eps * beta * dw) ^ 2 / (2 * eps * beta) :=
        div_nonneg (sq_nonneg _) (le_of_lt h2)
      have h3 : 0 ≤ (1 / 12 : ℝ) * (dv ^ 2 - 6 * c) ^ 2 := by positivity
      linarith
    linarith
  · -- Part 8: Refutation of Erratum 2 (completing-the-square '+ 6' sign error)
    intro u c
    refine ⟨by ring, fun hc hu => ?_⟩
    have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    nlinarith
  · -- Part 9: c(0) > 1 > 0 for all eps, beta > 0 (so Erratum 2 triggers at z = 0)
    intro eps beta sig0 hep hbe
    unfold multCoeffC
    simp only [mul_zero, neg_zero, Real.exp_zero, sub_zero]
    have h1 : 0 ≤ (eps * 1 - 1) ^ 2 / (2 * eps * beta) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have h2 : 0 < eps * beta / 2 := by positivity
    linarith
  · -- Part 10: Corrected factor-of-2 multiplicative-noise energy barrier (rescuing Eq. 5.6)
    intro I eps alpha beta sig0 z v w hep hbe
    have hinner : v * (multRdeV I sig0 z v w - multRdeV I sig0 z 0 0) +
        w * (multRdeW eps alpha beta sig0 z v w - multRdeW eps alpha beta sig0 z 0 0) ≤
        3 * (multCoeffC eps beta sig0 z) ^ 2 +
          (sig0 * z - eps * beta / 2) * (v ^ 2 + w ^ 2) := by
      unfold multRdeV multRdeW multCoeffC
      have h2 : 0 < 2 * eps * beta := by positivity
      set ke := eps * Real.exp (-(sig0 * z)) - Real.exp (sig0 * z)
      set c := 1 + ke ^ 2 / (2 * eps * beta) - sig0 * z + eps * beta / 2
      have hgap : (3 * c ^ 2 + (sig0 * z - eps * beta / 2) * (v ^ 2 + w ^ 2)) -
          (v * ((v - v ^ 3 / 3 - Real.exp (sig0 * z) * w + I) -
              (0 - 0 ^ 3 / 3 - Real.exp (sig0 * z) * 0 + I)) +
            w * ((Real.exp (-(sig0 * z)) * eps * v + (sig0 * z - eps * beta) * w +
                eps * alpha * Real.exp (-(sig0 * z))) -
              (Real.exp (-(sig0 * z)) * eps * 0 + (sig0 * z - eps * beta) * 0 +
                eps * alpha * Real.exp (-(sig0 * z))))) =
          (1 / 4 : ℝ) * v ^ 4 +
          (ke * v - eps * beta * w) ^ 2 / (2 * eps * beta) +
          (1 / 12 : ℝ) * (v ^ 2 - 6 * c) ^ 2 := by
        have hne : 2 * eps * beta ≠ 0 := ne_of_gt h2
        dsimp only [ke, c]
        field_simp [hne]
        ring
      have hnn : 0 ≤ (1 / 4 : ℝ) * v ^ 4 +
          (ke * v - eps * beta * w) ^ 2 / (2 * eps * beta) +
          (1 / 12 : ℝ) * (v ^ 2 - 6 * c) ^ 2 := by
        have h1 : 0 ≤ (1 / 4 : ℝ) * v ^ 4 := by positivity
        have h2' : 0 ≤ (ke * v - eps * beta * w) ^ 2 / (2 * eps * beta) :=
          div_nonneg (sq_nonneg _) (le_of_lt h2)
        have h3 : 0 ≤ (1 / 12 : ℝ) * (v ^ 2 - 6 * c) ^ 2 := by positivity
        linarith
      linarith
    set g10 := I
    set g20 := eps * alpha * Real.exp (-(sig0 * z))
    have hg0 : multRdeV I sig0 z 0 0 = g10 ∧ multRdeW eps alpha beta sig0 z 0 0 = g20 := by
      unfold multRdeV multRdeW; constructor <;> ring
    have hg0sq : g10 ^ 2 + g20 ^ 2 = I ^ 2 + eps ^ 2 * alpha ^ 2 * Real.exp (-(2 * sig0 * z)) := by
      dsimp only [g10, g20]
      have hexp : (Real.exp (-(sig0 * z))) ^ 2 = Real.exp (-(2 * sig0 * z)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      linear_combination eps ^ 2 * alpha ^ 2 * hexp
    have hyoung : 2 * (v * g10 + w * g20) ≤
        (eps * beta / 2) * (v ^ 2 + w ^ 2) + (2 / (eps * beta)) * (g10 ^ 2 + g20 ^ 2) := by
      have heb : 0 < eps * beta := by positivity
      have hne : eps * beta ≠ 0 := ne_of_gt heb
      have hsq : 0 ≤ ((eps * beta * v - 2 * g10) ^ 2 + (eps * beta * w - 2 * g20) ^ 2) /
          (2 * eps * beta) := div_nonneg (by positivity) (by positivity)
      have hid : (eps * beta / 2) * (v ^ 2 + w ^ 2) + (2 / (eps * beta)) * (g10 ^ 2 + g20 ^ 2) -
          2 * (v * g10 + w * g20) =
          ((eps * beta * v - 2 * g10) ^ 2 + (eps * beta * w - 2 * g20) ^ 2) / (2 * eps * beta) := by
        field_simp [hne]; ring
      linarith
    unfold multBarrierCorrP multBarrierCorrQ
    rw [← hg0sq]
    have hsplit : 2 * (v * multRdeV I sig0 z v w + w * multRdeW eps alpha beta sig0 z v w) =
        2 * (v * (multRdeV I sig0 z v w - multRdeV I sig0 z 0 0) +
          w * (multRdeW eps alpha beta sig0 z v w - multRdeW eps alpha beta sig0 z 0 0)) +
        2 * (v * g10 + w * g20) := by
      rw [hg0.1, hg0.2]; ring
    linarith
  · -- Part 11: Refutation of Erratum 3 (missing factor of 2 in Eq. 5.6 when sig0*z > 7/4 eps*beta)
    intro I eps alpha beta sig0 z hep hbe hsig hcrit
    set A := sig0 * z - (7 / 4 : ℝ) * eps * beta
    have hA : 0 < A := by dsimp only [A]; linarith
    set B := 2 * eps * alpha * Real.exp (-(sig0 * z))
    set P := multBarrierPrintedP I eps alpha beta sig0 z
    set w := max 1 ((|B| + |P| + 1) / A)
    have hw1 : 1 ≤ w := le_max_left _ _
    have hwpos : 0 < w := by linarith
    have hw2 : (|B| + |P| + 1) / A ≤ w := le_max_right _ _
    have hAw : |B| + |P| + 1 ≤ A * w := by
      have := (div_le_iff₀ hA).mp hw2
      linarith
    have hB : -|B| ≤ B := neg_abs_le B
    have hP : P ≤ |P| := le_abs_self P
    have hexcess : 2 * (w * multRdeW eps alpha beta sig0 z 0 w) -
        (multBarrierPrintedP I eps alpha beta sig0 z +
          multBarrierPrintedQ eps beta sig0 z * w ^ 2) =
        w * (A * w + B) - P := by
      unfold multRdeW multBarrierPrintedQ
      dsimp only [A, B, P]
      ring
    have hAwB : |P| + 1 ≤ A * w + B := by linarith
    have hwmul : |P| + 1 ≤ w * (A * w + B) := by nlinarith [abs_nonneg P]
    refine ⟨w, hwpos, ?_⟩
    linarith
  · -- Part 12: Refutation of Erratum 4 (Birkhoff limit (1/t) int_t^0 sign flip for t < 0)
    intro eps beta t _hep _hbe ht
    have hne : t ≠ 0 := ne_of_lt ht
    have hint : ∫ _u in t..(0 : ℝ), (-(eps * beta / 4)) = (-t) * (-(eps * beta / 4)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hint]
    constructor <;> field_simp [hne]
  · -- Part 13: Temperedness bound (1/2) log(1 + exp(-2 sig0 z)) <= (1/2) (1 + 2 sig0 |z|)
    intro sig0 z hsig
    have hlog : Real.log (1 + Real.exp (-(2 * sig0 * z))) ≤ 1 + 2 * sig0 * |z| := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have h1 : Real.exp (-(2 * sig0 * z)) ≤ Real.exp (2 * sig0 * |z|) := by
        apply Real.exp_le_exp.mpr
        have hnz : -z ≤ |z| := neg_le_abs z
        nlinarith
      have h2 : (1 : ℝ) ≤ Real.exp (2 * sig0 * |z|) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by positivity)
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc
        1 + Real.exp (-(2 * sig0 * z)) ≤ 2 * Real.exp (2 * sig0 * |z|) := by linarith
        _ ≤ Real.exp 1 * Real.exp (2 * sig0 * |z|) := by nlinarith [Real.exp_pos (2 * sig0 * |z|)]
        _ = Real.exp (1 + 2 * sig0 * |z|) := by rw [← Real.exp_add]
    linarith

/-! ## Theorem 3: Normal-form similarity, Theorem 3.2 bound, and Erratum 5 -/

theorem solution_normal_form_linearization_error_and_thm32_erratum :
    StatementNormalFormLinearizationErrorAndThm32Erratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact cubic Taylor remainder identity
    intro I ve we v w
    unfold fhnDriftV taylorRemV
    ring
  · -- Part 2: Nonlinear remainder bound ||Fbar|| <= gamma(r) ||X - Xe||
    intro ve we v w r hr hball
    unfold taylorRemV gammaBound
    set d := Real.sqrt ((v - ve) ^ 2 + (w - we) ^ 2)
    have hd_le : d ≤ r := (Real.sqrt_le_iff).mpr ⟨hr, hball⟩
    have hv_le_d : |v - ve| ≤ d := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w - we)])
    have hv_le_r : |v - ve| ≤ r := le_trans hv_le_d hd_le
    have htri : |v + 2 * ve| ≤ r + 3 * |ve| := by
      have heq : v + 2 * ve = (v - ve) + 3 * ve := by ring
      rw [heq]
      calc
        |(v - ve) + 3 * ve| ≤ |v - ve| + |3 * ve| := abs_add_le _ _
        _ = |v - ve| + 3 * |ve| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        _ ≤ r + 3 * |ve| := by linarith
    have habs : |-(1 / 3 : ℝ) * (v + 2 * ve) * (v - ve) ^ 2| =
        (1 / 3 : ℝ) * |v + 2 * ve| * |v - ve| * |v - ve| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), abs_pow, sq]
      ring
    rw [habs]
    have hprod : |v - ve| * |v - ve| ≤ r * d :=
      mul_le_mul hv_le_r hv_le_d (abs_nonneg _) hr
    have h1 : (1 / 3 : ℝ) * |v + 2 * ve| * (|v - ve| * |v - ve|) ≤
        (1 / 3 : ℝ) * (r + 3 * |ve|) * (r * d) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left htri (by norm_num))
        hprod (by positivity) (by nlinarith [abs_nonneg ve])
    linarith
  · -- Part 3: gamma(0) = 0 and strict monotonicity on [0, infty)
    intro ve
    refine ⟨by unfold gammaBound; ring, fun r1 r2 hr1 hlt => ?_⟩
    unfold gammaBound
    have hsq : r1 ^ 2 < r2 ^ 2 := by nlinarith
    have hlin : |ve| * r1 ≤ |ve| * r2 := mul_le_mul_of_nonneg_left (le_of_lt hlt) (abs_nonneg ve)
    linarith
  · -- Part 4: Normal-form similarity Q^{-1} M Q = A
    intro m11 m12 m21 m22 mu nu hm21 hnu htr hdet
    dsimp only
    have hm22 : m22 = -(2 * mu) - m11 := by linarith
    have hm12 : m12 * m21 = -((m11 + mu) ^ 2 + nu ^ 2) := by
      have : m11 * (-(2 * mu) - m11) - m12 * m21 = mu ^ 2 + nu ^ 2 := by rw [← hm22]; exact hdet
      linarith
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [matQ, matQInv, Matrix.mul_apply] <;>
        field_simp [hm21, hnu]
      ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [matQ, matQInv, Matrix.mul_apply] <;>
        field_simp [hm21, hnu]
      ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [matQ, matQInv, normalFormA, Matrix.mul_apply]
      · field_simp [hm21, hnu]; ring
      · field_simp [hm21, hnu]
        rw [hm22]
        linear_combination -hm12
      · field_simp [hm21, hnu]
      · field_simp [hm21, hnu]
        linarith [hm22]
  · -- Part 5: Skew-cancellation <z, A z> = -mu ||z||^2
    intro mu nu z1 z2; ring
  · -- Part 6: Rigorous Theorem 3.2 additive-noise integrating-factor bound (Eq. 3.10)
    intro Z1 Z2 F11 F12 mu nu K T hmu hK hT hZ10 hZ20 hode t ht
    set h : ℝ → ℝ := fun x =>
      Real.exp (mu * x) * ((Z1 x) ^ 2 + (Z2 x) ^ 2) - (K / mu) ^ 2 * (Real.exp (mu * x) - 1)
    have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt h (Real.exp (mu * x) *
          (-mu * ((Z1 x) ^ 2 + (Z2 x) ^ 2) + 2 * (Z1 x * F11 x + Z2 x * F12 x) - K ^ 2 / mu)) x ∧
        Real.exp (mu * x) *
          (-mu * ((Z1 x) ^ 2 + (Z2 x) ^ 2) + 2 * (Z1 x * F11 x + Z2 x * F12 x) - K ^ 2 / mu) ≤ 0 := by
      intro x hx
      rcases hode x hx with ⟨hd1, hd2, hF⟩
      have hsq : HasDerivAt (fun y => (Z1 y) ^ 2 + (Z2 y) ^ 2)
          (2 * Z1 x * (-mu * Z1 x + nu * Z2 x + F11 x) +
            2 * Z2 x * (-nu * Z1 x - mu * Z2 x + F12 x)) x := by
        exact ((hd1.pow 2).fun_add (hd2.pow 2)).congr_deriv (by ring)
      have h1 := (hasDerivAt_exp_mul mu x).fun_mul hsq
      have h2 := ((hasDerivAt_exp_mul mu x).sub_const (1 : ℝ)).const_mul ((K / mu) ^ 2)
      have hd : HasDerivAt h (Real.exp (mu * x) *
          (-mu * ((Z1 x) ^ 2 + (Z2 x) ^ 2) + 2 * (Z1 x * F11 x + Z2 x * F12 x) - K ^ 2 / mu)) x := by
        exact (h1.fun_sub h2).congr_deriv (by field_simp [ne_of_gt hmu]; ring)
      have hquad : -mu * ((Z1 x) ^ 2 + (Z2 x) ^ 2) + 2 * (Z1 x * F11 x + Z2 x * F12 x) -
          K ^ 2 / mu ≤ 0 := by
        have hne : mu ≠ 0 := ne_of_gt hmu
        have hle1 : -mu * ((Z1 x) ^ 2 + (Z2 x) ^ 2) + 2 * (Z1 x * F11 x + Z2 x * F12 x) -
            ((F11 x) ^ 2 + (F12 x) ^ 2) / mu =
            -(((mu * Z1 x - F11 x) ^ 2 + (mu * Z2 x - F12 x) ^ 2) / mu) := by
          field_simp [hne]; ring
        have hnn : 0 ≤ ((mu * Z1 x - F11 x) ^ 2 + (mu * Z2 x - F12 x) ^ 2) / mu :=
          div_nonneg (by positivity) (le_of_lt hmu)
        have hKdiv : ((F11 x) ^ 2 + (F12 x) ^ 2) / mu ≤ K ^ 2 / mu :=
          div_le_div_of_nonneg_right hF (le_of_lt hmu)
        linarith
      exact ⟨hd, mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hquad⟩
    have hanti : AntitoneOn h (Set.Icc (0 : ℝ) T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun x hx => (hderiv x hx).1.continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).1.differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hderiv x (interior_subset hx)).1.deriv]; exact (hderiv x (interior_subset hx)).2)
    have hle0 : h t ≤ h 0 := hanti (Set.left_mem_Icc.mpr hT) ht ht.1
    have h0eq : h 0 = 0 := by
      dsimp only [h]; rw [hZ10, hZ20]; simp
    rw [h0eq] at hle0
    have hexp_pos : 0 < Real.exp (mu * t) := Real.exp_pos _
    have hbound1 : (Z1 t) ^ 2 + (Z2 t) ^ 2 ≤ (K / mu) ^ 2 * (1 - Real.exp (-(mu * t))) := by
      have hmul : Real.exp (mu * t) * ((Z1 t) ^ 2 + (Z2 t) ^ 2) ≤
          Real.exp (mu * t) * ((K / mu) ^ 2 * (1 - Real.exp (-(mu * t)))) := by
        have hid : Real.exp (mu * t) * ((K / mu) ^ 2 * (1 - Real.exp (-(mu * t)))) =
            (K / mu) ^ 2 * (Real.exp (mu * t) - 1) := by
          have : Real.exp (mu * t) * Real.exp (-(mu * t)) = 1 := by
            rw [← Real.exp_add]; simp
          linear_combination -(K / mu) ^ 2 * this
        rw [hid]
        dsimp only [h] at hle0
        linarith
      exact le_of_mul_le_mul_left hmul hexp_pos
    have hbound2 : Real.sqrt ((Z1 t) ^ 2 + (Z2 t) ^ 2) ≤ K / mu := by
      rw [Real.sqrt_le_iff]
      refine ⟨div_nonneg hK (le_of_lt hmu), ?_⟩
      have h1 : 1 - Real.exp (-(mu * t)) ≤ 1 := by linarith [Real.exp_pos (-(mu * t))]
      nlinarith [sq_nonneg (K / mu)]
    exact ⟨hbound1, hbound2⟩
  · -- Part 7: Erratum 5 (B_1^2 vs B_1^T B_1) and exact sum-of-squares rescue inequality
    intro m11 m21 mu nu sig0 hm21 hnu
    dsimp only
    set k := (m11 + mu) / nu
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [matQ, matQInv, matB, matB1, Matrix.mul_apply, k] <;>
        field_simp [hm21, hnu]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [matB1, Matrix.mul_apply, Matrix.smul_apply]
      ring
    · constructor
      · intro heq
        have h01 := congr_fun (congr_fun heq 0) 1
        simp [matB1, Matrix.mul_apply] at h01
        rcases h01 with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact Or.inl h3
      · intro h
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matB1, Matrix.mul_apply]
        · tauto
        · tauto
    · intro z1 z2
      have hpos : 0 < 8 * (1 + k ^ 2) := by positivity
      have hsos : 8 * (1 + k ^ 2) *
          (2 * sig0 ^ 2 * (1 + k ^ 2) * (z1 ^ 2 + z2 ^ 2) -
            (sig0 ^ 2 * (k * z1 * z2 + z2 ^ 2) + sig0 ^ 2 * (1 + k ^ 2) * z2 ^ 2)) =
          sig0 ^ 2 * ((4 * (1 + k ^ 2) * z1 - k * z2) ^ 2 + k ^ 2 * (7 + 8 * k ^ 2) * z2 ^ 2) := by
        ring
      have hnn : 0 ≤ sig0 ^ 2 * ((4 * (1 + k ^ 2) * z1 - k * z2) ^ 2 +
          k ^ 2 * (7 + 8 * k ^ 2) * z2 ^ 2) := by positivity
      nlinarith
  · -- Part 8: Concrete witness at paper parameters (k in (0.10, 0.11), z = (11, 1))
    intro sig0 k hsig hk_lo hk_hi
    have hs2 : 0 < sig0 ^ 2 := sq_pos_of_ne_zero hsig
    have hcoeff : 2 * (1 + k ^ 2) < 11 * k + 1 := by nlinarith
    nlinarith

/-! ## Theorem 4: Embedded radial OU, Rayleigh FP, polar Ito generator, and Erratum 6 -/

private lemma period_integral_sin_sq {nu : ℝ} (hnu : 0 < nu) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / nu), (Real.sin (nu * t)) ^ 2 = Real.pi / nu := by
  have hne : nu ≠ 0 := ne_of_gt hnu
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / nu),
      HasDerivAt (fun x => x / 2 - Real.sin (2 * nu * x) / (4 * nu)) ((Real.sin (nu * t)) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id' t).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * nu * x) / (4 * nu))
        ((2 * nu) * Real.cos (2 * nu * t) / (4 * nu)) t :=
      (hasDerivAt_sin_mul (2 * nu) t).div_const (4 * nu)
    refine (h1.fun_sub h2).congr_deriv ?_
    have hcos : Real.cos (2 * nu * t) = 1 - 2 * (Real.sin (nu * t)) ^ 2 := by
      have harg : 2 * nu * t = 2 * (nu * t) := by ring
      rw [harg, Real.cos_two_mul']
      linear_combination Real.sin_sq_add_cos_sq (nu * t)
    rw [hcos]
    field_simp [hne]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _)]
  have harg : 2 * nu * (2 * Real.pi / nu) = 4 * Real.pi := by field_simp [hne]; ring
  rw [harg]
  have hs4 : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 : ℝ) * Real.pi = (4 : ℤ) * Real.pi by norm_num]
    exact Real.sin_int_mul_pi 4
  rw [hs4]
  simp
  ring

private lemma period_integral_cos_sq {nu : ℝ} (hnu : 0 < nu) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / nu), (Real.cos (nu * t)) ^ 2 = Real.pi / nu := by
  have hne : nu ≠ 0 := ne_of_gt hnu
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / nu),
      HasDerivAt (fun x => x / 2 + Real.sin (2 * nu * x) / (4 * nu)) ((Real.cos (nu * t)) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id' t).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * nu * x) / (4 * nu))
        ((2 * nu) * Real.cos (2 * nu * t) / (4 * nu)) t :=
      (hasDerivAt_sin_mul (2 * nu) t).div_const (4 * nu)
    refine (h1.fun_add h2).congr_deriv ?_
    have hcos : Real.cos (2 * nu * t) = 2 * (Real.cos (nu * t)) ^ 2 - 1 := by
      have harg : 2 * nu * t = 2 * (nu * t) := by ring
      rw [harg, Real.cos_two_mul]
    rw [hcos]
    field_simp [hne]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _)]
  have harg : 2 * nu * (2 * Real.pi / nu) = 4 * Real.pi := by field_simp [hne]; ring
  rw [harg]
  have hs4 : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 : ℝ) * Real.pi = (4 : ℤ) * Real.pi by norm_num]
    exact Real.sin_int_mul_pi 4
  rw [hs4]
  simp
  ring

private lemma period_integral_sin_cos {nu : ℝ} (hnu : 0 < nu) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / nu), Real.sin (nu * t) * Real.cos (nu * t) = 0 := by
  have hne : nu ≠ 0 := ne_of_gt hnu
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / nu),
      HasDerivAt (fun x => (Real.sin (nu * x)) ^ 2 / (2 * nu))
        (Real.sin (nu * t) * Real.cos (nu * t)) t := by
    intro t _
    exact (((hasDerivAt_sin_mul nu t).pow 2).div_const (2 * nu)).congr_deriv
      (by field_simp [hne]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  have harg : nu * (2 * Real.pi / nu) = 2 * Real.pi := by field_simp [hne]
  rw [harg, Real.sin_two_pi]
  simp

private lemma period_integral_odd_trig {nu : ℝ} (hnu : 0 < nu) (c1 c2 c3 c4 c5 c6 : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / nu),
      (c1 * Real.sin (nu * t) + c2 * Real.cos (nu * t) +
        c3 * (Real.sin (nu * t)) ^ 3 + c4 * (Real.sin (nu * t)) ^ 2 * Real.cos (nu * t) +
        c5 * Real.sin (nu * t) * (Real.cos (nu * t)) ^ 2 + c6 * (Real.cos (nu * t)) ^ 3) = 0 := by
  have hne : nu ≠ 0 := ne_of_gt hnu
  set F : ℝ → ℝ := fun x =>
    (c1 * (-Real.cos (nu * x)) + c2 * Real.sin (nu * x) +
      c3 * (-Real.cos (nu * x) + (Real.cos (nu * x)) ^ 3 / 3) +
      c4 * ((Real.sin (nu * x)) ^ 3 / 3) +
      c5 * (-(Real.cos (nu * x)) ^ 3 / 3) +
      c6 * (Real.sin (nu * x) - (Real.sin (nu * x)) ^ 3 / 3)) / nu
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / nu),
      HasDerivAt F
        (c1 * Real.sin (nu * t) + c2 * Real.cos (nu * t) +
          c3 * (Real.sin (nu * t)) ^ 3 + c4 * (Real.sin (nu * t)) ^ 2 * Real.cos (nu * t) +
          c5 * Real.sin (nu * t) * (Real.cos (nu * t)) ^ 2 + c6 * (Real.cos (nu * t)) ^ 3) t := by
    intro t _
    have hs := hasDerivAt_sin_mul nu t
    have hc := hasDerivAt_cos_mul nu t
    have hd1 := (hc.neg).const_mul c1
    have hd2 := hs.const_mul c2
    have hd3 := ((hc.neg).fun_add ((hc.pow 3).div_const 3)).const_mul c3
    have hd4 := ((hs.pow 3).div_const 3).const_mul c4
    have hd5 := (((hc.pow 3).neg).div_const 3).const_mul c5
    have hd6 := (hs.fun_sub ((hs.pow 3).div_const 3)).const_mul c6
    have hall := (((((hd1.fun_add hd2).fun_add hd3).fun_add hd4).fun_add hd5).fun_add hd6).div_const nu
    refine hall.congr_deriv ?_
    have hpyth := Real.sin_sq_add_cos_sq (nu * t)
    field_simp [hne]
    linear_combination -(3 * c3 * Real.sin (nu * t) + 3 * c6 * Real.cos (nu * t)) * hpyth
  have hcont : Continuous (fun t =>
      c1 * Real.sin (nu * t) + c2 * Real.cos (nu * t) +
        c3 * (Real.sin (nu * t)) ^ 3 + c4 * (Real.sin (nu * t)) ^ 2 * Real.cos (nu * t) +
        c5 * Real.sin (nu * t) * (Real.cos (nu * t)) ^ 2 + c6 * (Real.cos (nu * t)) ^ 3) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have harg : nu * (2 * Real.pi / nu) = 2 * Real.pi := by field_simp [hne]
  dsimp only [F]
  rw [harg, Real.sin_two_pi, Real.cos_two_pi]
  simp

private lemma hasDerivAt_sqrt_sum_sq_left {y1 y2 : ℝ} (hpos : 0 < y1 ^ 2 + y2 ^ 2) :
    HasDerivAt (fun x => Real.sqrt (x ^ 2 + y2 ^ 2)) (y1 / Real.sqrt (y1 ^ 2 + y2 ^ 2)) y1 := by
  have hd : HasDerivAt (fun x : ℝ => x ^ 2 + y2 ^ 2) (2 * y1) y1 :=
    ((hasDerivAt_pow 2 y1).add_const (y2 ^ 2)).congr_deriv (by ring)
  exact (hd.sqrt (ne_of_gt hpos)).congr_deriv (by field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)])

private lemma hasDerivAt_sqrt_sum_sq_right {y1 y2 : ℝ} (hpos : 0 < y1 ^ 2 + y2 ^ 2) :
    HasDerivAt (fun x => Real.sqrt (y1 ^ 2 + x ^ 2)) (y2 / Real.sqrt (y1 ^ 2 + y2 ^ 2)) y2 := by
  have hd : HasDerivAt (fun x : ℝ => y1 ^ 2 + x ^ 2) (2 * y2) y2 :=
    ((hasDerivAt_pow 2 y2).const_add (y1 ^ 2)).congr_deriv (by ring)
  exact (hd.sqrt (ne_of_gt hpos)).congr_deriv (by field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)])

theorem solution_embedded_radial_ou_polar_ito_and_sec4_erratum :
    StatementEmbeddedRadialOUPolarItoAndSec4Erratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact noise-strength cancellation ||h_e||^2 = (-m12 / (nu^2 m21)) sigma_0^2
    intro m11 m12 m21 m22 mu nu sig0 hm21 hnu htr hdet
    dsimp only
    have hcan : (m11 + mu) ^ 2 + nu ^ 2 = -(m12 * m21) := by
      have hm22 : m22 = -(2 * mu) - m11 := by linarith
      rw [hm22] at hdet
      linarith
    have hnorm : (noiseVecH m11 m21 mu nu sig0).1 ^ 2 + (noiseVecH m11 m21 mu nu sig0).2 ^ 2 =
        -m12 / (nu ^ 2 * m21) * sig0 ^ 2 := by
      unfold noiseVecH
      dsimp only
      field_simp [hm21, hnu]
      linear_combination sig0 ^ 2 * hcan
    refine ⟨hcan, hnorm, ?_⟩
    rw [hnorm]
    field_simp [hm21, hnu]
  · -- Part 2: Rotation orthogonality and fast-angle ODE
    intro nu s u1 u2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotMat, Matrix.mul_apply]
      · simpa [sq, add_comm] using Real.sin_sq_add_cos_sq s
      · ring
      · ring
      · simpa [sq] using Real.sin_sq_add_cos_sq s
    · exact hasDerivAt_sin_mul nu s
    · exact hasDerivAt_cos_mul nu s
    · unfold fastAngle; exact Real.sin_sq_add_cos_sq (nu * s)
    · have hpyth := Real.sin_sq_add_cos_sq s
      linear_combination (u1 ^ 2 + u2 ^ 2) * hpyth
  · -- Part 3: Exact period averages linking Eq. (4.4) to Eq. (4.3)
    intro nu h1 h2 hnu
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hne : nu ≠ 0 := ne_of_gt hnu
    have h1_int : ∫ t in (0 : ℝ)..(2 * Real.pi / nu),
        (h1 * (fastAngle nu t).1 + h2 * (fastAngle nu t).2) ^ 2 =
        (Real.pi / nu) * (h1 ^ 2 + h2 ^ 2) := by
      have hexp : (fun t => (h1 * (fastAngle nu t).1 + h2 * (fastAngle nu t).2) ^ 2) =
          (fun t => h1 ^ 2 * (Real.sin (nu * t)) ^ 2 +
            2 * h1 * h2 * (Real.sin (nu * t) * Real.cos (nu * t)) +
            h2 ^ 2 * (Real.cos (nu * t)) ^ 2) := by
        funext t; unfold fastAngle; ring
      rw [hexp]
      have hcs : IntervalIntegrable (fun t => Real.sin (nu * t) ^ 2) MeasureTheory.volume 0
          (2 * Real.pi / nu) := (by fun_prop : Continuous _).intervalIntegrable _ _
      have hcc : IntervalIntegrable (fun t => Real.cos (nu * t) ^ 2) MeasureTheory.volume 0
          (2 * Real.pi / nu) := (by fun_prop : Continuous _).intervalIntegrable _ _
      have hsc : IntervalIntegrable (fun t => Real.sin (nu * t) * Real.cos (nu * t))
          MeasureTheory.volume 0 (2 * Real.pi / nu) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add ((hcs.const_mul _).add (hsc.const_mul _)) (hcc.const_mul _),
        intervalIntegral.integral_add (hcs.const_mul _) (hsc.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        period_integral_sin_sq hnu, period_integral_sin_cos hnu, period_integral_cos_sq hnu]
      ring
    constructor
    · rw [h1_int]; field_simp [hpi, hne]
    · have hsub : ∫ t in (0 : ℝ)..(2 * Real.pi / nu),
          ((h1 ^ 2 + h2 ^ 2) - (h1 * (fastAngle nu t).1 + h2 * (fastAngle nu t).2) ^ 2) =
          (∫ _t in (0 : ℝ)..(2 * Real.pi / nu), (h1 ^ 2 + h2 ^ 2)) -
          ∫ t in (0 : ℝ)..(2 * Real.pi / nu),
            (h1 * (fastAngle nu t).1 + h2 * (fastAngle nu t).2) ^ 2 := by
        exact intervalIntegral.integral_sub
          (continuous_const.intervalIntegrable _ _)
          ((by unfold fastAngle; fun_prop : Continuous _).intervalIntegrable _ _)
      rw [hsub, intervalIntegral.integral_const, smul_eq_mul, h1_int]
      field_simp [hpi, hne]; ring
  · -- Part 4: Rayleigh stationary Fokker-Planck ODE, normalization = 1, and E[R^2] = sigma^2 / mu
    intro mu sig hmu hsig
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    have hsig0 : sig ≠ 0 := ne_of_gt hsig
    have ha : 0 < mu / sig ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      unfold rayleighDensity
      have hlin : HasDerivAt (fun x : ℝ => (2 * mu / sig ^ 2) * x) (2 * mu / sig ^ 2) r :=
        ((hasDerivAt_id' r).const_mul (2 * mu / sig ^ 2)).congr_deriv (by ring)
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(mu * x ^ 2 / sig ^ 2)))
          (-(2 * mu * r / sig ^ 2) * Real.exp (-(mu * r ^ 2 / sig ^ 2))) r := by
        have harg : HasDerivAt (fun x : ℝ => -(mu * x ^ 2 / sig ^ 2))
            (-(2 * mu * r / sig ^ 2)) r :=
          ((((hasDerivAt_pow 2 r).const_mul mu).div_const (sig ^ 2)).neg).congr_deriv (by ring)
        exact ((Real.hasDerivAt_exp _).comp r harg).congr_deriv (by ring)
      exact (hlin.fun_mul hexp).congr_deriv (by field_simp [hsig0, ne_of_gt hr]; ring)
    · have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
        (g := fun r => -Real.exp (-(mu * r ^ 2 / sig ^ 2)))
        (g' := rayleighDensity mu sig) (a := 0) (l := 0)
        (fun r _ => by
          have harg : HasDerivAt (fun x : ℝ => -(mu * x ^ 2 / sig ^ 2))
              (-(2 * mu * r / sig ^ 2)) r :=
            ((((hasDerivAt_pow 2 r).const_mul mu).div_const (sig ^ 2)).neg).congr_deriv (by ring)
          exact (((Real.hasDerivAt_exp _).comp r harg).neg).congr_deriv
            (by unfold rayleighDensity; field_simp [hsig0]))
        (fun r hr => by
          unfold rayleighDensity
          have hr0 : 0 ≤ r := le_of_lt hr
          positivity)
        (by
          have ht := (tendsto_exp_neg_sq_mul_atTop ha).neg
          simp only [neg_zero] at ht
          refine ht.congr (fun r => ?_)
          congr 2; ring)
      rw [h]; simp
    · have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
        (g := fun r => -(r ^ 2 + sig ^ 2 / mu) * Real.exp (-(mu * r ^ 2 / sig ^ 2)))
        (g' := fun r => r ^ 2 * rayleighDensity mu sig r) (a := 0) (l := 0)
        (fun r _ => by
          have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 + sig ^ 2 / mu)) (-(2 * r)) r :=
            (((hasDerivAt_pow 2 r).add_const (sig ^ 2 / mu)).neg).congr_deriv (by ring)
          have harg : HasDerivAt (fun x : ℝ => -(mu * x ^ 2 / sig ^ 2))
              (-(2 * mu * r / sig ^ 2)) r :=
            ((((hasDerivAt_pow 2 r).const_mul mu).div_const (sig ^ 2)).neg).congr_deriv (by ring)
          have h2 := (Real.hasDerivAt_exp _).comp r harg
          exact (h1.fun_mul h2).congr_deriv
            (by unfold rayleighDensity; dsimp only [Function.comp_def]; field_simp [hmu0, hsig0]; ring))
        (fun r hr => by
          unfold rayleighDensity
          have hr0 : 0 ≤ r := le_of_lt hr
          positivity)
        (by
          have h1 := (tendsto_sq_mul_exp_neg_sq_mul_atTop ha).neg
          have h2 := ((tendsto_exp_neg_sq_mul_atTop ha).const_mul (sig ^ 2 / mu)).neg
          have hadd := h1.add h2
          simp only [mul_zero, neg_zero, add_zero] at hadd
          refine hadd.congr (fun r => ?_)
          have hex : -(mu / sig ^ 2 * r ^ 2) = -(mu * r ^ 2 / sig ^ 2) := by ring
          rw [hex]; ring)
      rw [h]; simp
  · -- Part 5: Exact polar Ito generator for (R, theta) and Erratum 6 verification
    intro mu nu h1 h2 y1 y2 hpos
    dsimp only
    set r := Real.sqrt (y1 ^ 2 + y2 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = y1 ^ 2 + y2 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    have hdR1 := hasDerivAt_sqrt_sum_sq_left hpos
    have hdR2 := hasDerivAt_sqrt_sum_sq_right hpos
    have hd_r3_left : HasDerivAt (fun x => (Real.sqrt (x ^ 2 + y2 ^ 2)) ^ 3)
        (3 * y1 * r) y1 := by
      exact (hdR1.pow 3).congr_deriv (by field_simp [hr_ne]; ring)
    have hd_r3_right : HasDerivAt (fun x => (Real.sqrt (y1 ^ 2 + x ^ 2)) ^ 3)
        (3 * y2 * r) y2 := by
      exact (hdR2.pow 3).congr_deriv (by field_simp [hr_ne]; ring)
    have hhR11 : HasDerivAt (fun x => x / Real.sqrt (x ^ 2 + y2 ^ 2)) (y2 ^ 2 / r ^ 3) y1 := by
      exact ((hasDerivAt_id' y1).fun_div hdR1 hr_ne).congr_deriv
        (by
          change (1 * r - y1 * (y1 / r)) / r ^ 2 = y2 ^ 2 / r ^ 3
          field_simp [hr_ne]; linarith [hr_sq])
    have hhR12 : HasDerivAt (fun x => y1 / Real.sqrt (y1 ^ 2 + x ^ 2)) (-(y1 * y2) / r ^ 3) y2 := by
      exact ((hasDerivAt_const y2 y1).fun_div hdR2 hr_ne).congr_deriv
        (by
          change (0 * r - y1 * (y2 / r)) / r ^ 2 = -(y1 * y2) / r ^ 3
          field_simp [hr_ne]; ring)
    have hhR22 : HasDerivAt (fun x => x / Real.sqrt (y1 ^ 2 + x ^ 2)) (y1 ^ 2 / r ^ 3) y2 := by
      exact ((hasDerivAt_id' y2).fun_div hdR2 hr_ne).congr_deriv
        (by
          change (1 * r - y2 * (y2 / r)) / r ^ 2 = y1 ^ 2 / r ^ 3
          field_simp [hr_ne]; linarith [hr_sq])
    have hlap : y2 ^ 2 / r ^ 3 + y1 ^ 2 / r ^ 3 = 1 / r := by
      field_simp [hr_ne]; linarith [hr_sq]
    have hr4 : r ^ 4 = (y1 ^ 2 + y2 ^ 2) ^ 2 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq]
    have hr6 : r ^ 6 = (y1 ^ 2 + y2 ^ 2) ^ 3 := by rw [show r ^ 6 = (r ^ 2) ^ 3 by ring, hr_sq]
    have hRdrift : y1 / r * (-mu * y1 + nu * y2) + y2 / r * (-nu * y1 - mu * y2) +
        (1 / 2 : ℝ) * (y2 ^ 2 / r ^ 3 * h1 ^ 2 + 2 * (-(y1 * y2) / r ^ 3) * h1 * h2 +
          y1 ^ 2 / r ^ 3 * h2 ^ 2) =
        polarRadialDrift mu h1 h2 r (y1 / r) (y2 / r) := by
      unfold polarRadialDrift
      field_simp [hr_ne]
      simp only [hr4, hr_sq]
      ring
    have hht1_11 : HasDerivAt (fun x => y2 ^ 2 / (Real.sqrt (x ^ 2 + y2 ^ 2)) ^ 3)
        (-(3 * y1 * y2 ^ 2) / r ^ 5) y1 := by
      exact ((hasDerivAt_const y1 (y2 ^ 2)).fun_div hd_r3_left (pow_ne_zero 3 hr_ne)).congr_deriv
        (by
          change (0 * r ^ 3 - y2 ^ 2 * (3 * y1 * r)) / (r ^ 3) ^ 2 = -(3 * y1 * y2 ^ 2) / r ^ 5
          field_simp [hr_ne]; ring)
    have hht1_12 : HasDerivAt (fun x => x ^ 2 / (Real.sqrt (y1 ^ 2 + x ^ 2)) ^ 3)
        ((2 * y1 ^ 2 * y2 - y2 ^ 3) / r ^ 5) y2 := by
      exact ((hasDerivAt_pow 2 y2).fun_div hd_r3_right (pow_ne_zero 3 hr_ne)).congr_deriv
        (by
          change ((2 : ℕ) * y2 ^ (2 - 1) * r ^ 3 - y2 ^ 2 * (3 * y2 * r)) / (r ^ 3) ^ 2 =
            (2 * y1 ^ 2 * y2 - y2 ^ 3) / r ^ 5
          field_simp [hr_ne]; simp only [hr_sq]; ring)
    have hht1_22 : HasDerivAt (fun x => -(y1 * x) / (Real.sqrt (y1 ^ 2 + x ^ 2)) ^ 3)
        ((2 * y1 * y2 ^ 2 - y1 ^ 3) / r ^ 5) y2 := by
      have hnum : HasDerivAt (fun x : ℝ => -(y1 * x)) (-y1) y2 :=
        (((hasDerivAt_id' y2).const_mul y1).neg).congr_deriv (by ring)
      exact (hnum.fun_div hd_r3_right (pow_ne_zero 3 hr_ne)).congr_deriv
        (by
          change (-y1 * r ^ 3 - -(y1 * y2) * (3 * y2 * r)) / (r ^ 3) ^ 2 =
            (2 * y1 * y2 ^ 2 - y1 ^ 3) / r ^ 5
          field_simp [hr_ne]; simp only [hr_sq]; ring)
    have hht2_11 : HasDerivAt (fun x => -(x * y2) / (Real.sqrt (x ^ 2 + y2 ^ 2)) ^ 3)
        ((2 * y1 ^ 2 * y2 - y2 ^ 3) / r ^ 5) y1 := by
      have hnum : HasDerivAt (fun x : ℝ => -(x * y2)) (-y2) y1 :=
        (((hasDerivAt_id' y1).mul_const y2).neg).congr_deriv (by ring)
      exact (hnum.fun_div hd_r3_left (pow_ne_zero 3 hr_ne)).congr_deriv
        (by
          change (-y2 * r ^ 3 - -(y1 * y2) * (3 * y1 * r)) / (r ^ 3) ^ 2 =
            (2 * y1 ^ 2 * y2 - y2 ^ 3) / r ^ 5
          field_simp [hr_ne]; simp only [hr_sq]; ring)
    have hht2_12 : HasDerivAt (fun x => x ^ 2 / (Real.sqrt (x ^ 2 + y2 ^ 2)) ^ 3)
        ((2 * y1 * y2 ^ 2 - y1 ^ 3) / r ^ 5) y1 := by
      exact ((hasDerivAt_pow 2 y1).fun_div hd_r3_left (pow_ne_zero 3 hr_ne)).congr_deriv
        (by
          change ((2 : ℕ) * y1 ^ (2 - 1) * r ^ 3 - y1 ^ 2 * (3 * y1 * r)) / (r ^ 3) ^ 2 =
            (2 * y1 * y2 ^ 2 - y1 ^ 3) / r ^ 5
          field_simp [hr_ne]; simp only [hr_sq]; ring)
    have hht2_22 : HasDerivAt (fun x => y1 ^ 2 / (Real.sqrt (y1 ^ 2 + x ^ 2)) ^ 3)
        (-(3 * y1 ^ 2 * y2) / r ^ 5) y2 := by
      exact ((hasDerivAt_const y2 (y1 ^ 2)).fun_div hd_r3_right (pow_ne_zero 3 hr_ne)).congr_deriv
        (by
          change (0 * r ^ 3 - y1 ^ 2 * (3 * y2 * r)) / (r ^ 3) ^ 2 = -(3 * y1 ^ 2 * y2) / r ^ 5
          field_simp [hr_ne]; ring)
    have hth_exact :
        (y2 ^ 2 / r ^ 3 * (-mu * y1 + nu * y2) + -(y1 * y2) / r ^ 3 * (-nu * y1 - mu * y2) +
            (1 / 2 : ℝ) * (-(3 * y1 * y2 ^ 2) / r ^ 5 * h1 ^ 2 +
              2 * ((2 * y1 ^ 2 * y2 - y2 ^ 3) / r ^ 5) * h1 * h2 +
              (2 * y1 * y2 ^ 2 - y1 ^ 3) / r ^ 5 * h2 ^ 2) =
            (polarAngleDriftExact nu h1 h2 r (y1 / r) (y2 / r)).1) ∧
        (-(y1 * y2) / r ^ 3 * (-mu * y1 + nu * y2) + y1 ^ 2 / r ^ 3 * (-nu * y1 - mu * y2) +
            (1 / 2 : ℝ) * ((2 * y1 ^ 2 * y2 - y2 ^ 3) / r ^ 5 * h1 ^ 2 +
              2 * ((2 * y1 * y2 ^ 2 - y1 ^ 3) / r ^ 5) * h1 * h2 +
              -(3 * y1 ^ 2 * y2) / r ^ 5 * h2 ^ 2) =
            (polarAngleDriftExact nu h1 h2 r (y1 / r) (y2 / r)).2) := by
      unfold polarAngleDriftExact polarAngleDriftPrinted polarAngleMissingDrift
      constructor <;> (field_simp [hr_ne]; simp only [hr4, hr_sq]; ring)
    have horth : y1 / r * (polarAngleMissingDrift h1 h2 r (y1 / r) (y2 / r)).1 +
        y2 / r * (polarAngleMissingDrift h1 h2 r (y1 / r) (y2 / r)).2 = 0 := by
      unfold polarAngleMissingDrift
      field_simp [hr_ne]
      simp only [hr_sq]
      ring
    have hsphere_pr : 2 * (y1 / r * (polarAngleDriftPrinted nu h1 h2 r (y1 / r) (y2 / r)).1 +
        y2 / r * (polarAngleDriftPrinted nu h1 h2 r (y1 / r) (y2 / r)).2) +
        ((polarAngleDiff h1 h2 r (y1 / r) (y2 / r)).1 ^ 2 +
          (polarAngleDiff h1 h2 r (y1 / r) (y2 / r)).2 ^ 2) = 0 := by
      unfold polarAngleDriftPrinted polarAngleDiff
      field_simp [hr_ne]
      simp only [hr6, hr4, hr_sq]
      ring
    have hsphere_ex : 2 * (y1 / r * (polarAngleDriftExact nu h1 h2 r (y1 / r) (y2 / r)).1 +
        y2 / r * (polarAngleDriftExact nu h1 h2 r (y1 / r) (y2 / r)).2) +
        ((polarAngleDiff h1 h2 r (y1 / r) (y2 / r)).1 ^ 2 +
          (polarAngleDiff h1 h2 r (y1 / r) (y2 / r)).2 ^ 2) = 0 := by
      unfold polarAngleDriftExact
      dsimp only
      linear_combination hsphere_pr + 2 * horth
    exact ⟨hdR1, hdR2, hhR11, hhR12, hhR22, hlap, hRdrift,
      hht1_11, hht1_12, hht1_22, hht2_11, hht2_12, hht2_22,
      hth_exact, horth, hsphere_ex, hsphere_pr⟩
  · -- Part 6: Zero period average of the omitted tangential Ito drift
    intro nu h1 h2 hnu
    constructor
    · have heq : (fun t => (polarAngleMissingDrift h1 h2 1 (fastAngle nu t).1 (fastAngle nu t).2).1) =
          (fun t => (-h1 ^ 2) * Real.sin (nu * t) + (-h1 * h2) * Real.cos (nu * t) +
            h1 ^ 2 * (Real.sin (nu * t)) ^ 3 + (2 * h1 * h2) * (Real.sin (nu * t)) ^ 2 * Real.cos (nu * t) +
            h2 ^ 2 * Real.sin (nu * t) * (Real.cos (nu * t)) ^ 2 + 0 * (Real.cos (nu * t)) ^ 3) := by
        funext t; unfold polarAngleMissingDrift fastAngle; ring
      rw [heq]
      exact period_integral_odd_trig hnu _ _ _ _ _ _
    · have heq : (fun t => (polarAngleMissingDrift h1 h2 1 (fastAngle nu t).1 (fastAngle nu t).2).2) =
          (fun t => (-h1 * h2) * Real.sin (nu * t) + (-h2 ^ 2) * Real.cos (nu * t) +
            0 * (Real.sin (nu * t)) ^ 3 + h1 ^ 2 * (Real.sin (nu * t)) ^ 2 * Real.cos (nu * t) +
            (2 * h1 * h2) * Real.sin (nu * t) * (Real.cos (nu * t)) ^ 2 + h2 ^ 2 * (Real.cos (nu * t)) ^ 3) := by
        funext t; unfold polarAngleMissingDrift fastAngle; ring
      rw [heq]
      exact period_integral_odd_trig hnu _ _ _ _ _ _
  · -- Part 7: Nonzero concrete witness for Erratum 6 at paper's h_unit and theta = (1/sqrt 2, 1/sqrt 2)
    intro heq
    have h1 := congr_arg Prod.fst heq
    dsimp only [polarAngleMissingDrift] at h1
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hne] at h1
    nlinarith [hsq]

/-! ## Theorem 5: Sigmoidal firing probability, hazard rate, survival ISI bounds, and Table 1 -/

private lemma trapezoid_telescope (n : ℕ) (a : ℕ → ℝ) (hn : 0 < n) :
    ∑ i ∈ Finset.range n, (a (i + 1) + a i) / 2 =
      (a 0 + a n) / 2 + ∑ i ∈ Finset.Ico 1 n, a i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  induction m with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (Nat.succ_pos k)]
    have hico : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext x; simp [Finset.mem_Ico]; omega
    rw [hico, Finset.sum_insert (by simp [Finset.mem_Ico])]
    ring

theorem solution_sigmoid_firing_hazard_survival_and_isi_bounds :
    StatementSigmoidFiringHazardSurvivalAndISIBounds := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Coordinate invariance, range, symmetry, logistic derivative, strict monotonicity
    intro a b l kappa hb hkap
    have hb0 : b ≠ 0 := ne_of_gt hb
    have hkap0 : kappa ≠ 0 := ne_of_gt hkap
    have hexp_pos : 0 < Real.exp ((a - l) / b) := Real.exp_pos _
    have hden_pos : 0 < 1 + Real.exp ((a - l) / b) := by linarith
    have hinv : sigmoidProb (kappa * a) (kappa * b) (kappa * l) = sigmoidProb a b l := by
      unfold sigmoidProb
      congr 2
      field_simp [hb0, hkap0]
    have hpos : 0 < sigmoidProb a b l := by unfold sigmoidProb; positivity
    have hlt1 : sigmoidProb a b l < 1 := by
      unfold sigmoidProb; rw [div_lt_one hden_pos]; linarith
    have hmid : sigmoidProb a b a = 1 / 2 := by
      unfold sigmoidProb; simp; norm_num
    have hsym : ∀ delta : ℝ, sigmoidProb a b (a + delta) + sigmoidProb a b (a - delta) = 1 := by
      intro delta
      unfold sigmoidProb
      have harg1 : (a - (a + delta)) / b = -(delta / b) := by ring
      have harg2 : (a - (a - delta)) / b = delta / b := by ring
      rw [harg1, harg2, Real.exp_neg]
      have he : Real.exp (delta / b) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have h1 : 1 + (Real.exp (delta / b))⁻¹ ≠ 0 := by positivity
      have h2 : 1 + Real.exp (delta / b) ≠ 0 := by positivity
      field_simp [he, h1, h2]
      ring
    have hderiv : ∀ x : ℝ, HasDerivAt (sigmoidProb a b)
        ((1 / b) * sigmoidProb a b x * (1 - sigmoidProb a b x)) x := by
      intro x
      unfold sigmoidProb
      have harg : HasDerivAt (fun t : ℝ => (a - t) / b) (-(1 / b)) x :=
        (((hasDerivAt_const x a).fun_sub (hasDerivAt_id' x)).div_const b).congr_deriv (by ring)
      have hden : HasDerivAt (fun t : ℝ => 1 + Real.exp ((a - t) / b))
          (-(1 / b) * Real.exp ((a - x) / b)) x :=
        (((Real.hasDerivAt_exp _).comp x harg).const_add (1 : ℝ)).congr_deriv (by ring)
      have hne : 1 + Real.exp ((a - x) / b) ≠ 0 := by positivity
      exact ((hasDerivAt_const x (1 : ℝ)).fun_div hden hne).congr_deriv
        (by field_simp [hb0, hne]; ring)
    have hmono : ∀ l1 l2 : ℝ, l1 < l2 → sigmoidProb a b l1 < sigmoidProb a b l2 := by
      intro l1 l2 hlt
      have hsm : StrictMono (sigmoidProb a b) :=
        strictMono_of_deriv_pos (fun x => by
          rw [(hderiv x).deriv]
          have hp : 0 < sigmoidProb a b x := by unfold sigmoidProb; positivity
          have hl : sigmoidProb a b x < 1 := by
            unfold sigmoidProb; rw [div_lt_one (by linarith [Real.exp_pos ((a - x) / b)])]
            linarith [Real.exp_pos ((a - x) / b)]
          have h1 : 0 < 1 - sigmoidProb a b x := by linarith
          positivity)
      exact hsm hlt
    exact ⟨hinv, hpos, hlt1, hmid, hsym, hderiv l, hmono⟩
  · -- Part 2: Zero-noise step-function limits as b -> 0^+
    intro a l
    constructor
    · intro hla
      have hpos : 0 < a - l := by linarith
      have hdiv : Filter.Tendsto (fun b : ℝ => (a - l) / b)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
        simpa only [div_eq_mul_inv] using
          Filter.Tendsto.const_mul_atTop hpos tendsto_inv_nhdsGT_zero
      have hexp : Filter.Tendsto (fun b : ℝ => 1 + Real.exp ((a - l) / b))
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
        Filter.tendsto_atTop_add_const_left _ (1 : ℝ) (Real.tendsto_exp_atTop.comp hdiv)
      have hres := tendsto_inv_atTop_zero.comp hexp
      simpa only [Function.comp_def, sigmoidProb, one_div] using hres
    · intro hal
      have hpos : 0 < l - a := by linarith
      have hdiv : Filter.Tendsto (fun b : ℝ => (a - l) / b)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
        have h1 : Filter.Tendsto (fun b : ℝ => -((l - a) * b⁻¹))
            (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp
            (Filter.Tendsto.const_mul_atTop hpos tendsto_inv_nhdsGT_zero)
        refine h1.congr (fun b => ?_)
        ring
      have hexp : Filter.Tendsto (fun b : ℝ => 1 + Real.exp ((a - l) / b))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_exp_atBot.comp hdiv)
        rw [add_zero] at h0
        exact h0.congr (fun _ => rfl)
      have hres := (tendsto_const_nhds (x := (1 : ℝ))).div hexp (by norm_num)
      rw [div_one] at hres
      exact hres.congr (fun _ => rfl)
  · -- Part 3: Conditional hazard rate Eq. (4.7) bounds
    intro nu aStar bStar r hnu hbStar
    unfold hazardRate sigmoidProb
    have hpi : 0 < 2 * Real.pi := by positivity
    have hrat : 0 < nu / (2 * Real.pi) := div_pos hnu hpi
    have hexp : 0 < Real.exp ((aStar - r) / bStar) := Real.exp_pos _
    have hden : 0 < 1 + Real.exp ((aStar - r) / bStar) := by linarith
    refine ⟨by positivity, ?_, ?_⟩
    · have hlt : 1 / (1 + Real.exp ((aStar - r) / bStar)) < 1 := by
        rw [div_lt_one hden]; linarith
      nlinarith
    · simp; ring
  · -- Part 4: Pathwise survival FTC identity and universal ISI lower bound (Eq. 4.8)
    intro h lam T hcont hlam hT hbd
    have hderiv_S : ∀ t : ℝ, HasDerivAt (fun x => 1 - survivalFn h x) (firingDensity h t) t := by
      intro t
      unfold survivalFn firingDensity
      have hint : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, h s) (h t) t :=
        intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
          (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
      have hexp : HasDerivAt (fun x => Real.exp (-(∫ s in (0 : ℝ)..x, h s)))
          (-(h t) * Real.exp (-(∫ s in (0 : ℝ)..t, h s))) t :=
        ((Real.hasDerivAt_exp _).comp t hint.neg).congr_deriv (by dsimp only [Pi.neg_apply]; ring)
      exact ((hasDerivAt_const t (1 : ℝ)).fun_sub hexp).congr_deriv
        (by unfold survivalFn; ring)
    have hcont_S : Continuous (survivalFn h) := by
      unfold survivalFn
      exact Real.continuous_exp.comp
        (intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0).neg
    have hcont_g : Continuous (firingDensity h) := hcont.mul hcont_S
    have hftc : ∫ t in (0 : ℝ)..T, firingDensity h t = 1 - survivalFn h T := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv_S t) (hcont_g.intervalIntegrable 0 T)]
      unfold survivalFn
      simp
    have hS_ge : ∀ t : ℝ, 0 ≤ t → Real.exp (-(lam * t)) ≤ survivalFn h t := by
      intro t ht
      unfold survivalFn
      apply Real.exp_le_exp.mpr
      have hmono : ∫ s in (0 : ℝ)..t, h s ≤ ∫ _s in (0 : ℝ)..t, lam :=
        intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
          (continuous_const.intervalIntegrable 0 t) (fun s _ => (hbd s).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    have hisi : (1 - Real.exp (-(lam * T))) / lam ≤ ∫ t in (0 : ℝ)..T, survivalFn h t := by
      have hexp_int : ∫ t in (0 : ℝ)..T, Real.exp (-(lam * t)) = (1 - Real.exp (-(lam * T))) / lam := by
        have hne : lam ≠ 0 := ne_of_gt hlam
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T,
            HasDerivAt (fun x => -(Real.exp (-(lam * x)) / lam)) (Real.exp (-(lam * t))) t := by
          intro t _
          exact (((hasDerivAt_exp_neg_mul lam t).div_const lam).neg).congr_deriv
            (by field_simp [hne])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
        simp; ring
      rw [← hexp_int]
      exact intervalIntegral.integral_mono_on hT
        ((by fun_prop : Continuous _).intervalIntegrable 0 T)
        (hcont_S.intervalIntegrable 0 T)
        (fun t ht => hS_ge t ht.1)
    exact ⟨hderiv_S, hftc, hS_ge, hisi⟩
  · -- Part 5: Constant-hazard exponential normalization = 1 and mean = 1 / alpha0
    intro alpha0 hal
    have hal0 : alpha0 ≠ 0 := ne_of_gt hal
    constructor
    · have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
        (g := fun t => -Real.exp (-(alpha0 * t)))
        (g' := fun t => alpha0 * Real.exp (-(alpha0 * t))) (a := 0) (l := 0)
        (fun t _ => (hasDerivAt_exp_neg_mul alpha0 t).neg.congr_deriv (by ring))
        (fun t _ => by positivity)
        (by simpa using (tendsto_exp_neg_mul_atTop hal).neg)
      rw [h]; simp
    · have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
        (g := fun t => -((alpha0 * t + 1) / alpha0) * Real.exp (-(alpha0 * t)))
        (g' := fun t => t * (alpha0 * Real.exp (-(alpha0 * t)))) (a := 0) (l := 0)
        (fun t _ => by
          have hlin : HasDerivAt (fun x => -((alpha0 * x + 1) / alpha0)) (-1) t :=
            (((((hasDerivAt_id' t).const_mul alpha0).add_const 1).div_const alpha0).neg).congr_deriv
              (by field_simp [hal0])
          exact (hlin.fun_mul (hasDerivAt_exp_neg_mul alpha0 t)).congr_deriv
            (by field_simp [hal0]; ring))
        (fun t ht => by
          have ht0 : 0 ≤ t := le_of_lt ht
          positivity)
        (by
          have h1 := (tendsto_pow_mul_exp_neg_mul_atTop hal 1).neg
          have h2 := ((tendsto_exp_neg_mul_atTop hal).const_mul (1 / alpha0)).neg
          have hadd := h1.add h2
          simp only [mul_zero, neg_zero, add_zero] at hadd
          refine hadd.congr (fun t => ?_)
          simp only [pow_one]; field_simp [hal0]; ring)
      rw [h]; simp
  · -- Part 6: Trapezoidal quadrature bounds and telescoping identity (Sec. 4.2)
    intro n t lam a hn ht hlam hbd
    unfold trapezoidSum
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum_pos : 0 < ∑ i ∈ Finset.range n, (a (i + 1) + a i) / 2 := by
      apply Finset.sum_pos
      · intro i hi
        have hi' : i < n := Finset.mem_range.mp hi
        have h1 := (hbd (i + 1) (Nat.succ_le_of_lt hi')).1
        have h2 := (hbd i (le_of_lt hi')).1
        linarith
      · exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)
    have hsum_lt : ∑ i ∈ Finset.range n, (a (i + 1) + a i) / 2 < (n : ℝ) * lam := by
      calc
        ∑ i ∈ Finset.range n, (a (i + 1) + a i) / 2 < ∑ _i ∈ Finset.range n, lam := by
          apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn))
          intro i hi
          have hi' : i < n := Finset.mem_range.mp hi
          have h1 := (hbd (i + 1) (Nat.succ_le_of_lt hi')).2
          have h2 := (hbd i (le_of_lt hi')).2
          linarith
        _ = (n : ℝ) * lam := by simp
    refine ⟨mul_pos (div_pos ht hn_pos) hsum_pos, ?_, ?_⟩
    · calc
        t / (n : ℝ) * ∑ i ∈ Finset.range n, (a (i + 1) + a i) / 2
            < t / (n : ℝ) * ((n : ℝ) * lam) :=
          mul_lt_mul_of_pos_left hsum_lt (div_pos ht hn_pos)
        _ = lam * t := by field_simp [ne_of_gt hn_pos]
    · rw [trapezoid_telescope n a hn]
  · -- Part 7: Table 1 / Eq. (4.4) scaling enclosure
    dsimp only
    have hpar := paper_ve_enclosure
    dsimp only at hpar
    set ve := cardanoRootV (53 / 200) (7 / 10) (3 / 4)
    have hve_lo : -(100125 / 100000 : ℝ) < ve := hpar.2.2.2.1
    have hve_hi : ve < -(1001248 / 1000000 : ℝ) := hpar.2.2.2.2.1
    have hve2_lo : (1001248 / 1000000 : ℝ) ^ 2 < ve ^ 2 := by nlinarith
    have hve2_hi : ve ^ 2 < (100125 / 100000 : ℝ) ^ 2 := by nlinarith
    have hdisc_lo : (2 * (28137 / 100000 : ℝ)) ^ 2 < fhnJacDisc (2 / 25) (3 / 4) ve := by
      unfold fhnJacDisc; norm_num at *; nlinarith
    have hdisc_hi : fhnJacDisc (2 / 25) (3 / 4) ve < (2 * (28139 / 100000 : ℝ)) ^ 2 := by
      unfold fhnJacDisc; norm_num at *; nlinarith
    set nu := focusNu (2 / 25) (3 / 4) ve
    have hnu_lo : (28137 / 100000 : ℝ) < nu := by
      change (28137 / 100000 : ℝ) < (1 / 2 : ℝ) * Real.sqrt (fhnJacDisc (2 / 25) (3 / 4) ve)
      have := (Real.lt_sqrt (by norm_num)).mpr hdisc_lo
      linarith
    have hnu_hi : nu < (28139 / 100000 : ℝ) := by
      change (1 / 2 : ℝ) * Real.sqrt (fhnJacDisc (2 / 25) (3 / 4) ve) < (28139 / 100000 : ℝ)
      have := (Real.sqrt_lt' (by norm_num)).mpr hdisc_hi
      linarith
    have hnu_pos : 0 < nu := by linarith
    have hden_pos : 0 < (2 / 25 : ℝ) * nu ^ 2 := by positivity
    have hsq_lo : (1578 / 10 : ℝ) < 1 / ((2 / 25 : ℝ) * nu ^ 2) := by
      rw [lt_div_iff₀ hden_pos]
      nlinarith
    have hsq_hi : 1 / ((2 / 25 : ℝ) * nu ^ 2) < 158 := by
      rw [div_lt_iff₀ hden_pos]
      nlinarith
    have hk_lo : (1256 / 100 : ℝ) < Real.sqrt (1 / ((2 / 25 : ℝ) * nu ^ 2)) :=
      (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    have hk_hi : Real.sqrt (1 / ((2 / 25 : ℝ) * nu ^ 2)) < (1257 / 100 : ℝ) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    exact ⟨hsq_lo, hsq_hi, hk_lo, hk_hi⟩

end BioProblems.StochasticFitzHughNagumoExcitable
