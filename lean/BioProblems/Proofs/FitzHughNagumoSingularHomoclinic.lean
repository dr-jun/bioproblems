import BioProblems.Statements.FitzHughNagumoSingularHomoclinic

/-!
# Verified Proofs: FitzHugh-Nagumo Singular-Limit Homoclinic & Hopf Bifurcations

Machine-verified Lean 4.33.1 + Mathlib proofs of all four target theorems in
`BioProblems.Statements.FitzHughNagumoSingularHomoclinic` for Guckenheimer & Kuehn (2009/2012),
`arXiv:1201.5901` (*DCDS-S* 2(4):851-872, 2009).
-/

namespace BioProblems.Proofs.FitzHughNagumoSingularHomoclinic

open BioProblems.Statements.FitzHughNagumoSingularHomoclinic

/-! ### Helper algebraic lemmas -/

private lemma sqrt91_sq : Real.sqrt 91 ^ 2 = 91 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt91_pos : (0 : ℝ) < Real.sqrt 91 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt273_sq : Real.sqrt 273 ^ 2 = 273 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt273_pos : (0 : ℝ) < Real.sqrt 273 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma foldA_sq : foldA ^ 2 = 91 / 100 := by
  unfold foldA
  rw [div_pow, sqrt91_sq]
  norm_num

private lemma foldA_pos : (0 : ℝ) < foldA := by
  unfold foldA
  exact div_pos sqrt91_pos (by norm_num)

private lemma fhnF_hasDerivAt (x : ℝ) : HasDerivAt fhnF (fhnFDeriv x) x := by
  have h1 : HasDerivAt (fun u : ℝ => (-1 : ℝ) * u ^ 3) ((-1 : ℝ) * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul (-1 : ℝ)
  have h2 : HasDerivAt (fun u : ℝ => (11 / 10 : ℝ) * u ^ 2) ((11 / 10 : ℝ) * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (11 / 10 : ℝ)
  have h3 : HasDerivAt (fun u : ℝ => (1 / 10 : ℝ) * u) ((1 / 10 : ℝ) * 1) x :=
    (hasDerivAt_id x).const_mul (1 / 10 : ℝ)
  refine (((h1.add h2).sub h3).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => by
      simp only [Pi.sub_apply, Pi.add_apply]; unfold fhnF; ring)).congr_deriv ?_
  unfold fhnFDeriv; ring

private lemma fhnFDeriv_hasDerivAt (x : ℝ) : HasDerivAt fhnFDeriv (fhnFSecondDeriv x) x := by
  have h1 : HasDerivAt (fun _ : ℝ => -(1 / 10 : ℝ)) 0 x := hasDerivAt_const x _
  have h2 : HasDerivAt (fun u : ℝ => (11 / 5 : ℝ) * u) ((11 / 5 : ℝ) * 1) x :=
    (hasDerivAt_id x).const_mul (11 / 5 : ℝ)
  have h3 : HasDerivAt (fun u : ℝ => (3 : ℝ) * u ^ 2) (3 * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (3 : ℝ)
  have hsum := (h1.add h2).sub h3
  have hfun : (fun u : ℝ => -(1 / 10 : ℝ) + (11 / 5) * u - 3 * u ^ 2) = fhnFDeriv := by
    funext u; unfold fhnFDeriv; ring
  have hder : (0 : ℝ) + (11 / 5 : ℝ) * 1 - 3 * (2 * x) = fhnFSecondDeriv x := by
    unfold fhnFSecondDeriv; ring
  exact hfun ▸ hder ▸ hsum

private lemma pEq_hasDerivAt (x : ℝ) : HasDerivAt pEq (1 - fhnFDeriv x) x := by
  have h := (hasDerivAt_id x).sub (fhnF_hasDerivAt x)
  have hfun : (fun u : ℝ => u - fhnF u) = pEq := by funext u; rfl
  exact hfun ▸ h

private lemma pEq_deriv_lower_bound (x : ℝ) : (209 / 300 : ℝ) ≤ 1 - fhnFDeriv x := by
  unfold fhnFDeriv
  nlinarith [sq_nonneg (x - 11 / 30)]

private lemma pEq_strictMono : StrictMono pEq := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(pEq_hasDerivAt x).deriv]
  linarith [pEq_deriv_lower_bound x]

private lemma pEq_surjective : Function.Surjective pEq := by
  intro p
  have hcont : Continuous pEq :=
    continuous_iff_continuousAt.mpr fun x => (pEq_hasDerivAt x).continuousAt
  have hmono_diff : Monotone (fun u : ℝ => pEq u - (209 / 300) * u) := by
    apply monotone_of_deriv_nonneg
    · intro u
      have hd : HasDerivAt (fun y : ℝ => pEq y - (209 / 300) * y)
          (1 - fhnFDeriv u - (209 / 300) * 1) u :=
        (pEq_hasDerivAt u).sub ((hasDerivAt_id u).const_mul (209 / 300))
      exact hd.differentiableAt
    · intro u
      have hd : HasDerivAt (fun y : ℝ => pEq y - (209 / 300) * y)
          (1 - fhnFDeriv u - (209 / 300) * 1) u :=
        (pEq_hasDerivAt u).sub ((hasDerivAt_id u).const_mul (209 / 300))
      rw [hd.deriv]
      linarith [pEq_deriv_lower_bound u]
  have h0 : pEq 0 = 0 := by unfold pEq fhnF; ring
  let M : ℝ := max (|p| * 2) 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hhi : p ≤ pEq M := by
    have hge := hmono_diff (le_of_lt hMpos)
    simp only [h0, mul_zero, sub_zero] at hge
    have h1 : |p| * 2 ≤ M := le_max_left _ _
    have h2 : p ≤ |p| := le_abs_self p
    linarith
  have hlo : pEq (-M) ≤ p := by
    have hle := hmono_diff (by linarith : -M ≤ 0)
    simp only [h0, mul_zero, sub_zero] at hle
    have h1 : |p| * 2 ≤ M := le_max_left _ _
    have h2 : -|p| ≤ p := neg_abs_le p
    linarith
  have hmem : p ∈ Set.Icc (pEq (-M)) (pEq M) := ⟨hlo, hhi⟩
  have hivt := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn hmem
  rcases hivt with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

private lemma fhnFDeriv_factor (x : ℝ) :
    fhnFDeriv x = (91 - (30 * x - 11) ^ 2) / 300 := by
  unfold fhnFDeriv; ring

private lemma fhnFDeriv_eq_zero_iff (x : ℝ) :
    fhnFDeriv x = 0 ↔ x = xFoldMinus ∨ x = xFoldPlus := by
  rw [fhnFDeriv_factor]
  unfold xFoldMinus xFoldPlus
  constructor
  · intro h
    have hsq : (30 * x - 11) ^ 2 = (Real.sqrt 91) ^ 2 := by
      rw [sqrt91_sq]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
    · right; linarith
    · left; linarith
  · rintro (rfl | rfl)
    · have : (30 * ((11 - Real.sqrt 91) / 30) - 11) ^ 2 = 91 := by
        calc (30 * ((11 - Real.sqrt 91) / 30) - 11) ^ 2
            = Real.sqrt 91 ^ 2 := by ring
          _ = 91 := sqrt91_sq
      rw [this]; norm_num
    · have : (30 * ((11 + Real.sqrt 91) / 30) - 11) ^ 2 = 91 := by
        calc (30 * ((11 + Real.sqrt 91) / 30) - 11) ^ 2
            = Real.sqrt 91 ^ 2 := by ring
          _ = 91 := sqrt91_sq
      rw [this]; norm_num

private lemma fhnFDeriv_pos_iff (x : ℝ) :
    0 < fhnFDeriv x ↔ xFoldMinus < x ∧ x < xFoldPlus := by
  rw [fhnFDeriv_factor]
  unfold xFoldMinus xFoldPlus
  constructor
  · intro h
    have hsq : (30 * x - 11) ^ 2 < Real.sqrt 91 ^ 2 := by
      rw [sqrt91_sq]; linarith
    rw [sq_lt_sq, abs_of_pos sqrt91_pos] at hsq
    rw [abs_lt] at hsq
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have habs : |30 * x - 11| < Real.sqrt 91 := by
      rw [abs_lt]; constructor <;> linarith
    have hsq : (30 * x - 11) ^ 2 < Real.sqrt 91 ^ 2 := by
      rw [sq_lt_sq, abs_of_pos sqrt91_pos]; exact habs
    rw [sqrt91_sq] at hsq
    linarith

private lemma fhnFDeriv_neg_iff (x : ℝ) :
    fhnFDeriv x < 0 ↔ x < xFoldMinus ∨ xFoldPlus < x := by
  rw [fhnFDeriv_factor]
  unfold xFoldMinus xFoldPlus
  constructor
  · intro h
    have hsq : Real.sqrt 91 ^ 2 < (30 * x - 11) ^ 2 := by
      rw [sqrt91_sq]; linarith
    rw [sq_lt_sq, abs_of_pos sqrt91_pos] at hsq
    rcases lt_abs.mp hsq with h1 | h2
    · right; linarith
    · left; linarith
  · rintro (h1 | h2)
    · have habs : Real.sqrt 91 < |30 * x - 11| := lt_abs.mpr (Or.inr (by linarith))
      have hsq : Real.sqrt 91 ^ 2 < (30 * x - 11) ^ 2 := by
        rw [sq_lt_sq, abs_of_pos sqrt91_pos]; exact habs
      rw [sqrt91_sq] at hsq
      linarith
    · have habs : Real.sqrt 91 < |30 * x - 11| := lt_abs.mpr (Or.inl (by linarith))
      have hsq : Real.sqrt 91 ^ 2 < (30 * x - 11) ^ 2 := by
        rw [sq_lt_sq, abs_of_pos sqrt91_pos]; exact habs
      rw [sqrt91_sq] at hsq
      linarith

/-! ### Solution 1: Critical Manifold, Unique Global Equilibrium & Fast-Subsystem Hyperbolicity -/

theorem solution_critical_manifold_and_unique_equilibrium :
    TargetCriticalManifoldAndUniqueEquilibrium := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨fhnF_hasDerivAt x, fhnFDeriv_hasDerivAt x, pEq_hasDerivAt x, pEq_deriv_lower_bound x⟩
  · intro p
    rcases pEq_surjective p with ⟨x, hx⟩
    exact ⟨x, hx, fun y hy => pEq_strictMono.injective (hy.trans hx.symm)⟩
  · have hsq : Real.sqrt 91 ^ 2 = 91 := sqrt91_sq
    have hcb : Real.sqrt 91 ^ 3 = 91 * Real.sqrt 91 := by
      calc Real.sqrt 91 ^ 3 = Real.sqrt 91 ^ 2 * Real.sqrt 91 := by ring
        _ = 91 * Real.sqrt 91 := by rw [hsq]
    refine ⟨?_, fhnFDeriv_eq_zero_iff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold xFoldMinus xFoldPlus; linarith [sqrt91_pos]
    · unfold fhnFSecondDeriv xFoldMinus; ring
    · unfold fhnFSecondDeriv xFoldPlus; ring
    · unfold pEq fhnF xFoldMinus pFoldMinus
      linear_combination (-(1 / 27000) : ℝ) * hcb
    · unfold pEq fhnF xFoldPlus pFoldPlus
      linear_combination (1 / 27000 : ℝ) * hcb
    · unfold pFoldMinus pFoldPlus; ring
    · unfold fhnF xFoldPlus pbarLeft
      linear_combination (1 / 27000 : ℝ) * hcb
    · unfold fhnF xFoldMinus pbarRight
      linear_combination (-(1 / 27000) : ℝ) * hcb
    · unfold pbarLeft pbarRight pbarDoubleHet; ring
  · intro x s
    have htr : Matrix.trace (fastJac x s) = s / 5 := by
      unfold fastJac
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hdet : Matrix.det (fastJac x s) = fhnFDeriv x / 5 := by
      unfold fastJac fhnFDeriv
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    refine ⟨htr, hdet, ?_, ?_⟩
    · rw [hdet]
      constructor
      · intro h; exact (fhnFDeriv_pos_iff x).mp (by linarith)
      · intro h; linarith [(fhnFDeriv_pos_iff x).mpr h]
    · rw [hdet]
      constructor
      · intro h; exact (fhnFDeriv_neg_iff x).mp (by linarith)
      · intro h; linarith [(fhnFDeriv_neg_iff x).mpr h]

/-! ### Solution 2: Exact Double Heteroclinic Orbits (Props. 1 & 4) & Eq. (5) Symmetry Audit -/

theorem solution_exact_double_heteroclinic_and_symmetry_audit :
    TargetExactDoubleHeteroclinicAndSymmetryAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pbar x1 x2
    constructor
    · have hc : HasDerivAt (fun _ : ℝ => x2 ^ 2 / 2) 0 x1 := hasDerivAt_const x1 _
      have h1 : HasDerivAt (fun u : ℝ => (pbar / 5) * u) ((pbar / 5) * 1) x1 :=
        (hasDerivAt_id x1).const_mul (pbar / 5)
      have h2 : HasDerivAt (fun u : ℝ => (1 / 100 : ℝ) * u ^ 2) ((1 / 100 : ℝ) * (2 * x1)) x1 := by
        simpa using (hasDerivAt_pow 2 x1).const_mul (1 / 100 : ℝ)
      have h3 : HasDerivAt (fun u : ℝ => (11 / 150 : ℝ) * u ^ 3) ((11 / 150 : ℝ) * (3 * x1 ^ 2)) x1 := by
        simpa using (hasDerivAt_pow 3 x1).const_mul (11 / 150 : ℝ)
      have h4 : HasDerivAt (fun u : ℝ => (1 / 20 : ℝ) * u ^ 4) ((1 / 20 : ℝ) * (4 * x1 ^ 3)) x1 := by
        simpa using (hasDerivAt_pow 4 x1).const_mul (1 / 20 : ℝ)
      have hsum := hc.add (((h1.sub h2).add h3).sub h4)
      have hfun : (fun u : ℝ => x2 ^ 2 / 2 + ((pbar / 5) * u - (1 / 100) * u ^ 2 +
          (11 / 150) * u ^ 3 - (1 / 20) * u ^ 4)) = (fun u => fastHamiltonian pbar u x2) := by
        funext u; unfold fastHamiltonian fastPotential; ring
      have hder : 0 + ((pbar / 5) * 1 - (1 / 100) * (2 * x1) +
          (11 / 150) * (3 * x1 ^ 2) - (1 / 20) * (4 * x1 ^ 3)) = (fhnF x1 + pbar) / 5 := by
        unfold fhnF; ring
      exact hfun ▸ hder ▸ hsum
    · have h1 : HasDerivAt (fun v : ℝ => (1 / 2 : ℝ) * v ^ 2) ((1 / 2 : ℝ) * (2 * x2)) x2 := by
        simpa using (hasDerivAt_pow 2 x2).const_mul (1 / 2 : ℝ)
      have hc : HasDerivAt (fun _ : ℝ => fastPotential pbar x1) 0 x2 := hasDerivAt_const x2 _
      refine ((h1.add hc).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v => by
          simp only [Pi.add_apply]; unfold fastHamiltonian; ring)).congr_deriv ?_
      ring
  · have hsq : Real.sqrt 273 ^ 2 = 273 := sqrt273_sq
    have hcb : Real.sqrt 273 ^ 3 = 273 * Real.sqrt 273 := by
      calc Real.sqrt 273 ^ 3 = Real.sqrt 273 ^ 2 * Real.sqrt 273 := by ring
        _ = 273 * Real.sqrt 273 := by rw [hsq]
    have h4 : Real.sqrt 273 ^ 4 = 273 ^ 2 := by
      calc Real.sqrt 273 ^ 4 = (Real.sqrt 273 ^ 2) ^ 2 := by ring
        _ = 273 ^ 2 := by rw [hsq]
    have hVleft : fastPotential pbarDoubleHet xHetLeft = 361 / 253125 := by
      unfold fastPotential pbarDoubleHet xHetLeft
      ring_nf
      rw [h4, hsq]
      norm_num
    have hVright : fastPotential pbarDoubleHet xHetRight = 361 / 253125 := by
      unfold fastPotential pbarDoubleHet xHetRight
      ring_nf
      rw [h4, hsq]
      norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, hVleft, hVright, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold xHetLeft xHetMid; linarith [sqrt273_pos]
    · unfold xHetMid xHetRight; linarith [sqrt273_pos]
    · unfold fhnF xHetLeft pbarDoubleHet
      linear_combination (1 / 27000 : ℝ) * hcb
    · unfold fhnF xHetMid pbarDoubleHet; norm_num
    · unfold fhnF xHetRight pbarDoubleHet
      linear_combination (-(1 / 27000) : ℝ) * hcb
    · unfold fastPotential pbarDoubleHet xHetMid; norm_num
    · rw [hVleft]
      unfold fastPotential pbarDoubleHet xHetMid
      norm_num
    · intro x1 x2
      rw [hVleft]
      unfold fastHamiltonian fastPotential pbarDoubleHet
      ring
    · unfold xHetLeft pbarDoubleHet pDoubleHet; ring
    · unfold pDoubleHet
      have hlt : Real.sqrt 273 < 16525 / 1000 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    · unfold pDoubleHet
      have hgt : (165225 / 10000 : ℝ) < Real.sqrt 273 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
  · intro x1 x2 y p s eps _hs
    dsimp only [symCorr, fhnField]
    unfold fhnF
    refine ⟨by ring, by ring, by ring⟩
  · constructor
    · unfold xFoldMinus xFoldPlus; ring
    · unfold pFoldMinus pFoldPlus; ring
  · dsimp only [symPub, fhnField]
    unfold fhnF
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Helper lemmas for Proposition 3 (`R(h) < 0`) -/

private lemma canardDenom_lower (x : ℝ) : (309 / 400 : ℝ) ≤ 1 - foldA * x + x ^ 2 := by
  have hsq : foldA ^ 2 = 91 / 100 := foldA_sq
  nlinarith [sq_nonneg (x - foldA / 2)]

private lemma canardDenom_pos (x : ℝ) : (0 : ℝ) < 1 - foldA * x + x ^ 2 := by
  linarith [canardDenom_lower x]

private lemma canardFactor_pos (x : ℝ) (hx : -(foldA / 3) ≤ x) :
    (43 / 75 : ℝ) ≤ 3 - 2 * foldA ^ 2 + 2 * foldA * x := by
  have hsq : foldA ^ 2 = 91 / 100 := foldA_sq
  have ha : 0 < foldA := foldA_pos
  nlinarith

private lemma shiftPhi_hasDerivAt (x : ℝ) : HasDerivAt shiftPhi (shiftPhiDeriv x) x := by
  have h1 : HasDerivAt (fun u : ℝ => foldA * u ^ 2) (foldA * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul foldA
  have h2 : HasDerivAt (fun u : ℝ => u ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have hsub := h1.sub h2
  have hfun : (fun u : ℝ => foldA * u ^ 2 - u ^ 3) = shiftPhi := by funext u; rfl
  have hder : foldA * (2 * x) - 3 * x ^ 2 = shiftPhiDeriv x := by unfold shiftPhiDeriv; ring
  exact hfun ▸ hder ▸ hsub

private lemma canardIntegrand_sub_totalDeriv (x : ℝ) :
    canardIntegrand x - 2 * foldA * shiftPhiDeriv x =
      -(x ^ 2 * (2 * foldA - 3 * x) * (3 - 2 * foldA ^ 2 + 2 * foldA * x) /
        (1 - foldA * x + x ^ 2)) := by
  unfold canardIntegrand shiftPhiDeriv
  have hden : 1 - foldA * x + x ^ 2 ≠ 0 := ne_of_gt (canardDenom_pos x)
  rw [← neg_div, sub_eq_iff_eq_add, div_eq_iff hden, add_mul, div_mul_cancel₀ _ hden]
  ring

private lemma canardIntegrand_continuous : Continuous canardIntegrand := by
  unfold canardIntegrand
  refine Continuous.div ?_ ?_ (fun x => ne_of_gt (canardDenom_pos x))
  · fun_prop
  · fun_prop

/-! ### Solution 3: Reduced 2D Hopf Curve (Eq. 11), Maximal Canard Audit (Prop. 2) &
    Analytical Proof of Canard Stability `R(h) < 0` (Prop. 3) -/

theorem solution_reduced_hopf_and_canard_audit :
    TargetReducedHopfAndCanardAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, canardDenom_lower, ?_, ?_⟩
  · intro eps he0 he1
    have hrad_nn : 0 ≤ 91 - 300 * eps := by linarith
    have hs_sq : Real.sqrt (91 - 300 * eps) ^ 2 = 91 - 300 * eps := Real.sq_sqrt hrad_nn
    have hs_cb : Real.sqrt (91 - 300 * eps) ^ 3 = (91 - 300 * eps) * Real.sqrt (91 - 300 * eps) := by
      calc Real.sqrt (91 - 300 * eps) ^ 3
          = Real.sqrt (91 - 300 * eps) ^ 2 * Real.sqrt (91 - 300 * eps) := by ring
        _ = (91 - 300 * eps) * Real.sqrt (91 - 300 * eps) := by rw [hs_sq]
    have hrad_eq : hopfRedRadicand eps =
        ((359 - 150 * eps) * Real.sqrt (91 - 300 * eps) / 13500) ^ 2 := by
      unfold hopfRedRadicand
      rw [div_pow, mul_pow, hs_sq]
      ring
    have hcoeff_nn : 0 ≤ (359 - 150 * eps) * Real.sqrt (91 - 300 * eps) / 13500 := by
      apply div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by norm_num)
    have hsqrt_rad : Real.sqrt (hopfRedRadicand eps) =
        (359 - 150 * eps) * Real.sqrt (91 - 300 * eps) / 13500 := by
      rw [hrad_eq, Real.sqrt_sq hcoeff_nn]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold fhnFDeriv
      linear_combination (-(1 / 300) : ℝ) * hs_sq
    · unfold fhnFDeriv
      linear_combination (-(1 / 300) : ℝ) * hs_sq
    · rw [hrad_eq]; exact sq_nonneg _
    · rw [hsqrt_rad]
      unfold pEq fhnF
      linear_combination (-(1 / 27000) : ℝ) * hs_cb
    · rw [hsqrt_rad]
      unfold pEq fhnF
      linear_combination (1 / 27000 : ℝ) * hs_cb
  · have h0 : hopfRedRadicand 0 = (359 * Real.sqrt 91 / 13500) ^ 2 := by
      unfold hopfRedRadicand
      rw [div_pow, mul_pow, sqrt91_sq]
      norm_num
    have hsqrt0 : Real.sqrt (hopfRedRadicand 0) = 359 * Real.sqrt 91 / 13500 := by
      rw [h0, Real.sqrt_sq (by positivity)]
    constructor
    · rw [hsqrt0]; unfold pFoldMinus; ring
    · rw [hsqrt0]; unfold pFoldPlus; ring
  · intro X
    unfold fhnF xFoldMinus foldA
    have hsq : Real.sqrt 91 ^ 2 = 91 := sqrt91_sq
    linear_combination (-(1 / 300) : ℝ) * X * hsq
  · intro a b ha
    unfold maximalCanardSlope
    field_simp [ha]
    ring
  · have hmc_val : maximalCanardSlope foldA (-1) = 1205 * Real.sqrt 91 / 16562 := by
      unfold maximalCanardSlope foldA
      have hsq : Real.sqrt 91 ^ 2 = 91 := sqrt91_sq
      have hne : Real.sqrt 91 ≠ 0 := ne_of_gt sqrt91_pos
      have hcb : Real.sqrt 91 ^ 3 = 91 * Real.sqrt 91 := by
        calc Real.sqrt 91 ^ 3 = Real.sqrt 91 ^ 2 * Real.sqrt 91 := by ring
          _ = 91 * Real.sqrt 91 := by rw [hsq]
      rw [div_pow, div_pow, hsq, hcb]
      field_simp [hne]
      rw [hsq]
      norm_num
    refine ⟨by unfold maximalCanardSlope; norm_num, hmc_val, ?_⟩
    rw [hmc_val]
    have hgt : (9 : ℝ) < Real.sqrt 91 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · intro x hx
    unfold shiftPhiDeriv shiftPhi canardIntegrand
    have hden : 1 - foldA * x + x ^ 2 ≠ 0 := ne_of_gt (canardDenom_pos x)
    have hfac : x - (foldA * x ^ 2 - x ^ 3) = x * (1 - foldA * x + x ^ 2) := by ring
    rw [hfac]
    field_simp [hx, hden]
  · intro xl xm hxl_lo hxl_neg hxm_pos hxm_hi hphi_eq
    have hq_diff : ∀ x : ℝ,
        canardQ x - 2 * foldA =
          -(x * (3 - 2 * foldA ^ 2 + 2 * foldA * x)) / (1 - foldA * x + x ^ 2) := by
      intro x
      unfold canardQ
      have hden : 1 - foldA * x + x ^ 2 ≠ 0 := ne_of_gt (canardDenom_pos x)
      field_simp [hden]
      ring
    have hqm : canardQ xm < 2 * foldA := by
      have h := hq_diff xm
      have hfac : 0 < 3 - 2 * foldA ^ 2 + 2 * foldA * xm := by
        linarith [canardFactor_pos xm (by linarith [foldA_pos])]
      have hden : 0 < 1 - foldA * xm + xm ^ 2 := canardDenom_pos xm
      have hneg : -(xm * (3 - 2 * foldA ^ 2 + 2 * foldA * xm)) / (1 - foldA * xm + xm ^ 2) < 0 :=
        div_neg_of_neg_of_pos (by nlinarith) hden
      linarith
    have hql : 2 * foldA < canardQ xl := by
      have h := hq_diff xl
      have hfac : 0 < 3 - 2 * foldA ^ 2 + 2 * foldA * xl := by
        linarith [canardFactor_pos xl hxl_lo]
      have hden : 0 < 1 - foldA * xl + xl ^ 2 := canardDenom_pos xl
      have hpos : 0 < -(xl * (3 - 2 * foldA ^ 2 + 2 * foldA * xl)) / (1 - foldA * xl + xl ^ 2) :=
        div_pos (by nlinarith) hden
      linarith
    refine ⟨hqm, hql, by linarith, ?_⟩
    have hzero_tot : ∫ x in xl..xm, (2 * foldA * shiftPhiDeriv x) = 0 := by
      have hderiv : ∀ x ∈ Set.uIcc xl xm,
          HasDerivAt (fun u => 2 * foldA * shiftPhi u) (2 * foldA * shiftPhiDeriv x) x :=
        fun x _ => (shiftPhi_hasDerivAt x).const_mul (2 * foldA)
      have hint : IntervalIntegrable (fun x => 2 * foldA * shiftPhiDeriv x)
          MeasureTheory.volume xl xm := by
        apply Continuous.intervalIntegrable
        unfold shiftPhiDeriv; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hphi_eq, sub_self]
    have hint1 : IntervalIntegrable canardIntegrand MeasureTheory.volume xl xm :=
      canardIntegrand_continuous.intervalIntegrable xl xm
    have hint2 : IntervalIntegrable (fun x => 2 * foldA * shiftPhiDeriv x)
        MeasureTheory.volume xl xm := by
      apply Continuous.intervalIntegrable
      unfold shiftPhiDeriv; fun_prop
    have hsub : ∫ x in xl..xm, canardIntegrand x =
        ∫ x in xl..xm, (canardIntegrand x - 2 * foldA * shiftPhiDeriv x) := by
      rw [intervalIntegral.integral_sub hint1 hint2, hzero_tot, sub_zero]
    rw [hsub]
    have hcont_diff : ContinuousOn (fun x => canardIntegrand x - 2 * foldA * shiftPhiDeriv x)
        (Set.Icc xl xm) :=
      (canardIntegrand_continuous.sub (by unfold shiftPhiDeriv; fun_prop)).continuousOn
    have hle : ∀ x ∈ Set.Icc xl xm, canardIntegrand x - 2 * foldA * shiftPhiDeriv x ≤ 0 := by
      intro x hx
      rw [canardIntegrand_sub_totalDeriv]
      have h1 : 0 ≤ x ^ 2 := sq_nonneg x
      have h2 : 0 ≤ 2 * foldA - 3 * x := by linarith [hx.2]
      have h3 : 0 < 3 - 2 * foldA ^ 2 + 2 * foldA * x := by
        linarith [canardFactor_pos x (le_trans hxl_lo hx.1)]
      have h4 : 0 < 1 - foldA * x + x ^ 2 := canardDenom_pos x
      have hnn : 0 ≤ x ^ 2 * (2 * foldA - 3 * x) * (3 - 2 * foldA ^ 2 + 2 * foldA * x) /
          (1 - foldA * x + x ^ 2) := div_nonneg (by positivity) (le_of_lt h4)
      linarith
    have hex : ∃ c ∈ Set.Icc xl xm, canardIntegrand c - 2 * foldA * shiftPhiDeriv c < 0 := by
      refine ⟨xl, ⟨le_refl xl, le_of_lt (lt_trans hxl_neg hxm_pos)⟩, ?_⟩
      rw [canardIntegrand_sub_totalDeriv]
      have h1 : 0 < xl ^ 2 := by nlinarith
      have h2 : 0 < 2 * foldA - 3 * xl := by linarith [foldA_pos]
      have h3 : 0 < 3 - 2 * foldA ^ 2 + 2 * foldA * xl := by
        linarith [canardFactor_pos xl hxl_lo]
      have h4 : 0 < 1 - foldA * xl + xl ^ 2 := canardDenom_pos xl
      have hpos : 0 < xl ^ 2 * (2 * foldA - 3 * xl) * (3 - 2 * foldA ^ 2 + 2 * foldA * xl) /
          (1 - foldA * xl + xl ^ 2) := div_pos (by positivity) h4
      linarith
    have hcont0 : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc xl xm) := continuousOn_const
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (lt_trans hxl_neg hxm_pos) hcont_diff hcont0
      (fun x hx => hle x (Set.Ioc_subset_Icc_self hx)) hex
    simpa using hlt

/-! ### Solution 4: Full 3D Hopf Curve, Singular-Limit Asymptotics (Prop. 5) & Audits -/

theorem solution_full_3d_hopf_and_singular_limit_audit :
    TargetFull3DHopfAndSingularLimitAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x1 s eps lam hs
    constructor
    · unfold full3DJac charPolyPaper fhnFDeriv
      rw [Matrix.det_fin_three]
      simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      field_simp [hs]
      ring
    · unfold charPolyPaper charC2 charC1 charC0
      field_simp [hs]
      ring
  · intro x1 s eps hs hden
    unfold charC0 charC1 charC2 hopfS2
    have hident :
        eps * (11 - 22 * x1 + 30 * x1 ^ 2) / (50 * s) +
          (1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2) / 50 * (s / 5 - eps / s) =
        ((1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2) * s ^ 2 - 50 * eps * (eps - 1)) / (250 * s) := by
      field_simp [hs]
      ring
    constructor
    · intro h
      have hsum : eps * (11 - 22 * x1 + 30 * x1 ^ 2) / (50 * s) +
          (1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2) / 50 * (s / 5 - eps / s) = 0 := by linarith
      rw [hident] at hsum
      have hnum : (1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2) * s ^ 2 - 50 * eps * (eps - 1) = 0 := by
        have h250 : (250 * s : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hs
        exact (div_eq_zero_iff.mp hsum).resolve_right h250
      rw [eq_div_iff hden]
      linear_combination hnum
    · intro h
      have hnum : (1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2) * s ^ 2 - 50 * eps * (eps - 1) = 0 := by
        have := congrArg (fun u => (1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2) * u) h
        rw [mul_div_cancel₀ _ hden] at this
        linarith
      have hsum : eps * (11 - 22 * x1 + 30 * x1 ^ 2) / (50 * s) +
          (1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2) / 50 * (s / 5 - eps / s) = 0 := by
        rw [hident, hnum, zero_div]
      linarith
  · intro x1 eps he0 he1
    have hnum_neg : 50 * eps * (eps - 1) < 0 := by nlinarith
    have hrad_pos : 0 < 91 - 300 * eps := by linarith
    have hsr_pos : 0 < Real.sqrt (91 - 300 * eps) := Real.sqrt_pos.mpr hrad_pos
    have hsr_sq : Real.sqrt (91 - 300 * eps) ^ 2 = 91 - 300 * eps := Real.sq_sqrt (le_of_lt hrad_pos)
    have hden_iff : 0 < hopfS2 x1 eps ↔ 1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2 < 0 := by
      unfold hopfS2
      constructor
      · intro h
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with h0 | hpos
        · rw [← h0, div_zero] at h; exact lt_irrefl 0 h
        · have := div_neg_of_neg_of_pos hnum_neg hpos; linarith
      · intro hlt
        exact div_pos_of_neg_of_neg hnum_neg hlt
    constructor
    · rw [hden_iff]
      unfold charC1
      constructor <;> intro h <;> linarith
    · rw [hden_iff]
      have hfac : 30 * (1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2) =
          (30 * x1 - 11) ^ 2 - (91 - 300 * eps) := by ring
      constructor
      · intro h
        have hsq : (30 * x1 - 11) ^ 2 < Real.sqrt (91 - 300 * eps) ^ 2 := by
          rw [hsr_sq]; linarith
        rw [sq_lt_sq, abs_of_pos hsr_pos] at hsq
        rw [abs_lt] at hsq
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        have habs : |30 * x1 - 11| < Real.sqrt (91 - 300 * eps) := by
          rw [abs_lt]; constructor <;> linarith
        have hsq : (30 * x1 - 11) ^ 2 < Real.sqrt (91 - 300 * eps) ^ 2 := by
          rw [sq_lt_sq, abs_of_pos hsr_pos]; exact habs
        rw [hsr_sq] at hsq
        linarith
  · have hs2_val : hopfS2 (11 / 30) (1 / 100) = 297 / 1760 := by
      unfold hopfS2; norm_num
    have hs0_pos : 0 < Real.sqrt (hopfS2 (11 / 30) (1 / 100)) := by
      rw [hs2_val]; exact Real.sqrt_pos.mpr (by norm_num)
    have hs0_sq : Real.sqrt (hopfS2 (11 / 30) (1 / 100)) ^ 2 = 297 / 1760 := by
      rw [hs2_val]; exact Real.sq_sqrt (by norm_num)
    have hs0_ne : Real.sqrt (hopfS2 (11 / 30) (1 / 100)) ≠ 0 := ne_of_gt hs0_pos
    have htrue : charC0 (11 / 30) (Real.sqrt (hopfS2 (11 / 30) (1 / 100))) (1 / 100) =
        -(charC1 (11 / 30) (1 / 100) *
          charC2 (Real.sqrt (hopfS2 (11 / 30) (1 / 100))) (1 / 100)) := by
      unfold charC0 charC1 charC2
      field_simp [hs0_ne]
      rw [hs0_sq]
      norm_num
    have hc0_pos : 0 < charC0 (11 / 30) (Real.sqrt (hopfS2 (11 / 30) (1 / 100))) (1 / 100) := by
      unfold charC0
      apply div_pos (by norm_num) (by positivity)
    refine ⟨hs0_pos, htrue, ?_⟩
    intro hbad
    linarith
  · refine ⟨?_, ?_, ?_⟩
    · intro x1
      unfold pEqPub pEq fhnF
      constructor <;> intro h <;> linarith
    · unfold pFoldMinus
      have hgt : (95 / 10 : ℝ) < Real.sqrt 91 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    · unfold pEqPub xFoldMinus
      have h1 : (95 / 10 : ℝ) < Real.sqrt 91 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have h2 : Real.sqrt 91 < 96 / 10 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith
  · intro eps he0 he1
    have hmid : hopfS2 (11 / 30) eps = 1500 * eps * (1 - eps) / (91 - 300 * eps) := by
      unfold hopfS2
      have hne1 : (1 + 10 * eps - 22 * (11 / 30) + 30 * (11 / 30) ^ 2 : ℝ) =
          -(91 - 300 * eps) / 30 := by ring
      rw [hne1]
      have hne2 : (91 - 300 * eps : ℝ) ≠ 0 := by linarith
      field_simp [hne2]
      ring
    refine ⟨hmid, ?_⟩
    intro x1 hx1 hx2
    rw [hmid]
    unfold hopfS2
    have hrad_pos : 0 < 91 - 300 * eps := by linarith
    have hsr_pos : 0 < Real.sqrt (91 - 300 * eps) := Real.sqrt_pos.mpr hrad_pos
    have hsr_sq : Real.sqrt (91 - 300 * eps) ^ 2 = 91 - 300 * eps := Real.sq_sqrt (le_of_lt hrad_pos)
    have habs : |30 * x1 - 11| < Real.sqrt (91 - 300 * eps) := by
      rw [abs_lt]; constructor <;> linarith
    have hsq : (30 * x1 - 11) ^ 2 < Real.sqrt (91 - 300 * eps) ^ 2 := by
      rw [sq_lt_sq, abs_of_pos hsr_pos]; exact habs
    rw [hsr_sq] at hsq
    have hden_neg : 1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2 < 0 := by nlinarith
    have hden_pos : 0 < -(1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2) := by linarith
    have hrew : 50 * eps * (eps - 1) / (1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2) =
        50 * eps * (1 - eps) / (-(1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2)) := by
      have hne : 1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2 ≠ 0 := ne_of_lt hden_neg
      field_simp [hne]; ring
    rw [hrew]
    have hle_den : -(1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2) ≤ (91 - 300 * eps) / 30 := by
      nlinarith [sq_nonneg (30 * x1 - 11)]
    have hnum_pos : 0 ≤ 50 * eps * (1 - eps) := by nlinarith
    have hstep : 50 * eps * (1 - eps) / ((91 - 300 * eps) / 30) ≤
        50 * eps * (1 - eps) / (-(1 + 10 * eps - 22 * x1 + 30 * x1 ^ 2)) :=
      div_le_div_of_nonneg_left hnum_pos hden_pos hle_den
    have hsimp : 50 * eps * (1 - eps) / ((91 - 300 * eps) / 30) =
        1500 * eps * (1 - eps) / (91 - 300 * eps) := by
      have hne : (91 - 300 * eps : ℝ) ≠ 0 := ne_of_gt hrad_pos
      field_simp [hne]; ring
    linarith
  · intro x1 hx1 hx2
    have hd0_neg : 1 - 22 * x1 + 30 * x1 ^ 2 < 0 := by
      have h := (fhnFDeriv_pos_iff x1).mpr ⟨hx1, hx2⟩
      unfold fhnFDeriv at h; linarith
    have hne : 1 + 10 * (0 : ℝ) - 22 * x1 + 30 * x1 ^ 2 ≠ 0 := by linarith
    have hcont : ContinuousAt (fun eps => hopfS2 x1 eps) 0 := by
      unfold hopfS2
      refine ContinuousAt.div ?_ ?_ hne
      · fun_prop
      · fun_prop
    have hval : hopfS2 x1 0 = 0 := by unfold hopfS2; simp
    simpa [hval] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  · intro s0 hs0
    have hs0_ne : s0 ≠ 0 := ne_of_gt hs0
    refine ⟨?_, ?_, ?_⟩
    · intro eps he0 hbound
      have hrad_pos : 0 < 91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2 := by linarith
      have hsq : Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2) ^ 2 =
          91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2 := Real.sq_sqrt (le_of_lt hrad_pos)
      have hden_m :
          1 + 10 * eps - 22 * ((11 - Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2)) / 30) +
          30 * ((11 - Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2)) / 30) ^ 2 =
          50 * eps * (eps - 1) / s0 ^ 2 := by
        have hstep :
            1 + 10 * eps - 22 * ((11 - Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2)) / 30) +
            30 * ((11 - Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2)) / 30) ^ 2 =
            (Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2) ^ 2 - 91 + 300 * eps) / 30 := by
          ring
        rw [hstep, hsq]
        field_simp [hs0_ne]
        ring
      have hden_p :
          1 + 10 * eps - 22 * ((11 + Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2)) / 30) +
          30 * ((11 + Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2)) / 30) ^ 2 =
          50 * eps * (eps - 1) / s0 ^ 2 := by
        have hstep :
            1 + 10 * eps - 22 * ((11 + Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2)) / 30) +
            30 * ((11 + Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2)) / 30) ^ 2 =
            (Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2) ^ 2 - 91 + 300 * eps) / 30 := by
          ring
        rw [hstep, hsq]
        field_simp [hs0_ne]
        ring
      have he1 : eps - 1 ≠ 0 := by
        intro h
        have heq : eps = 1 := by linarith
        rw [heq] at hbound
        norm_num at hbound
      have he0_ne : eps ≠ 0 := ne_of_gt he0
      constructor
      · unfold hopfS2
        rw [hden_m]
        field_simp [he0_ne, he1, hs0_ne]
      · unfold hopfS2
        rw [hden_p]
        field_simp [he0_ne, he1, hs0_ne]
    · have hcont : ContinuousAt
          (fun eps => (11 - Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2)) / 30) 0 := by
        fun_prop
      unfold xFoldMinus
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · have hcont : ContinuousAt
          (fun eps => (11 + Real.sqrt (91 - 300 * eps - 1500 * eps * (1 - eps) / s0 ^ 2)) / 30) 0 := by
        fun_prop
      unfold xFoldPlus
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  · intro x1 x2 y p s
    unfold hetAtEqPub
    ring

end BioProblems.Proofs.FitzHughNagumoSingularHomoclinic
