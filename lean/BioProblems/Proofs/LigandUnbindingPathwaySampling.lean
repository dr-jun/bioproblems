import BioProblems.Statements.LigandUnbindingPathwaySampling

/-!
# Formal Proofs for Finding Multiple Reaction Pathways of Ligand Unbinding

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering:
1. Yukawa / screened-Coulomb contact kernel strict monotonicity, strict convexity, `r -> 0+`
   steric-clash singularity, far-field decay, and length-scale invariance (`Eq. 1`).
2. Simulated annealing Metropolis-Hastings acceptance bounds, exact Boltzmann detailed balance
   ratio, and geometric cooling monotonicity (`Eq. 2`, `sup.pdf` p. 2-3).
3. Directional adaptive steering bias potential `V(x)`, exact quadratic zero-energy hyperplane,
   transverse orthogonality, conservative steering force `F = -grad V`, and full Euclidean `E(d)`
   invariance (`Eq. 3`, `\label{eq:2}`).
4. Conditioned mean-bias `V(s)` convex-hull bounds, Boltzmann-Jarzynski cumulant Jensen inequality,
   log-partition midpoint convexity, and complete Table 1 T4L-benzene five-pathway audit (`Eq. 4`,
   `Table 1`).
5. Verbatim published errata audit directly against `arXiv:1808.08089` (`lb99.tex` and `sup.pdf`).
-/

namespace BioProblems.LigandUnbindingPathwaySampling

noncomputable section

open Finset

/-! ### Auxiliary Calculus & Geometry Lemmas -/

private lemma hasDerivAt_yukawaKernel {r : ℝ} (hr : 0 < r) :
    HasDerivAt yukawaKernel (yukawaDeriv r) r := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-r) * (-1)) r :=
    (hasDerivAt_neg r).exp
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x) / x)
      ((Real.exp (-r) * (-1) * r - Real.exp (-r) * 1) / r ^ 2) r :=
    h1.div (hasDerivAt_id r) hr0
  change HasDerivAt (fun x : ℝ => Real.exp (-x) / x) (yukawaDeriv r) r
  convert h2 using 1
  unfold yukawaDeriv
  ring

private lemma hasDerivAt_yukawaDeriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt yukawaDeriv (yukawaDeriv2 r) r := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hnum1 : HasDerivAt (fun x : ℝ => -(x + 1)) (-1) r :=
    ((hasDerivAt_id r).add_const (1 : ℝ)).neg
  have hnum2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-r) * (-1)) r :=
    (hasDerivAt_neg r).exp
  have hnum : HasDerivAt (fun x : ℝ => -(x + 1) * Real.exp (-x))
      (-1 * Real.exp (-r) + -(r + 1) * (Real.exp (-r) * (-1))) r :=
    hnum1.mul hnum2
  have hden : HasDerivAt (fun x : ℝ => x ^ 2) (1 * r + r * 1) r :=
    ((hasDerivAt_id' r).mul (hasDerivAt_id' r)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => sq x)
  have hdiv : HasDerivAt (fun x : ℝ => -(x + 1) * Real.exp (-x) / x ^ 2)
      (((-1 * Real.exp (-r) + -(r + 1) * (Real.exp (-r) * (-1))) * r ^ 2 -
        -(r + 1) * Real.exp (-r) * (1 * r + r * 1)) / (r ^ 2) ^ 2) r :=
    hnum.div hden (pow_ne_zero 2 hr0)
  change HasDerivAt (fun x : ℝ => -(x + 1) * Real.exp (-x) / x ^ 2) (yukawaDeriv2 r) r
  convert hdiv using 1
  unfold yukawaDeriv2
  field_simp [hr0]
  ring

private lemma normSq_pos_of_ne_zero {d : ℕ} {a : Fin d → ℝ} (ha : a ≠ 0) :
    0 < normSq a := by
  have hex : ∃ k : Fin d, a k ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  rcases hex with ⟨k0, hk0⟩
  have hkpos : 0 < a k0 * a k0 := mul_self_pos.mpr hk0
  have hle : a k0 * a k0 ≤ normSq a :=
    Finset.single_le_sum (f := fun k : Fin d => a k * a k)
      (fun k _ => mul_self_nonneg (a k)) (Finset.mem_univ k0)
  linarith

private lemma sub_ne_zero_of_ne {d : ℕ} {a b : Fin d → ℝ} (hab : a ≠ b) :
    (fun k => a k - b k) ≠ 0 := by
  intro h
  apply hab
  funext k
  have hk : a k - b k = 0 := congrFun h k
  linarith

private lemma unitDir_normSq {d : ℕ} {xPrev xCurr : Fin d → ℝ} (h : xCurr ≠ xPrev) :
    normSq (unitDir xPrev xCurr) = 1 := by
  set v : Fin d → ℝ := fun m => xCurr m - xPrev m
  have hpos : 0 < normSq v := normSq_pos_of_ne_zero (sub_ne_zero_of_ne h)
  have hsq : (eucNorm v) ^ 2 = normSq v := Real.sq_sqrt (le_of_lt hpos)
  unfold normSq dot unitDir
  have hfactor :
      ∑ k : Fin d, (v k / eucNorm v) * (v k / eucNorm v) =
        (∑ k : Fin d, v k * v k) / (eucNorm v) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  change ∑ k : Fin d, (v k / eucNorm v) * (v k / eucNorm v) = 1
  rw [hfactor, hsq]
  exact div_self (ne_of_gt hpos)

/-! ### Suite 1: Yukawa Contact Kernel Strict Monotonicity, Convexity, Singularity & Scale Invariance (`Eq. 1`) -/

theorem solution_yukawa_contact_kernel_and_loss :
    (∀ r : ℝ, 0 < r →
      0 < yukawaKernel r ∧
      HasDerivAt yukawaKernel (yukawaDeriv r) r ∧ yukawaDeriv r < 0 ∧
      HasDerivAt yukawaDeriv (yukawaDeriv2 r) r ∧ 0 < yukawaDeriv2 r) ∧
    StrictAntiOn yukawaKernel (Set.Ioi 0) ∧
    StrictConvexOn ℝ (Set.Ioi 0) yukawaKernel ∧
    (∀ {P : ℕ} (r₁ r₂ : Fin (P + 1) → ℝ),
      (∀ i, 0 < r₁ i ∧ r₁ i < r₂ i) →
      0 < yukawaLoss r₂ ∧ yukawaLoss r₂ < yukawaLoss r₁) ∧
    (∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → M < yukawaKernel r) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R < r → yukawaKernel r < ε) ∧
    (∀ c lam d : ℝ, 0 < c → rescaledDist (lam / c) (c * d) = rescaledDist lam d) := by
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt yukawaKernel (yukawaDeriv r) r :=
    fun r hr => hasDerivAt_yukawaKernel hr
  have hderiv2 : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt yukawaDeriv (yukawaDeriv2 r) r :=
    fun r hr => hasDerivAt_yukawaDeriv hr
  have hanti : StrictAntiOn yukawaKernel (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun r hr => (hderiv r hr).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      have hr_pos : 0 < r := hr
      rw [(hderiv r hr_pos).deriv]
      unfold yukawaDeriv
      have hexp : 0 < Real.exp (-r) := Real.exp_pos _
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      have hnum : -(r + 1) * Real.exp (-r) < 0 := by nlinarith
      exact div_neg_of_neg_of_pos hnum hr2
  have hconv : StrictConvexOn ℝ (Set.Ioi 0) yukawaKernel := by
    apply strictConvexOn_of_deriv2_pos (convex_Ioi 0)
    · exact fun r hr => (hderiv r hr).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      have hr_pos : 0 < r := hr
      have hd_eq : Set.EqOn (deriv yukawaKernel) yukawaDeriv (Set.Ioi 0) :=
        fun x hx => (hderiv x hx).deriv
      have hdd : HasDerivAt (deriv yukawaKernel) (yukawaDeriv2 r) r :=
        (hderiv2 r hr_pos).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr_pos) hd_eq)
      rw [show deriv^[2] yukawaKernel r = deriv (deriv yukawaKernel) r from rfl, hdd.deriv]
      unfold yukawaDeriv2
      have hexp : 0 < Real.exp (-r) := Real.exp_pos _
      have hr3 : 0 < r ^ 3 := pow_pos hr_pos 3
      have hpoly : 0 < r ^ 2 + 2 * r + 2 := by nlinarith
      exact div_pos (mul_pos hpoly hexp) hr3
  refine ⟨?_, hanti, hconv, ?_, ?_, ?_, ?_⟩
  · intro r hr
    refine ⟨div_pos (Real.exp_pos _) hr, hasDerivAt_yukawaKernel hr, ?_,
      hasDerivAt_yukawaDeriv hr, ?_⟩
    · unfold yukawaDeriv
      have hexp : 0 < Real.exp (-r) := Real.exp_pos _
      exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hr)
    · unfold yukawaDeriv2
      have hexp : 0 < Real.exp (-r) := Real.exp_pos _
      exact div_pos (mul_pos (by nlinarith) hexp) (pow_pos hr 3)
  · intro P r₁ r₂ hlt
    refine ⟨?_, ?_⟩
    · unfold yukawaLoss
      refine Finset.sum_pos (fun i _ => div_pos (Real.exp_pos _) (lt_trans (hlt i).1 (hlt i).2))
        Finset.univ_nonempty
    · unfold yukawaLoss
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      exact hanti (hlt i).1 (lt_trans (hlt i).1 (hlt i).2) (hlt i).2
  · intro M hM
    refine ⟨min 1 (Real.exp (-1) / M), lt_min zero_lt_one (div_pos (Real.exp_pos _) hM), ?_⟩
    intro r hr hlt
    have hr1 : r < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
    have hr2 : r < Real.exp (-1) / M := lt_of_lt_of_le hlt (min_le_right _ _)
    have hexp : Real.exp (-1) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by linarith)
    have hMr : M * r < Real.exp (-1) := (lt_div_iff₀' hM).mp hr2
    unfold yukawaKernel
    exact (lt_div_iff₀ hr).mpr (lt_of_lt_of_le hMr hexp)
  · intro ε hε
    refine ⟨1 / ε, div_pos one_pos hε, ?_⟩
    intro r hr
    have hr_pos : 0 < r := lt_trans (div_pos one_pos hε) hr
    have hexp : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : yukawaKernel r < 1 / r := (div_lt_div_iff_of_pos_right hr_pos).mpr hexp
    have h2 : 1 / r < ε := by
      have hmul : 1 < ε * r := by
        have := (div_lt_iff₀ hε).mp hr
        linarith
      exact (div_lt_iff₀ hr_pos).mpr (by linarith)
    exact lt_trans h1 h2
  · intro c lam d hc
    unfold rescaledDist
    field_simp [ne_of_gt hc]

/-! ### Suite 2: Simulated Annealing Metropolis-Hastings Acceptance & Detailed Balance (`Eq. 2`) -/

theorem solution_metropolis_acceptance_and_detailed_balance :
    (∀ beta sCur sProp : ℝ, 0 < beta →
      metropolisAccept beta sCur sProp = min 1 (Real.exp (-beta * (sProp - sCur))) ∧
      0 < metropolisAccept beta sCur sProp ∧
      metropolisAccept beta sCur sProp ≤ 1 ∧
      (metropolisAccept beta sCur sProp < 1 ↔ sCur < sProp)) ∧
    (∀ beta s1 s2 : ℝ, 0 < beta →
      boltzmannWeight beta s1 * metropolisAccept beta s1 s2 =
        boltzmannWeight beta s2 * metropolisAccept beta s2 s1 ∧
      metropolisAccept beta s1 s2 / metropolisAccept beta s2 s1 =
        Real.exp (-beta * (s2 - s1))) ∧
    (∀ T0 k : ℝ, ∀ j : ℕ, coolingTemp T0 k (j + 1) = k * coolingTemp T0 k j) ∧
    (∀ T0 k : ℝ, 0 < T0 → 0 < k → k < 1 → ∀ j : ℕ,
      coolingTemp T0 k (j + 1) < coolingTemp T0 k j ∧
      invCoolingTemp T0 k j < invCoolingTemp T0 k (j + 1)) ∧
    (∀ T0 k sCur sProp : ℝ, 0 < T0 → 0 < k → k < 1 → sCur < sProp → ∀ j : ℕ,
      metropolisAccept (invCoolingTemp T0 k (j + 1)) sCur sProp <
        metropolisAccept (invCoolingTemp T0 k j) sCur sProp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro beta sCur sProp hbeta
    unfold metropolisAccept
    split_ifs with hlt
    · have hneg : -beta * (sProp - sCur) < 0 := by nlinarith
      have hexp_lt : Real.exp (-beta * (sProp - sCur)) < 1 := Real.exp_lt_one_iff.mpr hneg
      refine ⟨(min_eq_right (le_of_lt hexp_lt)).symm, Real.exp_pos _, le_of_lt hexp_lt,
        ⟨fun _ => hlt, fun _ => hexp_lt⟩⟩
    · have hnonneg : 0 ≤ -beta * (sProp - sCur) := by nlinarith
      have hexp_ge : 1 ≤ Real.exp (-beta * (sProp - sCur)) := Real.one_le_exp hnonneg
      refine ⟨(min_eq_left hexp_ge).symm, zero_lt_one, le_rfl,
        ⟨fun h => absurd h (lt_irrefl 1), fun h => absurd h hlt⟩⟩
  · intro beta s1 s2 _hbeta
    unfold boltzmannWeight metropolisAccept
    rcases lt_trichotomy s1 s2 with hlt | heq | hgt
    · have hnot : ¬ (s2 < s1) := not_lt.mpr (le_of_lt hlt)
      simp only [hlt, hnot, ↓reduceIte, mul_one, div_one]
      refine ⟨?_, trivial⟩
      rw [← Real.exp_add]
      congr 1; ring
    · subst heq
      simp
    · have hnot : ¬ (s1 < s2) := not_lt.mpr (le_of_lt hgt)
      simp only [hgt, hnot, ↓reduceIte, mul_one, one_div]
      refine ⟨?_, ?_⟩
      · rw [← Real.exp_add]
        congr 1; ring
      · rw [← Real.exp_neg]
        congr 1; ring
  · intro T0 k j
    unfold coolingTemp
    rw [pow_succ']
    ring
  · intro T0 k hT0 hk0 hk1 j
    have hkj : 0 < k ^ j := pow_pos hk0 j
    have hTj1 : 0 < coolingTemp T0 k (j + 1) := mul_pos hT0 (pow_pos hk0 (j + 1))
    have hlt : coolingTemp T0 k (j + 1) < coolingTemp T0 k j := by
      unfold coolingTemp
      rw [pow_succ']
      exact mul_lt_mul_of_pos_left (by nlinarith) hT0
    refine ⟨hlt, ?_⟩
    unfold invCoolingTemp
    exact one_div_lt_one_div_of_lt hTj1 hlt
  · intro T0 k sCur sProp hT0 hk0 hk1 hlt j
    have hkj : 0 < k ^ j := pow_pos hk0 j
    have hTj1 : 0 < coolingTemp T0 k (j + 1) := mul_pos hT0 (pow_pos hk0 (j + 1))
    have hTlt : coolingTemp T0 k (j + 1) < coolingTemp T0 k j := by
      unfold coolingTemp
      rw [pow_succ']
      exact mul_lt_mul_of_pos_left (by nlinarith) hT0
    have hbetalt : invCoolingTemp T0 k j < invCoolingTemp T0 k (j + 1) :=
      one_div_lt_one_div_of_lt hTj1 hTlt
    unfold metropolisAccept
    simp only [hlt, ↓reduceIte]
    exact Real.exp_lt_exp.mpr (by nlinarith)

/-! ### Suite 3: Directional Steering Bias `V(x)`, Force Vector & `E(d)` Invariance (`Eq. 3`) -/

theorem solution_directional_steering_bias_and_e3_invariance :
    (∀ {d : ℕ} (alpha targetDist : ℝ) (x xPrev xCurr : Fin d → ℝ),
      0 < alpha → xCurr ≠ xPrev →
      normSq (unitDir xPrev xCurr) = 1 ∧
      0 ≤ steeringBias alpha targetDist x xPrev xCurr ∧
      (steeringBias alpha targetDist x xPrev xCurr = 0 ↔
        dot (fun k => x k - xPrev k) (unitDir xPrev xCurr) = targetDist)) ∧
    (∀ {d : ℕ} (alpha targetDist : ℝ) (x xPrev xCurr w : Fin d → ℝ),
      dot w (unitDir xPrev xCurr) = 0 →
      steeringBias alpha targetDist (fun k => x k + w k) xPrev xCurr =
        steeringBias alpha targetDist x xPrev xCurr ∧
      dot (steeringForce alpha targetDist x xPrev xCurr) w = 0) ∧
    (∀ {d : ℕ} (alpha targetDist : ℝ) (x xPrev xCurr h : Fin d → ℝ),
      HasDerivAt
        (fun t : ℝ => steeringBias alpha targetDist (fun k => x k + t * h k) xPrev xCurr)
        (-(dot (steeringForce alpha targetDist x xPrev xCurr) h)) 0) ∧
    (∀ {d : ℕ} (alpha targetDist : ℝ) (x xPrev xCurr c : Fin d → ℝ),
      steeringBias alpha targetDist (fun k => x k + c k) (fun k => xPrev k + c k)
        (fun k => xCurr k + c k) = steeringBias alpha targetDist x xPrev xCurr) ∧
    (∀ {d : ℕ} (alpha targetDist : ℝ) (x xPrev xCurr : Fin d → ℝ)
      (Q : (Fin d → ℝ) → (Fin d → ℝ)),
      (∀ a b, Q (fun k => a k - b k) = fun k => Q a k - Q b k) →
      (∀ a b, dot (Q a) (Q b) = dot a b) →
      steeringBias alpha targetDist (Q x) (Q xPrev) (Q xCurr) =
        steeringBias alpha targetDist x xPrev xCurr) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d alpha targetDist x xPrev xCurr halpha hne
    refine ⟨unitDir_normSq hne, mul_nonneg (le_of_lt halpha) (sq_nonneg _), ?_⟩
    unfold steeringBias steeringResidual
    constructor
    · intro h0
      have hsq0 : (targetDist - dot (fun k => x k - xPrev k) (unitDir xPrev xCurr)) ^ 2 = 0 :=
        (mul_eq_zero.mp h0).resolve_left (ne_of_gt halpha)
      linarith [sq_eq_zero_iff.mp hsq0]
    · intro heq
      rw [heq, sub_self, sq, mul_zero, mul_zero]
  · intro d alpha targetDist x xPrev xCurr w horth
    refine ⟨?_, ?_⟩
    · unfold steeringBias steeringResidual dot
      have hsum :
          ∑ k : Fin d, (x k + w k - xPrev k) * unitDir xPrev xCurr k =
            (∑ k : Fin d, (x k - xPrev k) * unitDir xPrev xCurr k) +
              (∑ k : Fin d, w k * unitDir xPrev xCurr k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_; ring
      rw [hsum, show (∑ k : Fin d, w k * unitDir xPrev xCurr k) = 0 from horth, add_zero]
    · unfold steeringForce dot
      have hfactor :
          ∑ k : Fin d, (2 * alpha * steeringResidual targetDist x xPrev xCurr *
            unitDir xPrev xCurr k) * w k =
            (2 * alpha * steeringResidual targetDist x xPrev xCurr) *
              ∑ k : Fin d, w k * unitDir xPrev xCurr k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_; ring
      rw [hfactor, show (∑ k : Fin d, w k * unitDir xPrev xCurr k) = 0 from horth, mul_zero]
  · intro d alpha targetDist x xPrev xCurr h
    set u := unitDir xPrev xCurr
    set r0 := steeringResidual targetDist x xPrev xCurr
    set dh := dot h u
    have hfun :
        (fun t : ℝ => steeringBias alpha targetDist (fun k => x k + t * h k) xPrev xCurr) =
          (fun t : ℝ => alpha * ((r0 - t * dh) * (r0 - t * dh))) := by
      funext t
      unfold steeringBias steeringResidual dot
      have hsum :
          ∑ k : Fin d, (x k + t * h k - xPrev k) * u k =
            (∑ k : Fin d, (x k - xPrev k) * u k) + t * (∑ k : Fin d, h k * u k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_; ring
      change alpha * (targetDist - ∑ k : Fin d, (x k + t * h k - xPrev k) * u k) ^ 2 =
        alpha * ((r0 - t * dh) * (r0 - t * dh))
      rw [hsum, sq]
      unfold r0 dh steeringResidual dot
      congr 1; ring
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ => r0 - t * dh) (-(1 * dh)) 0 :=
      ((hasDerivAt_id 0).mul_const dh).const_sub r0
    have hsq : HasDerivAt (fun t : ℝ => (r0 - t * dh) * (r0 - t * dh))
        (-(1 * dh) * (r0 - 0 * dh) + (r0 - 0 * dh) * -(1 * dh)) 0 :=
      hlin.mul hlin
    have hbias : HasDerivAt (fun t : ℝ => alpha * ((r0 - t * dh) * (r0 - t * dh)))
        (alpha * (-(1 * dh) * (r0 - 0 * dh) + (r0 - 0 * dh) * -(1 * dh))) 0 :=
      hsq.const_mul alpha
    convert hbias using 1
    unfold steeringForce dot
    have hforce :
        ∑ k : Fin d, (2 * alpha * r0 * u k) * h k = (2 * alpha * r0) * dh := by
      unfold dh dot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    change -(∑ k : Fin d, (2 * alpha * r0 * u k) * h k) =
      alpha * (-(1 * dh) * (r0 - 0 * dh) + (r0 - 0 * dh) * -(1 * dh))
    rw [hforce]
    ring
  · intro d alpha targetDist x xPrev xCurr c
    unfold steeringBias steeringResidual dot unitDir eucNorm normSq
    have h1 : ∀ k : Fin d, x k + c k - (xPrev k + c k) = x k - xPrev k := fun k => by ring
    have h2 : ∀ k : Fin d, xCurr k + c k - (xPrev k + c k) = xCurr k - xPrev k := fun k => by ring
    simp_rw [h1, h2]
  · intro d alpha targetDist x xPrev xCurr Q hsub hdot
    unfold steeringBias steeringResidual
    have hnorm :
        eucNorm (fun m => Q xCurr m - Q xPrev m) = eucNorm (fun m => xCurr m - xPrev m) := by
      unfold eucNorm normSq
      rw [← hsub xCurr xPrev, hdot]
    have hdot_u :
        dot (fun k => Q x k - Q xPrev k) (unitDir (Q xPrev) (Q xCurr)) =
          dot (fun k => x k - xPrev k) (unitDir xPrev xCurr) := by
      unfold dot unitDir
      simp_rw [hnorm]
      rw [show (∑ k : Fin d, (Q x k - Q xPrev k) * ((Q xCurr k - Q xPrev k) /
            eucNorm (fun m => xCurr m - xPrev m))) =
          (∑ k : Fin d, (Q x k - Q xPrev k) * (Q xCurr k - Q xPrev k)) /
            eucNorm (fun m => xCurr m - xPrev m) by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_; ring]
      rw [show (∑ k : Fin d, (x k - xPrev k) * ((xCurr k - xPrev k) /
            eucNorm (fun m => xCurr m - xPrev m))) =
          (∑ k : Fin d, (x k - xPrev k) * (xCurr k - xPrev k)) /
            eucNorm (fun m => xCurr m - xPrev m) by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_; ring]
      congr 1
      change dot (fun k => Q x k - Q xPrev k) (fun k => Q xCurr k - Q xPrev k) =
        dot (fun k => x k - xPrev k) (fun k => xCurr k - xPrev k)
      rw [← hsub x xPrev, ← hsub xCurr xPrev, hdot]
    rw [hdot_u]

/-! ### Suite 4: Conditioned Mean Bias `V(s)`, Boltzmann Convexity/Bounds & Table 1 Pathway Statistics -/

theorem solution_conditioned_bias_boltzmann_and_table1_pathways :
    (∀ {N : ℕ} (w V : Fin N → ℝ) (m M : ℝ),
      (∀ n, 0 ≤ w n) → 0 < ∑ n : Fin N, w n → (∀ n, m ≤ V n ∧ V n ≤ M) →
      m ≤ condWeightedMean w V ∧ condWeightedMean w V ≤ M) ∧
    (∀ {N : ℕ} (beta m M : ℝ) (p V : Fin N → ℝ),
      0 < beta → (∀ n, 0 ≤ p n) → ∑ n : Fin N, p n = 1 → (∀ n, m ≤ V n ∧ V n ≤ M) →
      m ≤ boltzmannCumulant beta p V ∧
      boltzmannCumulant beta p V ≤ ∑ n : Fin N, p n * V n ∧
      ∑ n : Fin N, p n * V n ≤ M) ∧
    (∀ {N : ℕ} (p V : Fin N → ℝ) (b1 b2 : ℝ),
      (∀ n, 0 ≤ p n) → ∑ n : Fin N, p n = 1 →
      logBoltzmannSum p V ((b1 + b2) / 2) ≤
        (logBoltzmannSum p V b1 + logBoltzmannSum p V b2) / 2) ∧
    (∑ pw : T4LPathway5, (table1Data pw).trajCount = 300 ∧
      (table1Data .pwd).trajCount < (table1Data .pwc).trajCount ∧
      (table1Data .pwc).trajCount < (table1Data .pwa).trajCount ∧
      (table1Data .pwa).trajCount < (table1Data .pwb).trajCount ∧
      (table1Data .pwb).trajCount < (table1Data .pwe).trajCount ∧
      (table1Data .pwd).unbindingTimeNs < (table1Data .pwe).unbindingTimeNs ∧
      (table1Data .pwe).unbindingTimeNs < (table1Data .pwb).unbindingTimeNs ∧
      (table1Data .pwb).unbindingTimeNs < (table1Data .pwc).unbindingTimeNs ∧
      (table1Data .pwc).unbindingTimeNs < (table1Data .pwa).unbindingTimeNs ∧
      (table1Data .pwb).radiusAng < (table1Data .pwe).radiusAng ∧
      (table1Data .pwe).radiusAng < (table1Data .pwd).radiusAng ∧
      (table1Data .pwd).radiusAng < (table1Data .pwa).radiusAng ∧
      (table1Data .pwa).radiusAng < (table1Data .pwc).radiusAng ∧
      (∑ pw : T4LPathway5, ((table1Data pw).trajCount : ℝ) * (table1Data pw).unbindingTimeNs) /
        (300 : ℝ) = 40571 / 15000 ∧
      (∑ pw : T4LPathway5, ((table1Data pw).trajCount : ℝ) * (table1Data pw).radiusAng) /
        (300 : ℝ) = 70441 / 30000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N w V m M hw hsum hb
    unfold condWeightedMean
    refine ⟨(le_div_iff₀ hsum).mpr ?_, (div_le_iff₀ hsum).mpr ?_⟩
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ => by
        rw [mul_comm m (w n)]
        exact mul_le_mul_of_nonneg_left (hb n).1 (hw n)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ => by
        rw [mul_comm M (w n)]
        exact mul_le_mul_of_nonneg_left (hb n).2 (hw n)
  · intro N beta m M p V hbeta hp hsum1 hb
    set Vbar := ∑ n : Fin N, p n * V n
    set Z := ∑ n : Fin N, p n * Real.exp (-beta * V n)
    have hZ_lo : Real.exp (-beta * M) ≤ Z := by
      calc Real.exp (-beta * M)
          = (∑ n : Fin N, p n) * Real.exp (-beta * M) := by rw [hsum1, one_mul]
        _ = ∑ n : Fin N, p n * Real.exp (-beta * M) := by rw [Finset.sum_mul]
        _ ≤ Z := Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [(hb n).2])) (hp n)
    have hZ_hi : Z ≤ Real.exp (-beta * m) := by
      calc Z
          ≤ ∑ n : Fin N, p n * Real.exp (-beta * m) := Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [(hb n).1])) (hp n)
        _ = (∑ n : Fin N, p n) * Real.exp (-beta * m) := by rw [Finset.sum_mul]
        _ = Real.exp (-beta * m) := by rw [hsum1, one_mul]
    have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ_lo
    have hJensen : Real.exp (-beta * Vbar) ≤ Z := by
      have h1 : (1 : ℝ) ≤ Real.exp (beta * Vbar) * Z := by
        have hstep :
            ∑ n : Fin N, p n * (1 - beta * (V n - Vbar)) ≤
              ∑ n : Fin N, p n * Real.exp (-beta * (V n - Vbar)) := by
          refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (hp n)
          have hlin := Real.add_one_le_exp (-beta * (V n - Vbar))
          linarith
        have hlhs : ∑ n : Fin N, p n * (1 - beta * (V n - Vbar)) = 1 := by
          have hrewrite :
              ∑ n : Fin N, p n * (1 - beta * (V n - Vbar)) =
                ∑ n : Fin N, (p n - (beta * (p n * V n) - (beta * Vbar) * p n)) := by
            refine Finset.sum_congr rfl fun n _ => ?_; ring
          rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, hsum1]
          change (1 : ℝ) - (beta * Vbar - beta * Vbar * 1) = 1
          ring
        have hrhs : ∑ n : Fin N, p n * Real.exp (-beta * (V n - Vbar)) = Real.exp (beta * Vbar) * Z := by
          unfold Z
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [show -beta * (V n - Vbar) = beta * Vbar + (-beta * V n) by ring, Real.exp_add]
          ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-beta * Vbar)))
      rw [mul_one, ← mul_assoc, ← Real.exp_add,
          show -beta * Vbar + beta * Vbar = 0 by ring, Real.exp_zero, one_mul] at hmul
      exact hmul
    refine ⟨?_, ?_, ?_⟩
    · unfold boltzmannCumulant
      have hlog : Real.log Z ≤ -beta * m := by
        calc Real.log Z ≤ Real.log (Real.exp (-beta * m)) := Real.log_le_log hZ_pos hZ_hi
          _ = -beta * m := Real.log_exp _
      have hpos_inv : 0 < 1 / beta := one_div_pos.mpr hbeta
      have hmul : -(1 / beta) * (-beta * m) ≤ -(1 / beta) * Real.log Z := by nlinarith
      have hsimp : -(1 / beta) * (-beta * m) = m := by field_simp [ne_of_gt hbeta]
      linarith
    · unfold boltzmannCumulant
      have hlog : -beta * Vbar ≤ Real.log Z := by
        calc -beta * Vbar = Real.log (Real.exp (-beta * Vbar)) := (Real.log_exp _).symm
          _ ≤ Real.log Z := Real.log_le_log (Real.exp_pos _) hJensen
      have hpos_inv : 0 < 1 / beta := one_div_pos.mpr hbeta
      have hmul : -(1 / beta) * Real.log Z ≤ -(1 / beta) * (-beta * Vbar) := by nlinarith
      have hsimp : -(1 / beta) * (-beta * Vbar) = Vbar := by field_simp [ne_of_gt hbeta]
      linarith
    · calc Vbar ≤ ∑ n : Fin N, p n * M :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hb n).2 (hp n)
        _ = (∑ n : Fin N, p n) * M := by rw [Finset.sum_mul]
        _ = M := by rw [hsum1, one_mul]
  · intro N p V b1 b2 hp hsum1
    have hex_pos : ∃ n0 : Fin N, 0 < p n0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ n : Fin N, p n = 0 :=
        Finset.sum_eq_zero fun n _ => le_antisymm (hall n) (hp n)
      linarith
    rcases hex_pos with ⟨n0, hn0⟩
    have hZpos : ∀ b : ℝ, 0 < ∑ n : Fin N, p n * Real.exp (b * V n) := fun b =>
      lt_of_lt_of_le (mul_pos hn0 (Real.exp_pos _))
        (Finset.single_le_sum (fun n _ => mul_nonneg (hp n) (le_of_lt (Real.exp_pos _)))
          (Finset.mem_univ n0))
    set Z1 := ∑ n : Fin N, p n * Real.exp (b1 * V n)
    set Z2 := ∑ n : Fin N, p n * Real.exp (b2 * V n)
    set Zm := ∑ n : Fin N, p n * Real.exp (((b1 + b2) / 2) * V n)
    have hcs : Zm ^ 2 ≤ Z1 * Z2 := by
      let f : Fin N → ℝ := fun n => Real.sqrt (p n) * Real.exp (b1 * V n / 2)
      let g : Fin N → ℝ := fun n => Real.sqrt (p n) * Real.exp (b2 * V n / 2)
      have hfg : ∑ n : Fin N, f n * g n = Zm := by
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only [f, g]
        rw [show Real.sqrt (p n) * Real.exp (b1 * V n / 2) *
            (Real.sqrt (p n) * Real.exp (b2 * V n / 2)) =
            (Real.sqrt (p n) * Real.sqrt (p n)) *
            (Real.exp (b1 * V n / 2) * Real.exp (b2 * V n / 2)) by ring]
        rw [Real.mul_self_sqrt (hp n), ← Real.exp_add]
        congr 2; ring
      have hf2 : ∑ n : Fin N, (f n) ^ 2 = Z1 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only [f]
        rw [mul_pow, Real.sq_sqrt (hp n), sq, ← Real.exp_add]
        congr 2; ring
      have hg2 : ∑ n : Fin N, (g n) ^ 2 = Z2 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only [g]
        rw [mul_pow, Real.sq_sqrt (hp n), sq, ← Real.exp_add]
        congr 2; ring
      rw [← hfg, ← hf2, ← hg2]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    have hlog : Real.log (Zm ^ 2) ≤ Real.log (Z1 * Z2) :=
      Real.log_le_log (sq_pos_of_pos (hZpos _)) hcs
    rw [Real.log_pow, Real.log_mul (ne_of_gt (hZpos b1)) (ne_of_gt (hZpos b2))] at hlog
    unfold logBoltzmannSum
    change Real.log Zm ≤ (Real.log Z1 + Real.log Z2) / 2
    push_cast at hlog
    linarith
  · have hsum300 : ∑ pw : T4LPathway5, (table1Data pw).trajCount = 300 := by decide
    have hmeanT :
        (∑ pw : T4LPathway5, ((table1Data pw).trajCount : ℝ) * (table1Data pw).unbindingTimeNs) /
          (300 : ℝ) = 40571 / 15000 := by
      have hfin : (Finset.univ : Finset T4LPathway5) = {.pwa, .pwb, .pwc, .pwd, .pwe} := rfl
      rw [hfin]
      simp [table1Data]
      norm_num
    have hmeanR :
        (∑ pw : T4LPathway5, ((table1Data pw).trajCount : ℝ) * (table1Data pw).radiusAng) /
          (300 : ℝ) = 70441 / 30000 := by
      have hfin : (Finset.univ : Finset T4LPathway5) = {.pwa, .pwb, .pwc, .pwd, .pwe} := rfl
      rw [hfin]
      simp [table1Data]
      norm_num
    refine ⟨hsum300, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmeanT, hmeanR⟩ <;>
      (unfold table1Data; norm_num)

/-! ### Suite 5: Verbatim Published Errata Audit (`arXiv:1808.08089`, `lb99.tex` & `sup.pdf`) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (lb99.tex L284 & sup.pdf p.3): alpha printed as kcal/(mol*A) gives E*L^1 != E in Eq. 3
    (let dimDispSq : DimEL := ⟨0, 2⟩
     let dimEnergy : DimEL := ⟨1, 0⟩
     let dimAlphaPrinted : DimEL := ⟨1, -1⟩
     let dimAlphaRequired : DimEL := ⟨1, -2⟩
     dimMul dimAlphaPrinted dimDispSq ≠ dimEnergy ∧
     dimMul dimAlphaRequired dimDispSq = dimEnergy) ∧
    -- Erratum 2 (sup.pdf p.4 Fig. S2): f(t) = 1 - exp(t/tau) is strictly negative & decreasing for t > 0
    (∀ tau t : ℝ, 0 < tau → 0 < t →
      printedWaitCDF tau t < 0 ∧
      HasDerivAt (printedWaitCDF tau) (-(1 / tau) * Real.exp (t / tau)) t ∧
      -(1 / tau) * Real.exp (t / tau) < 0 ∧
      0 < trueWaitCDF tau t ∧ trueWaitCDF tau t < 1 ∧
      HasDerivAt (trueWaitCDF tau) ((1 / tau) * Real.exp (-t / tau)) t ∧
      0 < (1 / tau) * Real.exp (-t / tau)) ∧
    -- Erratum 3 (lb99.tex L361-363 Eq. 4): unnormalized <delta(s-s(x)) V(x)>_p = P_p(s) * E_p[V|s] fails constant bias
    (∀ {N : ℕ} (inBin : Fin N → Bool) (V : Fin N → ℝ),
      (0 < ∑ n : Fin N, if inBin n then (1 : ℝ) else 0) →
      unnormLevelProj inBin V = levelProb inBin * normLevelMean inBin V) ∧
    (∀ {N : ℕ} (inBin : Fin N → Bool) (c : ℝ),
      0 < c →
      0 < (∑ n : Fin N, if inBin n then (1 : ℝ) else 0) →
      (∑ n : Fin N, if inBin n then (1 : ℝ) else 0) < (N : ℝ) →
      normLevelMean inBin (fun _ => c) = c ∧
      unnormLevelProj inBin (fun _ => c) < c) ∧
    -- Erratum 4 (lb99.tex L227-233, L269-270, L284-286): static v*dt = 4 A jump (57.6 vs 0) & s > 0 strictly for P_l >= 1
    ((2 / 100 : ℝ) * 200 = 4 ∧
      (∀ pw : T4LPathway5, (table1Data pw).radiusAng < (2 / 100 : ℝ) * 200) ∧
      steeringBias (36 / 10) ((2 / 100 : ℝ) * 200)
        (fun _ : Fin 3 => 0) (fun _ => 0) (fun i => if i = 0 then 1 else 0) = 576 / 10 ∧
      steeringBias (36 / 10) 0
        (fun _ : Fin 3 => 0) (fun _ => 0) (fun i => if i = 0 then 1 else 0) = 0 ∧
      (∀ {P : ℕ} (r : Fin (P + 1) → ℝ), (∀ i, 0 < r i) → yukawaLoss r ≠ 0) ∧
      0 < yukawaKernel 7) ∧
    -- Erratum 5 (lb99.tex L167, L212, L345, L376-380): dimensionless r_s vs A units & Table 1 pwb narrower than pwd/pwe beyond 1-sigma
    ((∀ lam d : ℝ, 0 < d → (rescaledDist lam d = d ↔ lam = 1)) ∧
      (table1Data .pwb).radiusAng + (table1Data .pwb).radiusSd <
        (table1Data .pwe).radiusAng - (table1Data .pwe).radiusSd ∧
      (table1Data .pwb).radiusAng + (table1Data .pwb).radiusSd <
        (table1Data .pwd).radiusAng - (table1Data .pwd).radiusSd) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    unfold dimMul
    decide
  · intro tau t htau ht
    have hratio : 0 < t / tau := div_pos ht htau
    have hp_deriv : HasDerivAt (printedWaitCDF tau) (-(1 / tau) * Real.exp (t / tau)) t := by
      have h := (((hasDerivAt_id' t).div_const tau).exp).const_sub (1 : ℝ)
      rw [show -(Real.exp (t / tau) * (1 / tau)) = -(1 / tau) * Real.exp (t / tau) by ring] at h
      exact h
    have ht_deriv : HasDerivAt (trueWaitCDF tau) ((1 / tau) * Real.exp (-t / tau)) t := by
      have h := ((((hasDerivAt_id' t).neg).div_const tau).exp).const_sub (1 : ℝ)
      change HasDerivAt (trueWaitCDF tau) (-(Real.exp (-t / tau) * (-1 / tau))) t at h
      rw [show -(Real.exp (-t / tau) * (-1 / tau)) = (1 / tau) * Real.exp (-t / tau) by ring] at h
      exact h
    refine ⟨?_, hp_deriv, ?_, ?_, ?_, ht_deriv, ?_⟩
    · unfold printedWaitCDF
      linarith [Real.one_lt_exp_iff.mpr hratio]
    · have hexp_pos : 0 < Real.exp (t / tau) := Real.exp_pos _
      have hinv_pos : 0 < 1 / tau := one_div_pos.mpr htau
      nlinarith
    · unfold trueWaitCDF
      have hlt1 : Real.exp (-t / tau) < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith)
      linarith
    · unfold trueWaitCDF
      linarith [Real.exp_pos (-t / tau)]
    · exact mul_pos (one_div_pos.mpr htau) (Real.exp_pos _)
  · intro N inBin V hcnt
    unfold unnormLevelProj levelProb normLevelMean
    field_simp [ne_of_gt hcnt]
  · intro N inBin c hc hcnt_pos hcnt_lt
    set cnt : ℝ := ∑ n : Fin N, if inBin n then (1 : ℝ) else 0
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans hcnt_pos hcnt_lt
    have hsum_c : (∑ n : Fin N, if inBin n then c else 0) = cnt * c := by
      unfold cnt
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    refine ⟨?_, ?_⟩
    · unfold normLevelMean
      rw [hsum_c]
      change (cnt * c) / cnt = c
      exact mul_div_cancel_left₀ c (ne_of_gt hcnt_pos)
    · unfold unnormLevelProj
      rw [hsum_c]
      have hlt1 : cnt / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr hcnt_lt
      have heq : (1 / (N : ℝ)) * (cnt * c) = (cnt / (N : ℝ)) * c := by ring
      rw [heq]
      nlinarith
  · refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · intro pw
      cases pw <;> (unfold table1Data; norm_num)
    · unfold steeringBias steeringResidual dot
      simp
      norm_num
    · unfold steeringBias steeringResidual dot
      simp
    · intro P r hr
      have hpos : 0 < yukawaLoss r :=
        Finset.sum_pos (fun i _ => div_pos (Real.exp_pos _) (hr i)) Finset.univ_nonempty
      exact ne_of_gt hpos
    · unfold yukawaKernel
      exact div_pos (Real.exp_pos _) (by norm_num)
  · refine ⟨?_, ?_, ?_⟩
    · intro lam d hd
      unfold rescaledDist
      constructor
      · intro h
        have : (lam - 1) * d = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_right (ne_of_gt hd)]
      · intro h; rw [h, one_mul]
    · unfold table1Data; norm_num
    · unfold table1Data; norm_num

end

end BioProblems.LigandUnbindingPathwaySampling
