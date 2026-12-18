import BioProblems.Statements.PocketVinaMultiPocketDocking

/-!
# Formal Proofs for PocketVina Multi-Pocket Conditioned Molecular Docking

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
5 verbatim-verified published mathematical errata for:

A. Sarigun, B. Uyar, V. Franke & A. Akalin (2025),
*PocketVina Enables Scalable and Highly Accurate Physically Valid Docking through Multi-Pocket
Conditioning*, arXiv:2506.20043 (q-bio.QM, cs.LG).

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms,
ZERO `unsafe`, ZERO warnings under `-DwarningAsError=true -DautoImplicit=false`, and depend
strictly on standard Lean axioms `{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.PocketVinaMultiPocketDocking

noncomputable section

/-! ### Auxiliary Analytical Helpers -/

private lemma distSq3_expand (p q : Fin 3 → ℝ) :
    distSq3 p q = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  unfold distSq3
  rw [Fin.sum_univ_three]

private lemma distSq3_nonneg (p q : Fin 3 → ℝ) : 0 ≤ distSq3 p q := by
  rw [distSq3_expand]
  positivity

private lemma dist3_nonneg (p q : Fin 3 → ℝ) : 0 ≤ dist3 p q :=
  Real.sqrt_nonneg _

private lemma dist3_triangle (a b c : Fin 3 → ℝ) :
    dist3 a c ≤ dist3 a b + dist3 b c := by
  have h1 : 0 ≤ dist3 a b := dist3_nonneg a b
  have h2 : 0 ≤ dist3 b c := dist3_nonneg b c
  have h3 : 0 ≤ dist3 a c := dist3_nonneg a c
  have hsq : distSq3 a c ≤ (dist3 a b + dist3 b c) ^ 2 := by
    have hcs :
        ((a 0 - b 0) * (b 0 - c 0) + (a 1 - b 1) * (b 1 - c 1) +
          (a 2 - b 2) * (b 2 - c 2)) ^ 2 ≤ distSq3 a b * distSq3 b c := by
      rw [distSq3_expand, distSq3_expand]
      nlinarith [sq ((a 0 - b 0) * (b 1 - c 1) - (a 1 - b 1) * (b 0 - c 0)),
        sq ((a 0 - b 0) * (b 2 - c 2) - (a 2 - b 2) * (b 0 - c 0)),
        sq ((a 1 - b 1) * (b 2 - c 2) - (a 2 - b 2) * (b 1 - c 1))]
    have hdot :
        (a 0 - b 0) * (b 0 - c 0) + (a 1 - b 1) * (b 1 - c 1) +
          (a 2 - b 2) * (b 2 - c 2) ≤ dist3 a b * dist3 b c := by
      have hmul_nonneg : 0 ≤ dist3 a b * dist3 b c := mul_nonneg h1 h2
      have hmul_sq : (dist3 a b * dist3 b c) ^ 2 = distSq3 a b * distSq3 b c := by
        rw [mul_pow]
        unfold dist3
        rw [Real.sq_sqrt (distSq3_nonneg a b), Real.sq_sqrt (distSq3_nonneg b c)]
      nlinarith [sq_nonneg (dist3 a b * dist3 b c), hcs, hmul_sq]
    have hsq_ab : dist3 a b ^ 2 = distSq3 a b := Real.sq_sqrt (distSq3_nonneg a b)
    have hsq_bc : dist3 b c ^ 2 = distSq3 b c := Real.sq_sqrt (distSq3_nonneg b c)
    rw [distSq3_expand] at hsq_ab hsq_bc ⊢
    nlinarith
  have hsq' : dist3 a c ^ 2 ≤ (dist3 a b + dist3 b c) ^ 2 := by
    unfold dist3
    rwa [Real.sq_sqrt (distSq3_nonneg a c)]
  nlinarith

private lemma dist3_symm (a b : Fin 3 → ℝ) : dist3 a b = dist3 b a := by
  unfold dist3
  congr 1
  rw [distSq3_expand, distSq3_expand]
  ring

private lemma abs_dist3_sub_le (a p p' : Fin 3 → ℝ) :
    |dist3 a p - dist3 a p'| ≤ dist3 p p' := by
  rw [abs_le]
  have h1 := dist3_triangle a p' p
  have h2 := dist3_triangle a p p'
  rw [dist3_symm p' p] at h1
  constructor <;> linarith

private lemma p2rankWeight_lipschitz {R : ℝ} (hR : 0 < R) (d1 d2 : ℝ) :
    |p2rankWeight R d1 - p2rankWeight R d2| ≤ |d1 - d2| / R := by
  unfold p2rankWeight
  have hmax : |max (0 : ℝ) (1 - d1 / R) - max (0 : ℝ) (1 - d2 / R)| ≤
      |(1 - d1 / R) - (1 - d2 / R)| := by
    rcases le_total 0 (1 - d1 / R) with h1 | h1 <;>
    rcases le_total 0 (1 - d2 / R) with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]
    · rw [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1]
      have hpos : 0 ≤ (1 - d1 / R) - (1 - d2 / R) := by linarith
      rw [abs_of_nonneg hpos]; linarith
    · rw [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2]
      have hneg : (1 - d1 / R) - (1 - d2 / R) ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]; linarith
    · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]
      exact abs_nonneg _
  have heq : |(1 - d1 / R) - (1 - d2 / R)| = |d1 - d2| / R := by
    have h1 : (1 - d1 / R) - (1 - d2 / R) = -((d1 - d2) / R) := by ring
    rw [h1, abs_neg, abs_div, abs_of_pos hR]
  rwa [heq] at hmax

private lemma quatRotApply_normSq (q : Quat) (v : Fin 3 → ℝ) :
    ∑ i : Fin 3, (quatRotApply q v i) ^ 2 = (quatNormSq q) ^ 2 * ∑ i : Fin 3, (v i) ^ 2 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  unfold quatRotApply quatNormSq
  ring

private lemma quatRotApply_sub (q : Quat) (u v : Fin 3 → ℝ) :
    (fun i : Fin 3 => quatRotApply q u i - quatRotApply q v i) =
      quatRotApply q (fun i => u i - v i) := by
  ext i
  fin_cases i <;> simp [quatRotApply] <;> ring

private lemma dist3_quatRot_trans (q : Quat) (hq : quatNormSq q = 1)
    (t u v : Fin 3 → ℝ) :
    dist3 (fun i => quatRotApply q u i + t i) (fun i => quatRotApply q v i + t i) =
      dist3 u v := by
  unfold dist3
  congr 1
  have hsub :
      distSq3 (fun i => quatRotApply q u i + t i) (fun i => quatRotApply q v i + t i) =
        ∑ i : Fin 3, (quatRotApply q (fun j => u j - v j) i) ^ 2 := by
    unfold distSq3
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlin := congr_fun (quatRotApply_sub q u v) i
    rw [show (quatRotApply q u i + t i) - (quatRotApply q v i + t i) =
      quatRotApply q u i - quatRotApply q v i by ring, hlin]
  rw [hsub, quatRotApply_normSq, hq]
  unfold distSq3
  ring

private lemma vecNormSq_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ vecNormSq u := by
  unfold vecNormSq vecDot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma vecDot_symm {n : ℕ} (u v : Fin n → ℝ) : vecDot u v = vecDot v u := by
  unfold vecDot
  exact Finset.sum_congr rfl fun i _ => mul_comm (u i) (v i)

private lemma vecDot_matVec_symm {n : ℕ} {H : Fin n → Fin n → ℝ} (hSym : isSymmetric H)
    (u v : Fin n → ℝ) :
    vecDot u (matVec H v) = vecDot v (matVec H u) := by
  unfold vecDot matVec
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hSym i j]
  ring

private lemma exp_neg_one_lt_two_fifths : Real.exp (-1 : ℝ) < (2 : ℝ) / 5 := by
  have hstep : (7 : ℝ) / 6 ≤ Real.exp ((1 : ℝ) / 6) := by
    have h := Real.add_one_le_exp ((1 : ℝ) / 6)
    linarith
  have hpow : ((7 : ℝ) / 6) ^ 6 ≤ Real.exp (1 : ℝ) := by
    have he : Real.exp (1 : ℝ) = (Real.exp ((1 : ℝ) / 6)) ^ 6 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    exact pow_le_pow_left₀ (by norm_num) hstep 6
  have hgt : (5 : ℝ) / 2 < Real.exp (1 : ℝ) := by
    have hnum : (5 : ℝ) / 2 < ((7 : ℝ) / 6) ^ 6 := by norm_num
    linarith
  have hpos : 0 < Real.exp (1 : ℝ) := Real.exp_pos 1
  rw [Real.exp_neg]
  have hmul : (Real.exp 1)⁻¹ * Real.exp 1 = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
  nlinarith

/-! ### Suite 1: P2Rank Feature Kernel, Protrusion Jump & Cluster Pocket Scoring (Eqs. 1-2, Alg. 1) -/

/-- **Suite 1 (`P2Rank`, Eqs. 1-2, Supp. Alg. 1)**:
    1. Exact range `[0, 1]`, support `[0, R)`, strict interior monotonicity, and `(1/R)`-Lipschitz
       continuity of the triangular distance kernel `w_R(d) = max(0, 1 - d / R)`.
    2. Exact equivalence of global and `R`-filtered feature aggregation `f_p^phi` (zero boundary
       jump at `6 A`), contrasted with the unit step-discontinuity of the `10 A` protrusion count.
    3. Global spatial Lipschitz bound `|f_p^phi - f_{p'}^phi| <= (dist(p, p') / R) sum |phi(a)|`
       and exact `SE(3)` rigid-motion invariance of `f_p^phi`.
    4. Exact variance-amplification identity `S_K = |K| s_bar^2 + sum (s_p - s_bar)^2`, Cauchy-Schwarz
       lower bound, and sharp `[|K| theta^2, |K|]` bounds for Eq. (2).
    5. Size-vs-quality ranking inversion theorem explaining why a large lower-ligandability cluster
       can strictly outrank a smaller higher-ligandability active site.
    6. Exact Huygens-Steiner parallel-axis identity proving global optimality of the cluster centroid. -/
theorem solution_p2rank_feature_kernel_and_pocket_scoring :
    (∀ R : ℝ, 0 < R →
      (∀ d : ℝ, 0 ≤ d → 0 ≤ p2rankWeight R d ∧ p2rankWeight R d ≤ 1) ∧
      (∀ d : ℝ, p2rankWeight R d = 0 ↔ R ≤ d) ∧
      (∀ d1 d2 : ℝ, 0 ≤ d1 → d1 < d2 → d2 ≤ R → p2rankWeight R d2 < p2rankWeight R d1) ∧
      (∀ d1 d2 : ℝ, |p2rankWeight R d1 - p2rankWeight R d2| ≤ |d1 - d2| / R)) ∧
    (∀ (m : ℕ) (R : ℝ), 0 < R →
      ∀ (pos : Fin m → Fin 3 → ℝ) (prop : Fin m → ℝ) (p : Fin 3 → ℝ),
        p2rankFeature R pos prop p = p2rankFeatureFiltered R pos prop p) ∧
    (let originAtom : Fin 1 → Fin 3 → ℝ := fun _ _ => 0;
      protrusionCount 10 originAtom (fun i => if i = 0 then 10 else 0) = 1 ∧
      ∀ δ : ℝ, 0 < δ →
        protrusionCount 10 originAtom (fun i => if i = 0 then 10 + δ else 0) = 0) ∧
    (∀ (m : ℕ) (R : ℝ), 0 < R →
      ∀ (pos : Fin m → Fin 3 → ℝ) (prop : Fin m → ℝ) (p p' : Fin 3 → ℝ),
        |p2rankFeature R pos prop p - p2rankFeature R pos prop p'| ≤
          (dist3 p p' / R) * ∑ a : Fin m, |prop a|) ∧
    (∀ (m : ℕ) (R : ℝ) (q : Quat) (t : Fin 3 → ℝ)
      (pos : Fin m → Fin 3 → ℝ) (prop : Fin m → ℝ) (p : Fin 3 → ℝ),
        quatNormSq q = 1 →
        p2rankFeature R (fun a i => quatRotApply q (pos a) i + t i) prop
          (fun i => quatRotApply q p i + t i) =
        p2rankFeature R pos prop p) ∧
    (∀ (k : ℕ), 0 < k → ∀ (s : Fin k → ℝ),
      clusterScore s = (k : ℝ) * (clusterMean s) ^ 2 + ∑ p : Fin k, (s p - clusterMean s) ^ 2 ∧
      (k : ℝ) * (clusterMean s) ^ 2 ≤ clusterScore s ∧
      (∀ θ : ℝ, 0 ≤ θ → (∀ p : Fin k, θ ≤ s p ∧ s p ≤ 1) →
        (k : ℝ) * θ ^ 2 ≤ clusterScore s ∧ clusterScore s ≤ (k : ℝ))) ∧
    (∀ (θ s1 s2 : ℝ) (n1 : ℕ), 0 < θ → θ ≤ s2 → s2 < s1 → s1 ≤ 1 → 0 < n1 →
      ∃ n2 : ℕ, n1 < n2 ∧ (n1 : ℝ) * s1 ^ 2 < (n2 : ℝ) * s2 ^ 2) ∧
    (∀ (k : ℕ), 0 < k → ∀ (pts : Fin k → Fin 3 → ℝ) (c : Fin 3 → ℝ),
      ∑ p : Fin k, distSq3 (pts p) c =
        (∑ p : Fin k, distSq3 (pts p) (clusterCentroid pts)) +
          (k : ℝ) * distSq3 (clusterCentroid pts) c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Kernel range, support, monotonicity, and Lipschitz constant
    intro R hR
    refine ⟨?_, ?_, ?_, fun d1 d2 => p2rankWeight_lipschitz hR d1 d2⟩
    · intro d hd
      unfold p2rankWeight
      refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
      have hdiv : 0 ≤ d / R := div_nonneg hd (le_of_lt hR)
      linarith
    · intro d
      unfold p2rankWeight
      constructor
      · intro h
        have hle : 1 - d / R ≤ 0 := by
          have := le_max_right (0 : ℝ) (1 - d / R)
          linarith
        have h1 : 1 ≤ d / R := by linarith
        exact (one_le_div hR).mp h1
      · intro h
        have h1 : 1 ≤ d / R := (one_le_div hR).mpr h
        exact max_eq_left (by linarith)
    · intro d1 d2 _ hlt hd2
      unfold p2rankWeight
      have h1 : 0 < 1 - d1 / R := by
        have hdiv : d1 / R < 1 := (div_lt_one hR).mpr (lt_of_lt_of_le hlt hd2)
        linarith
      have h2 : 0 ≤ 1 - d2 / R := by
        have hdiv : d2 / R ≤ 1 := (div_le_one hR).mpr hd2
        linarith
      rw [max_eq_right (le_of_lt h1), max_eq_right h2]
      have hdiv_lt : d1 / R < d2 / R := div_lt_div_of_pos_right hlt hR
      linarith
  · -- Part 2: Global sum = R-neighborhood filtered sum (no boundary jump at d = R)
    intro m R hR pos prop p
    unfold p2rankFeature p2rankFeatureFiltered
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro a _ ha_not
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha_not
    have hzero : p2rankWeight R (dist3 (pos a) p) = 0 := by
      unfold p2rankWeight
      have h1 : 1 ≤ dist3 (pos a) p / R := (one_le_div hR).mpr (le_of_lt ha_not)
      exact max_eq_left (by linarith)
    rw [hzero, zero_mul]
  · -- Part 3: Protrusion 10 A jump discontinuity witness
    dsimp only
    constructor
    · unfold protrusionCount
      have hdist : dist3 (fun _ : Fin 3 => (0 : ℝ)) (fun i => if i = 0 then 10 else 0) = 10 := by
        unfold dist3
        rw [distSq3_expand]
        have hsq : ((0 : ℝ) - 10) ^ 2 + ((0 : ℝ) - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 10 ^ 2 := by
          norm_num
        simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide]
        rw [hsq, Real.sqrt_sq (by norm_num)]
      have hfilt :
          Finset.univ.filter (fun a : Fin 1 =>
            dist3 (fun _ : Fin 3 => (0 : ℝ)) (fun i => if i = 0 then 10 else 0) ≤ 10) =
            Finset.univ := by
        ext a
        simp [hdist]
      rw [hfilt]
      simp
    · intro δ hδ
      unfold protrusionCount
      have hdist :
          dist3 (fun _ : Fin 3 => (0 : ℝ)) (fun i => if i = 0 then 10 + δ else 0) = 10 + δ := by
        unfold dist3
        rw [distSq3_expand]
        simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide]
        have hsq :
            ((0 : ℝ) - (10 + δ)) ^ 2 + ((0 : ℝ) - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 = (10 + δ) ^ 2 := by
          ring
        rw [hsq, Real.sqrt_sq (by linarith)]
      have hfilt :
          Finset.univ.filter (fun a : Fin 1 =>
            dist3 (fun _ : Fin 3 => (0 : ℝ)) (fun i => if i = 0 then 10 + δ else 0) ≤ 10) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_le]
        linarith [hdist]
      rw [hfilt]
      simp
  · -- Part 4: Global spatial Lipschitz stability of f_p^phi
    intro m R hR pos prop p p'
    unfold p2rankFeature
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ a : Fin m, (p2rankWeight R (dist3 (pos a) p) * prop a -
          p2rankWeight R (dist3 (pos a) p') * prop a)|
          ≤ ∑ a : Fin m, |p2rankWeight R (dist3 (pos a) p) * prop a -
              p2rankWeight R (dist3 (pos a) p') * prop a| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin m, (dist3 p p' / R) * |prop a| := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← sub_mul, abs_mul]
          have h1 := p2rankWeight_lipschitz hR (dist3 (pos a) p) (dist3 (pos a) p')
          have h2 := abs_dist3_sub_le (pos a) p p'
          have h3 : |dist3 (pos a) p - dist3 (pos a) p'| / R ≤ dist3 p p' / R :=
            div_le_div_of_nonneg_right h2 (le_of_lt hR)
          exact mul_le_mul_of_nonneg_right (le_trans h1 h3) (abs_nonneg _)
      _ = (dist3 p p' / R) * ∑ a : Fin m, |prop a| := by
          rw [Finset.mul_sum]
  · -- Part 5: SE(3) rigid-motion invariance of f_p^phi
    intro m R q t pos prop p hq
    unfold p2rankFeature
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dist3_quatRot_trans q hq t (pos a) p]
  · -- Part 6: Cluster score Eq. (2) variance decomposition, Cauchy-Schwarz, and [k theta^2, k] bounds
    intro k hk s
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hmean_sum : ∑ p : Fin k, s p = (k : ℝ) * clusterMean s := by
      unfold clusterMean
      field_simp [hk_ne]
    have hvar :
        clusterScore s =
          (k : ℝ) * (clusterMean s) ^ 2 + ∑ p : Fin k, (s p - clusterMean s) ^ 2 := by
      unfold clusterScore
      have hexp :
          ∑ p : Fin k, (s p - clusterMean s) ^ 2 =
            (∑ p : Fin k, (s p) ^ 2) - 2 * clusterMean s * (∑ p : Fin k, s p) +
              (k : ℝ) * (clusterMean s) ^ 2 := by
        have h1 :
            ∑ p : Fin k, (s p - clusterMean s) ^ 2 =
              ∑ p : Fin k, ((s p) ^ 2 - 2 * clusterMean s * s p + (clusterMean s) ^ 2) :=
          Finset.sum_congr rfl fun p _ => by ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [Finset.sum_const, Finset.card_univ]
      rw [hexp, hmean_sum]
      ring
    refine ⟨hvar, ?_, ?_⟩
    · have hnn : 0 ≤ ∑ p : Fin k, (s p - clusterMean s) ^ 2 :=
        Finset.sum_nonneg fun p _ => sq_nonneg _
      linarith
    · intro θ hθ hbounds
      unfold clusterScore
      constructor
      · calc
          (k : ℝ) * θ ^ 2 = ∑ _p : Fin k, θ ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ]
          _ ≤ ∑ p : Fin k, (s p) ^ 2 := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hp := (hbounds p).1
            nlinarith
      · calc
          ∑ p : Fin k, (s p) ^ 2 ≤ ∑ _p : Fin k, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hp1 := (hbounds p).1
            have hp2 := (hbounds p).2
            nlinarith
          _ = (k : ℝ) := by simp [Finset.sum_const, Finset.card_univ]
  · -- Part 7: Size-vs-quality ranking inversion theorem
    intro θ s1 s2 n1 hθ hs2 hlt hs1 hn1
    have hs2_pos : 0 < s2 := lt_of_lt_of_le hθ hs2
    have hs2_sq_pos : 0 < s2 ^ 2 := sq_pos_of_pos hs2_pos
    obtain ⟨m, hm⟩ := exists_nat_gt (((n1 : ℝ) * s1 ^ 2) / (s2 ^ 2))
    refine ⟨max (n1 + 1) m, ?_, ?_⟩
    · exact lt_of_lt_of_le (Nat.lt_succ_self n1) (le_max_left _ _)
    · have hm_le : (m : ℝ) ≤ ((max (n1 + 1) m : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      have hlt_m : ((n1 : ℝ) * s1 ^ 2) / (s2 ^ 2) < ((max (n1 + 1) m : ℕ) : ℝ) :=
        lt_of_lt_of_le hm hm_le
      exact (div_lt_iff₀ hs2_sq_pos).mp hlt_m
  · -- Part 8: Huygens-Steiner parallel-axis centroid optimality in R^3
    intro k hk pts c
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hk)
    have hcoord : ∀ i : Fin 3,
        ∑ p : Fin k, (pts p i - c i) ^ 2 =
          (∑ p : Fin k, (pts p i - clusterCentroid pts i) ^ 2) +
            (k : ℝ) * (clusterCentroid pts i - c i) ^ 2 := by
      intro i
      have hsum_zero : ∑ p : Fin k, (pts p i - clusterCentroid pts i) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        unfold clusterCentroid
        field_simp [hk_ne]
        ring
      have hexp :
          ∑ p : Fin k, (pts p i - c i) ^ 2 =
            ∑ p : Fin k, ((pts p i - clusterCentroid pts i) ^ 2 +
              2 * (clusterCentroid pts i - c i) * (pts p i - clusterCentroid pts i) +
              (clusterCentroid pts i - c i) ^ 2) :=
        Finset.sum_congr rfl fun p _ => by ring
      rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero,
        mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold distSq3
    rw [Finset.sum_comm, Finset.sum_comm (f := fun p i => (pts p i - clusterCentroid pts i) ^ 2),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hcoord i

/-! ### Suite 2: POT Quaternion `SO(3)`, Trilinear Grid Cache & Verbatim Erratum 5 (Eqs. 3-5, 11) -/

/-- **Suite 2 (`POT Quaternion SO(3)`, `Grid Cache Trilinear Interpolation` & `Verbatim Erratum 5`,
    Eqs. 3-5, 11)**:
    1. Exact quaternion action algebra: inner-product scaling `||q||^4`, determinant `||q||^6`,
       antipodal double cover `R(-q) = R(q)`, group homomorphism `R(p * q) = R(p) o R(q)`, and
       Euler's four-square identity `||p * q||^2 = ||p||^2 ||q||^2` (closure of `S^3` under
       repaired Lie-group updates).
    2. **Verbatim Erratum 5**: ambient Eq. (3) dimension exceeds true manifold dimension by `1`
       (`7 + N_rot = (6 + N_rot) + 1`); unconstrained additive step Eq. (11) along any nonzero
       tangent `d perp q` strictly leaves `S^3` (`||q + lam d||^2 = 1 + lam^2 ||d||^2 > 1`) and
       strictly stretches every nonzero ligand bond vector (breaking rigid-body PoseBusters
       validity); single-component mutation Eq. (4) preserves `||q||^2 = 1` iff `delta in {0, -2a}`.
    3. QuickVina grid-cache trilinear interpolation (`e_inter`, Eq. 5 & line 552): exact partition
       of unity, convex-hull zero-overshoot bounds `lo <= T(u,v,w) <= hi` on `[0, 1]^3`, exact
       corner interpolation, exact affine reproduction, and exact coordinate linearity / zero
       second derivative (no strict interior local minimum in `(0, 1)^3`). -/
theorem solution_pot_quaternion_so3_and_trilinear_grid_erratum5 :
    (∀ (p q : Quat) (v w : Fin 3 → ℝ),
      (∑ i : Fin 3, quatRotApply q v i * quatRotApply q w i =
        (quatNormSq q) ^ 2 * ∑ i : Fin 3, v i * w i) ∧
      quatRotDet q = (quatNormSq q) ^ 3 ∧
      quatRotApply (quatNeg q) v = quatRotApply q v ∧
      quatRotApply (quatMul p q) v = quatRotApply p (quatRotApply q v) ∧
      quatNormSq (quatMul p q) = quatNormSq p * quatNormSq q) ∧
    (∀ nRot : ℕ, potAmbientDim nRot = potManifoldDim nRot + 1) ∧
    (∀ (q d : Quat) (lam : ℝ) (v : Fin 3 → ℝ),
      quatNormSq q = 1 → quatDot q d = 0 → 0 < quatNormSq d → lam ≠ 0 →
      (quatNormSq (quatAddScale q d lam) = 1 + lam ^ 2 * quatNormSq d ∧
       1 < quatNormSq (quatAddScale q d lam) ∧
       (0 < ∑ i : Fin 3, (v i) ^ 2 →
         ∑ i : Fin 3, (v i) ^ 2 <
           ∑ i : Fin 3, (quatRotApply (quatAddScale q d lam) v i) ^ 2))) ∧
    (∀ (q : Quat) (delta : ℝ), quatNormSq q = 1 →
      (quatNormSq (quatMutateA q delta) = 1 ↔ delta = 0 ∨ delta = -2 * q.a)) ∧
    (∀ (val : Bool → Bool → Bool → ℝ) (u v w : ℝ),
      trilinearInterp (fun _ _ _ => 1) u v w = 1 ∧
      (0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
        ∀ lo hi : ℝ, (∀ a b c : Bool, lo ≤ val a b c ∧ val a b c ≤ hi) →
          lo ≤ trilinearInterp val u v w ∧ trilinearInterp val u v w ≤ hi) ∧
      (trilinearInterp val 0 0 0 = val false false false ∧
       trilinearInterp val 1 1 1 = val true true true) ∧
      (∀ c0 c1 c2 c3 : ℝ,
        trilinearInterp
          (fun a b c => c0 + c1 * (if a then 1 else 0) + c2 * (if b then 1 else 0) +
            c3 * (if c then 1 else 0)) u v w =
          c0 + c1 * u + c2 * v + c3 * w) ∧
      (HasDerivAt (fun x : ℝ => trilinearInterp val x v w)
        ((1 - v) * (1 - w) * (val true false false - val false false false) +
         (1 - v) * w * (val true false true - val false false true) +
         v * (1 - w) * (val true true false - val false true false) +
         v * w * (val true true true - val false true true)) u)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact quaternion SO(3) algebra & Euler four-square identity
    intro p q v w
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three, Fin.sum_univ_three]
      unfold quatRotApply quatNormSq
      ring
    · unfold quatRotDet quatNormSq
      ring
    · ext i
      fin_cases i <;> simp [quatRotApply, quatNeg]
    · ext i
      fin_cases i <;> simp [quatRotApply, quatMul] <;> ring
    · unfold quatNormSq quatMul
      ring
  · -- Part 2: Ambient vs true manifold dimension gap
    intro nRot
    unfold potAmbientDim potManifoldDim
    omega
  · -- Part 3: Verbatim Erratum 5a (unconstrained additive step Eq. 11 leaves S^3 & stretches bonds)
    intro q d lam v hq hdot hd hlam
    have hnorm : quatNormSq (quatAddScale q d lam) = 1 + lam ^ 2 * quatNormSq d := by
      unfold quatNormSq at hq ⊢
      unfold quatAddScale
      unfold quatDot at hdot
      dsimp only
      linear_combination hq + 2 * lam * hdot
    have hgt1 : 1 < quatNormSq (quatAddScale q d lam) := by
      rw [hnorm]
      have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
      nlinarith
    refine ⟨hnorm, hgt1, ?_⟩
    intro hv
    rw [quatRotApply_normSq]
    have hsq_gt1 : 1 < (quatNormSq (quatAddScale q d lam)) ^ 2 := by nlinarith
    nlinarith
  · -- Part 4: Verbatim Erratum 5b (single-component mutation Eq. 4 characterization)
    intro q delta hq
    unfold quatNormSq at hq ⊢
    unfold quatMutateA
    constructor
    · intro h
      have hfac : delta * (delta + 2 * q.a) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    · intro h
      rcases h with rfl | rfl <;> nlinarith
  · -- Part 5: Trilinear grid-cache interpolation exact properties (Eq. 5, line 552)
    intro val u v w
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold trilinearInterp
      ring
    · intro hu0 hu1 hv0 hv1 hw0 hw1 lo hi hbox
      have w000 : 0 ≤ (1 - u) * (1 - v) * (1 - w) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have w001 : 0 ≤ (1 - u) * (1 - v) * w :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hw0
      have w010 : 0 ≤ (1 - u) * v * (1 - w) :=
        mul_nonneg (mul_nonneg (by linarith) hv0) (by linarith)
      have w011 : 0 ≤ (1 - u) * v * w :=
        mul_nonneg (mul_nonneg (by linarith) hv0) hw0
      have w100 : 0 ≤ u * (1 - v) * (1 - w) :=
        mul_nonneg (mul_nonneg hu0 (by linarith)) (by linarith)
      have w101 : 0 ≤ u * (1 - v) * w :=
        mul_nonneg (mul_nonneg hu0 (by linarith)) hw0
      have w110 : 0 ≤ u * v * (1 - w) :=
        mul_nonneg (mul_nonneg hu0 hv0) (by linarith)
      have w111 : 0 ≤ u * v * w :=
        mul_nonneg (mul_nonneg hu0 hv0) hw0
      have hsum1 :
          (1 - u) * (1 - v) * (1 - w) + (1 - u) * (1 - v) * w +
          (1 - u) * v * (1 - w) + (1 - u) * v * w +
          u * (1 - v) * (1 - w) + u * (1 - v) * w +
          u * v * (1 - w) + u * v * w = 1 := by ring
      unfold trilinearInterp
      have b000 := hbox false false false
      have b001 := hbox false false true
      have b010 := hbox false true false
      have b011 := hbox false true true
      have b100 := hbox true false false
      have b101 := hbox true false true
      have b110 := hbox true true false
      have b111 := hbox true true true
      constructor
      · nlinarith
      · nlinarith
    · constructor <;> (unfold trilinearInterp; ring)
    · intro c0 c1 c2 c3
      unfold trilinearInterp
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    · set A : ℝ :=
        (1 - v) * (1 - w) * val false false false +
        (1 - v) * w * val false false true +
        v * (1 - w) * val false true false +
        v * w * val false true true
      set B : ℝ :=
        (1 - v) * (1 - w) * (val true false false - val false false false) +
        (1 - v) * w * (val true false true - val false false true) +
        v * (1 - w) * (val true true false - val false true false) +
        v * w * (val true true true - val false true true)
      have hd := (hasDerivAt_const u A).add ((hasDerivAt_id u).const_mul B)
      exact (hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by
          simp only [Pi.add_apply, id_eq, A, B]
          unfold trilinearInterp
          ring)).congr_deriv (by ring)

/-! ### Suite 3: First-Order Consistency Check Soundness & Verbatim Erratum 4 (Eqs. 4, 6-7) -/

private lemma realSign_mul_le_zero_iff (u v : ℝ) :
    realSign u * realSign v ≤ 0 ↔ u * v ≤ 0 := by
  rcases lt_trichotomy u 0 with hu | rfl | hu <;>
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · unfold realSign
    rw [if_neg (not_lt.mpr (le_of_lt hu)), if_pos hu,
        if_neg (not_lt.mpr (le_of_lt hv)), if_pos hv]
    constructor <;> intro h <;> nlinarith
  · unfold realSign; simp
  · unfold realSign
    rw [if_neg (not_lt.mpr (le_of_lt hu)), if_pos hu, if_pos hv]
    constructor <;> intro h <;> nlinarith
  · unfold realSign; simp
  · unfold realSign; simp
  · unfold realSign; simp
  · unfold realSign
    rw [if_pos hu, if_neg (not_lt.mpr (le_of_lt hv)), if_pos hv]
    constructor <;> intro h <;> nlinarith
  · unfold realSign; simp
  · unfold realSign
    rw [if_pos hu, if_pos hv]
    constructor <;> intro h <;> nlinarith

/-- **Suite 3 (`First-Order Consistency Check` & `Verbatim Erratum 4`, Eqs. 4, 6-7)**:
    1. Oddness of `realSign` (`sign(-x) = -sign(x)`, `sign(0) = 0`) and exact equivalence
       `sign(u) * sign(v) <= 0 <-> u * v <= 0`.
    2. Exact 1D soundness via IVT + MVT: on any `C^1` function over `[x_bar, x']`, either Eq. (6)
       or Eq. (7) guarantees existence of a critical point `c in [x_bar, x']` with `f'(c) = 0`.
    3. **Verbatim Erratum 4a (1D False-Negative Pruning of Strict Global Minimum)**: on the smooth
       bimodal potential `f(x) = 3x^4 - 4x^3 - 12x^2`, `x* = 2` is the unique strict global minimum
       (`f(2) = -32 < f(x)` for all `x != 2`), yet at `x_bar = -1/2, x' = 3` bracketing `x* = 2`,
       BOTH Eq. (6) and Eq. (7) strictly fail.
    4. **Verbatim Erratum 4b (Multivariate False-Positive Breakdown of Eq. 7)**: on the strictly
       convex quadratic `SF(x, y) = (x^2 + y^2)/2`, every point on the segment from `(1, 1)` to
       `(2, 1/2)` has strictly positive gradient (zero critical points), yet Eq. (7) passes at
       coordinate `p = 2` while Eq. (6) fails on both coordinates.
    5. **Verbatim Erratum 4c (Non-Strict `<= 0` Degeneracy Under Single-DOF Mutation Eq. 4)**:
       every unperturbed coordinate (`coordCur = coordNbr`) and every equal-energy pair
       (`sfCur = sfNbr`) vacuously satisfies Eq. (7) (`0 <= 0`), whereas strict `< 0` rejects them. -/
theorem solution_first_order_consistency_check_erratum4 :
    ((∀ x : ℝ, realSign (-x) = -realSign x) ∧
     realSign 0 = 0 ∧
     (∀ u v : ℝ, realSign u * realSign v ≤ 0 ↔ u * v ≤ 0)) ∧
    (∀ (f : ℝ → ℝ) (xBar xCur : ℝ), xBar < xCur →
      (∀ x ∈ Set.Icc xBar xCur, DifferentiableAt ℝ f x) →
      ContinuousOn (deriv f) (Set.Icc xBar xCur) →
      (firstOrderEq6 (deriv f xCur) (deriv f xBar) ∨
        firstOrderEq7 (deriv f xCur) (f xCur) (f xBar) xCur xBar) →
      ∃ c ∈ Set.Icc xBar xCur, deriv f c = 0) ∧
    ((∀ x : ℝ, HasDerivAt bimodalDoubleWell (bimodalDoubleWellDeriv x) x) ∧
     (∀ x : ℝ, x ≠ 2 → bimodalDoubleWell 2 < bimodalDoubleWell x) ∧
     (-(1 : ℝ) / 2 < 2 ∧ (2 : ℝ) < 3) ∧
     ¬ firstOrderEq6 (bimodalDoubleWellDeriv 3) (bimodalDoubleWellDeriv (-(1 : ℝ) / 2)) ∧
     ¬ firstOrderEq7 (bimodalDoubleWellDeriv 3) (bimodalDoubleWell 3)
        (bimodalDoubleWell (-(1 : ℝ) / 2)) 3 (-(1 : ℝ) / 2)) ∧
    ((∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        0 < (1 - t) * 1 + t * 2 ∧ 0 < (1 - t) * 1 + t * ((1 : ℝ) / 2)) ∧
     ¬ firstOrderEq6 2 1 ∧
     ¬ firstOrderEq6 ((1 : ℝ) / 2) 1 ∧
     firstOrderEq7 ((1 : ℝ) / 2) (quad2D 2 ((1 : ℝ) / 2)) (quad2D 1 1) ((1 : ℝ) / 2) 1) ∧
    (∀ gCur sfCur sfNbr c1 c2 : ℝ,
      firstOrderEq7 gCur sfCur sfNbr c1 c1 ∧
      ¬ firstOrderEq7Strict gCur sfCur sfNbr c1 c1 ∧
      firstOrderEq7 gCur sfCur sfCur c1 c2 ∧
      ¬ firstOrderEq7Strict gCur sfCur sfCur c1 c2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Oddness of sign & product characterization
    refine ⟨?_, ?_, realSign_mul_le_zero_iff⟩
    · intro x
      unfold realSign
      split_ifs with h1 h2 h3 h4
      all_goals linarith
    · unfold realSign
      norm_num
  · -- Part 2: Exact 1D soundness via IVT and MVT
    intro f xBar xCur hlt hdiff hcont hcheck
    have hIVT : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Set.Icc xBar xCur →
        deriv f b * deriv f a ≤ 0 → ∃ c ∈ Set.Icc xBar xCur, deriv f c = 0 := by
      intro a b hab hsub hprod
      have hcont_sub : ContinuousOn (deriv f) (Set.Icc a b) := hcont.mono hsub
      by_cases hfa : deriv f a ≤ 0
      · by_cases hfb : 0 ≤ deriv f b
        · have h0 : (0 : ℝ) ∈ Set.Icc (deriv f a) (deriv f b) := ⟨hfa, hfb⟩
          obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hab hcont_sub h0
          exact ⟨c, hsub hc_mem, hc_eq⟩
        · push Not at hfb
          have hfa0 : deriv f a = 0 := by nlinarith
          exact ⟨a, hsub ⟨le_refl a, hab⟩, hfa0⟩
      · push Not at hfa
        have hfb : deriv f b ≤ 0 := by nlinarith
        have h0 : (0 : ℝ) ∈ Set.Icc (deriv f b) (deriv f a) := ⟨hfb, le_of_lt hfa⟩
        obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hab hcont_sub h0
        exact ⟨c, hsub hc_mem, hc_eq⟩
    rcases hcheck with h6 | h7
    · unfold firstOrderEq6 at h6
      rw [realSign_mul_le_zero_iff] at h6
      exact hIVT xBar xCur (le_of_lt hlt) Set.Subset.rfl h6
    · unfold firstOrderEq7 at h7
      rw [realSign_mul_le_zero_iff] at h7
      have hcont_f : ContinuousOn f (Set.Icc xBar xCur) :=
        fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
      have hdiff_o : DifferentiableOn ℝ f (Set.Ioo xBar xCur) :=
        fun x hx => (hdiff x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableWithinAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope f hlt hcont_f hdiff_o
      have hdx_pos : 0 < xCur - xBar := sub_pos.mpr hlt
      have hprod_ξ : deriv f xCur * deriv f ξ ≤ 0 := by
        rw [hξ_eq]
        have hsq : 0 < (xCur - xBar) ^ 2 := sq_pos_of_pos hdx_pos
        have hmul :
            deriv f xCur * ((f xCur - f xBar) / (xCur - xBar)) =
              (deriv f xCur * ((f xCur - f xBar) * (xCur - xBar))) / (xCur - xBar) ^ 2 := by
          field_simp [ne_of_gt hdx_pos]
        rw [hmul]
        exact div_nonpos_of_nonpos_of_nonneg h7 (le_of_lt hsq)
      exact hIVT ξ xCur (le_of_lt hξ_mem.2)
        (fun x hx => ⟨le_trans (le_of_lt hξ_mem.1) hx.1, hx.2⟩) hprod_ξ
  · -- Part 3: Verbatim Erratum 4a (1D false-negative pruning of unique strict global minimum)
    refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
    · intro x
      unfold bimodalDoubleWell bimodalDoubleWellDeriv
      have hx2 : HasDerivAt (fun t : ℝ => t * t) (1 * x + x * 1) x :=
        (hasDerivAt_id x).mul (hasDerivAt_id x)
      have hx3 : HasDerivAt (fun t : ℝ => t * t * t) ((1 * x + x * 1) * x + (x * x) * 1) x :=
        hx2.mul (hasDerivAt_id x)
      have hx4 : HasDerivAt (fun t : ℝ => t * t * t * t)
          (((1 * x + x * 1) * x + (x * x) * 1) * x + (x * x * x) * 1) x :=
        hx3.mul (hasDerivAt_id x)
      have hcomb := ((hx4.const_mul 3).sub (hx3.const_mul 4)).sub (hx2.const_mul 12)
      exact (hcomb.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring)).congr_deriv
        (by ring)
    · intro x hx
      unfold bimodalDoubleWell
      have hne : x - 2 ≠ 0 := sub_ne_zero.mpr hx
      have hsq : 0 < (x - 2) ^ 2 := sq_pos_of_ne_zero hne
      have hquad : 0 < 3 * x ^ 2 + 8 * x + 8 := by
        nlinarith [sq_nonneg (3 * x + 4)]
      have hfac :
          (3 * x ^ 4 - 4 * x ^ 3 - 12 * x ^ 2) - (3 * 2 ^ 4 - 4 * 2 ^ 3 - 12 * 2 ^ 2) =
            (x - 2) ^ 2 * (3 * x ^ 2 + 8 * x + 8) := by ring
      nlinarith
    · unfold firstOrderEq6 bimodalDoubleWellDeriv realSign
      norm_num
    · unfold firstOrderEq7 bimodalDoubleWell bimodalDoubleWellDeriv realSign
      norm_num
  · -- Part 4: Verbatim Erratum 4b (multivariate false-positive breakdown of Eq. 7)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht0 ht1
      constructor <;> linarith
    · unfold firstOrderEq6 realSign
      norm_num
    · unfold firstOrderEq6 realSign
      norm_num
    · unfold firstOrderEq7 quad2D realSign
      norm_num
  · -- Part 5: Verbatim Erratum 4c (non-strict <= 0 vacuous pass under single-DOF mutation)
    intro gCur sfCur sfNbr c1 c2
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold firstOrderEq7 realSign
      simp
    · unfold firstOrderEq7Strict realSign
      simp
    · unfold firstOrderEq7 realSign
      simp
    · unfold firstOrderEq7Strict realSign
      simp

/-! ### Suite 4: Lewis-Overton Line Search & Verbatim Erratum 1 (Eqs. 8-12) -/

/-- **Suite 4 (`Lewis-Overton Line Search` & `Verbatim Erratum 1`, Eqs. 8-12)**:
    1. **Verbatim Erratum 1a (Global Empty Feasibility on EVERY Differentiable Convex Function)**:
       For EVERY convex differentiable `phi` on `[0, infty)`, EVERY descent slope `phi'(0) < 0`,
       and EVERY `0 < rho <= sigma < 1` (including `witnessLineSearch`: `rho = 10^-4, sigma = 0.1`),
       NO step size `lam > 0` satisfies both Printed Eq. (9) and Printed Eq. (10).
    2. **Verbatim Erratum 1b (Exact Quadratic Ray Separation, Minimizer Rejection & Energy Increase)**:
       On any strictly convex quadratic `phi(lam) = sf0 + g0 * lam + (h / 2) * lam^2` (`g0 < 0, h > 0`),
       Printed Eq. (9) rejects the exact minimizer `lam* = -g0 / h` (for `rho < 1/2`) and admits
       strictly energy-increasing steps `lam = 3 (-g0) / h`, while Printed Eq. (9) and Eq. (10)
       define disjoint open rays separated by exact gap `(1 + sigma - 2 rho) (-g0) / h > 0`.
    3. **Verbatim Erratum 1c (Concave Negative-Curvature Acceptance)**:
       Printed Eq. (10) accepts EVERY `lam > 0` on `phi(lam) = -lam - lam^2 / 2` despite negative
       secant curvature `y^T s = -lam^2 < 0`.
    4. **Repaired Armijo (`<=`) & Weak Wolfe (`>=`) Theorem**:
       Restores a nonempty open step interval on every strictly convex quadratic (containing the
       exact minimizer whenever `rho <= 1/2`), guarantees strict energy decrease `sf1 < sf0`, and
       guarantees strict positive BFGS secant curvature `lam * (g1 - g0) >= lam (1 - sigma)(-g0) > 0`. -/
theorem solution_lewis_overton_line_search_erratum1 :
    (∀ (φ : ℝ → ℝ) (ρ σ lam : ℝ),
      ConvexOn ℝ (Set.Ici 0) φ →
      (∀ x ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ φ x) →
      deriv φ 0 < 0 → 0 < ρ → ρ ≤ σ → σ < 1 → 0 < lam →
      ¬ (printedArmijoEq9 ρ lam (φ 0) (φ lam) (deriv φ 0) ∧
         printedWeakWolfeEq10 σ (deriv φ 0) (deriv φ lam))) ∧
    (∀ (sf0 g0 h : ℝ) (ls : LineSearchParams), g0 < 0 → 0 < h → ls.rho < (1 : ℝ) / 2 →
      let lamStar := -g0 / h
      (¬ printedArmijoEq9 ls.rho lamStar sf0 (quad1D sf0 g0 h lamStar) g0 ∧
       ¬ printedWeakWolfeEq10 ls.sigma g0 (quad1DDeriv g0 h lamStar) ∧
       (∀ lam : ℝ, 0 < lam →
         (printedArmijoEq9 ls.rho lam sf0 (quad1D sf0 g0 h lam) g0 ↔
           2 * (1 - ls.rho) * (-g0) / h < lam)) ∧
       (∀ lam : ℝ, 0 < lam →
         (printedWeakWolfeEq10 ls.sigma g0 (quad1DDeriv g0 h lam) ↔
           lam < (1 - ls.sigma) * (-g0) / h)) ∧
       2 * (1 - ls.rho) * (-g0) / h - (1 - ls.sigma) * (-g0) / h =
         (1 + ls.sigma - 2 * ls.rho) * (-g0) / h ∧
       0 < (1 + ls.sigma - 2 * ls.rho) * (-g0) / h ∧
       printedArmijoEq9 ls.rho (3 * (-g0) / h) sf0 (quad1D sf0 g0 h (3 * (-g0) / h)) g0 ∧
       sf0 < quad1D sf0 g0 h (3 * (-g0) / h))) ∧
    (∀ (σ lam : ℝ), 0 < σ → σ < 1 → 0 < lam →
      printedWeakWolfeEq10 σ (-1) (-1 - lam) ∧ lam * ((-1 - lam) - (-1)) < 0) ∧
    (∀ (sf0 g0 h : ℝ) (ls : LineSearchParams), g0 < 0 → 0 < h →
      (∃ lam : ℝ, 0 < lam ∧
        repairedArmijo ls.rho lam sf0 (quad1D sf0 g0 h lam) g0 ∧
        repairedWeakWolfe ls.sigma g0 (quad1DDeriv g0 h lam)) ∧
      (ls.rho ≤ (1 : ℝ) / 2 →
        repairedArmijo ls.rho (-g0 / h) sf0 (quad1D sf0 g0 h (-g0 / h)) g0 ∧
        repairedWeakWolfe ls.sigma g0 (quad1DDeriv g0 h (-g0 / h))) ∧
      (∀ (lam sf1 g1 : ℝ), 0 < lam →
        (repairedArmijo ls.rho lam sf0 sf1 g0 → sf1 < sf0) ∧
        (repairedWeakWolfe ls.sigma g0 g1 →
          lam * (1 - ls.sigma) * (-g0) ≤ lam * (g1 - g0) ∧ 0 < lam * (g1 - g0)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Verbatim Erratum 1a (empty feasibility on EVERY differentiable convex function)
    intro φ ρ σ lam hconv hdiff hg0 _ hρσ _ hlam ⟨hArm, hWolfe⟩
    unfold printedArmijoEq9 at hArm
    unfold printedWeakWolfeEq10 at hWolfe
    have hcont : ContinuousOn φ (Set.Icc 0 lam) :=
      fun x hx => (hdiff x hx.1).continuousAt.continuousWithinAt
    have hdiff_o : DifferentiableOn ℝ φ (Set.Ioo 0 lam) :=
      fun x hx => (hdiff x (le_of_lt hx.1)).differentiableWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope φ hlam hcont hdiff_o
    have hmono := hconv.monotoneOn_deriv hdiff
    have hle_deriv : deriv φ c ≤ deriv φ lam :=
      hmono (le_of_lt hc_mem.1) (le_of_lt hlam) (le_of_lt hc_mem.2)
    have hslope_le : (φ lam - φ 0) / lam ≤ deriv φ lam := by
      rw [hc_eq, sub_zero] at hle_deriv
      exact hle_deriv
    have hsec : φ lam - φ 0 ≤ lam * deriv φ lam := by
      have hmul := (div_le_iff₀ hlam).mp hslope_le
      linarith
    have h1 : lam * ρ * deriv φ 0 < lam * deriv φ lam := by linarith
    have h2 : lam * deriv φ lam < lam * σ * deriv φ 0 := by nlinarith
    have h3 : ρ * deriv φ 0 < σ * deriv φ 0 := by nlinarith
    have h4 : (σ - ρ) * (-deriv φ 0) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    linarith
  · -- Part 2: Verbatim Erratum 1b (exact quadratic ray separation, minimizer rejection, increase)
    intro sf0 g0 h ls hg0 hh hrho_half
    dsimp only
    have hh_ne : h ≠ 0 := ne_of_gt hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold printedArmijoEq9 quad1D
      have hid :
          sf0 + g0 * (-g0 / h) + h / 2 * (-g0 / h) ^ 2 - (sf0 + -g0 / h * ls.rho * g0) =
            -(1 - 2 * ls.rho) * g0 ^ 2 / (2 * h) := by
        field_simp [hh_ne]; ring
      have hneg : -(1 - 2 * ls.rho) * g0 ^ 2 / (2 * h) < 0 := by
        have hg2 : 0 < g0 ^ 2 := sq_pos_of_ne_zero (ne_of_lt hg0)
        exact div_neg_of_neg_of_pos (by nlinarith) (by linarith)
      linarith
    · unfold printedWeakWolfeEq10 quad1DDeriv
      have h0 : g0 + h * (-g0 / h) = 0 := by field_simp [hh_ne]; ring
      rw [h0]
      have hneg : ls.sigma * g0 < 0 := mul_neg_of_pos_of_neg (lt_trans ls.rho_pos ls.rho_lt_sigma) hg0
      linarith
    · intro lam hlam
      unfold printedArmijoEq9 quad1D
      have hfac :
          (sf0 + g0 * lam + h / 2 * lam ^ 2) - (sf0 + lam * ls.rho * g0) =
            (lam * h / 2) * (lam - 2 * (1 - ls.rho) * (-g0) / h) := by
        field_simp [hh_ne]; ring
      have hpos : 0 < lam * h / 2 := by positivity
      constructor
      · intro hA
        have hdiff_pos : 0 < (lam * h / 2) * (lam - 2 * (1 - ls.rho) * (-g0) / h) := by linarith
        nlinarith
      · intro hgt
        have hdiff_pos : 0 < (lam * h / 2) * (lam - 2 * (1 - ls.rho) * (-g0) / h) :=
          mul_pos hpos (sub_pos.mpr hgt)
        linarith
    · intro lam _
      unfold printedWeakWolfeEq10 quad1DDeriv
      constructor
      · intro hW
        have h1 : h * lam < (1 - ls.sigma) * (-g0) := by linarith
        exact (lt_div_iff₀ hh).mpr (by linarith)
      · intro hlt
        have h1 : lam * h < (1 - ls.sigma) * (-g0) := (lt_div_iff₀ hh).mp hlt
        linarith
    · field_simp [hh_ne]; ring
    · have hc : 0 < 1 + ls.sigma - 2 * ls.rho := by linarith [ls.rho_pos, ls.rho_lt_sigma]
      exact div_pos (mul_pos hc (by linarith)) hh
    · unfold printedArmijoEq9 quad1D
      have hid :
          (sf0 + g0 * (3 * -g0 / h) + h / 2 * (3 * -g0 / h) ^ 2) -
            (sf0 + 3 * -g0 / h * ls.rho * g0) =
          (3 + 6 * ls.rho) * g0 ^ 2 / (2 * h) := by
        field_simp [hh_ne]; ring
      have hpos : 0 < (3 + 6 * ls.rho) * g0 ^ 2 / (2 * h) := by
        have hg2 : 0 < g0 ^ 2 := sq_pos_of_ne_zero (ne_of_lt hg0)
        exact div_pos (mul_pos (by linarith [ls.rho_pos]) hg2) (by linarith)
      linarith
    · unfold quad1D
      have hid :
          (sf0 + g0 * (3 * -g0 / h) + h / 2 * (3 * -g0 / h) ^ 2) - sf0 =
            3 * g0 ^ 2 / (2 * h) := by
        field_simp [hh_ne]; ring
      have hpos : 0 < 3 * g0 ^ 2 / (2 * h) := by
        have hg2 : 0 < g0 ^ 2 := sq_pos_of_ne_zero (ne_of_lt hg0)
        exact div_pos (by linarith) (by linarith)
      linarith
  · -- Part 3: Verbatim Erratum 1c (concave negative-curvature step accepted by Eq. 10)
    intro σ lam _ hσ1 hlam
    unfold printedWeakWolfeEq10
    constructor <;> nlinarith
  · -- Part 4: Repaired Armijo & weak Wolfe feasibility, strict decrease & secant positivity
    intro sf0 g0 h ls hg0 hh
    have hh_ne : h ≠ 0 := ne_of_gt hh
    refine ⟨?_, ?_, ?_⟩
    · -- General nonempty repaired Wolfe interval (midpoint)
      refine ⟨(((1 - ls.sigma) + 2 * (1 - ls.rho)) / 2) * (-g0) / h, ?_, ?_, ?_⟩
      · have hc : 0 < ((1 - ls.sigma) + 2 * (1 - ls.rho)) / 2 := by
          linarith [ls.rho_lt_sigma, ls.sigma_lt_one]
        exact div_pos (mul_pos hc (by linarith)) hh
      · unfold repairedArmijo quad1D
        have hc_pos : 0 < (1 - ls.sigma) + 2 * (1 - ls.rho) := by
          linarith [ls.rho_lt_sigma, ls.sigma_lt_one]
        have hgap : 0 < 2 * (1 - ls.rho) - (1 - ls.sigma) := by
          linarith [ls.rho_lt_sigma, ls.sigma_lt_one]
        have hg2 : 0 < g0 ^ 2 := sq_pos_of_ne_zero (ne_of_lt hg0)
        have hid :
            (sf0 + g0 * ((((1 - ls.sigma) + 2 * (1 - ls.rho)) / 2) * (-g0) / h) +
              h / 2 * ((((1 - ls.sigma) + 2 * (1 - ls.rho)) / 2) * (-g0) / h) ^ 2) -
            (sf0 + ((((1 - ls.sigma) + 2 * (1 - ls.rho)) / 2) * (-g0) / h) * ls.rho * g0) =
            -((1 - ls.sigma + 2 * (1 - ls.rho)) * (2 * (1 - ls.rho) - (1 - ls.sigma)) * g0 ^ 2) /
              (8 * h) := by
          field_simp [hh_ne]; ring
        have hprod_pos :
            0 < (1 - ls.sigma + 2 * (1 - ls.rho)) * (2 * (1 - ls.rho) - (1 - ls.sigma)) * g0 ^ 2 :=
          mul_pos (mul_pos hc_pos hgap) hg2
        have hle :
            -((1 - ls.sigma + 2 * (1 - ls.rho)) * (2 * (1 - ls.rho) - (1 - ls.sigma)) * g0 ^ 2) /
              (8 * h) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith
      · unfold repairedWeakWolfe quad1DDeriv
        have hid :
            (g0 + h * ((((1 - ls.sigma) + 2 * (1 - ls.rho)) / 2) * (-g0) / h)) -
              ls.sigma * g0 =
            (2 * (1 - ls.rho) - (1 - ls.sigma)) * (-g0) / 2 := by
          field_simp [hh_ne]; ring
        have hpos : 0 ≤ (2 * (1 - ls.rho) - (1 - ls.sigma)) * (-g0) / 2 := by
          have hgap : 0 < 2 * (1 - ls.rho) - (1 - ls.sigma) := by
            linarith [ls.rho_lt_sigma, ls.sigma_lt_one]
          nlinarith
        linarith
    · -- Exact minimizer lam* = -g0 / h satisfies both repaired conditions when rho <= 1/2
      intro hrho_half
      constructor
      · unfold repairedArmijo quad1D
        have hid :
            (sf0 + g0 * (-g0 / h) + h / 2 * (-g0 / h) ^ 2) -
              (sf0 + (-g0 / h) * ls.rho * g0) =
            -(1 - 2 * ls.rho) * g0 ^ 2 / (2 * h) := by
          field_simp [hh_ne]; ring
        have hle : -(1 - 2 * ls.rho) * g0 ^ 2 / (2 * h) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg g0]) (by linarith)
        linarith
      · unfold repairedWeakWolfe quad1DDeriv
        have h0 : g0 + h * (-g0 / h) = 0 := by field_simp [hh_ne]; ring
        rw [h0]
        have hneg : ls.sigma * g0 < 0 :=
          mul_neg_of_pos_of_neg (lt_trans ls.rho_pos ls.rho_lt_sigma) hg0
        linarith
    · -- Strict decrease and strict secant curvature for any repaired Armijo-Wolfe step
      intro lam sf1 g1 hlam
      constructor
      · intro hArm
        unfold repairedArmijo at hArm
        have hneg : lam * ls.rho * g0 < 0 := by
          have hp : 0 < lam * ls.rho := mul_pos hlam ls.rho_pos
          exact mul_neg_of_pos_of_neg hp hg0
        linarith
      · intro hWolfe
        unfold repairedWeakWolfe at hWolfe
        have hdiff : (1 - ls.sigma) * (-g0) ≤ g1 - g0 := by linarith
        have hpos : 0 < (1 - ls.sigma) * (-g0) :=
          mul_pos (by linarith [ls.sigma_lt_one]) (by linarith)
        constructor
        · nlinarith
        · nlinarith

/-! ### Suite 5: RILC-BFGS Cautious Curvature, SPD Preservation & Complexity Crossover (Eqs. 8, 11-14) -/

/-- **Suite 5 (`RILC-BFGS`, Eqs. 8, 11-14)**:
    1. Cautious curvature condition Eq. (13) guarantees strict secant positivity `y^T s > 0`, and
       on any isotropic quadratic `SF(x) = (mu / 2) ||x||^2` (`mu > 0`) holds iff `eps ||x|| < 1`
       (far-field curvature-update skipping threshold independent of `mu`).
    2. Arbitrary-dimension `Fin n` BFGS inverse-Hessian update theorem: for any symmetric positive
       definite `H` and any `s, y` with `y^T s > 0`, `H_+ = bfgsInvUpdate H s y` is symmetric,
       satisfies the exact secant equation `H_+ y = s`, remains strictly positive definite, and
       produces a strict descent direction `d = -H_+ g` (`g^T d < 0`) at every `g != 0`.
    3. Exact two-loop L-BFGS vs dense BFGS crossover (`4 m d < d^2 <-> 4 m < d`), showing dense
       operations are fewer for rigid drug-like ligands (`N_rot = 5, d = 11, m = 5`) while L-BFGS
       wins for flexible ligands (`N_rot = 15, d = 21, m = 5`). -/
theorem solution_rilc_bfgs_curvature_spd_and_complexity :
    (∀ (n : ℕ) (ε : ℝ) (s y g : Fin n → ℝ),
      0 < ε → 0 < vecNormSq s → 0 < vecNormSq g →
      cautiousCurvatureEq13 ε s y g → 0 < vecDot y s) ∧
    (∀ (n : ℕ) (ε μ : ℝ) (s x : Fin n → ℝ),
      0 < ε → 0 < μ → 0 < vecNormSq s →
      (cautiousCurvatureEq13 ε s (fun i => μ * s i) (fun i => μ * x i) ↔
        ε * Real.sqrt (vecNormSq x) < 1)) ∧
    (∀ (n : ℕ) (H : Fin n → Fin n → ℝ) (s y : Fin n → ℝ),
      isSymmetric H → isPosDef H → 0 < vecDot y s →
      let H' := bfgsInvUpdate H s y
      isSymmetric H' ∧
      matVec H' y = s ∧
      isPosDef H' ∧
      (∀ g : Fin n → ℝ, (∃ i : Fin n, g i ≠ 0) →
        vecDot g (fun i => -matVec H' g i) < 0)) ∧
    ((∀ m d : ℕ, 0 < d → (lbfgsTwoLoopFlops m d < denseBfgsCost d ↔ 4 * m < d)) ∧
     denseBfgsCost (potManifoldDim 5) < lbfgsTwoLoopFlops 5 (potManifoldDim 5) ∧
     lbfgsTwoLoopFlops 5 (potManifoldDim 15) < denseBfgsCost (potManifoldDim 15)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Cautious curvature Eq. (13) => strict secant positivity
    intro n ε s y g hε hs hg hcurv
    unfold cautiousCurvatureEq13 at hcurv
    have hrt : 0 < Real.sqrt (vecNormSq g) := Real.sqrt_pos.mpr hg
    have hrhs : 0 < ε * Real.sqrt (vecNormSq g) := mul_pos hε hrt
    have hdiv : 0 < vecDot y s / vecNormSq s := lt_trans hrhs hcurv
    exact (div_pos_iff_of_pos_right hs).mp hdiv
  · -- Part 2: Exact isotropic quadratic threshold eps * ||x|| < 1
    intro n ε μ s x _ hμ hs
    unfold cautiousCurvatureEq13
    have hys : vecDot (fun i => μ * s i) s = μ * vecNormSq s := by
      change (∑ i : Fin n, (μ * s i) * s i) = μ * ∑ i : Fin n, s i * s i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hgn : vecNormSq (fun i => μ * x i) = μ ^ 2 * vecNormSq x := by
      change (∑ i : Fin n, (μ * x i) * (μ * x i)) = μ ^ 2 * ∑ i : Fin n, x i * x i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hys, hgn, mul_div_cancel_right₀ μ (ne_of_gt hs),
      Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq (le_of_lt hμ)]
    constructor
    · intro h
      have h1 : ε * Real.sqrt (vecNormSq x) * μ < 1 * μ := by linarith
      exact lt_of_mul_lt_mul_right h1 (le_of_lt hμ)
    · intro h
      nlinarith
  · -- Part 3: Arbitrary-dimension BFGS inverse-Hessian update preservation
    intro n H s y hSym hPD hys
    dsimp only
    set ρ := (vecDot y s)⁻¹ with hρ_def
    set Hy := matVec H y with hHy_def
    set yHy := vecDot y Hy with hyHy_def
    have hys_ne : vecDot y s ≠ 0 := ne_of_gt hys
    have hρ_pos : 0 < ρ := inv_pos.mpr hys
    have hρ_ys : ρ * vecDot y s = 1 := inv_mul_cancel₀ hys_ne
    have hSym' : isSymmetric (bfgsInvUpdate H s y) := by
      intro i j
      unfold bfgsInvUpdate
      rw [hSym i j]
      ring
    have hSec : matVec (bfgsInvUpdate H s y) y = s := by
      ext i
      unfold matVec bfgsInvUpdate
      change ∑ j : Fin n,
          (H i j - ρ * (s i * Hy j + Hy i * s j) + ρ * (1 + ρ * yHy) * (s i * s j)) * y j = s i
      have hsplit :
          ∑ j : Fin n,
            (H i j - ρ * (s i * Hy j + Hy i * s j) + ρ * (1 + ρ * yHy) * (s i * s j)) * y j =
          (∑ j : Fin n, H i j * y j) -
            ρ * s i * (∑ j : Fin n, y j * Hy j) -
            ρ * Hy i * (∑ j : Fin n, y j * s j) +
            ρ * (1 + ρ * yHy) * s i * (∑ j : Fin n, y j * s j) := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]
      have h1 : (∑ j : Fin n, H i j * y j) = Hy i := rfl
      have h2 : (∑ j : Fin n, y j * Hy j) = yHy := rfl
      have h3 : (∑ j : Fin n, y j * s j) = vecDot y s := rfl
      rw [h1, h2, h3]
      calc
        Hy i - ρ * s i * yHy - ρ * Hy i * vecDot y s +
            ρ * (1 + ρ * yHy) * s i * vecDot y s
            = Hy i * (1 - ρ * vecDot y s) + s i * (ρ * vecDot y s) +
                s i * yHy * ρ * (ρ * vecDot y s - 1) := by ring
        _ = Hy i * (1 - 1) + s i * 1 + s i * yHy * ρ * (1 - 1) := by rw [hρ_ys]
        _ = s i := by ring
    have hPD' : isPosDef (bfgsInvUpdate H s y) := by
      intro v hv
      set α := vecDot s v with hα_def
      set w : Fin n → ℝ := fun i => v i - ρ * α * y i with hw_def
      have hquad :
          vecDot v (matVec (bfgsInvUpdate H s y) v) =
            vecDot w (matVec H w) + ρ * α ^ 2 := by
        -- Expand w^T H w using symmetry of H
        have hwHw :
            vecDot w (matVec H w) =
              vecDot v (matVec H v) - 2 * ρ * α * vecDot v Hy + ρ ^ 2 * α ^ 2 * yHy := by
          have hmat_w : ∀ i : Fin n, matVec H w i = matVec H v i - ρ * α * Hy i := by
            intro i
            unfold matVec
            rw [hHy_def, hw_def]
            unfold matVec
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          unfold vecDot
          have h1 :
              ∑ i : Fin n, w i * matVec H w i =
                (∑ i : Fin n, v i * matVec H v i) -
                ρ * α * (∑ i : Fin n, v i * Hy i) -
                ρ * α * (∑ i : Fin n, y i * matVec H v i) +
                ρ ^ 2 * α ^ 2 * (∑ i : Fin n, y i * Hy i) := by
            simp_rw [hmat_w, hw_def, Finset.mul_sum]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [h1]
          have hsym_yv :
              (∑ i : Fin n, y i * matVec H v i) = (∑ i : Fin n, v i * Hy i) :=
            vecDot_matVec_symm hSym y v
          rw [hsym_yv]
          change vecDot v (matVec H v) - ρ * α * vecDot v Hy - ρ * α * vecDot v Hy +
              ρ ^ 2 * α ^ 2 * yHy =
            vecDot v (matVec H v) - 2 * ρ * α * vecDot v Hy + ρ ^ 2 * α ^ 2 * yHy
          ring
        -- Expand v^T H' v directly
        have hvH'v :
            vecDot v (matVec (bfgsInvUpdate H s y) v) =
              vecDot v (matVec H v) - 2 * ρ * α * vecDot v Hy +
                ρ * (1 + ρ * yHy) * α ^ 2 := by
          have hmat_v : ∀ i : Fin n,
              matVec (bfgsInvUpdate H s y) v i =
                matVec H v i - ρ * s i * vecDot Hy v - ρ * Hy i * α +
                  ρ * (1 + ρ * yHy) * s i * α := by
            intro i
            unfold matVec bfgsInvUpdate
            change ∑ j : Fin n,
                (H i j - ρ * (s i * Hy j + Hy i * s j) +
                  ρ * (1 + ρ * yHy) * (s i * s j)) * v j =
              (∑ j : Fin n, H i j * v j) - ρ * s i * (∑ j : Fin n, Hy j * v j) -
                ρ * Hy i * (∑ j : Fin n, s j * v j) +
                ρ * (1 + ρ * yHy) * s i * (∑ j : Fin n, s j * v j)
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          unfold vecDot
          have h1 :
              ∑ i : Fin n, v i * matVec (bfgsInvUpdate H s y) v i =
                (∑ i : Fin n, v i * matVec H v i) -
                ρ * vecDot Hy v * (∑ i : Fin n, s i * v i) -
                ρ * α * (∑ i : Fin n, v i * Hy i) +
                ρ * (1 + ρ * yHy) * α * (∑ i : Fin n, s i * v i) := by
            simp_rw [hmat_v, Finset.mul_sum]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [h1]
          have hHyv : vecDot Hy v = vecDot v Hy := vecDot_symm Hy v
          change vecDot v (matVec H v) - ρ * vecDot Hy v * α - ρ * α * vecDot v Hy +
              ρ * (1 + ρ * yHy) * α * α =
            vecDot v (matVec H v) - 2 * ρ * α * vecDot v Hy + ρ * (1 + ρ * yHy) * α ^ 2
          rw [hHyv]
          ring
        rw [hvH'v, hwHw]
        ring
      rw [hquad]
      by_cases hα0 : α = 0
      · have hw_eq : w = v := by
          ext i
          simp [hw_def, hα0]
        rw [hw_eq, hα0]
        have hpos_v : 0 < vecDot v (matVec H v) := hPD v hv
        nlinarith
      · have hterm2 : 0 < ρ * α ^ 2 := mul_pos hρ_pos (sq_pos_of_ne_zero hα0)
        have hterm1 : 0 ≤ vecDot w (matVec H w) := by
          by_cases hw0 : ∃ i : Fin n, w i ≠ 0
          · exact le_of_lt (hPD w hw0)
          · push Not at hw0
            have hzw : vecDot w (matVec H w) = 0 := by
              unfold vecDot
              exact Finset.sum_eq_zero fun i _ => by simp [hw0 i]
            linarith
        linarith
    refine ⟨hSym', hSec, hPD', ?_⟩
    intro g hg
    have hpos : 0 < vecDot g (matVec (bfgsInvUpdate H s y) g) := hPD' g hg
    have hneg :
        vecDot g (fun i => -matVec (bfgsInvUpdate H s y) g i) =
          -vecDot g (matVec (bfgsInvUpdate H s y) g) := by
      unfold vecDot
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  · -- Part 4: L-BFGS two-loop vs dense BFGS exact operation crossover
    refine ⟨?_, ?_, ?_⟩
    · intro m d hd
      unfold lbfgsTwoLoopFlops denseBfgsCost
      constructor
      · intro h
        have h1 : (4 * m) * d < d * d := by linarith
        exact Nat.lt_of_mul_lt_mul_right h1
      · intro h
        have h1 : (4 * m) * d < d * d := Nat.mul_lt_mul_of_pos_right h hd
        linarith
    · unfold denseBfgsCost lbfgsTwoLoopFlops potManifoldDim
      norm_num
    · unfold denseBfgsCost lbfgsTwoLoopFlops potManifoldDim
      norm_num

/-! ### Suite 6: Metropolis Detailed-Balance Obstruction & Alg. 2 Greedy Collapse (Errata 2 & 3) -/

/-- **Suite 6 (`Metropolis Criterion` & `Supp. Alg. 2`, Eq. 15, Alg. 2 — Verbatim Errata 2 & 3)**:
    1. Repaired Vina Metropolis `exp((e_i - e_o) / 1.2)`: continuous at `e_o = e_i` (`P(e, e) = 1`),
       lies in `(0, 1]`, satisfies exact Boltzmann detailed balance `pi(e1) P(e1, e2) = pi(e2) P(e2, e1)`
       with `pi(e) = exp(-e / 1.2)`, and obeys Kolmogorov 3-cycle transitivity.
    2. **Verbatim Erratum 2 (Printed Eq. 15 `exp(e_i - e_o) / 1.2`)**:
       jump discontinuity of exact height `1/6` at equal energy (`P_printed(e, e) = 5/6`); fails
       Kolmogorov's 3-cycle criterion by an exact factor `5/6` on EVERY triple `e1 < e2 < e3`;
       makes detailed balance mathematically IMPOSSIBLE for ANY strictly positive distribution
       `pi1, pi2, pi3 > 0` on any `>= 3`-state energy landscape; and suppresses uphill acceptance
       by `(5/6) exp(-(e_o - e_i)/6)` (`< 1/3` already at `Delta = 6 kcal/mol`).
    3. **Verbatim Erratum 3 (Supp. Algorithm 2 Greedy Collapse)**:
       passing `(C_cur, C_best)` into `Metropolis` maintains `C_cur = C_best` identically across all
       iterations, makes the uphill Metropolis branch 100% unreachable, and collapses simulated
       annealing into monotone greedy descent `E(C_cur^{(k+1)}) <= E(C_cur^{(k)})`; contrasted with
       an explicit uphill barrier-crossing witness for the repaired `Metropolis(C_cur, C_opt)` step. -/
theorem solution_metropolis_detailed_balance_and_alg2_errata2_3 :
    ((∀ eI eO : ℝ, 0 < metropolisRepaired eI eO ∧ metropolisRepaired eI eO ≤ 1) ∧
     (∀ e : ℝ, metropolisRepaired e e = 1) ∧
     (∀ e1 e2 : ℝ,
       boltzmannWeight e1 * metropolisRepaired e1 e2 =
         boltzmannWeight e2 * metropolisRepaired e2 e1) ∧
     (∀ e1 e2 e3 : ℝ,
       (metropolisRepaired e1 e2 / metropolisRepaired e2 e1) *
         (metropolisRepaired e2 e3 / metropolisRepaired e3 e2) =
         metropolisRepaired e1 e3 / metropolisRepaired e3 e1)) ∧
    ((∀ e : ℝ, metropolisPrintedEq15 e e = (5 : ℝ) / 6) ∧
     (∀ e1 e2 e3 : ℝ, e1 < e2 → e2 < e3 →
       (metropolisPrintedEq15 e1 e2 / metropolisPrintedEq15 e2 e1) *
         (metropolisPrintedEq15 e2 e3 / metropolisPrintedEq15 e3 e2) =
         ((5 : ℝ) / 6) * (metropolisPrintedEq15 e1 e3 / metropolisPrintedEq15 e3 e1)) ∧
     (∀ e1 e2 e3 : ℝ, e1 < e2 → e2 < e3 →
       ¬ ∃ π1 π2 π3 : ℝ, 0 < π1 ∧ 0 < π2 ∧ 0 < π3 ∧
         π1 * metropolisPrintedEq15 e1 e2 = π2 * metropolisPrintedEq15 e2 e1 ∧
         π2 * metropolisPrintedEq15 e2 e3 = π3 * metropolisPrintedEq15 e3 e2 ∧
         π1 * metropolisPrintedEq15 e1 e3 = π3 * metropolisPrintedEq15 e3 e1) ∧
     (∀ eI eO : ℝ, eI ≤ eO →
       metropolisPrintedEq15 eI eO / metropolisRepaired eI eO =
         ((5 : ℝ) / 6) * Real.exp (-(eO - eI) / 6)) ∧
     (∀ eI : ℝ,
       metropolisPrintedEq15 eI (eI + 6) / metropolisRepaired eI (eI + 6) < (1 : ℝ) / 3)) ∧
    ((∀ (Conf : Type) (score : Conf → ℝ) (acceptProb : ℝ → ℝ → ℝ),
       (∀ a b : ℝ, b < a → acceptProb a b = 1) →
       ∀ (c0 : Conf) (cands : ℕ → Conf) (checks : ℕ → Bool) (us : ℕ → ℝ),
       (∀ k : ℕ, us k < 1) →
       let traj : ℕ → Alg2State Conf :=
         Nat.rec ⟨c0, c0⟩
           (fun k st => alg2PrintedStep score acceptProb st (cands k) (checks k) (us k))
       ∀ k : ℕ,
         (traj k).cur = (traj k).best ∧
         score (traj (k + 1)).cur ≤ score (traj k).cur ∧
         score (if checks k ∧ score (cands k) < score (traj k).best then cands k else (traj k).best) ≤
           score (traj k).cur) ∧
     (let st0 : Alg2State ℝ := ⟨(-10 : ℝ), (-10 : ℝ)⟩
      let st1 := alg2RepairedStep id metropolisRepaired st0 (-94 / 10) true ((1 : ℝ) / 2)
      st1.best = (-10 : ℝ) ∧ st1.cur = (-94 : ℝ) / 10 ∧ st0.cur < st1.cur)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Repaired Vina Metropolis properties & exact Boltzmann detailed balance
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro eI eO
      unfold metropolisRepaired vinaTemp
      split_ifs with h
      · exact ⟨by norm_num, le_refl 1⟩
      · push Not at h
        refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
    · intro e
      unfold metropolisRepaired vinaTemp
      simp
    · intro e1 e2
      unfold boltzmannWeight metropolisRepaired vinaTemp
      rcases lt_trichotomy e1 e2 with hlt | rfl | hgt
      · have hnot : ¬ e2 < e1 := not_lt.mpr (le_of_lt hlt)
        rw [if_neg hnot, if_pos hlt, mul_one, ← Real.exp_add]
        congr 1; ring
      · simp
      · have hnot : ¬ e1 < e2 := not_lt.mpr (le_of_lt hgt)
        rw [if_pos hgt, if_neg hnot, mul_one, ← Real.exp_add]
        congr 1; ring
    · intro e1 e2 e3
      have hrat : ∀ a b : ℝ,
          metropolisRepaired a b / metropolisRepaired b a =
            boltzmannWeight b / boltzmannWeight a := by
        intro a b
        have hdb : boltzmannWeight a * metropolisRepaired a b =
            boltzmannWeight b * metropolisRepaired b a := by
          unfold boltzmannWeight metropolisRepaired vinaTemp
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · rw [if_neg (not_lt.mpr (le_of_lt hlt)), if_pos hlt, mul_one, ← Real.exp_add]
            congr 1; ring
          · simp
          · rw [if_pos hgt, if_neg (not_lt.mpr (le_of_lt hgt)), mul_one, ← Real.exp_add]
            congr 1; ring
        have hwa : boltzmannWeight a ≠ 0 := ne_of_gt (Real.exp_pos _)
        have hba : metropolisRepaired b a ≠ 0 := by
          unfold metropolisRepaired
          split_ifs
          · norm_num
          · exact ne_of_gt (Real.exp_pos _)
        field_simp [hwa, hba]
        linarith
      rw [hrat e1 e2, hrat e2 e3, hrat e1 e3]
      have hw1 : boltzmannWeight e1 ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hw2 : boltzmannWeight e2 ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp [hw1, hw2]
  · -- Part 2: Verbatim Erratum 2 (Printed Eq. 15 jump, 5/6 Kolmogorov defect, DB impossibility, suppression)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e
      unfold metropolisPrintedEq15 vinaTemp
      simp
      norm_num
    · intro e1 e2 e3 h12 h23
      have h13 : e1 < e3 := lt_trans h12 h23
      unfold metropolisPrintedEq15 vinaTemp
      rw [if_neg (not_lt.mpr (le_of_lt h12)), if_pos h12,
          if_neg (not_lt.mpr (le_of_lt h23)), if_pos h23,
          if_neg (not_lt.mpr (le_of_lt h13)), if_pos h13]
      simp only [div_one]
      have hexp : Real.exp (e1 - e2) * Real.exp (e2 - e3) = Real.exp (e1 - e3) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        Real.exp (e1 - e2) / (12 / 10) * (Real.exp (e2 - e3) / (12 / 10))
            = (Real.exp (e1 - e2) * Real.exp (e2 - e3)) / ((12 / 10) * (12 / 10)) := by ring
        _ = Real.exp (e1 - e3) / ((12 / 10) * (12 / 10)) := by rw [hexp]
        _ = (5 : ℝ) / 6 * (Real.exp (e1 - e3) / (12 / 10)) := by ring
    · intro e1 e2 e3 h12 h23 ⟨π1, π2, π3, hπ1, hπ2, hπ3, hdb12, hdb23, hdb13⟩
      have h13 : e1 < e3 := lt_trans h12 h23
      unfold metropolisPrintedEq15 vinaTemp at hdb12 hdb23 hdb13
      rw [if_neg (not_lt.mpr (le_of_lt h12)), if_pos h12] at hdb12
      rw [if_neg (not_lt.mpr (le_of_lt h23)), if_pos h23] at hdb23
      rw [if_neg (not_lt.mpr (le_of_lt h13)), if_pos h13] at hdb13
      simp only [mul_one] at hdb12 hdb23 hdb13
      have hexp : Real.exp (e1 - e2) * Real.exp (e2 - e3) = Real.exp (e1 - e3) := by
        rw [← Real.exp_add]; congr 1; ring
      have hπ3_eq : π3 = π1 * (Real.exp (e1 - e3) / ((12 / 10) * (12 / 10))) := by
        calc
          π3 = π2 * (Real.exp (e2 - e3) / (12 / 10)) := hdb23.symm
          _ = (π1 * (Real.exp (e1 - e2) / (12 / 10))) * (Real.exp (e2 - e3) / (12 / 10)) := by
                rw [hdb12]
          _ = π1 * ((Real.exp (e1 - e2) * Real.exp (e2 - e3)) / ((12 / 10) * (12 / 10))) := by
                ring
          _ = π1 * (Real.exp (e1 - e3) / ((12 / 10) * (12 / 10))) := by rw [hexp]
      have hEq3 :
          π1 * (Real.exp (e1 - e3) / (12 / 10)) =
            π1 * (Real.exp (e1 - e3) / ((12 / 10) * (12 / 10))) := by
        linarith
      have hcontr :
          π1 * Real.exp (e1 - e3) * (1 / ((12 : ℝ) / 10) - 1 / ((12 / 10) * (12 / 10))) = 0 := by
        linear_combination hEq3
      have hpos_prod : 0 < π1 * Real.exp (e1 - e3) := mul_pos hπ1 (Real.exp_pos _)
      have hpos_c : (0 : ℝ) < 1 / ((12 : ℝ) / 10) - 1 / ((12 / 10) * (12 / 10)) := by norm_num
      nlinarith
    · intro eI eO hle
      unfold metropolisPrintedEq15 metropolisRepaired vinaTemp
      have hnot : ¬ eO < eI := not_lt.mpr hle
      rw [if_neg hnot, if_neg hnot]
      rw [div_div, mul_comm (12 / 10 : ℝ), ← div_div, ← Real.exp_sub]
      have harg : (eI - eO) - (eI - eO) / (12 / 10) = -(eO - eI) / 6 := by ring
      rw [harg]
      ring
    · intro eI
      have hratio :
          metropolisPrintedEq15 eI (eI + 6) / metropolisRepaired eI (eI + 6) =
            ((5 : ℝ) / 6) * Real.exp (-1) := by
        unfold metropolisPrintedEq15 metropolisRepaired vinaTemp
        have hnot : ¬ eI + 6 < eI := by linarith
        rw [if_neg hnot, if_neg hnot]
        rw [div_div, mul_comm (12 / 10 : ℝ), ← div_div, ← Real.exp_sub]
        have harg : eI - (eI + 6) - (eI - (eI + 6)) / (12 / 10) = -1 := by ring
        rw [harg]
        ring
      rw [hratio]
      have hexp := exp_neg_one_lt_two_fifths
      linarith
  · -- Part 3: Verbatim Erratum 3 (Supp. Algorithm 2 greedy collapse vs repaired uphill step)
    constructor
    · intro Conf score acceptProb hDown c0 cands checks us hus
      dsimp only
      set traj : ℕ → Alg2State Conf :=
        Nat.rec ⟨c0, c0⟩
          (fun k st => alg2PrintedStep score acceptProb st (cands k) (checks k) (us k))
      have hEq : ∀ k : ℕ, (traj k).cur = (traj k).best := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          change (alg2PrintedStep score acceptProb (traj k) (cands k) (checks k) (us k)).cur =
            (alg2PrintedStep score acceptProb (traj k) (cands k) (checks k) (us k)).best
          unfold alg2PrintedStep
          dsimp only
          by_cases hcond : checks k ∧ score (cands k) < score (traj k).best
          · rw [if_pos hcond]
            have hlt : score (cands k) < score (traj k).cur := by rw [ih]; exact hcond.2
            rw [hDown (score (traj k).cur) (score (cands k)) hlt, if_pos (hus k)]
          · rw [if_neg hcond]
            split_ifs <;> [rfl; exact ih]
      intro k
      have hk := hEq k
      have hstep_le :
          score (if checks k ∧ score (cands k) < score (traj k).best then cands k else (traj k).best) ≤
            score (traj k).cur := by
        rw [hk]
        split_ifs with hcond
        · exact le_of_lt hcond.2
        · exact le_refl _
      refine ⟨hk, ?_, hstep_le⟩
      have hk1 := hEq (k + 1)
      rw [hk1]
      change score (alg2PrintedStep score acceptProb (traj k) (cands k) (checks k) (us k)).best ≤
        score (traj k).cur
      unfold alg2PrintedStep
      exact hstep_le
    · -- Repaired Algorithm 2 uphill barrier-crossing witness
      dsimp only
      unfold alg2RepairedStep metropolisRepaired vinaTemp
      have hnot_lt : ¬ ((-94 : ℝ) / 10 < -10) := by norm_num
      have hexp_half : (1 : ℝ) / 2 < Real.exp (-1 / 2 : ℝ) := by
        have h := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
        linarith
      have harg : ((-10 : ℝ) - -94 / 10) / (12 / 10) = -1 / 2 := by norm_num
      simp only [↓reduceIte, id_eq, hnot_lt, harg, hexp_half]
      norm_num

/-! ### Suite 7: Multi-Pocket Conditioning Duality, Censored-Median Bias & Benchmark Audit (Tables 1-3) -/

/-- **Suite 7 (`Multi-Pocket Conditioning Duality`, `Censored-Median Shift` & `Benchmark Audit`,
    Tables 1-3, Figs. 2-5, Ext. Fig. 1)**:
    1. Multi-pocket oracle best-RMSD monotonicity and disjoint site-coverage probability boost
       (`pi_1 q_1 <= sum_{k=1}^K pi_k q_k`, strictly greater whenever any rank `>= 2` pocket has
       positive hit mass), contrasted with the energy-selection decoy degradation counterexample
       mathematically explaining top-5 pocket truncation (lines 384 & 462).
    2. Censored-median order-statistic bias theorem: omitting `N - M` failed complexes shifts the
       median rank downward (`medianRank M <= medianRank N`, strictly when `M + 2 <= N`), causing
       the reported `Med(A)` to underestimate the full-dataset median; plus exact DockGen rank
       consistency (`85 < 86 = medianRank 171 => Med_171 >= 2.0 A`, matching printed `2.02 A`).
    3. Exact PDBbind2020 seen/unseen partition (`363 = 144 unseen + 219 seen`) proving PocketVina
       achieves strictly higher PB-valid, `< 1 A`, and `< 2 A` rates on unseen proteins than seen
       proteins (zero unseen degradation), beats every Table 1-2 baseline on `% < 2 A & PB`, and
       exact truncation-vs-rounding discrepancies (`215/363`, `45/189`, `77/85`), Extended Data
       Fig. 1 overlapping bin boundary at `15` heavy atoms, and Table 3 TargetDock-AI compute
       scaling (`15x` wall-clock, `300/7 > 42x` GPU-days, `2.5x` VRAM). -/
theorem solution_multipocket_conditioning_and_benchmark_audit :
    ((∀ (K : ℕ) (rmsd : Fin (K + 1) → ℝ),
        Finset.univ.inf' Finset.univ_nonempty rmsd ≤ rmsd ⟨0, Nat.zero_lt_succ K⟩) ∧
     (∀ (K : ℕ) (rmsd : Fin (K + 2) → ℝ),
        Finset.univ.inf' Finset.univ_nonempty rmsd ≤
          Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (K + 1) => rmsd i.castSucc)) ∧
     (∀ (K : ℕ) (piProb condSucc : Fin (K + 1) → ℝ),
        (∀ k, 0 ≤ piProb k ∧ 0 ≤ condSucc k) →
        piProb ⟨0, Nat.zero_lt_succ K⟩ * condSucc ⟨0, Nat.zero_lt_succ K⟩ ≤
          multiPocketCoverage piProb condSucc ∧
        ((∃ j : Fin (K + 1), j ≠ ⟨0, Nat.zero_lt_succ K⟩ ∧ 0 < piProb j * condSucc j) →
          piProb ⟨0, Nat.zero_lt_succ K⟩ * condSucc ⟨0, Nat.zero_lt_succ K⟩ <
            multiPocketCoverage piProb condSucc)) ∧
     (let e1 : ℝ := -(85 : ℝ) / 10; let r1 : ℝ := (11 : ℝ) / 10
      let e2 : ℝ := -(92 : ℝ) / 10; let r2 : ℝ := (84 : ℝ) / 10
      e2 < e1 ∧ min r1 r2 < 2 ∧ 2 < (if e2 < e1 then r2 else r1))) ∧
    ((∀ M N : ℕ, M ≤ N → medianRank M ≤ medianRank N) ∧
     (∀ M N : ℕ, M + 2 ≤ N → medianRank M < medianRank N) ∧
     (medianRank witnessPDBbindFull.generatedM = 152 ∧
      medianRank witnessPDBbindFull.totalN = 182 ∧
      medianRank witnessPDBbindUnseen.generatedM = 60 ∧
      medianRank witnessPDBbindUnseen.totalN = 72 ∧
      medianRank witnessDockGen.generatedM = 86 ∧
      medianRank witnessDockGen.totalN = 95 ∧
      witnessDockGen.lt2A < medianRank witnessDockGen.generatedM) ∧
     (∀ (r : ℕ → ℝ), Monotone r →
       (∀ k : ℕ, 1 ≤ k → k ≤ 85 → r k < 2) →
       (∀ k : ℕ, 86 ≤ k → (2 : ℝ) ≤ r k) →
       (2 : ℝ) ≤ r (medianRank 171) ∧ r (medianRank 171) ≤ r (medianRank 189))) ∧
    (((witnessPDBbindUnseen.pbValid : ℝ) / witnessPDBbindUnseen.totalN >
        ((witnessPDBbindFull.pbValid - witnessPDBbindUnseen.pbValid : ℕ) : ℝ) /
          (witnessPDBbindFull.totalN - witnessPDBbindUnseen.totalN : ℕ)) ∧
     ((witnessPDBbindUnseen.lt2A : ℝ) / witnessPDBbindUnseen.totalN >
        ((witnessPDBbindFull.lt2A - witnessPDBbindUnseen.lt2A : ℕ) : ℝ) /
          (witnessPDBbindFull.totalN - witnessPDBbindUnseen.totalN : ℕ)) ∧
     ((witnessPDBbindUnseen.lt1A : ℝ) / witnessPDBbindUnseen.totalN >
        ((witnessPDBbindFull.lt1A - witnessPDBbindUnseen.lt1A : ℕ) : ℝ) /
          (witnessPDBbindFull.totalN - witnessPDBbindUnseen.totalN : ℕ)) ∧
     ((witnessPDBbindFull.pbValid : ℝ) / witnessPDBbindFull.totalN > (4141 : ℝ) / 10000 ∧
      (witnessPDBbindUnseen.pbValid : ℝ) / witnessPDBbindUnseen.totalN > (3657 : ℝ) / 10000 ∧
      (witnessDockGen.pbValid : ℝ) / witnessDockGen.totalN > (3274 : ℝ) / 10000 ∧
      (281 : ℝ) / 428 > (6565 : ℝ) / 10000 ∧
      (77 : ℝ) / 85 > (9058 : ℝ) / 10000) ∧
     ((witnessPDBbindFull.lt2A : ℝ) / witnessPDBbindFull.totalN > (59225 : ℝ) / 100000 ∧
      (witnessDockGen.lt1A : ℝ) / witnessDockGen.totalN > (23805 : ℝ) / 100000 ∧
      (77 : ℝ) / 85 > (90585 : ℝ) / 100000) ∧
     ((15 : ℕ) ≤ 15 ∧ (15 : ℕ) ≤ 15 ∧ (15 : ℕ) ≤ 25) ∧
     ((witnessTargetDockAI.compassDays : ℝ) / witnessTargetDockAI.pvDays = 15 ∧
      ((witnessTargetDockAI.compassDays * witnessTargetDockAI.compassGPUs : ℕ) : ℝ) /
        (witnessTargetDockAI.pvDays * witnessTargetDockAI.pvGPUs : ℕ) = (300 : ℝ) / 7 ∧
      (witnessTargetDockAI.compassVRAM : ℝ) / witnessTargetDockAI.pvVRAM = (5 : ℝ) / 2 ∧
      witnessTargetDockAI.nActive + witnessTargetDockAI.nInactive = 16657 ∧
      witnessTargetDockAI.nPairs < witnessTargetDockAI.nProteins * witnessTargetDockAI.nDrugs)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Multi-pocket conditioning duality
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro K rmsd
      exact Finset.inf'_le rmsd (Finset.mem_univ _)
    · intro K rmsd
      refine Finset.le_inf' Finset.univ_nonempty _ fun i _ => ?_
      exact Finset.inf'_le rmsd (Finset.mem_univ i.castSucc)
    · intro K piProb condSucc hnn
      set z : Fin (K + 1) := ⟨0, Nat.zero_lt_succ K⟩
      unfold multiPocketCoverage
      have hterm_nn : ∀ k : Fin (K + 1), 0 ≤ piProb k * condSucc k :=
        fun k => mul_nonneg (hnn k).1 (hnn k).2
      have hsplit :
          ∑ k : Fin (K + 1), piProb k * condSucc k =
            piProb z * condSucc z + ∑ k ∈ Finset.univ.erase z, piProb k * condSucc k :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ z)).symm
      rw [hsplit]
      constructor
      · have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase z, piProb k * condSucc k :=
          Finset.sum_nonneg fun k _ => hterm_nn k
        linarith
      · rintro ⟨j, hj_ne, hj_pos⟩
        have hj_mem : j ∈ Finset.univ.erase z := Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩
        have hle :
            piProb j * condSucc j ≤ ∑ k ∈ Finset.univ.erase z, piProb k * condSucc k :=
          Finset.single_le_sum (fun k _ => hterm_nn k) hj_mem
        linarith
    · dsimp only
      norm_num
  · -- Part 2: Censored-median order-statistic shift & DockGen consistency
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro M N hMN
      unfold medianRank
      omega
    · intro M N hMN
      unfold medianRank
      omega
    · unfold medianRank witnessPDBbindFull witnessPDBbindUnseen witnessDockGen
      norm_num
    · intro r hmono _ hge
      have h1 : medianRank 171 = 86 := by unfold medianRank; norm_num
      have h2 : medianRank 189 = 95 := by unfold medianRank; norm_num
      rw [h1, h2]
      exact ⟨hge 86 (le_refl _), hmono (by norm_num : (86 : ℕ) ≤ 95)⟩
  · -- Part 3: Published benchmark audit (PDBbind seen/unseen, DockGen, PoseBusters, Astex, TargetDock-AI)
    unfold witnessPDBbindFull witnessPDBbindUnseen witnessDockGen witnessTargetDockAI
    norm_num

end

end BioProblems.PocketVinaMultiPocketDocking
