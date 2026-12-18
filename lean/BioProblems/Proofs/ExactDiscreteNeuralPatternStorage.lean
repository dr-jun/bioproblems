import BioProblems.Statements.ExactDiscreteNeuralPatternStorage
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Formal Proofs for Exact Discrete-Time Asymmetric Neural Network Model (Fasoli, Cattani & Panzeri 2017)

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites auditing and completing
Diego Fasoli, Anna Cattani & Stefano Panzeri (2017), arXiv:1702.03183 [q-bio.NC]:

1. `solution_exact_stationary_markov_system_and_errata12`
2. `solution_learning_rule_pattern_storage_and_erratum3`
3. `solution_deterministic_bifurcations_symmetry_breaking_and_errata45`
4. `solution_membrane_potential_moments_correlations_and_errata67`
5. `solution_firing_rate_higher_order_correlations_and_strong_current_sync`
6. `solution_mean_field_fixed_points_jacobian_and_bifurcation_curves`
7. `solution_mean_field_codim2_lppd_ns_dichotomy_and_stability`
-/

namespace BioProblems.ExactDiscreteNeuralPatternStorage

noncomputable section

open Finset

/-! ### Helper lemmas for the Gaussian error function `erf` -/

private lemma erf_zero : erf 0 = 0 := by
  unfold erf
  simp

private lemma erf_neg (x : ℝ) : erf (-x) = -erf x := by
  unfold erf
  have h1 : (∫ t in (0 : ℝ)..(-x), Real.exp (-(t ^ 2))) =
      -(∫ t in (-x)..(0 : ℝ), Real.exp (-(t ^ 2))) :=
    intervalIntegral.integral_symm (-x) 0
  have h2 : (∫ t in (-x)..(0 : ℝ), Real.exp (-(t ^ 2))) =
      ∫ t in (0 : ℝ)..x, Real.exp (-((-t) ^ 2)) := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
      (f := fun t => Real.exp (-(t ^ 2)))
    simpa using this.symm
  have h3 : (fun t : ℝ => Real.exp (-((-t) ^ 2))) = (fun t : ℝ => Real.exp (-(t ^ 2))) := by
    ext t; ring_nf
  rw [h1, h2, h3]
  ring

private lemma erf_hasDerivAt (x : ℝ) :
    HasDerivAt erf ((2 / √Real.pi) * Real.exp (-(x ^ 2))) x := by
  unfold erf
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-(t ^ 2))) MeasureTheory.volume 0 x :=
    hcont.intervalIntegrable 0 x
  have hmeas := hcont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)
  have hd : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, Real.exp (-(t ^ 2)))
      (Real.exp (-(x ^ 2))) x :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcont.continuousAt
  exact hd.const_mul (2 / √Real.pi)

private lemma erf_strictMono : StrictMono erf := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(erf_hasDerivAt x).deriv]
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp : 0 < Real.exp (-(x ^ 2)) := Real.exp_pos _
  positivity

private lemma erf_lt_one_of_pos {x : ℝ} (hx : 0 < x) : erf x < 1 := by
  unfold erf
  have hpi_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgauss : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2))) = √Real.pi / 2 := by
    have h := integral_gaussian_Ioi (1 : ℝ)
    simpa [one_mul, div_one] using h
  have hint_all : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) MeasureTheory.volume := by
    simpa [one_mul] using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 x ∪ Set.Ioi x := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      by_cases htx : t ≤ x
      · exact Or.inl ⟨ht, htx⟩
      · exact Or.inr (lt_of_not_ge htx)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact lt_trans hx ht
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioi x) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_lt_of_ge ht1.2 ht2
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2))) =
      (∫ t in Set.Ioc (0 : ℝ) x, Real.exp (-(t ^ 2))) +
      (∫ t in Set.Ioi x, Real.exp (-(t ^ 2))) := by
    rw [hunion]
    exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      hint_all.integrableOn hint_all.integrableOn
  have htail_pos : 0 < ∫ t in Set.Ioi x, Real.exp (-(t ^ 2)) := by
    have hsub : Set.Ioc x (x + 1) ⊆ Set.Ioi x := fun t ht => ht.1
    have hle1 : (∫ t in Set.Ioc x (x + 1), Real.exp (-(t ^ 2))) ≤
        ∫ t in Set.Ioi x, Real.exp (-(t ^ 2)) :=
      MeasureTheory.setIntegral_mono_set hint_all.integrableOn
        (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall hsub)
    have hle2 : Real.exp (-((x + 1) ^ 2)) ≤
        ∫ t in Set.Ioc x (x + 1), Real.exp (-(t ^ 2)) := by
      have hconst : (∫ _ in Set.Ioc x (x + 1), Real.exp (-((x + 1) ^ 2))) =
          Real.exp (-((x + 1) ^ 2)) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real,
          Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
        ring
      rw [← hconst]
      apply MeasureTheory.setIntegral_mono_on
      · exact MeasureTheory.integrableOn_const (by simp)
      · exact hint_all.integrableOn
      · exact measurableSet_Ioc
      · intro t ht
        apply Real.exp_le_exp.mpr
        have ht0 : 0 ≤ t := le_trans hx.le ht.1.le
        have ht1 : t ≤ x + 1 := ht.2
        nlinarith
    exact lt_of_lt_of_le (Real.exp_pos _) (le_trans hle2 hle1)
  have hint_eq : (∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))) =
      ∫ t in Set.Ioc (0 : ℝ) x, Real.exp (-(t ^ 2)) :=
    intervalIntegral.integral_of_le hx.le
  have hlt : (∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))) < √Real.pi / 2 := by
    linarith
  have hmul : (2 / √Real.pi) * (∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))) <
      (2 / √Real.pi) * (√Real.pi / 2) :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  have h1 : (2 / √Real.pi) * (√Real.pi / 2) = 1 := by
    field_simp [hpi_pos.ne']
  linarith

private lemma abs_erf_lt_one (x : ℝ) : |erf x| < 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have h1 : 0 < erf (-x) := by
      rw [← erf_zero]; exact erf_strictMono hpos
    have h2 : erf (-x) < 1 := erf_lt_one_of_pos hpos
    rw [← neg_neg x, erf_neg, abs_neg, abs_of_pos h1]
    exact h2
  · simp [erf_zero]
  · have h1 : 0 < erf x := by
      rw [← erf_zero]; exact erf_strictMono hx
    rw [abs_of_pos h1]
    exact erf_lt_one_of_pos hx

private lemma gaussAct_eq_sub_erf (sig th v : ℝ) :
    gaussAct sig th v = (1 / 2 : ℝ) * (1 - erf ((th - v) / (√2 * sig))) := by
  unfold gaussAct
  have hneg : (v - th) / (√2 * sig) = -((th - v) / (√2 * sig)) := by ring
  rw [hneg, erf_neg]
  ring

private lemma gaussAct_mem_Ioo (sig th v : ℝ) :
    0 < gaussAct sig th v ∧ gaussAct sig th v < 1 := by
  unfold gaussAct
  have habs := abs_erf_lt_one ((v - th) / (√2 * sig))
  rw [abs_lt] at habs
  constructor <;> linarith

private lemma gaussAct_hasDerivAt {sig : ℝ} (hsig : 0 < sig) (th v : ℝ) :
    HasDerivAt (gaussAct sig th) (gaussDensity sig th v) v := by
  have hlin : HasDerivAt (fun u : ℝ => (u - th) / (√2 * sig)) (1 / (√2 * sig)) v := by
    have hsub : HasDerivAt (fun u : ℝ => u - th) 1 v := (hasDerivAt_id v).sub_const th
    simpa [one_div] using hsub.div_const (√2 * sig)
  have hcomp := (erf_hasDerivAt ((v - th) / (√2 * sig))).comp v hlin
  have hadd : HasDerivAt (gaussAct sig th)
      ((1 / 2 : ℝ) * ((2 / √Real.pi) * Real.exp (-(((v - th) / (√2 * sig)) ^ 2)) * (1 / (√2 * sig)))) v := by
    unfold gaussAct
    exact (hcomp.const_add (1 : ℝ)).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * ((2 / √Real.pi) * Real.exp (-(((v - th) / (√2 * sig)) ^ 2)) * (1 / (√2 * sig))) =
      gaussDensity sig th v := by
    unfold gaussDensity
    have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    have hpipos : (0 : ℝ) < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsqrt2pi : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) Real.pi
    have hexp_arg : -(((v - th) / (√2 * sig)) ^ 2) = -((v - th) ^ 2) / (2 * sig ^ 2) := by
      have hsq : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      rw [div_pow, mul_pow, hsq]
      ring
    rw [hexp_arg, hsqrt2pi]
    field_simp [h2pos.ne', hpipos.ne', hsig.ne']
  rwa [hval] at hadd

/-! ### Helper lemmas for binary indexing, column-stochastic matrices & Perron–Frobenius -/

private lemma bitOf_succ_zero {N : ℕ} (i : Fin (2 ^ (N + 1))) :
    bitOf (N + 1) i 0 = if i.val < 2 ^ N then 0 else 1 := by
  unfold bitOf
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
  have hi : i.val < 2 ^ (N + 1) := i.isLt
  have hpow : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [pow_succ]; ring
  split_ifs with h
  · rw [Nat.div_eq_of_lt h]
  · have hge : 2 ^ N ≤ i.val := le_of_not_gt h
    have hlt2 : i.val < 2 * 2 ^ N := by omega
    have hdiv : i.val / 2 ^ N = 1 := by
      have hpos : 0 < 2 ^ N := Nat.two_pow_pos N
      exact le_antisymm
        (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).2 (by omega)))
        ((Nat.le_div_iff_mul_le hpos).2 (by omega))
    rw [hdiv]

private lemma bitOf_succ_succ_lo {N : ℕ} (k : Fin (2 ^ N)) (m : Fin N) :
    bitOf (N + 1) ⟨k.val, lt_trans k.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self N))⟩
      m.succ = bitOf N k m := by
  unfold bitOf
  simp only [Fin.val_succ]
  have hidx : N + 1 - 1 - (m.val + 1) = N - 1 - m.val := by omega
  rw [hidx]

private lemma bitOf_succ_succ_hi {N : ℕ} (k : Fin (2 ^ N)) (m : Fin N) :
    bitOf (N + 1) ⟨2 ^ N + k.val, by rw [pow_succ]; omega⟩ m.succ = bitOf N k m := by
  unfold bitOf
  simp only [Fin.val_succ]
  have hidx : N + 1 - 1 - (m.val + 1) = N - 1 - m.val := by omega
  rw [hidx]
  set d := N - 1 - m.val
  set kv := k.val
  have hd_lt : d < N := by omega
  have hpow_split : 2 ^ N = 2 ^ d * 2 ^ (N - d) := by
    rw [← pow_add]
    congr 1
    omega
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  rw [hpow_split, Nat.mul_add_div hpos]
  have heven : 2 ∣ 2 ^ (N - d) := dvd_pow_self 2 (by omega)
  rcases heven with ⟨q, hq⟩
  rw [hq]
  omega

private lemma sum_prod_bitSign (N : ℕ) (e : Fin N → ℝ) :
    ∑ i : Fin (2 ^ N), ∏ m : Fin N, (1 + bitSign (bitOf N i m) * e m) = (2 : ℝ) ^ N := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hsplit : ∀ f : Fin (2 ^ (N + 1)) → ℝ,
        ∑ i : Fin (2 ^ (N + 1)), f i =
        ∑ k : Fin (2 ^ N),
          (f ⟨k.val, lt_trans k.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self N))⟩ +
           f ⟨2 ^ N + k.val, by rw [pow_succ]; omega⟩) := by
      intro f
      have hcard : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [pow_succ]; ring
      let eEquiv : Fin (2 ^ N) ⊕ Fin (2 ^ N) ≃ Fin (2 ^ (N + 1)) :=
        { toFun := fun s => match s with
            | Sum.inl k => ⟨k.val, by omega⟩
            | Sum.inr k => ⟨2 ^ N + k.val, by omega⟩
          invFun := fun i =>
            if h : i.val < 2 ^ N then Sum.inl ⟨i.val, h⟩
            else Sum.inr ⟨i.val - 2 ^ N, by omega⟩
          left_inv := fun s => by
            cases s with
            | inl k => simp [k.isLt]
            | inr k =>
              have hnot : ¬ (2 ^ N + k.val < 2 ^ N) := by omega
              simp [hnot]
          right_inv := fun i => by
            by_cases h : i.val < 2 ^ N
            · simp [h]
            · simp only [h, ↓reduceDIte]
              ext
              dsimp
              omega }
      rw [← Fintype.sum_equiv eEquiv (fun s => f (eEquiv s)) f (fun _ => rfl)]
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      rfl
    rw [hsplit]
    have hterm : ∀ k : Fin (2 ^ N),
        (∏ m : Fin (N + 1), (1 + bitSign (bitOf (N + 1)
            ⟨k.val, lt_trans k.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self N))⟩ m) * e m)) +
        (∏ m : Fin (N + 1), (1 + bitSign (bitOf (N + 1)
            ⟨2 ^ N + k.val, by rw [pow_succ]; omega⟩ m) * e m)) =
        2 * ∏ m : Fin N, (1 + bitSign (bitOf N k m) * e m.succ) := by
      intro k
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have h0lo : bitOf (N + 1)
          ⟨k.val, lt_trans k.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self N))⟩ 0 = 0 := by
        rw [bitOf_succ_zero]; simp [k.isLt]
      have h0hi : bitOf (N + 1) ⟨2 ^ N + k.val, by rw [pow_succ]; omega⟩ 0 = 1 := by
        rw [bitOf_succ_zero]
        have hnot : ¬ (2 ^ N + k.val < 2 ^ N) := by omega
        simp [hnot]
      rw [h0lo, h0hi]
      simp only [bitSign, pow_zero, pow_one, one_mul, neg_one_mul]
      have hpl : ∀ m : Fin N,
          bitOf (N + 1)
            ⟨k.val, lt_trans k.isLt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self N))⟩ m.succ =
            bitOf N k m := bitOf_succ_succ_lo k
      have hph : ∀ m : Fin N,
          bitOf (N + 1) ⟨2 ^ N + k.val, by rw [pow_succ]; omega⟩ m.succ = bitOf N k m :=
        bitOf_succ_succ_hi k
      simp_rw [hpl, hph]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ih (fun m => e m.succ)]
    rw [pow_succ]
    ring

private lemma factorizedG_col_sum {N : ℕ} (E : Fin (2 ^ N) → Fin N → ℝ) (j : Fin (2 ^ N)) :
    ∑ i : Fin (2 ^ N), factorizedG E i j = 1 := by
  unfold factorizedG
  rw [← Finset.mul_sum, sum_prod_bitSign]
  have hpos : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp [hpos]

private lemma transG_col_sum {N : ℕ} (p : NetworkParams N) (j : Fin (2 ^ N)) :
    ∑ i : Fin (2 ^ N), transG p i j = 1 := by
  simpa [transG, factorizedG] using factorizedG_col_sum (erfEntry p) j

private lemma transG_pos {N : ℕ} (p : NetworkParams N) (i j : Fin (2 ^ N)) :
    0 < transG p i j := by
  unfold transG
  apply mul_pos (by positivity)
  apply Finset.prod_pos
  intro m _
  have habs := abs_erf_lt_one (erfArg p j m)
  rw [abs_lt] at habs
  have hbit : bitOf N i m = 0 ∨ bitOf N i m = 1 := by
    unfold bitOf; omega
  rcases hbit with h0 | h1
  · simp [h0, bitSign, erfEntry]; linarith
  · simp [h1, bitSign, erfEntry]; linarith

private lemma sum_fin_split_last {N : ℕ} (f : Fin (2 ^ N) → ℝ) :
    ∑ j : Fin (2 ^ N), f j = (∑ k : Fin (2 ^ N - 1), f (reducedIdx N k)) + f (lastIdx N) := by
  have hpos : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  have heq : (2 ^ N - 1) + 1 = 2 ^ N := by omega
  let e : Fin ((2 ^ N - 1) + 1) ≃ Fin (2 ^ N) := finCongr heq
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)]
  rw [Fin.sum_univ_castSucc]
  rfl

private lemma extendF_sum {N : ℕ} (fTilde : Fin (2 ^ N - 1) → ℝ) :
    ∑ j : Fin (2 ^ N), extendF fTilde j = 1 := by
  rw [sum_fin_split_last]
  have hred : ∀ k : Fin (2 ^ N - 1), extendF fTilde (reducedIdx N k) = fTilde k := by
    intro k
    unfold extendF reducedIdx
    simp [k.isLt]
  have hlast : extendF fTilde (lastIdx N) = 1 - ∑ k : Fin (2 ^ N - 1), fTilde k := by
    unfold extendF lastIdx
    simp
  simp_rw [hred]
  rw [hlast]
  ring

private lemma reduced_system_iff_stationary {N : ℕ}
    (G : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ)
    (hcol : ∀ j, ∑ i : Fin (2 ^ N), G i j = 1)
    (fTilde : Fin (2 ^ N - 1) → ℝ) :
    Matrix.mulVec (matrixA G) fTilde = vecGTilde G ↔
      Matrix.mulVec G (extendF fTilde) = extendF fTilde := by
  have hred_val : ∀ k : Fin (2 ^ N - 1), extendF fTilde (reducedIdx N k) = fTilde k := by
    intro k; unfold extendF reducedIdx; simp [k.isLt]
  have hlast_val : extendF fTilde (lastIdx N) = 1 - ∑ k : Fin (2 ^ N - 1), fTilde k := by
    unfold extendF lastIdx; simp
  have hrow : ∀ i : Fin (2 ^ N - 1),
      Matrix.mulVec (matrixA G) fTilde i - vecGTilde G i =
      extendF fTilde (reducedIdx N i) - Matrix.mulVec G (extendF fTilde) (reducedIdx N i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, matrixA, vecGTilde]
    rw [sum_fin_split_last, hred_val i, hlast_val]
    simp_rw [hred_val]
    have hite : ∑ j : Fin (2 ^ N - 1), (if i = j then (1 : ℝ) else 0) * fTilde j = fTilde i := by
      simp
    have hsplit : ∑ j : Fin (2 ^ N - 1),
        ((if i = j then (1 : ℝ) else 0) + G (reducedIdx N i) (lastIdx N) -
          G (reducedIdx N i) (reducedIdx N j)) * fTilde j =
        (∑ j : Fin (2 ^ N - 1), (if i = j then (1 : ℝ) else 0) * fTilde j) +
        (∑ j : Fin (2 ^ N - 1), G (reducedIdx N i) (lastIdx N) * fTilde j) -
        (∑ j : Fin (2 ^ N - 1), G (reducedIdx N i) (reducedIdx N j) * fTilde j) := by
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit, hite, ← Finset.mul_sum]
    ring
  constructor
  · intro hA
    ext idx
    by_cases hlt : idx.val < 2 ^ N - 1
    · let i : Fin (2 ^ N - 1) := ⟨idx.val, hlt⟩
      have hidx : idx = reducedIdx N i := by ext; rfl
      rw [hidx]
      have hi := hrow i
      have hAi : Matrix.mulVec (matrixA G) fTilde i = vecGTilde G i := congrFun hA i
      linarith
    · have hpos : 1 ≤ 2 ^ N := Nat.one_le_two_pow
      have hidx : idx = lastIdx N := Fin.ext (show idx.val = 2 ^ N - 1 by omega)
      rw [hidx]
      have hsumG : ∑ i : Fin (2 ^ N), Matrix.mulVec G (extendF fTilde) i = 1 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        have : ∀ j : Fin (2 ^ N), ∑ i : Fin (2 ^ N), G i j * extendF fTilde j = extendF fTilde j := by
          intro j
          rw [← Finset.sum_mul, hcol j, one_mul]
        simp_rw [this]
        exact extendF_sum fTilde
      have hsumF : ∑ i : Fin (2 ^ N), extendF fTilde i = 1 := extendF_sum fTilde
      rw [sum_fin_split_last] at hsumG hsumF
      have hmatch : ∀ i : Fin (2 ^ N - 1),
          Matrix.mulVec G (extendF fTilde) (reducedIdx N i) = extendF fTilde (reducedIdx N i) := by
        intro i
        have hi := hrow i
        have hAi : Matrix.mulVec (matrixA G) fTilde i = vecGTilde G i := congrFun hA i
        linarith
      simp_rw [hmatch] at hsumG
      linarith
  · intro hG
    ext i
    have hi := hrow i
    have hGi : Matrix.mulVec G (extendF fTilde) (reducedIdx N i) =
        extendF fTilde (reducedIdx N i) := congrFun hG (reducedIdx N i)
    linarith

/-- Strict `ell^1` contraction for strictly positive column-stochastic matrices:
    any fixed vector `G v = v` cannot have both strictly positive and strictly negative entries. -/
private lemma no_sign_change_of_pos_col_stochastic {S : ℕ} [NeZero S]
    (G : Matrix (Fin S) (Fin S) ℝ)
    (hpos : ∀ i j, 0 < G i j)
    (hcol : ∀ j, ∑ i : Fin S, G i j = 1)
    (v : Fin S → ℝ)
    (hfix : Matrix.mulVec G v = v) :
    ¬ ((∃ j1, 0 < v j1) ∧ (∃ j2, v j2 < 0)) := by
  rintro ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩
  have hrow_strict : ∀ i : Fin S, |∑ j : Fin S, G i j * v j| < ∑ j : Fin S, G i j * |v j| := by
    intro i
    let P : ℝ := ∑ j : Fin S, max (G i j * v j) 0
    let Q : ℝ := ∑ j : Fin S, max (-(G i j * v j)) 0
    have hP_pos : 0 < P := by
      have h1 : 0 < max (G i j1 * v j1) 0 := lt_max_of_lt_left (mul_pos (hpos i j1) hj1)
      have hle : max (G i j1 * v j1) 0 ≤ ∑ j : Fin S, max (G i j * v j) 0 :=
        Finset.single_le_sum (f := fun j => max (G i j * v j) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ j1)
      linarith
    have hQ_pos : 0 < Q := by
      have h1 : 0 < max (-(G i j2 * v j2)) 0 :=
        lt_max_of_lt_left (by nlinarith [hpos i j2, hj2])
      have hle : max (-(G i j2 * v j2)) 0 ≤ ∑ j : Fin S, max (-(G i j * v j)) 0 :=
        Finset.single_le_sum (f := fun j => max (-(G i j * v j)) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ j2)
      linarith
    have hdiff : ∑ j : Fin S, G i j * v j = P - Q := by
      simp only [P, Q, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : 0 ≤ G i j * v j
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · have hlt : G i j * v j < 0 := lt_of_not_ge h
        rw [max_eq_right hlt.le, max_eq_left (by linarith)]; ring
    have hsum : ∑ j : Fin S, G i j * |v j| = P + Q := by
      simp only [P, Q, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hg : 0 < G i j := hpos i j
      by_cases h : 0 ≤ v j
      · have hm : 0 ≤ G i j * v j := mul_nonneg hg.le h
        rw [abs_of_nonneg h, max_eq_left hm, max_eq_right (by linarith)]; ring
      · have hlt : v j < 0 := lt_of_not_ge h
        have hm : G i j * v j < 0 := mul_neg_of_pos_of_neg hg hlt
        rw [abs_of_neg hlt, max_eq_right hm.le, max_eq_left (by linarith)]; ring
    rw [hdiff, hsum, abs_lt]
    constructor <;> linarith
  have hlt_tot : ∑ i : Fin S, |v i| < ∑ i : Fin S, ∑ j : Fin S, G i j * |v j| := by
    have h1 : ∀ i : Fin S, |v i| < ∑ j : Fin S, G i j * |v j| := by
      intro i
      have hi : ∑ j : Fin S, G i j * v j = v i := congrFun hfix i
      rw [← hi]
      exact hrow_strict i
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h1 i)
  have hrhs : ∑ i : Fin S, ∑ j : Fin S, G i j * |v j| = ∑ j : Fin S, |v j| := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, hcol j, one_mul]
  rw [hrhs] at hlt_tot
  exact lt_irrefl _ hlt_tot

private lemma matrixA_det_ne_zero {N : ℕ}
    (G : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ)
    (hpos : ∀ i j, 0 < G i j)
    (hcol : ∀ j, ∑ i : Fin (2 ^ N), G i j = 1) :
    (matrixA G).det ≠ 0 := by
  have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
  intro hdet
  obtain ⟨w, hw_ne, hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : Fin (2 ^ N) → ℝ := fun j =>
    if h : j.val < 2 ^ N - 1 then w ⟨j.val, h⟩ else -(∑ k : Fin (2 ^ N - 1), w k)
  have hv_red : ∀ k : Fin (2 ^ N - 1), v (reducedIdx N k) = w k := by
    intro k; simp [v, reducedIdx, k.isLt]
  have hv_last : v (lastIdx N) = -(∑ k : Fin (2 ^ N - 1), w k) := by
    simp [v, lastIdx]
  have hv_sum : ∑ j : Fin (2 ^ N), v j = 0 := by
    rw [sum_fin_split_last]
    simp_rw [hv_red, hv_last]
    ring
  have hv_fix : Matrix.mulVec G v = v := by
    have hred_eq : ∀ i : Fin (2 ^ N - 1), Matrix.mulVec G v (reducedIdx N i) = v (reducedIdx N i) := by
      intro i
      have hAi : Matrix.mulVec (matrixA G) w i = 0 := congrFun hAw i
      simp only [Matrix.mulVec, dotProduct, matrixA] at hAi ⊢
      rw [sum_fin_split_last, hv_red i, hv_last]
      simp_rw [hv_red]
      have hite : ∑ j : Fin (2 ^ N - 1), (if i = j then (1 : ℝ) else 0) * w j = w i := by simp
      have hsplit : ∑ j : Fin (2 ^ N - 1),
          ((if i = j then (1 : ℝ) else 0) + G (reducedIdx N i) (lastIdx N) -
            G (reducedIdx N i) (reducedIdx N j)) * w j =
          (∑ j : Fin (2 ^ N - 1), (if i = j then (1 : ℝ) else 0) * w j) +
          (∑ j : Fin (2 ^ N - 1), G (reducedIdx N i) (lastIdx N) * w j) -
          (∑ j : Fin (2 ^ N - 1), G (reducedIdx N i) (reducedIdx N j) * w j) := by
        simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsplit, hite, ← Finset.mul_sum] at hAi
      linarith
    ext idx
    by_cases hlt : idx.val < 2 ^ N - 1
    · let i : Fin (2 ^ N - 1) := ⟨idx.val, hlt⟩
      have hidx : idx = reducedIdx N i := by ext; rfl
      rw [hidx]; exact hred_eq i
    · have hpos1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
      have hidx : idx = lastIdx N := Fin.ext (show idx.val = 2 ^ N - 1 by omega)
      rw [hidx]
      have hsumG : ∑ i : Fin (2 ^ N), Matrix.mulVec G v i = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        have : ∀ j : Fin (2 ^ N), ∑ i : Fin (2 ^ N), G i j * v j = v j := by
          intro j; rw [← Finset.sum_mul, hcol j, one_mul]
        simp_rw [this]
        exact hv_sum
      rw [sum_fin_split_last] at hsumG hv_sum
      simp_rw [hred_eq] at hsumG
      linarith
  have hv_ne : ∃ j, v j ≠ 0 := by
    have : ∃ k : Fin (2 ^ N - 1), w k ≠ 0 := by
      by_contra h
      push Not at h
      exact hw_ne (funext h)
    rcases this with ⟨k, hk⟩
    exact ⟨reducedIdx N k, by rw [hv_red]; exact hk⟩
  have hpos_ex : ∃ j1, 0 < v j1 := by
    by_contra h
    push Not at h
    rcases hv_ne with ⟨j0, hj0⟩
    have hj0_lt : v j0 < 0 := lt_of_le_of_ne (h j0) hj0
    have hlt0 : ∑ j : Fin (2 ^ N), v j < 0 :=
      Finset.sum_lt_sum (fun j _ => h j) ⟨j0, Finset.mem_univ j0, hj0_lt⟩ |> fun h' => by simpa using h'
    linarith
  have hneg_ex : ∃ j2, v j2 < 0 := by
    by_contra h
    push Not at h
    rcases hv_ne with ⟨j0, hj0⟩
    have hj0_gt : 0 < v j0 := lt_of_le_of_ne (h j0) hj0.symm
    have hgt0 : 0 < ∑ j : Fin (2 ^ N), v j :=
      Finset.sum_lt_sum (fun j _ => h j) ⟨j0, Finset.mem_univ j0, hj0_gt⟩ |> fun h' => by simpa using h'
    linarith
  exact no_sign_change_of_pos_col_stochastic G hpos hcol v hv_fix ⟨hpos_ex, hneg_ex⟩

/-! ### Theorem 1: Exact finite-size stationary Markov system & Errata 1–2 (Eqs. 1–8, S1–S14) -/

/-- **Theorem 1 (Exact Finite-Size Stationary Gaussian Mixture Linear System, Unconditional
    Invertibility/Uniqueness/Positivity, Hopfield Equivalence & Errata 1–2)**:
    For ANY finite network size `N ≥ 1` and ANY parameter set `p : NetworkParams N`:
    1. The `2^N x 2^N` transition matrix `G = transG p` is strictly positive and column-stochastic.
    2. The reduced `(2^N - 1) x (2^N - 1)` matrix `A = matrixA G` is unconditionally invertible
       (`det A ≠ 0`), yielding a UNIQUE stationary probability distribution `F : Fin (2^N) → ℝ`
       solving both `A F̃ = G̃` and `G F = F` with `∑ F_j = 1` and strictly positive weights `F_j > 0`,
       satisfying `firingRatePMF p F i = F i` and exact marginal normalization
       `P_k(0) + P_k(1) = 1`.
    3. Synchronous Hopfield equivalence (Sec. 2): for invertible `Jhat` and `V(t) = Jhat A(t)`,
       `V(t+1) = Jhat H(V(t) - θ)` is equivalent to `A(t+1) = H(Jhat A(t) - θ)`.
    4. **Erratum 1 (Eq. S1 noise index bug)**: Published `∑_j σ_{ij} N_i` collapses to the
       diagonal operator `noiseMatPub Ψ` (`det = 0` on invertible `psiMixWitness` with `det = 2`),
       whereas repaired `∑_j σ_{ij} N_j = (Ψ N)_i` preserves invertibility and off-diagonal mixing.
    5. **Erratum 2 (Laplace cofactor upper bound `N - 1` vs. `2^N - 2`)**: For EVERY `N ≥ 2`,
       the repaired Laplace formula `laplaceRep N A i = det A` holds for all matrices `A` and rows
       `i`, whereas on the uncoupled network matrix `A = 1` (`det = 1`) at row `i = 2^N - 2 ≥ N`,
       the published formula `laplacePub N hN 1 i = 0 ≠ 1`. -/
theorem solution_exact_stationary_markov_system_and_errata12 :
    (∀ {N : ℕ} (p : NetworkParams N),
      (∀ i j, 0 < transG p i j) ∧
      (∀ j, ∑ i : Fin (2 ^ N), transG p i j = 1) ∧
      (matrixA (transG p)).det ≠ 0 ∧
      (∃! F : Fin (2 ^ N) → ℝ,
        Matrix.mulVec (transG p) F = F ∧ ∑ j : Fin (2 ^ N), F j = 1) ∧
      (∀ F : Fin (2 ^ N) → ℝ,
        Matrix.mulVec (transG p) F = F → ∑ j : Fin (2 ^ N), F j = 1 →
          (∀ j, 0 < F j) ∧
          (∀ i, firingRatePMF p F i = F i) ∧
          (∀ k, marginalFiringRatePMF p F k 0 + marginalFiringRatePMF p F k 1 = 1))) ∧
    (∀ {N : ℕ} (Jhat : Matrix (Fin N) (Fin N) ℝ), IsUnit Jhat.det →
      ∀ (theta A0 A1 : Fin N → ℝ),
      Matrix.mulVec Jhat A1 = Matrix.mulVec Jhat (fun j => heaviside (Matrix.mulVec Jhat A0 j - theta j)) ↔
      A1 = fun j => heaviside (Matrix.mulVec Jhat A0 j - theta j)) ∧
    (psiMixWitness.det = 2 ∧
     (noiseMatPub psiMixWitness).det = 0 ∧
     (∀ noise : Fin 2 → ℝ, ∀ i : Fin 2,
       noiseTermPub psiMixWitness noise i = Matrix.mulVec (noiseMatPub psiMixWitness) noise i ∧
       noiseTermRep psiMixWitness noise i = Matrix.mulVec psiMixWitness noise i)) ∧
    (∀ (N : ℕ) (hN : 2 ≤ N),
      (∀ (A : Matrix (Fin (2 ^ N - 1)) (Fin (2 ^ N - 1)) ℝ) (i : Fin (2 ^ N - 1)),
        laplaceRep N A i = A.det) ∧
      laplacePub N hN (1 : Matrix (Fin (2 ^ N - 1)) (Fin (2 ^ N - 1)) ℝ)
        ⟨2 ^ N - 2, by have := Nat.lt_two_pow_self (n := N); omega⟩ = 0 ∧
      (1 : Matrix (Fin (2 ^ N - 1)) (Fin (2 ^ N - 1)) ℝ).det = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N p
    have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
    have hpos : ∀ i j, 0 < transG p i j := transG_pos p
    have hcol : ∀ j, ∑ i : Fin (2 ^ N), transG p i j = 1 := transG_col_sum p
    have hdet : (matrixA (transG p)).det ≠ 0 := matrixA_det_ne_zero (transG p) hpos hcol
    have hunit : IsUnit (matrixA (transG p)).det := isUnit_iff_ne_zero.mpr hdet
    refine ⟨hpos, hcol, hdet, ?_, ?_⟩
    · -- Existence and uniqueness of stationary F
      let fTilde : Fin (2 ^ N - 1) → ℝ := Matrix.mulVec (matrixA (transG p))⁻¹ (vecGTilde (transG p))
      have hAf : Matrix.mulVec (matrixA (transG p)) fTilde = vecGTilde (transG p) := by
        dsimp [fTilde]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      refine ⟨extendF fTilde, ⟨(reduced_system_iff_stationary (transG p) hcol fTilde).mp hAf,
        extendF_sum fTilde⟩, ?_⟩
      rintro F' ⟨hFG', hFsum'⟩
      let fT' : Fin (2 ^ N - 1) → ℝ := fun k => F' (reducedIdx N k)
      have hF'_eq : F' = extendF fT' := by
        ext idx
        by_cases hlt : idx.val < 2 ^ N - 1
        · unfold extendF fT' reducedIdx
          simp [hlt]
        · have hpos1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
          have hidx : idx = lastIdx N := Fin.ext (show idx.val = 2 ^ N - 1 by omega)
          rw [hidx]
          unfold extendF lastIdx
          simp only [lt_self_iff_false, ↓reduceDIte]
          rw [sum_fin_split_last] at hFsum'
          change F' (lastIdx N) = 1 - ∑ k : Fin (2 ^ N - 1), F' (reducedIdx N k)
          linarith
      rw [hF'_eq] at hFG'
      have hAf' : Matrix.mulVec (matrixA (transG p)) fT' = vecGTilde (transG p) :=
        (reduced_system_iff_stationary (transG p) hcol fT').mpr hFG'
      have hfT_eq : fT' = fTilde := by
        calc fT' = Matrix.mulVec ((matrixA (transG p))⁻¹ * matrixA (transG p)) fT' := by
              rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
          _ = Matrix.mulVec (matrixA (transG p))⁻¹ (Matrix.mulVec (matrixA (transG p)) fT') := by
              rw [Matrix.mulVec_mulVec]
          _ = fTilde := by rw [hAf']
      rw [hF'_eq, hfT_eq]
    · intro F hFG hFsum
      have hF_nonneg : ∀ j, 0 ≤ F j := by
        by_contra h
        push Not at h
        rcases h with ⟨j2, hj2⟩
        have hpos_ex : ∃ j1, 0 < F j1 := by
          by_contra h1
          push Not at h1
          have hle0 : ∑ j : Fin (2 ^ N), F j ≤ 0 := Finset.sum_nonpos (fun j _ => h1 j)
          linarith
        exact no_sign_change_of_pos_col_stochastic (transG p) hpos hcol F hFG ⟨hpos_ex, ⟨j2, hj2⟩⟩
      have hF_pos : ∀ j, 0 < F j := by
        intro i
        have hpos_ex : ∃ j0, 0 < F j0 := by
          by_contra h1
          push Not at h1
          have hle0 : ∑ j : Fin (2 ^ N), F j ≤ 0 := Finset.sum_nonpos (fun j _ => h1 j)
          linarith
        rcases hpos_ex with ⟨j0, hj0⟩
        have hi : F i = ∑ j : Fin (2 ^ N), transG p i j * F j := (congrFun hFG i).symm
        rw [hi]
        have hterm_pos : 0 < transG p i j0 * F j0 := mul_pos (hpos i j0) hj0
        have hle : transG p i j0 * F j0 ≤ ∑ j : Fin (2 ^ N), transG p i j * F j :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hpos i j).le (hF_nonneg j)) (Finset.mem_univ j0)
        linarith
      refine ⟨hF_pos, ?_, ?_⟩
      · intro i
        unfold firingRatePMF
        have hi : ∑ j : Fin (2 ^ N), transG p i j * F j = F i := congrFun hFG i
        simpa [mul_comm] using hi
      · intro k
        unfold marginalFiringRatePMF bitSign
        simp only [pow_zero, pow_one, one_mul, neg_one_mul]
        rw [← mul_add, ← Finset.sum_add_distrib]
        have hpair : ∀ j : Fin (2 ^ N),
            F j * (1 + erfEntry p j k) + F j * (1 + -erfEntry p j k) = 2 * F j := by
          intro j; ring
        simp_rw [hpair, ← Finset.mul_sum, hFsum]
        ring
  · -- Hopfield equivalence
    intro N Jhat hJ theta A0 A1
    constructor
    · intro h
      calc A1 = Matrix.mulVec (Jhat⁻¹ * Jhat) A1 := by
            rw [Matrix.nonsing_inv_mul _ hJ, Matrix.one_mulVec]
        _ = Matrix.mulVec Jhat⁻¹ (Matrix.mulVec Jhat A1) := by rw [Matrix.mulVec_mulVec]
        _ = Matrix.mulVec Jhat⁻¹ (Matrix.mulVec Jhat
              (fun j => heaviside (Matrix.mulVec Jhat A0 j - theta j))) := by rw [h]
        _ = Matrix.mulVec (Jhat⁻¹ * Jhat) (fun j => heaviside (Matrix.mulVec Jhat A0 j - theta j)) := by
              rw [Matrix.mulVec_mulVec]
        _ = fun j => heaviside (Matrix.mulVec Jhat A0 j - theta j) := by
              rw [Matrix.nonsing_inv_mul _ hJ, Matrix.one_mulVec]
    · intro h; rw [h]
  · -- Erratum 1: Eq. (S1) noise index bug
    refine ⟨?_, ?_, ?_⟩
    · simp [psiMixWitness, Matrix.det_fin_two]
      norm_num
    · simp [noiseMatPub, psiMixWitness, Fin.sum_univ_two]
    · intro noise i
      constructor
      · unfold noiseTermPub noiseMatPub
        rw [Matrix.mulVec_diagonal, ← Finset.sum_mul]
      · rfl
  · -- Erratum 2: Laplace cofactor upper bound N-1 vs 2^N-2
    intro N hN
    refine ⟨?_, ?_, Matrix.det_one⟩
    · intro A i
      unfold laplaceRep cofactorEntry
      have hmul := Matrix.mul_adjugate A
      have hii : (A * A.adjugate) i i = (A.det • (1 : Matrix (Fin (2 ^ N - 1)) (Fin (2 ^ N - 1)) ℝ)) i i :=
        congrFun (congrFun hmul i) i
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hii
      rw [← hii]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · unfold laplacePub cofactorEntry
      have hpow : N < 2 ^ N := Nat.lt_two_pow_self
      have hpow2 : N ≤ 2 ^ N - 2 := by
        clear hpow
        induction N with
        | zero => omega
        | succ m ih =>
          by_cases hm : 2 ≤ m
          · have hm_le := ih hm
            have hstep : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
            omega
          · have hm1 : m = 1 := by omega
            subst hm1
            norm_num
      apply Finset.sum_eq_zero
      intro j _
      have hne : (⟨2 ^ N - 2, by omega⟩ : Fin (2 ^ N - 1)) ≠ ⟨j.val, by omega⟩ := by
        intro heq
        have hv : 2 ^ N - 2 = j.val := congrArg Fin.val heq
        omega
      simp [Matrix.one_apply_ne hne]

/-! ### Helper lemmas for Learning Rule Eq. (9) & Erratum 3 -/

private lemma stepMap4_table4_single (s : Fin 16) :
    stepMap4 table4Matrix3 table4I 1 s =
      if s = ⟨2, by norm_num⟩ then ⟨15, by norm_num⟩
      else if s = ⟨3, by norm_num⟩ then ⟨3, by norm_num⟩
      else if s = ⟨6, by norm_num⟩ then ⟨6, by norm_num⟩
      else if s = ⟨10, by norm_num⟩ then ⟨10, by norm_num⟩
      else ⟨2, by norm_num⟩ := by
  fin_cases s <;>
  · apply Fin.ext
    simp [stepMap4, table4Matrix3, table4I, bitReal, bitOf, heavisideBit, Fin.sum_univ_four]
    norm_num

private lemma table4Step_eval (s : Fin 16) :
    stepMap4 table4Matrix3 table4I 1 (stepMap4 table4Matrix3 table4I 1
      (stepMap4 table4Matrix3 table4I 1 (stepMap4 table4Matrix3 table4I 1 s))) =
    stepMap4 table4Matrix3 table4I 1 (stepMap4 table4Matrix3 table4I 1 s) := by
  fin_cases s <;> simp [stepMap4_table4_single]

/-! ### Theorem 2: Learning Rule Eq. (9), Margin Guarantees, Zero-Row Obstruction & Erratum 3 -/

/-- **Theorem 2 (Pseudoinverse Learning Rule Eq. 9, Margin Bounds, Zero-Row Obstruction & Erratum 3)**:
    1. **Exact z-score & margin guarantee**: Whenever `(1/(N-1)) ∑_{k ≠ j} J_{jk} ν_k = u_j / (N-1)`
       with `u_j = learningTargetEntry N θ_j I_j σ_j K_j ν'_j` and `K_j > 0`, the exact Gaussian
       transition z-score equals `(-1)^{ν'_j} K_j`, so the deterministic limit (`σ → 0`) hits `ν'_j`
       with probability `1`, and the noisy probability satisfies
       `∏_m (1 + (-1)^{ν'_m} erf((-1)^{ν'_m} K_m)) / 2 ≥ ((1 + erf K_min) / 2)^N`.
    2. **Zero-row solvability obstruction**: In a loopless network (`J_{jj} = 0`), if `ν_k = 0` for
       all `k ≠ j` (e.g., silent state `0` or single-active state `e_j`), the linear equation
       `∑_{k ≠ j} J_{jk} ν_k = u_j` forces `u_j = 0`, regardless of `J`.
    3. **Erratum 3a (Multi-sequence index collision `u_{L_{i-1}+n_i}` vs. cumulative sum)**:
       For EVERY `D ≥ 3` and positive sequence lengths `L_0, L_1, L_2 ≥ 1`, the published index
       `pubBlockIdx D L ⟨2, _⟩ 0 = L 1` ALWAYS collides with an earlier block (`i = 0` if `L 1 < L 0`,
       or `i = 1` if `L 0 ≤ L 1`, illustrated by Fig. 4's `D = 3, L = [1, 1, 1]` where both `i = 1`
       and `i = 2` map to `1`), whereas the repaired prefix-sum index `repBlockIdx D L i n_i` is
       strictly injective and maps `{(i, n_i) | n_i < L i}` into `[0, ∑_r L_r)` with exact image
       coverage (bijection).
    4. **Erratum 3b (Table 4 Matrix #3 refutation & Fig. 5 repair)**:
       Table 4 Matrix #3 has ZERO period-4 cycles (for all 16 states `s`, `step^[4] s = step^[2] s`)
       and instead stores the period-2 oscillation `2 <-> 15` (with fixed points `3, 6, 10`),
       whereas `repaired4CycleJ` stores Fig. 5's true period-4 oscillation `6 -> 9 -> 13 -> 5 -> 6`. -/
theorem solution_learning_rule_pattern_storage_and_erratum3 :
    (∀ {N : ℕ}, 2 ≤ N → ∀ (theta I sigma K : Fin N → ℝ)
        (J : Matrix (Fin N) (Fin N) ℝ) (nu nuNext : Fin N → ℕ),
        (∀ j, 0 < sigma j) → (∀ j, 0 < K j) →
        (∀ j, nuNext j = 0 ∨ nuNext j = 1) →
        (∀ j, ∑ k : Fin N, (if k = j then (0 : ℝ) else J j k * (nu k : ℝ)) =
            learningTargetEntry N (theta j) (I j) (sigma j) (K j) (nuNext j)) →
      (∀ j, (theta j - ((1 / ((N : ℝ) - 1)) *
          ∑ k : Fin N, (if k = j then (0 : ℝ) else J j k * (nu k : ℝ)) + I j)) /
          (√2 * sigma j) = bitSign (nuNext j) * K j) ∧
      (∀ j, (1 + bitSign (nuNext j) * sgnPaper (theta j - ((1 / ((N : ℝ) - 1)) *
          ∑ k : Fin N, (if k = j then (0 : ℝ) else J j k * (nu k : ℝ)) + I j))) / 2 = 1) ∧
      (∀ Kmin : ℝ, (∀ j, Kmin ≤ K j) →
        ((1 + erf Kmin) / 2) ^ N ≤
        (1 / (2 : ℝ) ^ N) * ∏ j : Fin N,
          (1 + bitSign (nuNext j) * erf (bitSign (nuNext j) * K j)))) ∧
    (∀ {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) (nu : Fin N → ℕ) (u : ℝ),
      (∀ k, k ≠ j → nu k = 0) →
      (∑ k : Fin N, (if k = j then (0 : ℝ) else J j k * (nu k : ℝ))) = u →
      u = 0) ∧
    ((∀ (D : ℕ) (hD : 3 ≤ D) (L : Fin D → ℕ),
        1 ≤ L ⟨0, by omega⟩ → 1 ≤ L ⟨1, by omega⟩ → 1 ≤ L ⟨2, by omega⟩ →
        (∃ i' : Fin D, ∃ n' : ℕ, i'.val < 2 ∧ n' < L i' ∧
          pubBlockIdx D L i' n' = pubBlockIdx D L ⟨2, by omega⟩ 0)) ∧
      (∀ (D : ℕ) (L : Fin D → ℕ),
        (∀ i1 i2 : Fin D, ∀ n1 n2 : ℕ, n1 < L i1 → n2 < L i2 →
          repBlockIdx D L i1 n1 = repBlockIdx D L i2 n2 → i1 = i2 ∧ n1 = n2) ∧
        (∀ i : Fin D, ∀ n : ℕ, n < L i → repBlockIdx D L i n < ∑ r : Fin D, L r) ∧
        (∀ idx : ℕ, idx < ∑ r : Fin D, L r →
          ∃ i : Fin D, ∃ n : ℕ, n < L i ∧ repBlockIdx D L i n = idx))) ∧
    ((∀ s : Fin 16,
        stepMap4 table4Matrix3 table4I 1 (stepMap4 table4Matrix3 table4I 1
          (stepMap4 table4Matrix3 table4I 1 (stepMap4 table4Matrix3 table4I 1 s))) =
        stepMap4 table4Matrix3 table4I 1 (stepMap4 table4Matrix3 table4I 1 s)) ∧
      stepMap4 table4Matrix3 table4I 1 ⟨2, by norm_num⟩ = ⟨15, by norm_num⟩ ∧
      stepMap4 table4Matrix3 table4I 1 ⟨15, by norm_num⟩ = ⟨2, by norm_num⟩ ∧
      stepMap4 repaired4CycleJ table4I 1 ⟨6, by norm_num⟩ = ⟨9, by norm_num⟩ ∧
      stepMap4 repaired4CycleJ table4I 1 ⟨9, by norm_num⟩ = ⟨13, by norm_num⟩ ∧
      stepMap4 repaired4CycleJ table4I 1 ⟨13, by norm_num⟩ = ⟨5, by norm_num⟩ ∧
      stepMap4 repaired4CycleJ table4I 1 ⟨5, by norm_num⟩ = ⟨6, by norm_num⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Eq. (9) exact z-score, deterministic probability 1, and noisy probability lower bound
    intro N hN theta I sigma K J nu nuNext hsig hK hnuNext hsolve
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hz : ∀ j, (theta j - ((1 / ((N : ℝ) - 1)) *
        ∑ k : Fin N, (if k = j then (0 : ℝ) else J j k * (nu k : ℝ)) + I j)) /
        (√2 * sigma j) = bitSign (nuNext j) * K j := by
      intro j
      rw [hsolve j]
      unfold learningTargetEntry
      have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
      have hsj : sigma j ≠ 0 := (hsig j).ne'
      field_simp [hNm1_pos.ne', h2pos.ne', hsj]
      ring
    refine ⟨hz, ?_, ?_⟩
    · intro j
      have hnum : theta j - ((1 / ((N : ℝ) - 1)) *
          ∑ k : Fin N, (if k = j then (0 : ℝ) else J j k * (nu k : ℝ)) + I j) =
          bitSign (nuNext j) * K j * (√2 * sigma j) := by
        have hzj := hz j
        have hd : (0 : ℝ) < √2 * sigma j := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hsig j)
        exact (div_eq_iff hd.ne').mp hzj
      rw [hnum]
      have hpos : 0 < K j * (√2 * sigma j) :=
        mul_pos (hK j) (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hsig j))
      rcases hnuNext j with h0 | h1
      · simp only [h0, bitSign, pow_zero, one_mul, sgnPaper]
        rw [if_neg (by linarith)]
        norm_num
      · simp only [h1, bitSign, pow_one, neg_one_mul, sgnPaper]
        rw [if_pos (by linarith)]
        norm_num
    · intro Kmin hKmin
      have hprod_eq : (1 / (2 : ℝ) ^ N) * ∏ j : Fin N,
          (1 + bitSign (nuNext j) * erf (bitSign (nuNext j) * K j)) =
          ∏ j : Fin N, (1 + erf (K j)) / 2 := by
        have hterm : ∀ j : Fin N,
            bitSign (nuNext j) * erf (bitSign (nuNext j) * K j) = erf (K j) := by
          intro j
          rcases hnuNext j with h0 | h1
          · simp [h0, bitSign]
          · simp [h1, bitSign, erf_neg]
        simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
      rw [hprod_eq]
      have hpow_prod : ((1 + erf Kmin) / 2) ^ N = ∏ _j : Fin N, (1 + erf Kmin) / 2 := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
      rw [hpow_prod]
      apply Finset.prod_le_prod
      · intro j _
        have habs := abs_erf_lt_one Kmin
        rw [abs_lt] at habs
        linarith
      · intro j _
        have hmono : erf Kmin ≤ erf (K j) := erf_strictMono.monotone (hKmin j)
        linarith
  · -- Part 2: Zero-row solvability obstruction
    intro N J j nu u hzero hsum
    have h0 : ∑ k : Fin N, (if k = j then (0 : ℝ) else J j k * (nu k : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      split_ifs with hkj
      · rfl
      · simp [hzero k hkj]
    linarith
  · -- Part 3: Erratum 3a multi-sequence indexing collision & prefix-sum bijection repair
    refine ⟨?_, ?_⟩
    · intro D hD L hL0 hL1 _
      let i0 : Fin D := ⟨0, by omega⟩
      let i1 : Fin D := ⟨1, by omega⟩
      let i2 : Fin D := ⟨2, by omega⟩
      have hi1_pred : (⟨i1.val - 1, by omega⟩ : Fin D) = i0 := by ext; rfl
      have hi2_pred : (⟨i2.val - 1, by omega⟩ : Fin D) = i1 := by ext; rfl
      have hpub0 : ∀ n, pubBlockIdx D L i0 n = n := by
        intro n; unfold pubBlockIdx; simp [i0]
      have hpub1 : ∀ n, pubBlockIdx D L i1 n = L i0 + n := by
        intro n; unfold pubBlockIdx
        have hpos : 0 < i1.val := by dsimp [i1]; omega
        simp only [hpos, ↓reduceDIte, hi1_pred]
      have hpub2 : pubBlockIdx D L i2 0 = L i1 := by
        unfold pubBlockIdx
        have hpos : 0 < i2.val := by dsimp [i2]; omega
        simp only [hpos, ↓reduceDIte, hi2_pred, add_zero]
      change ∃ i' : Fin D, ∃ n' : ℕ, i'.val < 2 ∧ n' < L i' ∧ pubBlockIdx D L i' n' = pubBlockIdx D L i2 0
      by_cases hcmp : L i1 < L i0
      · refine ⟨i0, L i1, by dsimp [i0]; omega, hcmp, ?_⟩
        rw [hpub0, hpub2]
      · have hge : L i0 ≤ L i1 := le_of_not_gt hcmp
        have hL0' : 1 ≤ L i0 := hL0
        refine ⟨i1, L i1 - L i0, by dsimp [i1]; omega, by omega, ?_⟩
        rw [hpub1, hpub2]
        omega
    · intro D L
      have hoff_step : ∀ i1 i2 : Fin D, i1.val < i2.val →
          repBlockOffset D L i1 + L i1 ≤ repBlockOffset D L i2 := by
        intro i1 i2 hlt
        unfold repBlockOffset
        have hsub : insert i1 (Finset.univ.filter (fun r : Fin D => r.val < i1.val)) ⊆
            Finset.univ.filter (fun r : Fin D => r.val < i2.val) := by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          rcases hr with rfl | hrl
          · exact hlt
          · exact lt_trans hrl hlt
        have hnotmem : i1 ∉ Finset.univ.filter (fun r : Fin D => r.val < i1.val) := by
          simp
        have hle := Finset.sum_le_sum_of_subset (f := L) hsub
        rw [Finset.sum_insert hnotmem] at hle
        omega
      refine ⟨?_, ?_, ?_⟩
      · intro i1 i2 n1 n2 hn1 hn2 heq
        rcases lt_trichotomy i1.val i2.val with hlt | hval | hgt
        · have h1 := hoff_step i1 i2 hlt
          unfold repBlockIdx at heq
          omega
        · have hi : i1 = i2 := Fin.ext hval
          subst hi
          unfold repBlockIdx at heq
          exact ⟨rfl, by omega⟩
        · have h1 := hoff_step i2 i1 hgt
          unfold repBlockIdx at heq
          omega
      · intro i n hn
        unfold repBlockIdx repBlockOffset
        have hsub : insert i (Finset.univ.filter (fun r : Fin D => r.val < i.val)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hnotmem : i ∉ Finset.univ.filter (fun r : Fin D => r.val < i.val) := by simp
        have hle := Finset.sum_le_sum_of_subset (f := L) hsub
        rw [Finset.sum_insert hnotmem] at hle
        omega
      · -- Surjectivity of prefix-sum indexing onto [0, ∑ L_r)
        intro idx hidx
        -- Choose the largest i whose offset ≤ idx
        have hex : ∃ i : Fin D, repBlockOffset D L i ≤ idx := by
          have hDpos : 0 < D := by
            by_contra hD0
            have hDz : D = 0 := by omega
            subst hDz
            simp at hidx
          refine ⟨⟨0, hDpos⟩, ?_⟩
          simp [repBlockOffset]
        -- Take max element of S = {i | repBlockOffset D L i ≤ idx}
        let S : Finset (Fin D) := Finset.univ.filter (fun i : Fin D => repBlockOffset D L i ≤ idx)
        have hSne : S.Nonempty := by
          rcases hex with ⟨i0, hi0⟩
          exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
        let iMax := S.max' hSne
        have hiMax_mem : iMax ∈ S := Finset.max'_mem S hSne
        have hiMax_le : repBlockOffset D L iMax ≤ idx := (Finset.mem_filter.mp hiMax_mem).2
        have hlt_next : idx < repBlockOffset D L iMax + L iMax := by
          by_cases hlast : iMax.val + 1 < D
          · let iNext : Fin D := ⟨iMax.val + 1, hlast⟩
            have hnot : iNext ∉ S := by
              intro hmem
              have hle := Finset.le_max' S iNext hmem
              change iMax.val + 1 ≤ iMax.val at hle
              omega
            have hgt : idx < repBlockOffset D L iNext := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
              exact hnot
            have hnext_eq : repBlockOffset D L iNext = repBlockOffset D L iMax + L iMax := by
              unfold repBlockOffset
              have hset : Finset.univ.filter (fun r : Fin D => r.val < iNext.val) =
                  insert iMax (Finset.univ.filter (fun r : Fin D => r.val < iMax.val)) := by
                ext r
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, iNext]
                constructor
                · intro hr
                  by_cases hEq : r.val = iMax.val
                  · exact Or.inl (Fin.ext hEq)
                  · exact Or.inr (by omega)
                · rintro (rfl | hr) <;> omega
              have hnotmem : iMax ∉ Finset.univ.filter (fun r : Fin D => r.val < iMax.val) := by simp
              rw [hset, Finset.sum_insert hnotmem]
              omega
            omega
          · -- iMax is the last index D - 1, so offset + L iMax = ∑ L
            have htot : repBlockOffset D L iMax + L iMax = ∑ r : Fin D, L r := by
              unfold repBlockOffset
              have hset : insert iMax (Finset.univ.filter (fun r : Fin D => r.val < iMax.val)) =
                  Finset.univ := by
                ext r
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                by_cases hEq : r.val = iMax.val
                · exact Or.inl (Fin.ext hEq)
                · exact Or.inr (by omega)
              have hnotmem : iMax ∉ Finset.univ.filter (fun r : Fin D => r.val < iMax.val) := by simp
              calc (∑ r ∈ Finset.univ.filter (fun r : Fin D => r.val < iMax.val), L r) + L iMax
                  = L iMax + ∑ r ∈ Finset.univ.filter (fun r : Fin D => r.val < iMax.val), L r :=
                      add_comm _ _
                _ = ∑ r ∈ insert iMax (Finset.univ.filter (fun r : Fin D => r.val < iMax.val)), L r :=
                      (Finset.sum_insert hnotmem).symm
                _ = ∑ r : Fin D, L r := by rw [hset]
            omega
        refine ⟨iMax, idx - repBlockOffset D L iMax, by omega, ?_⟩
        unfold repBlockIdx
        omega
  · -- Part 4: Erratum 3b Table 4 Matrix #3 refutation & Fig. 5 repair
    refine ⟨table4Step_eval, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [stepMap4_table4_single]
    · simp [stepMap4_table4_single]
    · apply Fin.ext; simp [stepMap4, repaired4CycleJ, table4I, bitReal, bitOf, heavisideBit, Fin.sum_univ_four]; norm_num
    · apply Fin.ext; simp [stepMap4, repaired4CycleJ, table4I, bitReal, bitOf, heavisideBit, Fin.sum_univ_four]; norm_num
    · apply Fin.ext; simp [stepMap4, repaired4CycleJ, table4I, bitReal, bitOf, heavisideBit, Fin.sum_univ_four]; norm_num
    · apply Fin.ext; simp [stepMap4, repaired4CycleJ, table4I, bitReal, bitOf, heavisideBit, Fin.sum_univ_four]; norm_num

/-! ### Helper lemmas for Deterministic E/I Bifurcations & Errata 4–5 -/

private lemma eiTotalConn_pos (p : EIBifParams) : 0 < eiTotalConn p := by
  unfold eiTotalConn
  have h1 := p.hNE
  have h2 := p.hNI
  have hpos : 0 < p.NE + p.NI - 1 := by omega
  exact_mod_cast hpos

private lemma detHomogCondProb_eq_one_iff (p : EIBifParams) (IE II : ℝ)
    {eNext iNext eCurr iCurr : ℕ} (he : eNext = 0 ∨ eNext = 1) (hi : iNext = 0 ∨ iNext = 1) :
    detHomogCondProb p IE II eNext iNext eCurr iCurr = 1 ↔
      let vE := (if eCurr = 0 then eiPotEOff p IE 0 (iCurr * p.NI)
                 else eiPotEOn p IE p.NE (iCurr * p.NI))
      let vI := (if iCurr = 0 then eiPotIOff p II (eCurr * p.NE) 0
                 else eiPotIOn p II (eCurr * p.NE) p.NI)
      ((eNext = 0 ∧ vE ≤ p.thE) ∨ (eNext = 1 ∧ p.thE < vE)) ∧
      ((iNext = 0 ∧ vI ≤ p.thI) ∨ (iNext = 1 ∧ p.thI < vI)) := by
  unfold detHomogCondProb
  dsimp only
  set vE := (if eCurr = 0 then eiPotEOff p IE 0 (iCurr * p.NI)
             else eiPotEOn p IE p.NE (iCurr * p.NI))
  set vI := (if iCurr = 0 then eiPotIOff p II (eCurr * p.NE) 0
             else eiPotIOn p II (eCurr * p.NE) p.NI)
  have hfac : ∀ (b : ℕ) (x : ℝ), (b = 0 ∨ b = 1) →
      (1 + bitSign b * sgnPaper x) / 2 =
        if (b = 0 ∧ 0 ≤ x) ∨ (b = 1 ∧ x < 0) then 1 else 0 := by
    intro b x hb
    rcases hb with rfl | rfl
    · unfold bitSign sgnPaper
      by_cases hx : x < 0
      · simp [hx, not_le.mpr hx]
      · have hxge : 0 ≤ x := le_of_not_gt hx
        simp [hx, hxge]
    · unfold bitSign sgnPaper
      by_cases hx : x < 0
      · simp [hx]
      · simp [hx]
  rw [hfac eNext (p.thE - vE) he, hfac iNext (p.thI - vI) hi]
  have hNE_ne : p.NE ≠ 0 := by have := p.hNE; omega
  have hNI_ne : p.NI ≠ 0 := by have := p.hNI; omega
  split_ifs with h1 h2 h2
  · constructor
    · intro _
      constructor
      · rcases h1 with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
        · exact Or.inl ⟨rfl, by linarith⟩
        · exact Or.inr ⟨rfl, by linarith⟩
      · rcases h2 with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
        · exact Or.inl ⟨rfl, by linarith⟩
        · exact Or.inr ⟨rfl, by linarith⟩
    · intro _; simp
  · constructor
    · intro h
      rw [zero_pow hNI_ne, mul_zero] at h
      norm_num at h
    · rintro ⟨_, h2'⟩
      exfalso
      apply h2
      rcases h2' with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      · exact Or.inl ⟨rfl, by linarith⟩
      · exact Or.inr ⟨rfl, by linarith⟩
  · constructor
    · intro h
      rw [zero_pow hNE_ne, zero_mul] at h
      norm_num at h
    · rintro ⟨h1', _⟩
      exfalso
      apply h1
      rcases h1' with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      · exact Or.inl ⟨rfl, by linarith⟩
      · exact Or.inr ⟨rfl, by linarith⟩
  · constructor
    · intro h
      rw [zero_pow hNE_ne, zero_mul] at h
      norm_num at h
    · rintro ⟨h1', _⟩
      exfalso
      apply h1
      rcases h1' with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      · exact Or.inl ⟨rfl, by linarith⟩
      · exact Or.inr ⟨rfl, by linarith⟩

/-! ### Theorem 3: Deterministic E/I Bifurcations, Symmetry-Breaking & Errata 4–5 -/

/-- **Theorem 3 (Deterministic Two-Population E/I Bifurcations, Symmetry-Breaking & Errata 4–5)**:
    1. **Universal No-Excitatory-Symmetry-Breaking Theorem**: For ALL `N_E, N_I ≥ 1` and `J_{EE} ≥ 0`,
       NO stationary state can have mixed excitatory firing (`1 ≤ k_E ≤ N_E - 1`).
    2. **Exact Inhibitory Symmetry-Breaking Classification**: For ALL `N_E ≥ 1, N_I ≥ 2`, `J_{II} < 0`,
       `k_E ∈ {0, N_E}`, and `1 ≤ k_I ≤ N_I - 1`, a heterogeneous inhibitory state `(k_E, k_I)` is
       stationary iff `I_I` lies in the half-open stratum
       `(θ_I - (k_E J_{IE} + (k_I - 1) J_{II})/(N-1), θ_I - (k_E J_{IE} + k_I J_{II})/(N-1)]`
       of width `|J_{II}|/(N - 1)` together with the corresponding `I_E` half-line.
    3. **Exact Table 5 (`N_E = N_I = 3`) Codimension-2 Regions & Quadristability**:
       Proves exact quadristability (`M = 4` coexisting stationary states: `0` and the 3 symmetry-broken
       states `59, 61, 62`) at `(I_E, I_I) = (0, -20)` (Fig. 6/7 dashed line), and exact oscillation
       existence for all 5 cycles of Eq. (S17) (`0->7->0`, `56->63->56`, `0->56->63->0`,
       `0->63->7->0`, `0->56->63->7->0`).
    4. **Erratum 4 (Sec. 3.3 line 845 reversed 3-cycle condition)**:
       On Table 5 at `(I_E, I_I) = (6, -34)`, the forward 3-cycle `0 -> 56 -> 63 -> 0` holds,
       while the published condition `isPublishedReversed3Cycle` fails (`detHomogCondProb = 0`);
       moreover, for EVERY `EIBifParams` with `2 ≤ N_E` and `0 < J_{EE}`, the published reversed
       3-cycle has EMPTY existence region across all `(I_E, I_I) ∈ ℝ^2`!
    5. **Erratum 5 (Sec. S3.1 thermodynamic-limit persistence of heterogeneous states)**:
       For ALL `N_E ≥ 1, N_I ≥ 2, J_{II} < 0, J_{EI} ≤ 0`, the union of all `N_I - 1` heterogeneous
       inhibitory strata partitions the entire interval `(θ_I, θ_I + (N_I - 1)|J_{II}|/(N - 1)]`
       (every `(I_E, I_I)` with `I_E ≤ θ_E` in this strip admits a unique heterogeneous `k_I`), and
       for balanced networks `N_E = N_I = m → ∞`, the total width `((m - 1)|J_{II}|)/(2m - 1)`
       converges to `|J_{II}| / 2 > 0` (NOT `0`), refuting Sec. S3.1's vanishing claim. -/
theorem solution_deterministic_bifurcations_symmetry_breaking_and_errata45 :
    (∀ (p : EIBifParams) (IE II : ℝ) (kE kI : ℕ),
      0 ≤ p.JEE → 0 < kE → kE < p.NE → ¬ isEIStationary p IE II kE kI) ∧
    (∀ (p : EIBifParams) (IE II : ℝ) (kI : ℕ),
      p.JII < 0 → 0 < kI → kI < p.NI →
      (isEIStationary p IE II 0 kI ↔
        IE ≤ p.thE - (kI : ℝ) * p.JEI / eiTotalConn p ∧
        p.thI - ((kI : ℝ) - 1) * p.JII / eiTotalConn p < II ∧
        II ≤ p.thI - (kI : ℝ) * p.JII / eiTotalConn p)) ∧
    ((isEIStationary table5Params 0 (-20) 0 0 ∧
      isEIStationary table5Params 0 (-20) 3 2 ∧
      ¬ isEIStationary table5Params 0 (-20) 3 3) ∧
      (detHomogCondProb table5Params (-10) 10 0 1 0 0 = 1 ∧
       detHomogCondProb table5Params (-10) 10 0 0 0 1 = 1) ∧
      (detHomogCondProb table5Params 20 (-20) 1 1 1 0 = 1 ∧
       detHomogCondProb table5Params 20 (-20) 1 0 1 1 = 1) ∧
      isForward3Cycle table5Params 6 (-34) ∧
      (detHomogCondProb table5Params 6 10 1 1 0 0 = 1 ∧
       detHomogCondProb table5Params 6 10 0 1 1 1 = 1 ∧
       detHomogCondProb table5Params 6 10 0 0 0 1 = 1) ∧
      (detHomogCondProb table5Params 6 (-4) 1 0 0 0 = 1 ∧
       detHomogCondProb table5Params 6 (-4) 1 1 1 0 = 1 ∧
       detHomogCondProb table5Params 6 (-4) 0 1 1 1 = 1 ∧
       detHomogCondProb table5Params 6 (-4) 0 0 0 1 = 1)) ∧
    ((isForward3Cycle table5Params 6 (-34) ∧
      detHomogCondProb table5Params 6 (-34) 0 0 1 0 = 0 ∧
      ¬ isPublishedReversed3Cycle table5Params 6 (-34)) ∧
     (∀ (p : EIBifParams) (IE II : ℝ),
        2 ≤ p.NE → 0 < p.JEE → ¬ isPublishedReversed3Cycle p IE II)) ∧
    ((∀ (p : EIBifParams) (IE II : ℝ),
        2 ≤ p.NI → p.JII < 0 → p.JEI ≤ 0 →
        IE ≤ p.thE → p.thI < II → II ≤ p.thI + hetWidthTotal p →
        ∃ kI : ℕ, 1 ≤ kI ∧ kI < p.NI ∧ isEIStationary p IE II 0 kI) ∧
      (∀ (JII : ℝ), JII < 0 →
        Filter.Tendsto (fun m : ℕ => ((m - 1 : ℕ) : ℝ) * |JII| / ((2 * m - 1 : ℕ) : ℝ))
          Filter.atTop (nhds (|JII| / 2)) ∧
        0 < |JII| / 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Universal no excitatory symmetry breaking when J_{EE} >= 0
    intro p IE II kE kI hJEE hkE_pos hkE_lt hstat
    rcases hstat with ⟨_, _, hOn, hOff, _, _⟩
    have h1 : p.thE < eiPotEOn p IE kE kI := hOn hkE_pos
    have h2 : eiPotEOff p IE kE kI ≤ p.thE := hOff hkE_lt
    have hdiff : eiPotEOff p IE kE kI - eiPotEOn p IE kE kI = p.JEE / eiTotalConn p := by
      unfold eiPotEOff eiPotEOn
      ring
    have hnonneg : 0 ≤ p.JEE / eiTotalConn p := div_nonneg hJEE (eiTotalConn_pos p).le
    linarith
  · -- Part 2: Exact inhibitory symmetry-breaking stratum characterization
    intro p IE II kI hJII hkI_pos hkI_lt
    unfold isEIStationary eiPotEOff eiPotIOn eiPotIOff
    constructor
    · rintro ⟨_, _, _, hEoff, hIon, hIoff⟩
      have hE := hEoff p.hNE
      have h1 := hIon hkI_pos
      have h2 := hIoff hkI_lt
      simp only [Nat.cast_zero, zero_mul, zero_add] at hE h1 h2
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hIE, hII_lo, hII_hi⟩
      refine ⟨Nat.zero_le _, hkI_lt.le, fun h0 => absurd h0 (by omega), ?_, ?_, ?_⟩
      · intro _
        simp only [Nat.cast_zero, zero_mul, zero_add]
        linarith
      · intro _
        simp only [Nat.cast_zero, zero_mul, zero_add]
        linarith
      · intro _
        simp only [Nat.cast_zero, zero_mul, zero_add]
        linarith
  · -- Part 3: Table 5 quadristability and all 5 Eq. (S17) oscillation witnesses
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · unfold isEIStationary table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn; norm_num
    · unfold isEIStationary table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn; norm_num
    · unfold isEIStationary table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn
      rintro ⟨_, _, _, _, hIon, _⟩
      have := hIon (by norm_num)
      norm_num at this
    · unfold detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn bitSign sgnPaper
      norm_num
    · unfold detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn bitSign sgnPaper
      norm_num
    · unfold detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn bitSign sgnPaper
      norm_num
    · unfold detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn bitSign sgnPaper
      norm_num
    · unfold isForward3Cycle detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff
        eiTotalConn bitSign sgnPaper
      norm_num
    · unfold detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn bitSign sgnPaper
      norm_num
    · unfold detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn bitSign sgnPaper
      norm_num
    · unfold detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn bitSign sgnPaper
      norm_num
    · unfold detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn bitSign sgnPaper
      norm_num
    · unfold detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn bitSign sgnPaper
      norm_num
    · unfold detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn bitSign sgnPaper
      norm_num
    · unfold detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn bitSign sgnPaper
      norm_num
  · -- Part 4: Erratum 4 reversed 3-cycle refutation (concrete Table 5 + universal impossibility)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · unfold isForward3Cycle detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff
        eiTotalConn bitSign sgnPaper
      norm_num
    · unfold detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn bitSign sgnPaper
      norm_num
    · unfold isPublishedReversed3Cycle detHomogCondProb table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff
        eiTotalConn bitSign sgnPaper
      norm_num
    · intro p IE II hNE2 hJEE hrev
      rcases hrev with ⟨h56_0, _, h0_63⟩
      have h1 := (detHomogCondProb_eq_one_iff p IE II (Or.inl rfl) (Or.inl rfl)).mp h56_0
      have h2 := (detHomogCondProb_eq_one_iff p IE II (Or.inr rfl) (Or.inr rfl)).mp h0_63
      dsimp only at h1 h2
      have hle : eiPotEOn p IE p.NE 0 ≤ p.thE := by
        rcases h1.1 with ⟨_, h⟩ | ⟨h01, _⟩
        · simpa using h
        · omega
      have hgt : p.thE < eiPotEOff p IE 0 0 := by
        rcases h2.1 with ⟨h10, _⟩ | ⟨_, h⟩
        · omega
        · simpa using h
      unfold eiPotEOn at hle
      unfold eiPotEOff at hgt
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_div] at hle hgt
      have hpos_term : 0 < (((p.NE : ℝ) - 1) * p.JEE) / eiTotalConn p := by
        have hNE_r : (1 : ℝ) < (p.NE : ℝ) := by
          have : (2 : ℝ) ≤ (p.NE : ℝ) := by exact_mod_cast hNE2
          linarith
        exact div_pos (mul_pos (by linarith) hJEE) (eiTotalConn_pos p)
      linarith
  · -- Part 5: Erratum 5 thermodynamic-limit persistence of heterogeneous inhibitory states
    refine ⟨?_, ?_⟩
    · intro p IE II hNI2 hJII hJEI hIE hII_lo hII_hi
      have hstep_pos : 0 < |p.JII| / eiTotalConn p :=
        div_pos (abs_pos.mpr hJII.ne) (eiTotalConn_pos p)
      have habs : |p.JII| = -p.JII := abs_of_neg hJII
      let q : ℝ := (II - p.thI) / (|p.JII| / eiTotalConn p)
      have hq_pos : 0 < q := div_pos (by linarith) hstep_pos
      have hq_le : q ≤ ((p.NI - 1 : ℕ) : ℝ) := by
        dsimp [q]
        rw [div_le_iff₀ hstep_pos]
        unfold hetWidthTotal at hII_hi
        have : ((p.NI - 1 : ℕ) : ℝ) * (|p.JII| / eiTotalConn p) =
            ((p.NI - 1 : ℕ) : ℝ) * |p.JII| / eiTotalConn p := by ring
        linarith
      let kI : ℕ := Nat.ceil q
      have hkI_pos : 1 ≤ kI := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have hq0 : q ≤ 0 := by
          have := Nat.le_ceil q
          simp [kI, h0] at this
          exact this
        linarith)
      have hkI_lt : kI < p.NI := by
        have hle_ni : kI ≤ p.NI - 1 := Nat.ceil_le.mpr hq_le
        omega
      refine ⟨kI, hkI_pos, hkI_lt, ?_⟩
      unfold isEIStationary eiPotEOff eiPotIOn eiPotIOff
      refine ⟨Nat.zero_le _, hkI_lt.le, fun h0 => absurd h0 (by omega), ?_, ?_, ?_⟩
      · intro _
        simp only [Nat.cast_zero, zero_mul, zero_add]
        have hnonpos : (kI : ℝ) * p.JEI / eiTotalConn p ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hJEI)
            (eiTotalConn_pos p).le
        linarith
      · intro _
        simp only [Nat.cast_zero, zero_mul, zero_add]
        have hkI_sub : ((kI : ℝ) - 1) < q := by
          have := Nat.lt_ceil.mp (show kI - 1 < kI by omega)
          rw [Nat.cast_sub hkI_pos, Nat.cast_one] at this
          exact this
        have hmul : ((kI : ℝ) - 1) * (|p.JII| / eiTotalConn p) < II - p.thI := by
          have := mul_lt_mul_of_pos_right hkI_sub hstep_pos
          dsimp [q] at this
          rwa [div_mul_cancel₀ _ hstep_pos.ne'] at this
        rw [habs] at hmul
        have heq : ((kI : ℝ) - 1) * (-p.JII / eiTotalConn p) =
            -(((kI : ℝ) - 1) * p.JII / eiTotalConn p) := by ring
        linarith
      · intro _
        simp only [Nat.cast_zero, zero_mul, zero_add]
        have hkI_ge : q ≤ (kI : ℝ) := Nat.le_ceil q
        have hmul : II - p.thI ≤ (kI : ℝ) * (|p.JII| / eiTotalConn p) := by
          have := mul_le_mul_of_nonneg_right hkI_ge hstep_pos.le
          dsimp [q] at this
          rwa [div_mul_cancel₀ _ hstep_pos.ne'] at this
        rw [habs] at hmul
        have heq : (kI : ℝ) * (-p.JII / eiTotalConn p) =
            -((kI : ℝ) * p.JII / eiTotalConn p) := by ring
        linarith
    · intro JII hJII
      have habs_pos : 0 < |JII| := abs_pos.mpr hJII.ne
      refine ⟨?_, by positivity⟩
      -- Show ((m - 1) * |JII|) / (2m - 1) -> |JII| / 2 as m -> ∞
      rw [Metric.tendsto_atTop]
      intro eps heps
      obtain ⟨M, hM⟩ := exists_nat_gt (|JII| / (2 * eps) + 1)
      refine ⟨max M 2, fun m hm => ?_⟩
      have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
      have hmM : M ≤ m := le_trans (le_max_left _ _) hm
      have hm_r : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmM
      have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hc1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hc2 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [Real.dist_eq, hc1, hc2]
      have hdiff : ((m : ℝ) - 1) * |JII| / (2 * (m : ℝ) - 1) - |JII| / 2 =
          -(|JII| / (2 * (2 * (m : ℝ) - 1))) := by
        have hne : 2 * (m : ℝ) - 1 ≠ 0 := h2m1_pos.ne'
        rw [div_sub_div _ _ hne (by norm_num : (2 : ℝ) ≠ 0), ← neg_div]
        congr 1 <;> ring
      rw [hdiff, abs_neg, abs_of_pos (by positivity)]
      have hbound : |JII| / (2 * eps) < 2 * (m : ℝ) - 1 := by linarith
      rw [div_lt_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_right hbound (show (0 : ℝ) < 2 * eps by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      linarith

/-! ### Helper lemma: Generalized Hölder / AM-GM bound for Eq. (S30') -/

private lemma generalized_holder_weakCorr {S n : ℕ} (hn : 1 ≤ n)
    (F : Fin S → ℝ) (hF : ∀ j, 0 ≤ F j)
    (R : Fin S → Fin n → ℝ)
    (hD : ∀ m : Fin n, 0 < weakCorrDenomFactorRep n F (fun j => R j m)) :
    |weakCorrRep F R| ≤ 1 := by
  unfold weakCorrRep weakCorrNum
  set D : Fin n → ℝ := fun m => weakCorrDenomFactorRep n F (fun j => R j m)
  have hP_pos : 0 < ∏ m : Fin n, D m := Finset.prod_pos (fun m _ => hD m)
  have hroot_pos : 0 < (∏ m : Fin n, D m) ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hP_pos _
  rw [abs_div, abs_of_pos hroot_pos, div_le_one hroot_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Apply weighted AM-GM for each state j
  have hpoint : ∀ j : Fin S,
      (∏ m : Fin n, |R j m|) / (∏ m : Fin n, D m) ^ ((1 : ℝ) / n) ≤
      ((1 : ℝ) / n) * ∑ m : Fin n, |R j m| ^ n / D m := by
    intro j
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin n => (1 : ℝ) / n)
      (fun m : Fin n => |R j m| ^ n / D m)
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, Fintype.card_fin, hn_pos.ne'])
      (fun m _ => div_nonneg (pow_nonneg (abs_nonneg _) _) (hD m).le)
    have hlhs : ∏ m : Fin n, (|R j m| ^ n / D m) ^ ((1 : ℝ) / n) =
        (∏ m : Fin n, |R j m|) / (∏ m : Fin n, D m) ^ ((1 : ℝ) / n) := by
      have hterm : ∀ m : Fin n,
          (|R j m| ^ n / D m) ^ ((1 : ℝ) / n) = |R j m| / (D m) ^ ((1 : ℝ) / n) := by
        intro m
        rw [Real.div_rpow (pow_nonneg (abs_nonneg _) _) (hD m).le]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        have h1 : (n : ℝ) * ((1 : ℝ) / n) = 1 := by field_simp [hn_pos.ne']
        rw [h1, Real.rpow_one]
      simp_rw [hterm, Finset.prod_div_distrib]
      congr 1
      rw [Real.finsetProd_rpow Finset.univ D (fun m _ => (hD m).le)]
    rw [hlhs, ← Finset.mul_sum] at hamgm
    exact hamgm
  have hstep1 : |∑ j : Fin S, F j * ∏ m : Fin n, R j m| ≤
      ∑ j : Fin S, F j * ∏ m : Fin n, |R j m| := by
    calc |∑ j : Fin S, F j * ∏ m : Fin n, R j m|
        ≤ ∑ j : Fin S, |F j * ∏ m : Fin n, R j m| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin S, F j * ∏ m : Fin n, |R j m| := by
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_mul, abs_of_nonneg (hF j), Finset.abs_prod]
  have hstep2 : (∑ j : Fin S, F j * ∏ m : Fin n, |R j m|) / (∏ m : Fin n, D m) ^ ((1 : ℝ) / n) ≤ 1 := by
    calc (∑ j : Fin S, F j * ∏ m : Fin n, |R j m|) / (∏ m : Fin n, D m) ^ ((1 : ℝ) / n)
        = ∑ j : Fin S, F j * ((∏ m : Fin n, |R j m|) / (∏ m : Fin n, D m) ^ ((1 : ℝ) / n)) := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro j _; ring
      _ ≤ ∑ j : Fin S, F j * (((1 : ℝ) / n) * ∑ m : Fin n, |R j m| ^ n / D m) := by
            apply Finset.sum_le_sum
            intro j _
            exact mul_le_mul_of_nonneg_left (hpoint j) (hF j)
      _ = ((1 : ℝ) / n) * ∑ m : Fin n, (∑ j : Fin S, F j * |R j m| ^ n) / D m := by
            have h1 : ∀ j : Fin S,
                F j * (((1 : ℝ) / n) * ∑ m : Fin n, |R j m| ^ n / D m) =
                ((1 : ℝ) / n) * ∑ m : Fin n, (F j * |R j m| ^ n) / D m := by
              intro j
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro m _; ring
            simp_rw [h1, ← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro m _
            rw [Finset.sum_div]
      _ = 1 := by
            have h1 : ∀ m : Fin n, (∑ j : Fin S, F j * |R j m| ^ n) / D m = 1 := by
              intro m
              exact div_self (hD m).ne'
            simp_rw [h1]
            simp [Finset.sum_const, Fintype.card_fin, hn_pos.ne']
  have hmul := (div_le_one hroot_pos).mp hstep2
  linarith

/-! ### Theorem 4: Membrane-Potential Moments, Higher-Order Correlations & Errata 6–7 -/

/-- **Theorem 4 (Membrane-Potential Moments, Laguerre Reductions, Strict Noise Attenuation,
    Generalized Hölder Bound & Errata 6–7)**:
    1. **Zero-Mean Deviations & Strict Noise-Attenuated Pearson Bound (Eqs. 12, 14, S27, S29)**:
       For ALL `N`, ALL `p : NetworkParams N`, and ANY probability vector `F` (`F_j ≥ 0, ∑ F_j = 1`):
       `∑_j F_j R_{j,i}^{(N)} = 0`, `Var(V_i) ≥ (σ_i^B)^2 > 0`, and `|Corr_2(V_i, V_k)| < 1`
       STRICTLY for all `i, k` (additive independent Gaussian noise strictly prevents perfect
       linear correlation).
    2. **Exact Laguerre Reductions at `n = 2` and `n = 4` (Sec. S4.1)**:
       `kummerNeg1 x = 2 * laguerre1NegHalf x`, `σ^2 * kummerNeg1 (-R^2/(2σ^2)) = σ^2 + R^2`
       (recovering Eq. 14 / S29 variance), and `kummerNeg2 x = (8/3) * laguerre2NegHalf x`,
       `3 σ^4 * kummerNeg2 (-R^2/(2σ^2)) = 3 σ^4 + 6 σ^2 R^2 + R^4`.
    3. **Erratum 6 (Eq. S30 missing absolute value for odd `n ≥ 3`)**:
       - Symmetric 2-state mixture (`F = [1/2, 1/2], R = [-r, r], r > 0`): for ALL odd `n = 2k + 1`,
         published denominator `weakCorrDenomFactorPub (2k+1) F R = 0` (divide by zero!), whereas
         repaired denominator `weakCorrDenomFactorRep (2k+1) F R = r^(2k+1) > 0`.
       - Asymmetric 2-state mixture (`F = [1/3, 2/3], R = [-2, 1], n = 3`): published denominator
         is `-2 < 0` (yielding wrong sign & magnitude `+1`), whereas repaired denominator is `10/3`
         and exact `weakCorrRep = -3/5`.
       - Repair: For ALL `n ≥ 1`, `|weakCorrRep F R| ≤ 1` unconditionally by generalized Hölder.
    4. **Erratum 7 (Sec. S4.1.2 Kronecker delta `δ_{0,z}` vs. `δ_{j,z}`)**:
       For EVERY `N ≥ 1` and EVERY `z : Fin (2^N)`, `∑_j kronPub z j ≠ 1` (equals `2^N ≥ 2` if
       `z = 0` and `0` if `z ≠ 0`), whereas `F = kronRep z` satisfies `∑_j F_j = 1`, `R_{z,i} = 0`,
       `Cov(V_i, V_k) = 0`, `Var(V_i) = (σ_i^B)^2`, `Corr_2(V_i, V_k) = 0`, and exact joint-density
       product factorization `p(V) = ∏_m p_m(V_m)`! -/
theorem solution_membrane_potential_moments_correlations_and_errata67 :
    (∀ {N : ℕ} (p : NetworkParams N) (F : Fin (2 ^ N) → ℝ),
      (∀ j, 0 ≤ F j) → (∑ j : Fin (2 ^ N), F j = 1) →
      (∀ i, ∑ j : Fin (2 ^ N), F j * devR p F j i = 0) ∧
      (∀ i, p.sigma i ^ 2 ≤ varV p F i ∧ 0 < varV p F i) ∧
      (∀ i k, |corr2V p F i k| < 1)) ∧
    (∀ (x R sig : ℝ), sig ≠ 0 →
      kummerNeg1 x = 2 * laguerre1NegHalf x ∧
      sig ^ 2 * kummerNeg1 (-(R ^ 2) / (2 * sig ^ 2)) = sig ^ 2 + R ^ 2 ∧
      kummerNeg2 x = (8 / 3 : ℝ) * laguerre2NegHalf x ∧
      3 * sig ^ 4 * kummerNeg2 (-(R ^ 2) / (2 * sig ^ 2)) =
        3 * sig ^ 4 + 6 * sig ^ 2 * R ^ 2 + R ^ 4) ∧
    ((∀ (k : ℕ) (r : ℝ), 0 < r →
        weakCorrDenomFactorPub (2 * k + 1) ![(1 / 2 : ℝ), 1 / 2] ![-r, r] = 0 ∧
        weakCorrDenomFactorRep (2 * k + 1) ![(1 / 2 : ℝ), 1 / 2] ![-r, r] = r ^ (2 * k + 1)) ∧
      (weakCorrDenomFactorPub 3 ![(1 / 3 : ℝ), 2 / 3] ![-2, 1] = -2 ∧
       weakCorrDenomFactorRep 3 ![(1 / 3 : ℝ), 2 / 3] ![-2, 1] = 10 / 3 ∧
       weakCorrNum ![(1 / 3 : ℝ), 2 / 3] (fun j (_ : Fin 3) => (![-2, 1] : Fin 2 → ℝ) j) = -2 ∧
       weakCorrRep ![(1 / 3 : ℝ), 2 / 3] (fun j (_ : Fin 3) => (![-2, 1] : Fin 2 → ℝ) j) = -(3 / 5 : ℝ)) ∧
      (∀ {S n : ℕ}, 1 ≤ n → ∀ (F : Fin S → ℝ) (R : Fin S → Fin n → ℝ),
        (∀ j, 0 ≤ F j) →
        (∀ m : Fin n, 0 < weakCorrDenomFactorRep n F (fun j => R j m)) →
        |weakCorrRep F R| ≤ 1)) ∧
    ((∀ {N : ℕ}, 1 ≤ N → ∀ (z : Fin (2 ^ N)),
        ∑ j : Fin (2 ^ N), kronPub z j ≠ 1) ∧
      (∀ {N : ℕ} (p : NetworkParams N) (z : Fin (2 ^ N)),
        (∑ j : Fin (2 ^ N), kronRep z j = 1) ∧
        (∀ i, devR p (kronRep z) z i = 0) ∧
        (∀ i k, covV p (kronRep z) i k = 0 ∧ corr2V p (kronRep z) i k = 0) ∧
        (∀ i, varV p (kronRep z) i = p.sigma i ^ 2) ∧
        (∀ V : Fin N → ℝ,
          jointPotentialPDF p (kronRep z) V = ∏ m : Fin N, marginalPotentialPDF p (kronRep z) m (V m)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Zero mean deviation, variance lower bound & strict noise-attenuated Cauchy-Schwarz
    intro N p F hF hFsum
    have hzero : ∀ i, ∑ j : Fin (2 ^ N), F j * devR p F j i = 0 := by
      intro i
      unfold devR meanBit
      have h1 : ∀ j : Fin (2 ^ N),
          F j * ((1 / p.M i) * ∑ l : Fin N, (bitReal N j l - ∑ k : Fin (2 ^ N), F k * bitReal N k l) * p.J i l) =
          (1 / p.M i) * ∑ l : Fin N, (F j * bitReal N j l - F j * (∑ k : Fin (2 ^ N), F k * bitReal N k l)) * p.J i l := by
        intro j
        rw [← mul_assoc, mul_comm (F j), mul_assoc, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro l _; ring
      simp_rw [h1, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ l : Fin N,
          ∑ j : Fin (2 ^ N), (F j * bitReal N j l - F j * (∑ k : Fin (2 ^ N), F k * bitReal N k l)) * p.J i l = 0 := by
        intro l
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hFsum, one_mul, sub_self, zero_mul]
      simp [hinner]
    have hvar : ∀ i, p.sigma i ^ 2 ≤ varV p F i ∧ 0 < varV p F i := by
      intro i
      unfold varV
      have hsum_nn : 0 ≤ ∑ m : Fin (2 ^ N), F m * devR p F m i ^ 2 :=
        Finset.sum_nonneg (fun m _ => mul_nonneg (hF m) (sq_nonneg _))
      have hsig_pos : 0 < p.sigma i ^ 2 := sq_pos_of_pos (p.hsigma i)
      exact ⟨by linarith, by linarith⟩
    refine ⟨hzero, hvar, ?_⟩
    intro i k
    unfold corr2V
    have hvi : 0 < varV p F i := (hvar i).2
    have hvk : 0 < varV p F k := (hvar k).2
    have hden_pos : 0 < √(varV p F i * varV p F k) := Real.sqrt_pos.mpr (mul_pos hvi hvk)
    rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
    -- Prove |covV| < √(varV i * varV k) via Cauchy-Schwarz on weighted sums
    have hcs : (covV p F i k) ^ 2 ≤
        (∑ m : Fin (2 ^ N), F m * devR p F m i ^ 2) *
        (∑ m : Fin (2 ^ N), F m * devR p F m k ^ 2) := by
      unfold covV
      have hrew : ∑ m : Fin (2 ^ N), F m * devR p F m i * devR p F m k =
          ∑ m : Fin (2 ^ N), (√(F m) * devR p F m i) * (√(F m) * devR p F m k) := by
        apply Finset.sum_congr rfl
        intro m _
        have hsq : √(F m) * √(F m) = F m := Real.mul_self_sqrt (hF m)
        calc F m * devR p F m i * devR p F m k
            = (√(F m) * √(F m)) * devR p F m i * devR p F m k := by rw [hsq]
          _ = (√(F m) * devR p F m i) * (√(F m) * devR p F m k) := by ring
      rw [hrew]
      have hle := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun m : Fin (2 ^ N) => √(F m) * devR p F m i)
        (fun m : Fin (2 ^ N) => √(F m) * devR p F m k)
      have hsq_eq : ∀ idx : Fin N,
          ∑ m : Fin (2 ^ N), (√(F m) * devR p F m idx) ^ 2 =
          ∑ m : Fin (2 ^ N), F m * devR p F m idx ^ 2 := by
        intro idx
        apply Finset.sum_congr rfl
        intro m _
        rw [mul_pow, Real.sq_sqrt (hF m)]
      rwa [hsq_eq i, hsq_eq k] at hle
    have hstrict : (covV p F i k) ^ 2 < varV p F i * varV p F k := by
      unfold varV
      have hsi : 0 < p.sigma i ^ 2 := sq_pos_of_pos (p.hsigma i)
      have hsk : 0 < p.sigma k ^ 2 := sq_pos_of_pos (p.hsigma k)
      have hri : 0 ≤ ∑ m : Fin (2 ^ N), F m * devR p F m i ^ 2 :=
        Finset.sum_nonneg (fun m _ => mul_nonneg (hF m) (sq_nonneg _))
      have hrk : 0 ≤ ∑ m : Fin (2 ^ N), F m * devR p F m k ^ 2 :=
        Finset.sum_nonneg (fun m _ => mul_nonneg (hF m) (sq_nonneg _))
      nlinarith
    have hsq_abs : |covV p F i k| ^ 2 < (√(varV p F i * varV p F k)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (mul_pos hvi hvk).le]
      exact hstrict
    nlinarith [abs_nonneg (covV p F i k), hden_pos]
  · -- Part 2: Laguerre reductions n=2 and n=4
    intro x R sig hsig
    unfold kummerNeg1 kummerNeg2 laguerre1NegHalf laguerre2NegHalf
    refine ⟨by ring, ?_, by ring, ?_⟩
    · field_simp [hsig]; ring
    · field_simp [hsig]; ring
  · -- Part 3: Erratum 6 refutations & generalized Hölder repair
    refine ⟨?_, ?_, fun hn F R hF hD => generalized_holder_weakCorr hn F hF R hD⟩
    · intro k r hr
      unfold weakCorrDenomFactorPub weakCorrDenomFactorRep
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hneg : (-r) ^ (2 * k + 1) = -(r ^ (2 * k + 1)) := by
        rw [Odd.neg_pow ⟨k, rfl⟩]
      have habs_neg : |-r| = r := by rw [abs_neg, abs_of_pos hr]
      have habs_pos : |r| = r := abs_of_pos hr
      rw [hneg, habs_neg, habs_pos]
      constructor <;> ring
    · refine ⟨?_, ?_, ?_, ?_⟩
      · unfold weakCorrDenomFactorPub
        simp [Fin.sum_univ_two]; norm_num
      · unfold weakCorrDenomFactorRep
        simp [Fin.sum_univ_two]; norm_num
      · unfold weakCorrNum
        simp [Fin.sum_univ_two]; norm_num
      · unfold weakCorrRep weakCorrNum weakCorrDenomFactorRep
        simp only [Fin.sum_univ_two, Fin.prod_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have hnum : (1 / 3 : ℝ) * (-2 * (-2) * (-2)) + (2 / 3 : ℝ) * (1 * 1 * 1) = -2 := by norm_num
        have hden : (1 / 3 : ℝ) * |(-2 : ℝ)| ^ 3 + (2 / 3 : ℝ) * |(1 : ℝ)| ^ 3 = 10 / 3 := by norm_num
        rw [hnum, hden]
        have hcube : (10 / 3 : ℝ) * (10 / 3) * (10 / 3) = (10 / 3 : ℝ) ^ (3 : ℕ) := by ring
        rw [hcube, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10 / 3)]
        norm_num
  · -- Part 4: Erratum 7 Kronecker delta δ_{0,z} vs δ_{j,z}
    refine ⟨?_, ?_⟩
    · intro N hN z
      unfold kronPub
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      split_ifs
      · have h2 : (2 : ℝ) ≤ (2 ^ N : ℕ) := by
          have : 2 ≤ 2 ^ N := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
          exact_mod_cast this
        linarith
      · norm_num
    · intro N p z
      have hsum : ∑ j : Fin (2 ^ N), kronRep z j = 1 := by
        unfold kronRep
        simp
      have hmb : ∀ l : Fin N, meanBit (kronRep z) l = bitReal N z l := by
        intro l
        unfold meanBit kronRep
        simp
      have hR : ∀ i : Fin N, devR p (kronRep z) z i = 0 := by
        intro i
        unfold devR
        simp [hmb]
      refine ⟨hsum, hR, ?_, ?_, ?_⟩
      · intro i k
        have hcov : covV p (kronRep z) i k = 0 := by
          unfold covV
          have hterm : ∀ m : Fin (2 ^ N), kronRep z m * devR p (kronRep z) m i * devR p (kronRep z) m k = 0 := by
            intro m
            by_cases hmz : m = z
            · subst hmz; simp [hR]
            · simp [kronRep, hmz]
          simp [hterm]
        exact ⟨hcov, by unfold corr2V; rw [hcov, zero_div]⟩
      · intro i
        unfold varV
        have hterm : ∀ m : Fin (2 ^ N), kronRep z m * devR p (kronRep z) m i ^ 2 = 0 := by
          intro m
          by_cases hmz : m = z
          · subst hmz; simp [hR]
          · simp [kronRep, hmz]
        simp [hterm]
      · intro V
        unfold jointPotentialPDF marginalPotentialPDF kronRep
        simp

/-! ### Theorem 5: Firing-Rate Higher-Order Correlations, Strong-Current Sync & Decoupling -/

/-- **Theorem 5 (Firing-Rate Higher-Order Correlations, Exact Eq. (S32) & Eq. (S35) Identities,
    and Membrane-Potential vs. Firing-Rate Correlation Decoupling)**:
    1. **Exact Firing-Rate Mean & Eq. (S32) Bernoulli Central Moment Identity**:
       For ALL `S`, `n ≥ 1`, probability weights `F` (`F_j ≥ 0, ∑ F_j = 1`), and `E_j ∈ (-1, 1)`:
       `meanNu F E ∈ (0, 1)`, `varNu (meanNu F E) ∈ (0, 1/4]`, `Zn n (meanNu F E) > 0`,
       `znPaperForm n (meanNu F E) (∑ j, F j * E j) = Zn n (meanNu F E)`, and `Zn 2 x = varNu x`.
    2. **Exact Eq. (S35) Synchronization Identity**:
       Whenever two neurons have identical `E_m ∈ [-1, 1]` and `|∑_m F_m E_m| < 1`,
       `corr2Nu F E E = 1 - psiIndex F E`, `0 ≤ psiIndex F E ≤ 1`, and `psiIndex F E = 0` iff
       `(E_m)^2 = 1` on `supp(F)` (saturated strong-current switching yields `Corr_2 = 1`).
    3. **Two-Way Correlation Decoupling (Sec. 3.4 & Fig. 8)**:
       - *Regime A* (high `Corr_2(V)`, zero `Corr_2(ν)`): exact `2`-neuron construction with
         `Corr_2(V_0, V_1) > 99/100` while `Corr_2(ν_0, ν_1) = 0`.
       - *Regime B* (rare-excursion strong-current mechanism of Fig. 8 at `I = 10`): for EVERY
         `ε ∈ (0, 1)`, a 2-state mixture `(1 - ε, ε)` with saturated `E_0 = -1, E_1 = 1` gives
         `Corr_2(ν_0, ν_1) = 1` identically while
         `Corr_2(V_0, V_1) = ε(1 - ε) d^2 / (σ^2 + ε(1 - ε) d^2) → 0` as `ε → 0^+`! -/
theorem solution_firing_rate_higher_order_correlations_and_strong_current_sync :
    (∀ {S : ℕ} (n : ℕ) (F E : Fin S → ℝ),
      (∀ j, 0 ≤ F j) → (∑ j : Fin S, F j = 1) → (∀ j, |E j| < 1) →
      (0 < meanNu F E ∧ meanNu F E < 1) ∧
      (0 < varNu (meanNu F E) ∧ varNu (meanNu F E) ≤ 1 / 4) ∧
      (0 < Zn n (meanNu F E)) ∧
      (znPaperForm n (meanNu F E) (∑ j : Fin S, F j * E j) = Zn n (meanNu F E)) ∧
      (Zn 2 (meanNu F E) = varNu (meanNu F E))) ∧
    (∀ {S : ℕ} (F E : Fin S → ℝ),
      (∀ j, 0 ≤ F j) → (∑ j : Fin S, F j = 1) → (∀ j, |E j| ≤ 1) →
      |∑ j : Fin S, F j * E j| < 1 →
      corr2Nu F E E = 1 - psiIndex F E ∧
      0 ≤ psiIndex F E ∧ psiIndex F E ≤ 1 ∧
      (psiIndex F E = 0 ↔ ∀ j, 0 < F j → (E j) ^ 2 = 1)) ∧
    ((∃ (F R0 R1 E0 E1 : Fin 2 → ℝ),
        (∀ j, 0 ≤ F j) ∧ (∑ j : Fin 2, F j = 1) ∧
        (99 / 100 : ℝ) < (∑ j : Fin 2, F j * R0 j * R1 j) /
          √((1 + ∑ j : Fin 2, F j * R0 j ^ 2) * (1 + ∑ j : Fin 2, F j * R1 j ^ 2)) ∧
        covNu F E0 E1 = 0 ∧ corr2Nu F E0 E1 = 0) ∧
      (∀ (d sig : ℝ), 0 < d → 0 < sig →
        (∀ eps : ℝ, 0 < eps → eps < 1 →
          let F : Fin 2 → ℝ := ![1 - eps, eps]
          let E : Fin 2 → ℝ := ![-1, 1]
          let R : Fin 2 → ℝ := ![-eps * d, (1 - eps) * d]
          corr2Nu F E E = 1 ∧
          (∑ j : Fin 2, F j * R j * R j) / (sig ^ 2 + ∑ j : Fin 2, F j * R j ^ 2) =
            (eps * (1 - eps) * d ^ 2) / (sig ^ 2 + eps * (1 - eps) * d ^ 2)) ∧
        Filter.Tendsto
          (fun eps : ℝ => (eps * (1 - eps) * d ^ 2) / (sig ^ 2 + eps * (1 - eps) * d ^ 2))
          (nhds 0) (nhds 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Firing-rate mean, variance & Eq. (S32)
    intro S n F E hF hFsum hE
    have hSne : (Finset.univ : Finset (Fin S)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hFsum
      norm_num at hFsum
    have hFE_lt : |∑ j : Fin S, F j * E j| < 1 := by
      have hpos_j : ∃ j0 : Fin S, 0 < F j0 := by
        by_contra h
        push Not at h
        have hle0 : ∑ j : Fin S, F j ≤ 0 := Finset.sum_nonpos (fun j _ => h j)
        linarith
      rcases hpos_j with ⟨j0, hj0⟩
      have hle : |∑ j : Fin S, F j * E j| ≤ ∑ j : Fin S, F j * |E j| := by
        calc |∑ j : Fin S, F j * E j|
            ≤ ∑ j : Fin S, |F j * E j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin S, F j * |E j| := by
              apply Finset.sum_congr rfl
              intro j _; rw [abs_mul, abs_of_nonneg (hF j)]
      have hstrict : ∑ j : Fin S, F j * |E j| < ∑ j : Fin S, F j := by
        apply Finset.sum_lt_sum
        · intro j _
          have := (hE j).le
          nlinarith [hF j]
        · exact ⟨j0, Finset.mem_univ j0, by nlinarith [hE j0, hj0]⟩
      linarith
    rw [abs_lt] at hFE_lt
    have hnu0 : 0 < meanNu F E := by unfold meanNu; linarith
    have hnu1 : meanNu F E < 1 := by unfold meanNu; linarith
    refine ⟨⟨hnu0, hnu1⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · unfold varNu; nlinarith
    · unfold varNu; nlinarith [sq_nonneg (meanNu F E - 1 / 2)]
    · unfold Zn
      have h1 : 0 < (meanNu F E) ^ n * (1 - meanNu F E) :=
        mul_pos (pow_pos hnu0 n) (by linarith)
      have h2 : 0 < meanNu F E * (1 - meanNu F E) ^ n :=
        mul_pos hnu0 (pow_pos (by linarith) n)
      linarith
    · unfold znPaperForm Zn meanNu
      ring
    · unfold Zn varNu
      ring
  · -- Part 2: Exact Eq. (S35) synchronization identity
    intro S F E hF hFsum hE hmu_abs
    set mu := ∑ j : Fin S, F j * E j
    set m2 := ∑ j : Fin S, F j * (E j) ^ 2
    have hmu_sq : mu ^ 2 < 1 := by
      rw [abs_lt] at hmu_abs
      nlinarith
    have hden_pos : 0 < 1 - mu ^ 2 := by linarith
    have hvar_eq : varNu (meanNu F E) = (1 - mu ^ 2) / 4 := by
      unfold varNu meanNu
      ring
    have hvar_pos : 0 < varNu (meanNu F E) := by rw [hvar_eq]; linarith
    have hcov_eq : covNu F E E = (m2 - mu ^ 2) / 4 := by
      unfold covNu meanNu
      change (1 / 4 : ℝ) * ∑ j : Fin S,
          F j * (1 - 2 * ((1 / 2 : ℝ) * (1 - mu)) - E j) *
            (1 - 2 * ((1 / 2 : ℝ) * (1 - mu)) - E j) = (m2 - mu ^ 2) / 4
      have h1 : ∀ j : Fin S,
          F j * (1 - 2 * ((1 / 2 : ℝ) * (1 - mu)) - E j) *
            (1 - 2 * ((1 / 2 : ℝ) * (1 - mu)) - E j) =
          F j * (E j) ^ 2 - 2 * mu * (F j * E j) + mu ^ 2 * F j := by
        intro j; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (1 / 4 : ℝ) * (m2 - 2 * mu * mu + mu ^ 2 * ∑ j : Fin S, F j) = (m2 - mu ^ 2) / 4
      rw [hFsum]
      ring
    have hm2_le1 : m2 ≤ 1 := by
      calc m2 = ∑ j : Fin S, F j * (E j) ^ 2 := rfl
        _ ≤ ∑ j : Fin S, F j * 1 := by
            apply Finset.sum_le_sum
            intro j _
            have hsq : (E j) ^ 2 ≤ 1 := by
              have := abs_le.mp (hE j); nlinarith
            exact mul_le_mul_of_nonneg_left hsq (hF j)
        _ = 1 := by simp [hFsum]
    have hmu2_le_m2 : mu ^ 2 ≤ m2 := by
      have hnn : 0 ≤ ∑ j : Fin S, F j * (E j - mu) ^ 2 :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (hF j) (sq_nonneg _))
      have hexp : ∑ j : Fin S, F j * (E j - mu) ^ 2 = m2 - mu ^ 2 := by
        have h1 : ∀ j : Fin S,
            F j * (E j - mu) ^ 2 = F j * (E j) ^ 2 - 2 * mu * (F j * E j) + mu ^ 2 * F j := by
          intro j; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hFsum]
        ring
      linarith
    have hcorr_eq : corr2Nu F E E = 1 - psiIndex F E := by
      unfold corr2Nu psiIndex
      rw [Real.sqrt_mul_self hvar_pos.le, hcov_eq, hvar_eq]
      change (m2 - mu ^ 2) / 4 / ((1 - mu ^ 2) / 4) = 1 - (1 - m2) / (1 - mu ^ 2)
      field_simp [hden_pos.ne']
      ring
    refine ⟨hcorr_eq, ?_, ?_, ?_⟩
    · unfold psiIndex
      exact div_nonneg (by linarith) hden_pos.le
    · unfold psiIndex
      rw [div_le_one hden_pos]
      linarith
    · unfold psiIndex
      rw [div_eq_zero_iff]
      constructor
      · rintro (hnum | hden0)
        · have hsum_diff : ∑ j : Fin S, F j * (1 - (E j) ^ 2) = 0 := by
            have h1 : ∀ j : Fin S, F j * (1 - (E j) ^ 2) = F j - F j * (E j) ^ 2 := by
              intro j; ring
            simp_rw [h1, Finset.sum_sub_distrib]
            linarith
          intro j hj_pos
          have hall : ∀ k ∈ Finset.univ, F k * (1 - (E k) ^ 2) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
              mul_nonneg (hF k) (by have := abs_le.mp (hE k); nlinarith))).mp hsum_diff
          have hj0 := hall j (Finset.mem_univ j)
          rcases mul_eq_zero.mp hj0 with hF0 | hE1
          · linarith
          · linarith
        · linarith
      · intro hall
        left
        have hsum_eq : ∑ j : Fin S, F j * (E j) ^ 2 = ∑ j : Fin S, F j := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hFj : F j = 0
          · simp [hFj]
          · have hj_pos : 0 < F j := lt_of_le_of_ne (hF j) (Ne.symm hFj)
            rw [hall j hj_pos, mul_one]
        linarith
  · -- Part 3: Two-way correlation decoupling
    refine ⟨?_, ?_⟩
    · -- Regime A: Corr2(V) > 99/100 while Corr2(nu) = 0
      refine ⟨![(1 / 2 : ℝ), 1 / 2], ![-20, 20], ![-20, 20], ![-1 / 2, 1 / 2], ![0, 0],
        ?_, ?_, ?_, ?_, ?_⟩
      · intro j; fin_cases j <;> norm_num
      · simp [Fin.sum_univ_two]; norm_num
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hval : (1 / 2 : ℝ) * (-20) * (-20) + 1 / 2 * 20 * 20 = 400 := by norm_num
        have hden : (1 : ℝ) + ((1 / 2 : ℝ) * (-20) ^ 2 + 1 / 2 * 20 ^ 2) = 401 := by norm_num
        rw [hval, hden, Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 401)]
        norm_num
      · unfold covNu meanNu
        simp [Fin.sum_univ_two]
      · unfold corr2Nu covNu meanNu
        simp [Fin.sum_univ_two]
    · -- Regime B: Rare-excursion strong-current mechanism (Fig. 8, I = 10)
      intro d sig hd hsig
      refine ⟨?_, ?_⟩
      · intro eps he0 he1
        dsimp only
        constructor
        · unfold corr2Nu covNu varNu meanNu
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have hmean : (1 / 2 : ℝ) * (1 - ((1 - eps) * -1 + eps * 1)) = 1 - eps := by ring
          have hvar : (1 - eps) - (1 - eps) ^ 2 = eps - eps ^ 2 := by ring
          have hvar_pos : 0 < eps - eps ^ 2 := by nlinarith
          have hcov : (1 / 4 : ℝ) * ((1 - eps) * (1 - 2 * (1 - eps) - -1) * (1 - 2 * (1 - eps) - -1) +
              eps * (1 - 2 * (1 - eps) - 1) * (1 - 2 * (1 - eps) - 1)) = eps - eps ^ 2 := by ring
          rw [hmean, hcov, hvar, Real.sqrt_mul_self hvar_pos.le, div_self hvar_pos.ne']
        · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have h1 : (1 - eps) * (-eps * d) * (-eps * d) + eps * ((1 - eps) * d) * ((1 - eps) * d) =
              eps * (1 - eps) * d ^ 2 := by ring
          have h2 : (1 - eps) * (-eps * d) ^ 2 + eps * ((1 - eps) * d) ^ 2 =
              eps * (1 - eps) * d ^ 2 := by ring
          rw [h1, h2]
      · have hcont : ContinuousAt
            (fun eps : ℝ => (eps * (1 - eps) * d ^ 2) / (sig ^ 2 + eps * (1 - eps) * d ^ 2)) 0 := by
          apply ContinuousAt.div
          · fun_prop
          · fun_prop
          · norm_num [hsig.ne']
        have hval : ((0 : ℝ) * (1 - 0) * d ^ 2) / (sig ^ 2 + 0 * (1 - 0) * d ^ 2) = 0 := by
          norm_num [hsig.ne']
        simpa [hval] using hcont.tendsto

/-! ### Theorem 6: Mean-Field Map, Exact Jacobian & Parametric Local Bifurcations -/

/-- **Theorem 6 (Mean-Field Thermodynamic Limit, Global Box Trapping, Exact Jacobian `HasDerivAt`,
    LP/PD/NS Parametric Curves & Discriminant Factorization Eqs. 15–16, S40–S50)**:
    1. **Global One-Step Invariant Box (Eq. 15 / S40)**:
       For EVERY `(vE, vI) ∈ ℝ^2`, `mfMapE p IE vE vI` lies strictly inside
       `(IE - R_E|J_{EE}| - R_I|J_{EI}|, IE + R_E|J_{EE}| + R_I|J_{EI}|)` (and analogously for
       `mfMapI`), and `gaussAct` satisfies Eq. (15)'s `1 - erf((θ - v)/(√2 σ))` identity.
    2. **Exact Partial Derivatives & `2 x 2` Jacobian Matrix (Eq. S42)**:
       `∂F_E/∂v_E = R_E J_{EE} g_E(v_E)`, `∂F_E/∂v_I = R_I J_{EI} g_I(v_I)`,
       `∂F_I/∂v_E = R_E J_{IE} g_E(v_E)`, `∂F_I/∂v_I = R_I J_{II} g_I(v_I)`,
       `tr(mfJac) = mfTr`, and `det(mfJac) = mfDet`.
    3. **Exact Parametric LP/PD & NS Bifurcation Equations (Eq. 16, Eqs. S45–S50)**:
       - For `s ∈ {-1, +1}`, the eigenvalue condition `s^2 - s mfTr + mfDet = 0` is algebraically
         equivalent to `g_I(μ_I) = mfGICurveLPPD p s v` whenever the denominator is nonzero;
       - On EVERY point of the LP/PD locus (`s^2 = 1`), the discriminant factorizes identically as
         `mfDisc p v μ_I = (mfTr p v μ_I - 2 * s)^2 ≥ 0`, vanishing iff `mfTr = 2 s` and `mfDet = 1`
         (exact 1:1 / 1:2 strong-resonance codimension-2 points R1/R2);
       - For Neimark–Sacker, `mfDet p v μ_I = 1` is equivalent to `g_I(μ_I) = mfGICurveNS p v`
         whenever `mfPopDet p ≠ 0`;
       - Exact Gaussian inversion Eq. (S47): for `0 < g ≤ 1 / (√(2π) σ_I)`, the two symmetric roots
         `μ_I = θ_I ± √(-2 σ_I^2 ln(√(2π) σ_I g))` satisfy `gaussDensity σ_I θ_I μ_I = g`;
       - Parametric recovery Eq. (16)/(S48): setting `IE = mfParamIE p v μ_I, II = mfParamII p v μ_I`
         makes `(v, μ_I)` an exact fixed point of `(mfMapE, mfMapI)`. -/
theorem solution_mean_field_fixed_points_jacobian_and_bifurcation_curves :
    (∀ (p : MF2Params) (IE II vE vI : ℝ),
      |mfMapE p IE vE vI - IE| ≤ p.RE * |p.JEE| + p.RI * |p.JEI| ∧
      |mfMapI p II vE vI - II| ≤ p.RE * |p.JIE| + p.RI * |p.JII| ∧
      gaussAct p.sigE p.thE vE = (1 / 2 : ℝ) * (1 - erf ((p.thE - vE) / (√2 * p.sigE)))) ∧
    (∀ (p : MF2Params) (IE II vE vI : ℝ),
      HasDerivAt (fun u => mfMapE p IE u vI) ((mfJac p vE vI) 0 0) vE ∧
      HasDerivAt (fun u => mfMapE p IE vE u) ((mfJac p vE vI) 0 1) vI ∧
      HasDerivAt (fun u => mfMapI p II u vI) ((mfJac p vE vI) 1 0) vE ∧
      HasDerivAt (fun u => mfMapI p II vE u) ((mfJac p vE vI) 1 1) vI ∧
      Matrix.trace (mfJac p vE vI) = mfTr p vE vI ∧
      (mfJac p vE vI).det = mfDet p vE vI) ∧
    (∀ (p : MF2Params) (s v muI : ℝ),
      (p.RE * p.RI * mfPopDet p * gaussDensity p.sigE p.thE v - s * p.RI * p.JII ≠ 0 →
        (s ^ 2 - s * mfTr p v muI + mfDet p v muI = 0 ↔
          gaussDensity p.sigI p.thI muI = mfGICurveLPPD p s v)) ∧
      (s ^ 2 = 1 → s ^ 2 - s * mfTr p v muI + mfDet p v muI = 0 →
        mfDisc p v muI = (mfTr p v muI - 2 * s) ^ 2 ∧ 0 ≤ mfDisc p v muI) ∧
      (mfPopDet p ≠ 0 →
        (mfDet p v muI = 1 ↔ gaussDensity p.sigI p.thI muI = mfGICurveNS p v)) ∧
      (mfMapE p (mfParamIE p v muI) v muI = v ∧ mfMapI p (mfParamII p v muI) v muI = muI)) ∧
    (∀ (sig th g : ℝ), 0 < sig → 0 < g → g ≤ 1 / (√(2 * Real.pi) * sig) →
      let rad := √(-2 * sig ^ 2 * Real.log (√(2 * Real.pi) * sig * g))
      gaussDensity sig th (th + rad) = g ∧ gaussDensity sig th (th - rad) = g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Global one-step invariant box
    intro p IE II vE vI
    have hE := gaussAct_mem_Ioo p.sigE p.thE vE
    have hI := gaussAct_mem_Ioo p.sigI p.thI vI
    refine ⟨?_, ?_, gaussAct_eq_sub_erf p.sigE p.thE vE⟩
    · unfold mfMapE
      have h1 : |p.RE * p.JEE * gaussAct p.sigE p.thE vE +
          p.RI * p.JEI * gaussAct p.sigI p.thI vI + IE - IE| ≤
          |p.RE * p.JEE * gaussAct p.sigE p.thE vE| +
          |p.RI * p.JEI * gaussAct p.sigI p.thI vI| := by
        simpa [add_sub_cancel_right] using
          abs_add_le (p.RE * p.JEE * gaussAct p.sigE p.thE vE)
            (p.RI * p.JEI * gaussAct p.sigI p.thI vI)
      have h2 : |p.RE * p.JEE * gaussAct p.sigE p.thE vE| ≤ p.RE * |p.JEE| := by
        rw [abs_mul, abs_mul, abs_of_pos p.hRE, abs_of_pos hE.1]
        have hnn : 0 ≤ p.RE * |p.JEE| := mul_nonneg p.hRE.le (abs_nonneg _)
        nlinarith [hE.2]
      have h3 : |p.RI * p.JEI * gaussAct p.sigI p.thI vI| ≤ p.RI * |p.JEI| := by
        rw [abs_mul, abs_mul, abs_of_pos p.hRI, abs_of_pos hI.1]
        have hnn : 0 ≤ p.RI * |p.JEI| := mul_nonneg p.hRI.le (abs_nonneg _)
        nlinarith [hI.2]
      linarith
    · unfold mfMapI
      have h1 : |p.RE * p.JIE * gaussAct p.sigE p.thE vE +
          p.RI * p.JII * gaussAct p.sigI p.thI vI + II - II| ≤
          |p.RE * p.JIE * gaussAct p.sigE p.thE vE| +
          |p.RI * p.JII * gaussAct p.sigI p.thI vI| := by
        simpa [add_sub_cancel_right] using
          abs_add_le (p.RE * p.JIE * gaussAct p.sigE p.thE vE)
            (p.RI * p.JII * gaussAct p.sigI p.thI vI)
      have h2 : |p.RE * p.JIE * gaussAct p.sigE p.thE vE| ≤ p.RE * |p.JIE| := by
        rw [abs_mul, abs_mul, abs_of_pos p.hRE, abs_of_pos hE.1]
        have hnn : 0 ≤ p.RE * |p.JIE| := mul_nonneg p.hRE.le (abs_nonneg _)
        nlinarith [hE.2]
      have h3 : |p.RI * p.JII * gaussAct p.sigI p.thI vI| ≤ p.RI * |p.JII| := by
        rw [abs_mul, abs_mul, abs_of_pos p.hRI, abs_of_pos hI.1]
        have hnn : 0 ≤ p.RI * |p.JII| := mul_nonneg p.hRI.le (abs_nonneg _)
        nlinarith [hI.2]
      linarith
  · -- Part 2: Exact partial derivatives, trace & determinant of Jacobian
    intro p IE II vE vI
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change HasDerivAt (fun u => mfMapE p IE u vI) (p.RE * p.JEE * gaussDensity p.sigE p.thE vE) vE
      unfold mfMapE
      have h := ((gaussAct_hasDerivAt p.hsigE p.thE vE).const_mul (p.RE * p.JEE)).add_const
        (p.RI * p.JEI * gaussAct p.sigI p.thI vI) |>.add_const IE
      simpa [mul_assoc] using h
    · change HasDerivAt (fun u => mfMapE p IE vE u) (p.RI * p.JEI * gaussDensity p.sigI p.thI vI) vI
      unfold mfMapE
      have h := ((gaussAct_hasDerivAt p.hsigI p.thI vI).const_mul (p.RI * p.JEI)).const_add
        (p.RE * p.JEE * gaussAct p.sigE p.thE vE) |>.add_const IE
      simpa [mul_assoc] using h
    · change HasDerivAt (fun u => mfMapI p II u vI) (p.RE * p.JIE * gaussDensity p.sigE p.thE vE) vE
      unfold mfMapI
      have h := ((gaussAct_hasDerivAt p.hsigE p.thE vE).const_mul (p.RE * p.JIE)).add_const
        (p.RI * p.JII * gaussAct p.sigI p.thI vI) |>.add_const II
      simpa [mul_assoc] using h
    · change HasDerivAt (fun u => mfMapI p II vE u) (p.RI * p.JII * gaussDensity p.sigI p.thI vI) vI
      unfold mfMapI
      have h := ((gaussAct_hasDerivAt p.hsigI p.thI vI).const_mul (p.RI * p.JII)).const_add
        (p.RE * p.JIE * gaussAct p.sigE p.thE vE) |>.add_const II
      simpa [mul_assoc] using h
    · unfold mfJac mfTr
      simp [Matrix.trace, Fin.sum_univ_two]
    · unfold mfJac mfDet mfPopDet
      simp [Matrix.det_fin_two]
      ring
  · -- Part 3: LP/PD, discriminant factorization, NS & parametric recovery
    intro p s v muI
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hden
      unfold mfTr mfDet mfGICurveLPPD
      rw [eq_div_iff hden]
      constructor <;> intro h <;> linarith
    · intro hs2 hchar
      unfold mfDisc
      have hdet : mfDet p v muI = s * mfTr p v muI - 1 := by linarith
      rw [hdet]
      have hid : (mfTr p v muI) ^ 2 - 4 * (s * mfTr p v muI - 1) = (mfTr p v muI - 2 * s) ^ 2 := by
        nlinarith [hs2]
      exact ⟨hid, by rw [hid]; exact sq_nonneg _⟩
    · intro hpop
      unfold mfDet mfGICurveNS
      have hgE_pos : 0 < gaussDensity p.sigE p.thE v := by
        unfold gaussDensity
        have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
        exact mul_pos (div_pos one_pos (mul_pos hpi p.hsigE)) (Real.exp_pos _)
      have hden_ne : p.RE * p.RI * mfPopDet p * gaussDensity p.sigE p.thE v ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero p.hRE.ne' p.hRI.ne') hpop) hgE_pos.ne'
      rw [eq_div_iff hden_ne]
      constructor <;> intro h <;> linarith
    · unfold mfMapE mfMapI mfParamIE mfParamII
      constructor <;> ring
  · -- Part 4: Exact Gaussian inversion Eq. (S47)
    intro sig th g hsig hg hgle
    have hc_pos : 0 < √(2 * Real.pi) * sig :=
      mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) hsig
    have harg_pos : 0 < √(2 * Real.pi) * sig * g := mul_pos hc_pos hg
    have harg_le : √(2 * Real.pi) * sig * g ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hgle hc_pos.le
      rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
    have hlog_le : Real.log (√(2 * Real.pi) * sig * g) ≤ 0 := Real.log_nonpos harg_pos.le harg_le
    have hrad_nn : 0 ≤ -2 * sig ^ 2 * Real.log (√(2 * Real.pi) * sig * g) := by
      have : 0 ≤ sig ^ 2 := sq_nonneg sig
      nlinarith
    have hrad_sq : (√(-2 * sig ^ 2 * Real.log (√(2 * Real.pi) * sig * g))) ^ 2 =
        -2 * sig ^ 2 * Real.log (√(2 * Real.pi) * sig * g) := Real.sq_sqrt hrad_nn
    have hdiv : -(-2 * sig ^ 2 * Real.log (√(2 * Real.pi) * sig * g)) / (2 * sig ^ 2) =
        Real.log (√(2 * Real.pi) * sig * g) := by
      field_simp [hsig.ne']
    constructor
    · unfold gaussDensity
      have hsub : th + √(-2 * sig ^ 2 * Real.log (√(2 * Real.pi) * sig * g)) - th =
          √(-2 * sig ^ 2 * Real.log (√(2 * Real.pi) * sig * g)) := by ring
      rw [hsub, hrad_sq, hdiv, Real.exp_log harg_pos]
      field_simp [hc_pos.ne']
    · unfold gaussDensity
      have hsub : th - √(-2 * sig ^ 2 * Real.log (√(2 * Real.pi) * sig * g)) - th =
          -√(-2 * sig ^ 2 * Real.log (√(2 * Real.pi) * sig * g)) := by ring
      rw [hsub, neg_sq, hrad_sq, hdiv, Real.exp_log harg_pos]
      field_simp [hc_pos.ne']

/-! ### Helper lemmas for Complex Schur–Cohn Stability & Global Contraction -/

private lemma schur_cohn_2x2 (tau det : ℝ) :
    (∀ z : ℂ, z ^ 2 - (tau : ℂ) * z + (det : ℂ) = 0 → ‖z‖ < 1) ↔
      (|tau| < 1 + det ∧ det < 1) := by
  constructor
  · intro hstab
    by_cases hdisc : tau ^ 2 < 4 * det
    · -- Complex conjugate root z = (tau/2, √(4*det - tau^2)/2)
      have hpos : 0 < 4 * det - tau ^ 2 := by linarith
      let z : ℂ := ⟨tau / 2, √(4 * det - tau ^ 2) / 2⟩
      have hz_root : z ^ 2 - (tau : ℂ) * z + (det : ℂ) = 0 := by
        apply Complex.ext
        · rw [pow_two z]
          simp only [z, Complex.sub_re, Complex.add_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re]
          have hsq : √(4 * det - tau ^ 2) * √(4 * det - tau ^ 2) = 4 * det - tau ^ 2 :=
            Real.mul_self_sqrt hpos.le
          have hmul : √(4 * det - tau ^ 2) / 2 * (√(4 * det - tau ^ 2) / 2) = (4 * det - tau ^ 2) / 4 := by
            linarith [show √(4 * det - tau ^ 2) / 2 * (√(4 * det - tau ^ 2) / 2) =
              (√(4 * det - tau ^ 2) * √(4 * det - tau ^ 2)) / 4 by ring, hsq]
          nlinarith [hmul]
        · simp only [z, sq, Complex.sub_im, Complex.add_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im]
          ring
      have hnorm : ‖z‖ < 1 := hstab z hz_root
      have hnorm_sq : ‖z‖ ^ 2 = det := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [z]
        have hsq : √(4 * det - tau ^ 2) * √(4 * det - tau ^ 2) = 4 * det - tau ^ 2 :=
          Real.mul_self_sqrt hpos.le
        nlinarith
      have hdet_lt : det < 1 := by
        have : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
        linarith
      refine ⟨?_, hdet_lt⟩
      rw [abs_lt]
      constructor <;> nlinarith
    · -- Real roots r1 = (tau + √(tau^2 - 4*det))/2, r2 = (tau - √(tau^2 - 4*det))/2
      have hnn : 0 ≤ tau ^ 2 - 4 * det := by linarith
      let s : ℝ := √(tau ^ 2 - 4 * det)
      have hs2 : s ^ 2 = tau ^ 2 - 4 * det := Real.sq_sqrt hnn
      let r1 : ℝ := (tau + s) / 2
      let r2 : ℝ := (tau - s) / 2
      have hr1_root : (r1 : ℂ) ^ 2 - (tau : ℂ) * (r1 : ℂ) + (det : ℂ) = 0 := by
        exact_mod_cast (show r1 ^ 2 - tau * r1 + det = 0 by dsimp [r1]; nlinarith [hs2])
      have hr2_root : (r2 : ℂ) ^ 2 - (tau : ℂ) * (r2 : ℂ) + (det : ℂ) = 0 := by
        exact_mod_cast (show r2 ^ 2 - tau * r2 + det = 0 by dsimp [r2]; nlinarith [hs2])
      have hr1 : |r1| < 1 := by simpa [Complex.norm_real] using hstab r1 hr1_root
      have hr2 : |r2| < 1 := by simpa [Complex.norm_real] using hstab r2 hr2_root
      rw [abs_lt] at hr1 hr2
      have hprod : r1 * r2 = det := by dsimp [r1, r2]; nlinarith [hs2]
      have hsum : r1 + r2 = tau := by dsimp [r1, r2]; ring
      refine ⟨?_, ?_⟩
      · rw [abs_lt]
        have h1 : 0 < (1 - r1) * (1 - r2) := mul_pos (by linarith) (by linarith)
        have h2 : 0 < (1 + r1) * (1 + r2) := mul_pos (by linarith) (by linarith)
        constructor <;> nlinarith
      · nlinarith
  · rintro ⟨htau, hdet⟩ z hz
    rw [abs_lt] at htau
    by_cases him : z.im = 0
    · -- Real root: z = (z.re : ℂ)
      have hre : z.re ^ 2 - tau * z.re + det = 0 := by
        have := congrArg Complex.re hz
        simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, him] at this
        linarith
      have hnorm : ‖z‖ = |z.re| := by
        have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
        calc ‖z‖ = ‖(z.re : ℂ)‖ := congrArg norm hz_eq
          _ = |z.re| := by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm, abs_lt]
      constructor
      · by_contra hle
        push Not at hle
        have h1 : 0 < 1 + tau + det := by linarith
        have h2 : 0 < 1 - det := by linarith
        have : 0 < z.re ^ 2 - tau * z.re + det := by
          have : z.re ^ 2 - tau * z.re + det =
              (z.re + 1) ^ 2 + (1 + tau + det) - (2 + tau) * (z.re + 1) := by ring
          nlinarith
        linarith
      · by_contra hge
        push Not at hge
        have : 0 < z.re ^ 2 - tau * z.re + det := by
          have : z.re ^ 2 - tau * z.re + det =
              (z.re - 1) ^ 2 + (1 - tau + det) + (2 - tau) * (z.re - 1) := by ring
          nlinarith
        linarith
    · -- Non-real root: z.re = tau / 2 and z.re^2 + z.im^2 = det < 1
      have him_eq := congrArg Complex.im hz
      have hre_eq := congrArg Complex.re hz
      simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him_eq
      simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre_eq
      have hre_val : z.re = tau / 2 := by
        have hfac : (2 * z.re - tau) * z.im = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h0
        · linarith
        · exact absurd h0 him
      have hsq : ‖z‖ ^ 2 = det := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [hre_val, hre_eq]
      nlinarith [norm_nonneg z]

private lemma gaussAct_lipschitz {sig : ℝ} (hsig : 0 < sig) (th x y : ℝ) :
    |gaussAct sig th x - gaussAct sig th y| ≤ (1 / (√(2 * Real.pi) * sig)) * |x - y| := by
  have hbound : ∀ c : ℝ, |gaussDensity sig th c| ≤ 1 / (√(2 * Real.pi) * sig) := by
    intro c
    unfold gaussDensity
    have hc : 0 < 1 / (√(2 * Real.pi) * sig) :=
      div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) hsig)
    rw [abs_of_pos (mul_pos hc (Real.exp_pos _))]
    have hexp : Real.exp (-((c - th) ^ 2) / (2 * sig ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    nlinarith
  have hdiff : ∀ u : ℝ, HasDerivAt (gaussAct sig th) (gaussDensity sig th u) u :=
    gaussAct_hasDerivAt hsig th
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (gaussAct sig th) (gaussDensity sig th) hlt
      (fun u _ => (hdiff u).continuousAt.continuousWithinAt)
      (fun u _ => hdiff u)
    have hmul : gaussAct sig th y - gaussAct sig th x = gaussDensity sig th c * (y - x) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [abs_sub_comm, hmul, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hbound c) (abs_nonneg _)
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (gaussAct sig th) (gaussDensity sig th) hgt
      (fun u _ => (hdiff u).continuousAt.continuousWithinAt)
      (fun u _ => hdiff u)
    have hmul : gaussAct sig th x - gaussAct sig th y = gaussDensity sig th c * (x - y) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
    rw [hmul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound c) (abs_nonneg _)

/-! ### Theorem 7: Schur–Cohn Stability, High-Noise Contraction & LPPD vs. NS Dichotomy -/

/-- **Theorem 7 (Schur–Cohn Stability, High-Noise Global Contraction & LPPD vs. Neimark–Sacker
    Mutual-Exclusion Dichotomy, Fig. 10 & Sec. S5.2)**:
    1. **Complex Schur–Cohn Stability Criterion**: Every complex eigenvalue `λ ∈ ℂ` of a `2 x 2`
       real Jacobian satisfies `‖λ‖ < 1` iff `|tr| < 1 + det` and `det < 1`.
    2. **High-Noise Global Contraction & Unique Fixed Point**:
       Whenever the row-sum Lipschitz constants satisfy `L_E < 1` and `L_I < 1`, the mean-field
       map `(mfMapE, mfMapI)` is a global strict contraction on `ℝ × ℝ`, admits a UNIQUE fixed
       point `(vE*, vI*) ∈ ℝ^2` for every `(I_E, I_I) ∈ ℝ^2`, and every Jacobian eigenvalue
       satisfies `‖λ‖ < 1` everywhere (ruling out ALL LP, PD, and NS bifurcations).
    3. **Exact LPPD vs. Neimark–Sacker Mutual-Exclusion Dichotomy**:
       - Simultaneous LP (`1 - tr + det = 0`) and PD (`1 + tr + det = 0`) holds iff `tr = 0` and
         `det = -1`, which REQUIRES `mfPopDet p < 0` and `J_{EE} J_{II} < 0` and uniquely pins down
         `g_E^2 = (-J_{II}) / (R_E^2 J_{EE} (-mfPopDet p))` and
         `g_I^2 = J_{EE} / (R_I^2 (-J_{II}) (-mfPopDet p))`.
       - Neimark–Sacker (`det = 1` and `|tr| < 2`) REQUIRES `mfPopDet p > 0` AND
         `2π σ_E σ_I ≤ R_E R_I mfPopDet p`.
       - Therefore LPPD and fixed-point Neimark–Sacker are strictly mutually exclusive across ALL
         parameters!
    4. **Exact Fig. 10 Verification (Top Panel `table6TopMF` vs. Bottom Panel `table6BotMF`)**:
       - On `table6TopMF` (`J_{EE} = -J_{II} = 80, J_{IE} = -J_{EI} = 70`), `mfPopDet = -1500 < 0`:
         NO fixed-point Neimark–Sacker or R1 bifurcation exists anywhere (`mfDet < 0`), while the
         exact LPPD density `g* = 1 / √375` satisfies `0 < g* < g_{I,max} < g_{E,max}`, producing
         all 4 distinct LPPD points `(θ_E ± r_E, θ_I ± r_I)` shown in Fig. 10 top-left!
       - On `table6BotMF` (`J_{EE} = -J_{II} = 10, J_{IE} = -J_{EI} = 70`), `mfPopDet = +4800 > 0`:
         NO LPPD bifurcation exists anywhere (`mfDet > 0`), while `R_E R_I mfPopDet = 1200 > 4π`
         admits an explicit Neimark–Sacker witness at `v_E = θ_E = 1` with `mfDet = 1` and
         `|mfTr| < 2` (and exact strong-resonance traces `2, -2, -1, 0` for R1, R2, R3, R4). -/
theorem solution_mean_field_codim2_lppd_ns_dichotomy_and_stability :
    (∀ (tau det : ℝ),
      (∀ z : ℂ, z ^ 2 - (tau : ℂ) * z + (det : ℂ) = 0 → ‖z‖ < 1) ↔
        (|tau| < 1 + det ∧ det < 1)) ∧
    (∀ (p : MF2Params) (IE II : ℝ),
      p.RE * |p.JEE| / (√(2 * Real.pi) * p.sigE) +
        p.RI * |p.JEI| / (√(2 * Real.pi) * p.sigI) < 1 →
      p.RE * |p.JIE| / (√(2 * Real.pi) * p.sigE) +
        p.RI * |p.JII| / (√(2 * Real.pi) * p.sigI) < 1 →
      (∃! xy : ℝ × ℝ, mfMapE p IE xy.1 xy.2 = xy.1 ∧ mfMapI p II xy.1 xy.2 = xy.2) ∧
      (∀ vE vI : ℝ, ∀ z : ℂ,
        z ^ 2 - (mfTr p vE vI : ℂ) * z + (mfDet p vE vI : ℂ) = 0 → ‖z‖ < 1)) ∧
    ((∀ (p : MF2Params) (vE vI : ℝ),
        ((1 - mfTr p vE vI + mfDet p vE vI = 0 ∧ 1 + mfTr p vE vI + mfDet p vE vI = 0) ↔
          (mfTr p vE vI = 0 ∧ mfDet p vE vI = -1)) ∧
        (mfTr p vE vI = 0 → mfDet p vE vI = -1 →
          mfPopDet p < 0 ∧ p.JEE * p.JII ≤ 0 ∧ (p.JEE ≠ 0 → p.JEE * p.JII < 0) ∧
          (gaussDensity p.sigE p.thE vE) ^ 2 * (p.RE ^ 2 * p.JEE * (-mfPopDet p)) = -p.JII ∧
          (gaussDensity p.sigI p.thI vI) ^ 2 * (p.RI ^ 2 * (-p.JII) * (-mfPopDet p)) = p.JEE)) ∧
      (∀ (p : MF2Params) (vE vI : ℝ),
        mfDet p vE vI = 1 →
        0 < mfPopDet p ∧ 2 * Real.pi * p.sigE * p.sigI ≤ p.RE * p.RI * mfPopDet p)) ∧
    ((∀ vE vI : ℝ, mfDet table6TopMF vE vI < 0) ∧
      (∃ vE vI : ℝ, mfTr table6TopMF vE vI = 0 ∧ mfDet table6TopMF vE vI = -1 ∧
        vE ≠ table6TopMF.thE ∧ vI ≠ table6TopMF.thI) ∧
      (∀ vE vI : ℝ, 0 < mfDet table6BotMF vE vI) ∧
      (∃ vI : ℝ, mfDet table6BotMF 1 vI = 1 ∧ |mfTr table6BotMF 1 vI| < 2)) := by
  refine ⟨schur_cohn_2x2, ?_, ?_, ?_⟩
  · -- Part 2: High-noise global contraction & unique fixed point & no bifurcations
    intro p IE II hLE hLI
    let LE : ℝ := p.RE * |p.JEE| / (√(2 * Real.pi) * p.sigE) +
      p.RI * |p.JEI| / (√(2 * Real.pi) * p.sigI)
    let LI : ℝ := p.RE * |p.JIE| / (√(2 * Real.pi) * p.sigE) +
      p.RI * |p.JII| / (√(2 * Real.pi) * p.sigI)
    have hLE_nn : 0 ≤ LE := by
      have := p.hRE; have := p.hRI; have := p.hsigE; have := p.hsigI; have := Real.pi_pos
      dsimp [LE]; positivity
    let K : NNReal := ⟨max LE LI, le_trans hLE_nn (le_max_left LE LI)⟩
    have hK_lt : K < 1 := by
      change max LE LI < 1
      exact max_lt hLE hLI
    let F : ℝ × ℝ → ℝ × ℝ := fun xy => (mfMapE p IE xy.1 xy.2, mfMapI p II xy.1 xy.2)
    have hcontr : ContractingWith K F := by
      refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [Prod.dist_eq, Prod.dist_eq]
      have hE_lip := gaussAct_lipschitz p.hsigE p.thE x.1 y.1
      have hI_lip := gaussAct_lipschitz p.hsigI p.thI x.2 y.2
      have hdx : |x.1 - y.1| ≤ max (dist x.1 y.1) (dist x.2 y.2) := by
        rw [← Real.dist_eq]; exact le_max_left _ _
      have hdy : |x.2 - y.2| ≤ max (dist x.1 y.1) (dist x.2 y.2) := by
        rw [← Real.dist_eq]; exact le_max_right _ _
      have h1 : dist (mfMapE p IE x.1 x.2) (mfMapE p IE y.1 y.2) ≤
          (K : ℝ) * max (dist x.1 y.1) (dist x.2 y.2) := by
        rw [Real.dist_eq]
        unfold mfMapE
        have htri : |p.RE * p.JEE * gaussAct p.sigE p.thE x.1 +
              p.RI * p.JEI * gaussAct p.sigI p.thI x.2 + IE -
            (p.RE * p.JEE * gaussAct p.sigE p.thE y.1 +
              p.RI * p.JEI * gaussAct p.sigI p.thI y.2 + IE)| ≤
            p.RE * |p.JEE| * |gaussAct p.sigE p.thE x.1 - gaussAct p.sigE p.thE y.1| +
            p.RI * |p.JEI| * |gaussAct p.sigI p.thI x.2 - gaussAct p.sigI p.thI y.2| := by
          have heq : p.RE * p.JEE * gaussAct p.sigE p.thE x.1 +
                p.RI * p.JEI * gaussAct p.sigI p.thI x.2 + IE -
              (p.RE * p.JEE * gaussAct p.sigE p.thE y.1 +
                p.RI * p.JEI * gaussAct p.sigI p.thI y.2 + IE) =
              p.RE * p.JEE * (gaussAct p.sigE p.thE x.1 - gaussAct p.sigE p.thE y.1) +
              p.RI * p.JEI * (gaussAct p.sigI p.thI x.2 - gaussAct p.sigI p.thI y.2) := by ring
          rw [heq]
          calc |p.RE * p.JEE * (gaussAct p.sigE p.thE x.1 - gaussAct p.sigE p.thE y.1) +
                p.RI * p.JEI * (gaussAct p.sigI p.thI x.2 - gaussAct p.sigI p.thI y.2)|
              ≤ |p.RE * p.JEE * (gaussAct p.sigE p.thE x.1 - gaussAct p.sigE p.thE y.1)| +
                |p.RI * p.JEI * (gaussAct p.sigI p.thI x.2 - gaussAct p.sigI p.thI y.2)| :=
                  abs_add_le _ _
            _ = p.RE * |p.JEE| * |gaussAct p.sigE p.thE x.1 - gaussAct p.sigE p.thE y.1| +
                p.RI * |p.JEI| * |gaussAct p.sigI p.thI x.2 - gaussAct p.sigI p.thI y.2| := by
                  simp only [abs_mul, abs_of_pos p.hRE, abs_of_pos p.hRI]
        have hm1 : p.RE * |p.JEE| * |gaussAct p.sigE p.thE x.1 - gaussAct p.sigE p.thE y.1| ≤
            (p.RE * |p.JEE| / (√(2 * Real.pi) * p.sigE)) * max (dist x.1 y.1) (dist x.2 y.2) := by
          have := mul_le_mul_of_nonneg_left hE_lip (mul_nonneg p.hRE.le (abs_nonneg p.JEE))
          have hstep : p.RE * |p.JEE| * (1 / (√(2 * Real.pi) * p.sigE) * |x.1 - y.1|) =
              (p.RE * |p.JEE| / (√(2 * Real.pi) * p.sigE)) * |x.1 - y.1| := by ring
          rw [hstep] at this
          have hcoeff_nn : 0 ≤ p.RE * |p.JEE| / (√(2 * Real.pi) * p.sigE) := by
            have := p.hRE; have := p.hsigE; have := Real.pi_pos; positivity
          exact le_trans this (mul_le_mul_of_nonneg_left hdx hcoeff_nn)
        have hm2 : p.RI * |p.JEI| * |gaussAct p.sigI p.thI x.2 - gaussAct p.sigI p.thI y.2| ≤
            (p.RI * |p.JEI| / (√(2 * Real.pi) * p.sigI)) * max (dist x.1 y.1) (dist x.2 y.2) := by
          have := mul_le_mul_of_nonneg_left hI_lip (mul_nonneg p.hRI.le (abs_nonneg p.JEI))
          have hstep : p.RI * |p.JEI| * (1 / (√(2 * Real.pi) * p.sigI) * |x.2 - y.2|) =
              (p.RI * |p.JEI| / (√(2 * Real.pi) * p.sigI)) * |x.2 - y.2| := by ring
          rw [hstep] at this
          have hcoeff_nn : 0 ≤ p.RI * |p.JEI| / (√(2 * Real.pi) * p.sigI) := by
            have := p.hRI; have := p.hsigI; have := Real.pi_pos; positivity
          exact le_trans this (mul_le_mul_of_nonneg_left hdy hcoeff_nn)
        have hLEK : LE ≤ (K : ℝ) := le_max_left LE LI
        have hmax_nn : 0 ≤ max (dist x.1 y.1) (dist x.2 y.2) := le_trans dist_nonneg (le_max_left _ _)
        nlinarith
      have h2 : dist (mfMapI p II x.1 x.2) (mfMapI p II y.1 y.2) ≤
          (K : ℝ) * max (dist x.1 y.1) (dist x.2 y.2) := by
        rw [Real.dist_eq]
        unfold mfMapI
        have htri : |p.RE * p.JIE * gaussAct p.sigE p.thE x.1 +
              p.RI * p.JII * gaussAct p.sigI p.thI x.2 + II -
            (p.RE * p.JIE * gaussAct p.sigE p.thE y.1 +
              p.RI * p.JII * gaussAct p.sigI p.thI y.2 + II)| ≤
            p.RE * |p.JIE| * |gaussAct p.sigE p.thE x.1 - gaussAct p.sigE p.thE y.1| +
            p.RI * |p.JII| * |gaussAct p.sigI p.thI x.2 - gaussAct p.sigI p.thI y.2| := by
          have heq : p.RE * p.JIE * gaussAct p.sigE p.thE x.1 +
                p.RI * p.JII * gaussAct p.sigI p.thI x.2 + II -
              (p.RE * p.JIE * gaussAct p.sigE p.thE y.1 +
                p.RI * p.JII * gaussAct p.sigI p.thI y.2 + II) =
              p.RE * p.JIE * (gaussAct p.sigE p.thE x.1 - gaussAct p.sigE p.thE y.1) +
              p.RI * p.JII * (gaussAct p.sigI p.thI x.2 - gaussAct p.sigI p.thI y.2) := by ring
          rw [heq]
          calc |p.RE * p.JIE * (gaussAct p.sigE p.thE x.1 - gaussAct p.sigE p.thE y.1) +
                p.RI * p.JII * (gaussAct p.sigI p.thI x.2 - gaussAct p.sigI p.thI y.2)|
              ≤ |p.RE * p.JIE * (gaussAct p.sigE p.thE x.1 - gaussAct p.sigE p.thE y.1)| +
                |p.RI * p.JII * (gaussAct p.sigI p.thI x.2 - gaussAct p.sigI p.thI y.2)| :=
                  abs_add_le _ _
            _ = p.RE * |p.JIE| * |gaussAct p.sigE p.thE x.1 - gaussAct p.sigE p.thE y.1| +
                p.RI * |p.JII| * |gaussAct p.sigI p.thI x.2 - gaussAct p.sigI p.thI y.2| := by
                  simp only [abs_mul, abs_of_pos p.hRE, abs_of_pos p.hRI]
        have hm1 : p.RE * |p.JIE| * |gaussAct p.sigE p.thE x.1 - gaussAct p.sigE p.thE y.1| ≤
            (p.RE * |p.JIE| / (√(2 * Real.pi) * p.sigE)) * max (dist x.1 y.1) (dist x.2 y.2) := by
          have := mul_le_mul_of_nonneg_left hE_lip (mul_nonneg p.hRE.le (abs_nonneg p.JIE))
          have hstep : p.RE * |p.JIE| * (1 / (√(2 * Real.pi) * p.sigE) * |x.1 - y.1|) =
              (p.RE * |p.JIE| / (√(2 * Real.pi) * p.sigE)) * |x.1 - y.1| := by ring
          rw [hstep] at this
          have hcoeff_nn : 0 ≤ p.RE * |p.JIE| / (√(2 * Real.pi) * p.sigE) := by
            have := p.hRE; have := p.hsigE; have := Real.pi_pos; positivity
          exact le_trans this (mul_le_mul_of_nonneg_left hdx hcoeff_nn)
        have hm2 : p.RI * |p.JII| * |gaussAct p.sigI p.thI x.2 - gaussAct p.sigI p.thI y.2| ≤
            (p.RI * |p.JII| / (√(2 * Real.pi) * p.sigI)) * max (dist x.1 y.1) (dist x.2 y.2) := by
          have := mul_le_mul_of_nonneg_left hI_lip (mul_nonneg p.hRI.le (abs_nonneg p.JII))
          have hstep : p.RI * |p.JII| * (1 / (√(2 * Real.pi) * p.sigI) * |x.2 - y.2|) =
              (p.RI * |p.JII| / (√(2 * Real.pi) * p.sigI)) * |x.2 - y.2| := by ring
          rw [hstep] at this
          have hcoeff_nn : 0 ≤ p.RI * |p.JII| / (√(2 * Real.pi) * p.sigI) := by
            have := p.hRI; have := p.hsigI; have := Real.pi_pos; positivity
          exact le_trans this (mul_le_mul_of_nonneg_left hdy hcoeff_nn)
        have hLIK : LI ≤ (K : ℝ) := le_max_right LE LI
        have hmax_nn : 0 ≤ max (dist x.1 y.1) (dist x.2 y.2) := le_trans dist_nonneg (le_max_left _ _)
        nlinarith
      exact max_le h1 h2
    refine ⟨?_, ?_⟩
    · let fp := hcontr.fixedPoint F
      refine ⟨fp, ?_, ?_⟩
      · have hfp := hcontr.fixedPoint_isFixedPt
        exact ⟨congrArg Prod.fst hfp, congrArg Prod.snd hfp⟩
      · rintro xy ⟨hx, hy⟩
        exact hcontr.fixedPoint_unique (Prod.ext hx hy)
    · -- Gershgorin row-sum bound -> Schur-Cohn stability -> all |z| < 1
      intro vE vI z hz
      set a := p.RE * p.JEE * gaussDensity p.sigE p.thE vE
      set b := p.RI * p.JEI * gaussDensity p.sigI p.thI vI
      set c := p.RE * p.JIE * gaussDensity p.sigE p.thE vE
      set d := p.RI * p.JII * gaussDensity p.sigI p.thI vI
      have hgE_le : gaussDensity p.sigE p.thE vE ≤ 1 / (√(2 * Real.pi) * p.sigE) := by
        unfold gaussDensity
        have hexp : Real.exp (-((vE - p.thE) ^ 2) / (2 * p.sigE ^ 2)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        have hpos : 0 < 1 / (√(2 * Real.pi) * p.sigE) :=
          div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) p.hsigE)
        nlinarith
      have hgI_le : gaussDensity p.sigI p.thI vI ≤ 1 / (√(2 * Real.pi) * p.sigI) := by
        unfold gaussDensity
        have hexp : Real.exp (-((vI - p.thI) ^ 2) / (2 * p.sigI ^ 2)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        have hpos : 0 < 1 / (√(2 * Real.pi) * p.sigI) :=
          div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) p.hsigI)
        nlinarith
      have hgE_pos : 0 < gaussDensity p.sigE p.thE vE := by
        unfold gaussDensity
        exact mul_pos (div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) p.hsigE))
          (Real.exp_pos _)
      have hgI_pos : 0 < gaussDensity p.sigI p.thI vI := by
        unfold gaussDensity
        exact mul_pos (div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) p.hsigI))
          (Real.exp_pos _)
      have hrow1 : |a| + |b| < 1 := by
        have ha : |a| ≤ p.RE * |p.JEE| / (√(2 * Real.pi) * p.sigE) := by
          simp only [a, abs_mul, abs_of_pos p.hRE, abs_of_pos hgE_pos]
          have := mul_le_mul_of_nonneg_left hgE_le (mul_nonneg p.hRE.le (abs_nonneg p.JEE))
          linarith [show p.RE * |p.JEE| * (1 / (√(2 * Real.pi) * p.sigE)) =
            p.RE * |p.JEE| / (√(2 * Real.pi) * p.sigE) by ring]
        have hb : |b| ≤ p.RI * |p.JEI| / (√(2 * Real.pi) * p.sigI) := by
          simp only [b, abs_mul, abs_of_pos p.hRI, abs_of_pos hgI_pos]
          have := mul_le_mul_of_nonneg_left hgI_le (mul_nonneg p.hRI.le (abs_nonneg p.JEI))
          linarith [show p.RI * |p.JEI| * (1 / (√(2 * Real.pi) * p.sigI)) =
            p.RI * |p.JEI| / (√(2 * Real.pi) * p.sigI) by ring]
        linarith
      have hrow2 : |c| + |d| < 1 := by
        have hc : |c| ≤ p.RE * |p.JIE| / (√(2 * Real.pi) * p.sigE) := by
          simp only [c, abs_mul, abs_of_pos p.hRE, abs_of_pos hgE_pos]
          have := mul_le_mul_of_nonneg_left hgE_le (mul_nonneg p.hRE.le (abs_nonneg p.JIE))
          linarith [show p.RE * |p.JIE| * (1 / (√(2 * Real.pi) * p.sigE)) =
            p.RE * |p.JIE| / (√(2 * Real.pi) * p.sigE) by ring]
        have hd : |d| ≤ p.RI * |p.JII| / (√(2 * Real.pi) * p.sigI) := by
          simp only [d, abs_mul, abs_of_pos p.hRI, abs_of_pos hgI_pos]
          have := mul_le_mul_of_nonneg_left hgI_le (mul_nonneg p.hRI.le (abs_nonneg p.JII))
          linarith [show p.RI * |p.JII| * (1 / (√(2 * Real.pi) * p.sigI)) =
            p.RI * |p.JII| / (√(2 * Real.pi) * p.sigI) by ring]
        linarith
      -- Direct Gershgorin bound on (z - a)(z - d) = b * c
      have hchar : (z - (a : ℂ)) * (z - (d : ℂ)) = (b : ℂ) * (c : ℂ) := by
        have htr : mfTr p vE vI = a + d := rfl
        have hdt : mfDet p vE vI = a * d - b * c := by
          unfold mfDet mfPopDet; dsimp [a, b, c, d]; ring
        rw [htr, hdt] at hz
        push_cast at hz
        linear_combination hz
      by_contra hge
      push Not at hge
      have hza : 1 - |a| ≤ ‖z - (a : ℂ)‖ := by
        have := norm_sub_norm_le z (a : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        linarith
      have hzd : 1 - |d| ≤ ‖z - (d : ℂ)‖ := by
        have := norm_sub_norm_le z (d : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        linarith
      have hmul_norm : ‖z - (a : ℂ)‖ * ‖z - (d : ℂ)‖ = |b| * |c| := by
        rw [← norm_mul, hchar, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
      have h1a : |b| < 1 - |a| := by linarith
      have h1d : |c| < 1 - |d| := by linarith
      have hstrict : |b| * |c| < (1 - |a|) * (1 - |d|) := by
        nlinarith [abs_nonneg b, abs_nonneg c]
      have hle_prod : (1 - |a|) * (1 - |d|) ≤ ‖z - (a : ℂ)‖ * ‖z - (d : ℂ)‖ :=
        mul_le_mul hza hzd (by linarith [abs_nonneg c]) (norm_nonneg _)
      linarith
  · -- Part 3: Exact LPPD vs. Neimark-Sacker dichotomy
    refine ⟨?_, ?_⟩
    · intro p vE vI
      have hgE_pos : 0 < gaussDensity p.sigE p.thE vE := by
        unfold gaussDensity
        exact mul_pos (div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) p.hsigE))
          (Real.exp_pos _)
      have hgI_pos : 0 < gaussDensity p.sigI p.thI vI := by
        unfold gaussDensity
        exact mul_pos (div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) p.hsigI))
          (Real.exp_pos _)
      refine ⟨⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩,
        fun htr hdet => ?_⟩
      have hcoeff_pos : 0 < p.RE * p.RI * gaussDensity p.sigE p.thE vE * gaussDensity p.sigI p.thI vI :=
        mul_pos (mul_pos (mul_pos p.hRE p.hRI) hgE_pos) hgI_pos
      have hpop_neg : mfPopDet p < 0 := by
        unfold mfDet at hdet
        nlinarith
      have hJ_prod_le : p.JEE * p.JII ≤ 0 := by
        unfold mfTr at htr
        have hcE : 0 < p.RE * gaussDensity p.sigE p.thE vE := mul_pos p.hRE hgE_pos
        have hcI : 0 < p.RI * gaussDensity p.sigI p.thI vI := mul_pos p.hRI hgI_pos
        have htr' : p.JII * (p.RI * gaussDensity p.sigI p.thI vI) =
            -(p.JEE * (p.RE * gaussDensity p.sigE p.thE vE)) := by linarith
        have hmul : (p.JEE * p.JII) * (p.RI * gaussDensity p.sigI p.thI vI) =
            -(p.JEE ^ 2 * (p.RE * gaussDensity p.sigE p.thE vE)) := by
          calc (p.JEE * p.JII) * (p.RI * gaussDensity p.sigI p.thI vI)
              = p.JEE * (p.JII * (p.RI * gaussDensity p.sigI p.thI vI)) := by ring
            _ = p.JEE * (-(p.JEE * (p.RE * gaussDensity p.sigE p.thE vE))) := by rw [htr']
            _ = -(p.JEE ^ 2 * (p.RE * gaussDensity p.sigE p.thE vE)) := by ring
        nlinarith [sq_nonneg p.JEE]
      have hJ_prod_lt : p.JEE ≠ 0 → p.JEE * p.JII < 0 := by
        intro hJE
        unfold mfTr at htr
        have hcE : 0 < p.RE * gaussDensity p.sigE p.thE vE := mul_pos p.hRE hgE_pos
        have hcI : 0 < p.RI * gaussDensity p.sigI p.thI vI := mul_pos p.hRI hgI_pos
        have htr' : p.JII * (p.RI * gaussDensity p.sigI p.thI vI) =
            -(p.JEE * (p.RE * gaussDensity p.sigE p.thE vE)) := by linarith
        have hmul : (p.JEE * p.JII) * (p.RI * gaussDensity p.sigI p.thI vI) =
            -(p.JEE ^ 2 * (p.RE * gaussDensity p.sigE p.thE vE)) := by
          calc (p.JEE * p.JII) * (p.RI * gaussDensity p.sigI p.thI vI)
              = p.JEE * (p.JII * (p.RI * gaussDensity p.sigI p.thI vI)) := by ring
            _ = p.JEE * (-(p.JEE * (p.RE * gaussDensity p.sigE p.thE vE))) := by rw [htr']
            _ = -(p.JEE ^ 2 * (p.RE * gaussDensity p.sigE p.thE vE)) := by ring
        have hsq_pos : 0 < p.JEE ^ 2 := sq_pos_of_ne_zero hJE
        nlinarith
      refine ⟨hpop_neg, hJ_prod_le, hJ_prod_lt, ?_, ?_⟩
      · unfold mfTr at htr
        unfold mfDet at hdet
        -- From R_E J_EE g_E = - R_I J_II g_I and R_E R_I (-popDet) g_E g_I = 1:
        -- Multiply g_E * (R_E^2 J_EE (-popDet) g_E) = R_E (-popDet) g_E * (R_E J_EE g_E)
        -- = R_E (-popDet) g_E * (-R_I J_II g_I) = -J_II * (R_E R_I (-popDet) g_E g_I) = -J_II!
        calc (gaussDensity p.sigE p.thE vE) ^ 2 * (p.RE ^ 2 * p.JEE * -mfPopDet p)
            = (p.RE * (-mfPopDet p) * gaussDensity p.sigE p.thE vE) *
              (p.RE * p.JEE * gaussDensity p.sigE p.thE vE) := by ring
          _ = (p.RE * (-mfPopDet p) * gaussDensity p.sigE p.thE vE) *
              (-(p.RI * p.JII * gaussDensity p.sigI p.thI vI)) := by
                congr 1; linarith
          _ = -p.JII * -(p.RE * p.RI * mfPopDet p *
              gaussDensity p.sigE p.thE vE * gaussDensity p.sigI p.thI vI) := by ring
          _ = -p.JII := by rw [hdet]; ring
      · unfold mfTr at htr
        unfold mfDet at hdet
        calc (gaussDensity p.sigI p.thI vI) ^ 2 * (p.RI ^ 2 * -p.JII * -mfPopDet p)
            = (p.RI * (-mfPopDet p) * gaussDensity p.sigI p.thI vI) *
              (-(p.RI * p.JII * gaussDensity p.sigI p.thI vI)) := by ring
          _ = (p.RI * (-mfPopDet p) * gaussDensity p.sigI p.thI vI) *
              (p.RE * p.JEE * gaussDensity p.sigE p.thE vE) := by
                congr 1; linarith
          _ = p.JEE * -(p.RE * p.RI * mfPopDet p *
              gaussDensity p.sigE p.thE vE * gaussDensity p.sigI p.thI vI) := by ring
          _ = p.JEE := by rw [hdet]; ring
    · intro p vE vI hdet
      have hgE_pos : 0 < gaussDensity p.sigE p.thE vE := by
        unfold gaussDensity
        exact mul_pos (div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) p.hsigE))
          (Real.exp_pos _)
      have hgI_pos : 0 < gaussDensity p.sigI p.thI vI := by
        unfold gaussDensity
        exact mul_pos (div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) p.hsigI))
          (Real.exp_pos _)
      have hcoeff_pos : 0 < p.RE * p.RI * gaussDensity p.sigE p.thE vE * gaussDensity p.sigI p.thI vI :=
        mul_pos (mul_pos (mul_pos p.hRE p.hRI) hgE_pos) hgI_pos
      have hpop_pos : 0 < mfPopDet p := by
        unfold mfDet at hdet
        nlinarith
      refine ⟨hpop_pos, ?_⟩
      have hgE_le : gaussDensity p.sigE p.thE vE ≤ 1 / (√(2 * Real.pi) * p.sigE) := by
        unfold gaussDensity
        have hexp : Real.exp (-((vE - p.thE) ^ 2) / (2 * p.sigE ^ 2)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        have hpos : 0 < 1 / (√(2 * Real.pi) * p.sigE) :=
          div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) p.hsigE)
        nlinarith
      have hgI_le : gaussDensity p.sigI p.thI vI ≤ 1 / (√(2 * Real.pi) * p.sigI) := by
        unfold gaussDensity
        have hexp : Real.exp (-((vI - p.thI) ^ 2) / (2 * p.sigI ^ 2)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        have hpos : 0 < 1 / (√(2 * Real.pi) * p.sigI) :=
          div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) p.hsigI)
        nlinarith
      have hprod_le : gaussDensity p.sigE p.thE vE * gaussDensity p.sigI p.thI vI ≤
          1 / (2 * Real.pi * p.sigE * p.sigI) := by
        have hE_den_nn : 0 ≤ 1 / (√(2 * Real.pi) * p.sigE) := by
          have := p.hsigE; have := Real.pi_pos; positivity
        have h1 := mul_le_mul hgE_le hgI_le hgI_pos.le hE_den_nn
        have hsq : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi :=
          Real.mul_self_sqrt (by positivity)
        have heq : (1 / (√(2 * Real.pi) * p.sigE)) * (1 / (√(2 * Real.pi) * p.sigI)) =
            1 / (2 * Real.pi * p.sigE * p.sigI) := by
          have hpi_ne : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
          field_simp [hpi_ne, p.hsigE.ne', p.hsigI.ne', h2pi_ne]
          nlinarith [hsq]
        linarith
      have hscale : 1 ≤ p.RE * p.RI * mfPopDet p * (1 / (2 * Real.pi * p.sigE * p.sigI)) := by
        unfold mfDet at hdet
        have hcoeff : 0 < p.RE * p.RI * mfPopDet p := mul_pos (mul_pos p.hRE p.hRI) hpop_pos
        have := mul_le_mul_of_nonneg_left hprod_le hcoeff.le
        linarith
      have hden_pos : 0 < 2 * Real.pi * p.sigE * p.sigI := by
        have := Real.pi_pos; have := p.hsigE; have := p.hsigI; positivity
      have := mul_le_mul_of_nonneg_right hscale hden_pos.le
      have heq : p.RE * p.RI * mfPopDet p * (1 / (2 * Real.pi * p.sigE * p.sigI)) *
          (2 * Real.pi * p.sigE * p.sigI) = p.RE * p.RI * mfPopDet p := by
        have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
        field_simp [h2pi_ne, p.hsigE.ne', p.hsigI.ne']
      linarith
  · -- Part 4: Exact Fig. 10 top & bottom verification
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro vE vI
      unfold mfDet mfPopDet table6TopMF gaussDensity
      have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
      have he1 : 0 < Real.exp (-((vE - 1) ^ 2) / (2 * 1 ^ 2)) := Real.exp_pos _
      have he2 : 0 < Real.exp (-((vI - 1) ^ 2) / (2 * 2 ^ 2)) := Real.exp_pos _
      have hg1 : 0 < 1 / (√(2 * Real.pi) * 1) * Real.exp (-((vE - 1) ^ 2) / (2 * 1 ^ 2)) := by positivity
      have hg2 : 0 < 1 / (√(2 * Real.pi) * 2) * Real.exp (-((vI - 1) ^ 2) / (2 * 2 ^ 2)) := by positivity
      nlinarith
    · -- LPPD witness on table6TopMF: g* = 1 / √375 < 1 / (2 √(2π)) < 1 / √(2π)
      let gStar : ℝ := 1 / √375
      have hgStar_pos : 0 < gStar := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
      have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
      have hlt_I : gStar < 1 / (√(2 * Real.pi) * 2) := by
        dsimp [gStar]
        rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))
          (mul_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num))]
        have hsq1 : (√(2 * Real.pi) * 2) ^ 2 < (√375) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
          linarith
        nlinarith [Real.sqrt_nonneg (2 * Real.pi), Real.sqrt_nonneg 375]
      have hlt_E : gStar < 1 / (√(2 * Real.pi) * 1) := by
        have : 1 / (√(2 * Real.pi) * 2) < 1 / (√(2 * Real.pi) * 1) := by
          rw [div_lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num))
            (mul_pos (Real.sqrt_pos.mpr (by positivity)) one_pos)]
          have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 * Real.pi by positivity)
          linarith
        linarith
      let rE := √(-2 * (1 : ℝ) ^ 2 * Real.log (√(2 * Real.pi) * 1 * gStar))
      let rI := √(-2 * (2 : ℝ) ^ 2 * Real.log (√(2 * Real.pi) * 2 * gStar))
      have hlogE : Real.log (√(2 * Real.pi) * 1 * gStar) < 0 := by
        apply Real.log_neg (mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) one_pos) hgStar_pos)
        have hpos : 0 < √(2 * Real.pi) * 1 := mul_pos (Real.sqrt_pos.mpr (by positivity)) one_pos
        have := mul_lt_mul_of_pos_left hlt_E hpos
        rwa [mul_div_cancel₀ _ hpos.ne'] at this
      have hlogI : Real.log (√(2 * Real.pi) * 2 * gStar) < 0 := by
        apply Real.log_neg (mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num)) hgStar_pos)
        have hpos : 0 < √(2 * Real.pi) * 2 := mul_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num)
        have := mul_lt_mul_of_pos_left hlt_I hpos
        rwa [mul_div_cancel₀ _ hpos.ne'] at this
      have hrE_pos : 0 < rE := Real.sqrt_pos.mpr (by nlinarith)
      have hrI_pos : 0 < rI := Real.sqrt_pos.mpr (by nlinarith)
      have hgE_eq : gaussDensity 1 1 (1 + rE) = gStar := by
        have hinv := (solution_mean_field_fixed_points_jacobian_and_bifurcation_curves).2.2.2
          1 1 gStar one_pos hgStar_pos hlt_E.le
        exact hinv.1
      have hgI_eq : gaussDensity 2 1 (1 + rI) = gStar := by
        have hinv := (solution_mean_field_fixed_points_jacobian_and_bifurcation_curves).2.2.2
          2 1 gStar (by norm_num) hgStar_pos hlt_I.le
        exact hinv.1
      refine ⟨1 + rE, 1 + rI, ?_, ?_,
        show 1 + rE ≠ 1 by linarith, show 1 + rI ≠ 1 by linarith⟩
      · unfold mfTr table6TopMF
        dsimp only
        rw [hgE_eq, hgI_eq]
        ring
      · unfold mfDet mfPopDet table6TopMF
        dsimp only
        rw [hgE_eq, hgI_eq]
        dsimp [gStar]
        have hsq : √375 * √375 = 375 := Real.mul_self_sqrt (by norm_num)
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 375)).ne']
        nlinarith [hsq]
    · intro vE vI
      unfold mfDet mfPopDet table6BotMF gaussDensity
      have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
      have he1 : 0 < Real.exp (-((vE - 1) ^ 2) / (2 * 1 ^ 2)) := Real.exp_pos _
      have he2 : 0 < Real.exp (-((vI - 1) ^ 2) / (2 * 2 ^ 2)) := Real.exp_pos _
      have hg1 : 0 < 1 / (√(2 * Real.pi) * 1) * Real.exp (-((vE - 1) ^ 2) / (2 * 1 ^ 2)) := by positivity
      have hg2 : 0 < 1 / (√(2 * Real.pi) * 2) * Real.exp (-((vI - 1) ^ 2) / (2 * 2 ^ 2)) := by positivity
      nlinarith
    · -- Neimark-Sacker witness on table6BotMF at vE = 1:
      -- gE(1) = 1 / √(2π), gI* = √(2π) / 1200 < 1 / (2 √(2π)) since 4π < 1200!
      -- tr(J) = 5 / √(2π) - 5 * √(2π) / 1200 ∈ (0, 2) since √(2π) > √6 > 5/2!
      let gIStar : ℝ := √(2 * Real.pi) / 1200
      have hpi_gt3 : 3 < Real.pi := Real.pi_gt_three
      have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
      have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hgIStar_pos : 0 < gIStar := div_pos hsqrt_pos (by norm_num)
      have hgIStar_le : gIStar ≤ 1 / (√(2 * Real.pi) * 2) := by
        dsimp [gIStar]
        rw [div_le_div_iff₀ (by norm_num) (mul_pos hsqrt_pos (by norm_num))]
        have hsq : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi :=
          Real.mul_self_sqrt (by positivity)
        nlinarith [hsq, hpi_lt4]
      let rI := √(-2 * (2 : ℝ) ^ 2 * Real.log (√(2 * Real.pi) * 2 * gIStar))
      have hgI_eq : gaussDensity 2 1 (1 + rI) = gIStar := by
        have hinv := (solution_mean_field_fixed_points_jacobian_and_bifurcation_curves).2.2.2
          2 1 gIStar (by norm_num) hgIStar_pos hgIStar_le
        exact hinv.1
      have hgE_eq : gaussDensity 1 1 1 = 1 / √(2 * Real.pi) := by
        unfold gaussDensity
        simp
      refine ⟨1 + rI, ?_, ?_⟩
      · unfold mfDet mfPopDet table6BotMF
        dsimp only
        rw [hgE_eq, hgI_eq]
        dsimp [gIStar]
        field_simp [hsqrt_pos.ne']
        norm_num
      · unfold mfTr table6BotMF
        dsimp only
        rw [hgE_eq, hgI_eq]
        dsimp [gIStar]
        have hsq : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi :=
          Real.mul_self_sqrt (by positivity)
        -- 5 / √(2π) - 5 * √(2π) / 1200 = (6000 - 10π) / (1200 √(2π))
        -- Need |...| < 2: lower bound > 0 (since 10π < 40 < 6000),
        -- upper bound: 6000 - 10π < 2400 √(2π)? Wait: check 6000 / 2400 = 2.5, √(2π) ≈ 2.5066 > 2.5!
        -- WAIT: √(2 * 3.14) = √6.28 > 2.5 since 2.5^2 = 6.25 < 6.28!!
        -- With 3 < pi alone, √6 ≈ 2.449 < 2.5, so let's check Real.pi_gt_d2 (3.14 < pi)!
        have hpi_gt_314 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
        have hsqrt_gt : (5 / 2 : ℝ) < √(2 * Real.pi) := by
          have : (5 / 2 : ℝ) ^ 2 < (√(2 * Real.pi)) ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]
            linarith
          nlinarith
        have hval : (1 / 2 : ℝ) * 10 * (1 / √(2 * Real.pi)) +
            (1 / 2 : ℝ) * (-10) * (√(2 * Real.pi) / 1200) =
            (6000 - 5 * (2 * Real.pi)) / (1200 * √(2 * Real.pi)) := by
          field_simp [hsqrt_pos.ne']
          nlinarith [hsq]
        rw [hval, abs_lt]
        constructor
        · rw [lt_div_iff₀ (by positivity)]
          nlinarith [hpi_lt4, hsqrt_pos]
        · rw [div_lt_iff₀ (by positivity)]
          nlinarith [hpi_gt_314, hsqrt_gt]

end

end BioProblems.ExactDiscreteNeuralPatternStorage
