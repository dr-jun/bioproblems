import BioProblems.Statements.CryptStemCellOptimality

/-!
# Verified Proofs for Global Bang-Bang Optimality in Intestinal Crypt Development

Machine-checked Lean 4 proofs for Itzkovitz, Blat, Jacks, Clevers & van Oudenaarden (2012),
*Cell* 148(3):608–619:
1. Discounted conservation law and sharp pointwise bang-bang envelope
   (`solution_conservation_and_envelope`).
2. Global bang-bang sufficiency across all three parameter regimes
   (`solution_global_bang_bang_sufficiency`).
3. Symmetric-differentiation reduction and Pontryagin switching transversality
   (`solution_symmetric_diff_and_pontryagin_switch`).
-/

namespace BioProblems.Proofs.CryptStemCellOptimality

open BioProblems.Statements.CryptStemCellOptimality

theorem solution_conservation_and_envelope : TargetConservationAndEnvelope := by
  intro p n N pCtrl T hT hn hN hp hnn
  set r : ℝ := netNonStemRate p
  constructor
  · intro t ht
    have hnt := hn t ht
    have hNt := hN t ht
    have hsum : HasDerivAt (fun s => N s + n s)
        ((p.betaN * (1 - pCtrl t) * n t + r * N t) + p.betaN * pCtrl t * n t) t :=
      hNt.add hnt
    have hexp : HasDerivAt (fun s => Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t := by
      have hlin : HasDerivAt (fun s => -r * s) (-r) t := by
        simpa using (hasDerivAt_id t).const_mul (-r)
      exact hlin.exp
    have hprod := hexp.mul hsum
    have hval :
        Real.exp (-r * t) * (-r) * (N t + n t) +
          Real.exp (-r * t) * ((p.betaN * (1 - pCtrl t) * n t + r * N t) + p.betaN * pCtrl t * n t) =
        (p.betaN - r) * Real.exp (-r * t) * n t := by ring
    dsimp only [r] at hprod hval ⊢
    rw [hval] at hprod
    exact hprod
  · have hn_mono : MonotoneOn n (Set.Icc 0 T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      · intro t ht
        exact (hn t ht).continuousAt.continuousWithinAt
      · intro t ht
        exact (hn t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmem : t ∈ Set.Icc 0 T := interior_subset ht
        rw [(hn t hmem).deriv]
        exact mul_nonneg (mul_nonneg (le_of_lt p.h_betaN) (hp t hmem).1) (hnn t hmem)
    set g : ℝ → ℝ := fun s => Real.exp (-p.betaN * s) * n s
    have hg_deriv : ∀ t ∈ Set.Icc 0 T,
        HasDerivAt g (p.betaN * (pCtrl t - 1) * Real.exp (-p.betaN * t) * n t) t := by
      intro t ht
      have hexp : HasDerivAt (fun s => Real.exp (-p.betaN * s))
          (Real.exp (-p.betaN * t) * (-p.betaN)) t := by
        have hlin : HasDerivAt (fun s => -p.betaN * s) (-p.betaN) t := by
          simpa using (hasDerivAt_id t).const_mul (-p.betaN)
        exact hlin.exp
      have hprod := hexp.mul (hn t ht)
      have hval :
          Real.exp (-p.betaN * t) * (-p.betaN) * n t +
            Real.exp (-p.betaN * t) * (p.betaN * pCtrl t * n t) =
          p.betaN * (pCtrl t - 1) * Real.exp (-p.betaN * t) * n t := by ring
      rw [hval] at hprod
      exact hprod
    have hg_anti : AntitoneOn g (Set.Icc 0 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      · intro t ht
        exact (hg_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht
        exact (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmem : t ∈ Set.Icc 0 T := interior_subset ht
        rw [(hg_deriv t hmem).deriv]
        have h1 : p.betaN * (pCtrl t - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt p.h_betaN) (by linarith [(hp t hmem).2])
        have h12 : p.betaN * (pCtrl t - 1) * Real.exp (-p.betaN * t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h1 (le_of_lt (Real.exp_pos _))
        exact mul_nonpos_of_nonpos_of_nonneg h12 (hnn t hmem)
    intro t ht
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_refl 0, hT⟩
    have hTmem : T ∈ Set.Icc 0 T := ⟨hT, le_refl T⟩
    have h_lo1 : n 0 ≤ n t := hn_mono h0mem ht ht.1
    have h_hi2 : n t ≤ n T := hn_mono ht hTmem ht.2
    have h_g0 : g t ≤ g 0 := hg_anti h0mem ht ht.1
    have h_gT : g T ≤ g t := hg_anti ht hTmem ht.2
    have h_hi1 : n t ≤ n 0 * Real.exp (p.betaN * t) := by
      dsimp only [g] at h_g0
      simp only [mul_zero, Real.exp_zero, one_mul] at h_g0
      have hmul := mul_le_mul_of_nonneg_left h_g0 (le_of_lt (Real.exp_pos (p.betaN * t)))
      have hcancel : Real.exp (p.betaN * t) * (Real.exp (-p.betaN * t) * n t) = n t := by
        rw [← mul_assoc, ← Real.exp_add]
        have : p.betaN * t + -p.betaN * t = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      linarith
    have h_lo2 : n T * Real.exp (-p.betaN * (T - t)) ≤ n t := by
      dsimp only [g] at h_gT
      have hmul := mul_le_mul_of_nonneg_left h_gT (le_of_lt (Real.exp_pos (p.betaN * t)))
      have hL : Real.exp (p.betaN * t) * (Real.exp (-p.betaN * T) * n T) =
          n T * Real.exp (-p.betaN * (T - t)) := by
        rw [← mul_assoc, ← Real.exp_add]
        have : p.betaN * t + -p.betaN * T = -p.betaN * (T - t) := by ring
        rw [this, mul_comm]
      have hR : Real.exp (p.betaN * t) * (Real.exp (-p.betaN * t) * n t) = n t := by
        rw [← mul_assoc, ← Real.exp_add]
        have : p.betaN * t + -p.betaN * t = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      linarith
    constructor
    · exact max_le h_lo1 h_lo2
    · exact le_min h_hi1 h_hi2

theorem solution_global_bang_bang_sufficiency : TargetGlobalBangBangSufficiency := by
  intro p n N pCtrl T hT hn hN hp hnn
  set r : ℝ := netNonStemRate p
  have hcons := solution_conservation_and_envelope p n N pCtrl T hT hn hN hp hnn
  have hderiv := hcons.1
  have henv := hcons.2
  have hn_cont : ContinuousOn n (Set.Icc 0 T) := by
    intro t ht
    exact (hn t ht).continuousAt.continuousWithinAt
  have hintegrand_cont : ContinuousOn (fun t => Real.exp (-r * t) * n t) (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hn_cont
  have hftc :
      ∫ t in (0 : ℝ)..T, ((p.betaN - r) * Real.exp (-r * t) * n t) =
        Real.exp (-r * T) * (N T + n T) - Real.exp (-r * 0) * (N 0 + n 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hT] at ht
      exact hderiv t ht
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hT]
      have h1 : ContinuousOn (fun t => (p.betaN - r) * (Real.exp (-r * t) * n t)) (Set.Icc 0 T) :=
        continuousOn_const.mul hintegrand_cont
      simpa [mul_assoc] using h1
  have hftc' :
      (p.betaN - r) * ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * n t =
        Real.exp (-r * T) * (N T + n T) - (N 0 + n 0) := by
    have hmul :
        ∫ t in (0 : ℝ)..T, ((p.betaN - r) * Real.exp (-r * t) * n t) =
          (p.betaN - r) * ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * n t := by
      have : (fun t => (p.betaN - r) * Real.exp (-r * t) * n t) =
          (fun t => (p.betaN - r) * (Real.exp (-r * t) * n t)) := by
        funext t; ring
      rw [this, intervalIntegral.integral_const_mul]
    simp only [mul_zero, Real.exp_zero, one_mul] at hftc
    linarith
  have hNT_eq : N T = finalNonStem p (N 0) (n 0) (n T) T n := by
    unfold finalNonStem
    dsimp only [r] at hftc' ⊢
    have h1 : Real.exp (-(netNonStemRate p) * T) * (N T + n T) =
        N 0 + n 0 + (p.betaN - netNonStemRate p) * ∫ t in (0 : ℝ)..T, Real.exp (-(netNonStemRate p) * t) * n t := by
      linarith
    have hmul := congrArg (fun x => Real.exp (netNonStemRate p * T) * x) h1
    have hL : Real.exp (netNonStemRate p * T) * (Real.exp (-(netNonStemRate p) * T) * (N T + n T)) =
        N T + n T := by
      rw [← mul_assoc, ← Real.exp_add]
      have : netNonStemRate p * T + -(netNonStemRate p) * T = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith
  have hsym_cont : ContinuousOn (fun t => Real.exp (-r * t) * nSymFirst p (n 0) (n T) t) (Set.Icc 0 T) := by
    have h1 : Continuous (nSymFirst p (n 0) (n T)) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).min continuous_const
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul h1.continuousOn
  have hasym_cont : ContinuousOn (fun t => Real.exp (-r * t) * nAsymFirst p (n 0) (n T) T t) (Set.Icc 0 T) := by
    have h1 : Continuous (nAsymFirst p (n 0) (n T) T) :=
      continuous_const.max
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))))
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul h1.continuousOn
  refine ⟨hNT_eq, ?_, ?_, ?_⟩
  · intro hlt
    rw [hNT_eq]
    unfold finalNonStem
    dsimp only
    have hint_le :
        ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * n t ≤
        ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * nSymFirst p (n 0) (n T) t := by
      apply intervalIntegral.integral_mono_on hT
      · exact hintegrand_cont.intervalIntegrable_of_Icc hT
      · exact hsym_cont.intervalIntegrable_of_Icc hT
      · intro t ht
        exact mul_le_mul_of_nonneg_left (henv t ht).2 (le_of_lt (Real.exp_pos _))
    have hexp_pos : 0 < Real.exp (r * T) := Real.exp_pos _
    have hcoef_pos : 0 < p.betaN - r := by dsimp only [r]; linarith
    have hstep1 := mul_le_mul_of_nonneg_left hint_le (le_of_lt hcoef_pos)
    have hstep2 := mul_le_mul_of_nonneg_left (show N 0 + n 0 + (p.betaN - r) *
        ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * n t ≤
        N 0 + n 0 + (p.betaN - r) *
        ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * nSymFirst p (n 0) (n T) t by linarith)
      (le_of_lt hexp_pos)
    dsimp only [r] at hstep2
    linarith
  · intro hgt
    rw [hNT_eq]
    unfold finalNonStem
    dsimp only
    have hint_ge :
        ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * nAsymFirst p (n 0) (n T) T t ≤
        ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * n t := by
      apply intervalIntegral.integral_mono_on hT
      · exact hasym_cont.intervalIntegrable_of_Icc hT
      · exact hintegrand_cont.intervalIntegrable_of_Icc hT
      · intro t ht
        exact mul_le_mul_of_nonneg_left (henv t ht).1 (le_of_lt (Real.exp_pos _))
    have hexp_pos : 0 < Real.exp (r * T) := Real.exp_pos _
    have hcoef_neg : p.betaN - r < 0 := by dsimp only [r]; linarith
    have hstep1 := mul_le_mul_of_nonpos_left hint_ge (le_of_lt hcoef_neg)
    have hstep2 := mul_le_mul_of_nonneg_left (show N 0 + n 0 + (p.betaN - r) *
        ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * n t ≤
        N 0 + n 0 + (p.betaN - r) *
        ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * nAsymFirst p (n 0) (n T) T t by linarith)
      (le_of_lt hexp_pos)
    dsimp only [r] at hstep2
    linarith
  · intro heq
    rw [hNT_eq]
    unfold finalNonStem
    dsimp only
    dsimp only [r] at heq
    rw [heq, sub_self, zero_mul, add_zero]
    ring

theorem solution_symmetric_diff_and_pontryagin_switch : TargetSymmetricDiffAndPontryaginSwitch := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p psym qdiff n N
    unfold dnExtended dNExtended
    constructor <;> ring
  · intro p psym lam
    unfold dSwitchFunc
    ring
  · intro p psym lam hlam hlt
    unfold dSwitchFunc
    have : -p.betaN * (psym * lam + (1 - psym) * lam) + netNonStemRate p * lam =
        -(p.betaN - netNonStemRate p) * lam := by ring
    rw [this]
    nlinarith
  · intro p psym lam hlam hgt
    unfold dSwitchFunc
    have : -p.betaN * (psym * lam + (1 - psym) * lam) + netNonStemRate p * lam =
        -(p.betaN - netNonStemRate p) * lam := by ring
    rw [this]
    nlinarith

end BioProblems.Proofs.CryptStemCellOptimality
