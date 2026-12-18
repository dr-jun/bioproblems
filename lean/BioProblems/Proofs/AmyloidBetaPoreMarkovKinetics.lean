import BioProblems.Statements.AmyloidBetaPoreMarkovKinetics
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.Basic

/-!
# Formal Proofs for Amyloid Beta Pore Markov Kinetics and Alzheimer Calcium Dysregulation

Complete machine-verified Lean 4.33.1 + Mathlib proofs for
Ghanim Ullah, Angelo Demuro, Ian Parker & John E. Pearson (2015),
*Analyzing and Modeling the Kinetics of Amyloid Beta Pores Associated with Alzheimer's Disease
Pathology*, PLoS ONE 10(9): e0137357 (PMC4562663, PMID:26348728,
DOI:10.1371/journal.pone.0137357).
-/

namespace BioProblems.AmyloidBetaPoreMarkovKinetics

noncomputable section

open Finset Filter Topology MeasureTheory

/-! ### Private helper lemmas: improper exponential integrals -/

private lemma integral_Ioi_exp_neg_mul {k : ℝ} (hk : 0 < k) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-k * t) = 1 / k := by
  let g : ℝ → ℝ := fun t => -Real.exp (-k * t) / k
  have hcont : ContinuousWithinAt g (Set.Ici (0 : ℝ)) 0 := by
    have hc : Continuous g := by
      unfold g
      fun_prop
    exact hc.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (Real.exp (-k * x)) x := by
    intro x _
    unfold g
    have h1 : HasDerivAt (fun t : ℝ => -k * t) (-k) x := by
      have := (hasDerivAt_id' x).const_mul (-k)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-k * t)) (Real.exp (-k * x) * (-k)) x :=
      h1.exp
    have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-k * t) / k)
        (-(Real.exp (-k * x) * (-k)) / k) x :=
      h2.neg.div_const k
    refine h3.congr_deriv ?_
    have hk0 : k ≠ 0 := ne_of_gt hk
    field_simp [hk0]
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-k * x) := fun x _ =>
    le_of_lt (Real.exp_pos _)
  have htend : Tendsto g atTop (nhds (0 : ℝ)) := by
    unfold g
    have hmul : Tendsto (fun t : ℝ => -k * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hk) tendsto_id
    have hexp : Tendsto (fun t : ℝ => Real.exp (-k * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hmul
    have hdiv : Tendsto (fun t : ℝ => -Real.exp (-k * t) / k) atTop (nhds (-0 / k)) :=
      hexp.neg.div_const k
    simpa using hdiv
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg htend
  rw [hint]
  unfold g
  simp [neg_div, one_div]

private lemma integral_Ioi_mul_exp_neg_mul {k : ℝ} (hk : 0 < k) :
    ∫ t in Set.Ioi (0 : ℝ), k * Real.exp (-k * t) = 1 := by
  rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_mul hk]
  have hk0 : k ≠ 0 := ne_of_gt hk
  field_simp [hk0]

/-! ### Private helper lemmas: IP3R algebra and calculus -/

private lemma ip3rA_pos (P : IP3RParams) (p : ℝ) : 0 < ip3rA P p := by
  unfold ip3rA
  have h1 : 0 ≤ p ^ 4 := by positivity
  have h2 : 0 ≤ P.KR04 * p ^ 4 := mul_nonneg (le_of_lt P.hR04) h1
  linarith [P.hR00]

private lemma ip3rB_pos (P : IP3RParams) (p : ℝ) : 0 < ip3rB P p := by
  unfold ip3rB
  have h1 : 0 ≤ p ^ 4 := by positivity
  have h2 : 0 ≤ (P.KA24 + P.KO24) * p ^ 4 := mul_nonneg (by linarith [P.hA24, P.hO24]) h1
  linarith [P.hA20]

private lemma ip3rC_pos (P : IP3RParams) (p : ℝ) : 0 < ip3rC P p := by
  unfold ip3rC
  have h1 : 0 ≤ p ^ 4 := by positivity
  have h2 : 0 ≤ P.KI54 * p ^ 4 := mul_nonneg (le_of_lt P.hI54) h1
  linarith [P.hI50]

private lemma ip3rZ_eq_grouped (P : IP3RParams) (c p : ℝ) :
    ip3rZ P c p = ip3rA P p + ip3rB P p * c ^ 2 + ip3rC P p * c ^ 5 := by
  unfold ip3rZ ip3rA ip3rB ip3rC
  ring

private lemma ip3rZ_pos (P : IP3RParams) {c : ℝ} (hc : 0 ≤ c) (p : ℝ) :
    0 < ip3rZ P c p := by
  rw [ip3rZ_eq_grouped]
  have hA := ip3rA_pos P p
  have hB := ip3rB_pos P p
  have hC := ip3rC_pos P p
  have hc2 : 0 ≤ c ^ 2 := by positivity
  have hc5 : 0 ≤ c ^ 5 := by positivity
  nlinarith

private lemma ip3rCaPeak_pos (P : IP3RParams) (p : ℝ) : 0 < ip3rCaPeak P p := by
  unfold ip3rCaPeak
  apply Real.rpow_pos_of_pos
  exact div_pos (by linarith [ip3rA_pos P p]) (by linarith [ip3rC_pos P p])

private lemma ip3rCaPeak_pow_five (P : IP3RParams) (p : ℝ) :
    (ip3rCaPeak P p) ^ 5 = 2 * ip3rA P p / (3 * ip3rC P p) := by
  unfold ip3rCaPeak
  have hpos : 0 ≤ 2 * ip3rA P p / (3 * ip3rC P p) :=
    le_of_lt (div_pos (by linarith [ip3rA_pos P p]) (by linarith [ip3rC_pos P p]))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
  norm_num

private lemma ip3rPo_hasDerivAt_ca (P : IP3RParams) {c : ℝ} (hc : 0 ≤ c) (p : ℝ) :
    HasDerivAt (fun x : ℝ => ip3rPo P x p)
      (P.KO24 * p ^ 4 * c * (2 * ip3rA P p - 3 * ip3rC P p * c ^ 5) / (ip3rZ P c p) ^ 2) c := by
  have hfn : (fun x : ℝ => ip3rPo P x p) =
      fun x : ℝ => (P.KO24 * p ^ 4 * x ^ 2) / (ip3rA P p + ip3rB P p * x ^ 2 + ip3rC P p * x ^ 5) := by
    ext x
    unfold ip3rPo
    rw [ip3rZ_eq_grouped]
    ring
  rw [hfn]
  have hnum : HasDerivAt (fun x : ℝ => P.KO24 * p ^ 4 * x ^ 2)
      (P.KO24 * p ^ 4 * (2 * c)) c := by
    have h1 := ((hasDerivAt_id' c).pow 2).const_mul (P.KO24 * p ^ 4)
    refine h1.congr_deriv ?_
    ring
  have hden : HasDerivAt (fun x : ℝ => ip3rA P p + ip3rB P p * x ^ 2 + ip3rC P p * x ^ 5)
      (2 * ip3rB P p * c + 5 * ip3rC P p * c ^ 4) c := by
    have h1 := hasDerivAt_const c (ip3rA P p)
    have h2 := ((hasDerivAt_id' c).pow 2).const_mul (ip3rB P p)
    have h3 := ((hasDerivAt_id' c).pow 5).const_mul (ip3rC P p)
    have hsum := (h1.add h2).add h3
    refine hsum.congr_deriv ?_
    ring
  have hZne : ip3rA P p + ip3rB P p * c ^ 2 + ip3rC P p * c ^ 5 ≠ 0 := by
    rw [← ip3rZ_eq_grouped]
    exact ne_of_gt (ip3rZ_pos P hc p)
  have hq := hnum.div hden hZne
  refine hq.congr_deriv ?_
  rw [ip3rZ_eq_grouped]
  ring

private lemma ip3rPo_hasDerivAt_ip3 (P : IP3RParams) {c : ℝ} (hc : 0 ≤ c) (p : ℝ) :
    HasDerivAt (fun x : ℝ => ip3rPo P c x)
      (4 * P.KO24 * c ^ 2 * p ^ 3 * (P.KR00 + P.KA20 * c ^ 2 + P.KI50 * c ^ 5) /
        (ip3rZ P c p) ^ 2) p := by
  let D0 := P.KR00 + P.KA20 * c ^ 2 + P.KI50 * c ^ 5
  let D4 := P.KR04 + (P.KA24 + P.KO24) * c ^ 2 + P.KI54 * c ^ 5
  have hfn : (fun x : ℝ => ip3rPo P c x) =
      fun x : ℝ => (P.KO24 * c ^ 2 * x ^ 4) / (D0 + D4 * x ^ 4) := by
    ext x
    unfold ip3rPo ip3rZ
    dsimp [D0, D4]
    ring
  rw [hfn]
  have hnum : HasDerivAt (fun x : ℝ => P.KO24 * c ^ 2 * x ^ 4)
      (4 * P.KO24 * c ^ 2 * p ^ 3) p := by
    have h1 := ((hasDerivAt_id' p).pow 4).const_mul (P.KO24 * c ^ 2)
    refine h1.congr_deriv ?_
    ring
  have hden : HasDerivAt (fun x : ℝ => D0 + D4 * x ^ 4) (4 * D4 * p ^ 3) p := by
    have h1 := (hasDerivAt_const p D0).add (((hasDerivAt_id' p).pow 4).const_mul D4)
    refine h1.congr_deriv ?_
    ring
  have hZeq : D0 + D4 * p ^ 4 = ip3rZ P c p := by
    unfold ip3rZ
    dsimp [D0, D4]
    ring
  have hZne : D0 + D4 * p ^ 4 ≠ 0 := by
    rw [hZeq]
    exact ne_of_gt (ip3rZ_pos P hc p)
  have hq := hnum.div hden hZne
  refine hq.congr_deriv ?_
  rw [hZeq]
  unfold ip3rZ
  dsimp [D0, D4]
  ring

/-! ### Private helper lemmas: Hill channel calculus and BK bounds -/

private lemma hillResponse_eq_alt {M KD n c : ℝ} (hKD : 0 < KD) (hc : 0 < c) :
    hillResponse M KD n c = M * c ^ n / (c ^ n + KD ^ n) := by
  unfold hillResponse
  rw [Real.div_rpow (le_of_lt hKD) (le_of_lt hc)]
  have hcn : c ^ n ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc n)
  have hden1 : KD ^ n / c ^ n + 1 ≠ 0 := by
    have h1 : 0 < KD ^ n / c ^ n :=
      div_pos (Real.rpow_pos_of_pos hKD n) (Real.rpow_pos_of_pos hc n)
    linarith
  have hden2 : c ^ n + KD ^ n ≠ 0 := by
    have h1 : 0 < c ^ n := Real.rpow_pos_of_pos hc n
    have h2 : 0 < KD ^ n := Real.rpow_pos_of_pos hKD n
    linarith
  field_simp [hcn, hden1, hden2]
  ring

private lemma hillResponse_hasDerivAt {M KD n c : ℝ} (hKD : 0 < KD) (hc : 0 < c) :
    HasDerivAt (hillResponse M KD n)
      (M * n * KD ^ n * c ^ (n - 1) / (c ^ n + KD ^ n) ^ 2) c := by
  have heq : hillResponse M KD n =ᶠ[nhds c]
      fun x : ℝ => M * x ^ n / (x ^ n + KD ^ n) := by
    filter_upwards [eventually_gt_nhds hc] with x hx
    exact hillResponse_eq_alt hKD hx
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hrp : HasDerivAt (fun x : ℝ => x ^ n) (n * c ^ (n - 1)) c :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hc))
  have hnum : HasDerivAt (fun x : ℝ => M * x ^ n) (M * (n * c ^ (n - 1))) c :=
    hrp.const_mul M
  have hden : HasDerivAt (fun x : ℝ => x ^ n + KD ^ n) (n * c ^ (n - 1)) c := by
    exact (hrp.add (hasDerivAt_const c (KD ^ n))).congr_deriv (by ring)
  have hden_ne : c ^ n + KD ^ n ≠ 0 :=
    ne_of_gt (add_pos (Real.rpow_pos_of_pos hc n) (Real.rpow_pos_of_pos hKD n))
  have hq := hnum.div hden hden_ne
  refine hq.congr_deriv ?_
  ring

private lemma hillResponse_secondDeriv_hasDerivAt {M KD n c : ℝ} (hKD : 0 < KD) (hc : 0 < c) :
    HasDerivAt (fun x : ℝ => M * n * KD ^ n * x ^ (n - 1) / (x ^ n + KD ^ n) ^ 2)
      (M * n * KD ^ n * c ^ (n - 2) * ((n - 1) * KD ^ n - (n + 1) * c ^ n) /
        (c ^ n + KD ^ n) ^ 3) c := by
  have hrp1 : HasDerivAt (fun x : ℝ => x ^ (n - 1)) ((n - 1) * c ^ (n - 1 - 1)) c :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hc))
  have hnum : HasDerivAt (fun x : ℝ => M * n * KD ^ n * x ^ (n - 1))
      (M * n * KD ^ n * ((n - 1) * c ^ (n - 1 - 1))) c :=
    hrp1.const_mul (M * n * KD ^ n)
  have hrp0 : HasDerivAt (fun x : ℝ => x ^ n) (n * c ^ (n - 1)) c :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hc))
  have hsum : HasDerivAt (fun x : ℝ => x ^ n + KD ^ n) (n * c ^ (n - 1)) c := by
    exact (hrp0.add (hasDerivAt_const c (KD ^ n))).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => (x ^ n + KD ^ n) ^ 2)
      (2 * (c ^ n + KD ^ n) * (n * c ^ (n - 1))) c := by
    have h2 := hsum.pow 2
    refine h2.congr_deriv ?_
    ring
  have hpos : 0 < c ^ n + KD ^ n :=
    add_pos (Real.rpow_pos_of_pos hc n) (Real.rpow_pos_of_pos hKD n)
  have hden_ne : (c ^ n + KD ^ n) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hpos)
  have hq := hnum.div hden hden_ne
  refine hq.congr_deriv ?_
  have hc_sub2 : c ^ (n - 1 - 1) = c ^ (n - 2) := by ring_nf
  have hpow_mul : c ^ (n - 1) * c ^ (n - 1) = c ^ (n - 2) * c ^ n := by
    rw [← Real.rpow_add hc, ← Real.rpow_add hc]
    congr 1
    ring
  rw [hc_sub2]
  have hterm : M * n * KD ^ n * c ^ (n - 1) * (2 * (c ^ n + KD ^ n) * (n * c ^ (n - 1))) =
      2 * M * n ^ 2 * KD ^ n * (c ^ n + KD ^ n) * (c ^ (n - 2) * c ^ n) := by
    linear_combination 2 * M * n ^ 2 * KD ^ n * (c ^ n + KD ^ n) * hpow_mul
  rw [hterm]
  have hne : c ^ n + KD ^ n ≠ 0 := ne_of_gt hpos
  field_simp [hne]
  ring

private lemma rpow_lt_of_nat_pow_lt {x y : ℝ} {p q : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq : 0 < q) (h : x ^ p < y ^ q) : x ^ ((p : ℝ) / (q : ℝ)) < y := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 : (x ^ ((p : ℝ) / (q : ℝ))) ^ (q : ℝ) < y ^ (q : ℝ) := by
    rw [← Real.rpow_mul hx, div_mul_cancel₀ _ (ne_of_gt hqR),
      Real.rpow_natCast, Real.rpow_natCast]
    exact h
  exact (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hx _) hy hqR).mp h1

private lemma lt_rpow_of_lt_nat_pow {x y : ℝ} {p q : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq : 0 < q) (h : y ^ q < x ^ p) : y < x ^ ((p : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 : y ^ (q : ℝ) < (x ^ ((p : ℝ) / (q : ℝ))) ^ (q : ℝ) := by
    rw [← Real.rpow_mul hx, div_mul_cancel₀ _ (ne_of_gt hqR),
      Real.rpow_natCast, Real.rpow_natCast]
    exact h
  exact (Real.rpow_lt_rpow_iff hy (Real.rpow_nonneg hx _) hqR).mp h1

/-! ### Private helper lemmas: 1D Neumann path-Laplacian summation by parts -/

private lemma neumannLaplacian_inner {T : ℕ} (u v : Fin T → ℝ) :
    ∑ t : Fin T, u t * neumannLaplacianApply v t =
      ∑ i : Fin (T - 1),
        (u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩) *
        (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) := by
  unfold neumannLaplacianApply
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hfirst :
      ∑ t : Fin T, u t * (if h1 : t.val + 1 < T then v t - v ⟨t.val + 1, h1⟩ else 0) =
      ∑ i : Fin (T - 1), u ⟨i.val, by omega⟩ *
        (v ⟨i.val, by omega⟩ - v ⟨i.val + 1, by omega⟩) := by
    cases T with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_castSucc]
      have hlast : u (Fin.last m) *
          (if h1 : (Fin.last m).val + 1 < m + 1 then
            v (Fin.last m) - v ⟨(Fin.last m).val + 1, h1⟩ else 0) = 0 := by
        simp
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val + 1 < m + 1 := by omega
      simp [hi]
      rfl
  have hsecond :
      ∑ t : Fin T, u t * (if h0 : 0 < t.val then v t - v ⟨t.val - 1, by omega⟩ else 0) =
      ∑ i : Fin (T - 1), u ⟨i.val + 1, by omega⟩ *
        (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) := by
    cases T with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_succ]
      have hzero : u 0 *
          (if h0 : 0 < (0 : Fin (m + 1)).val then
            v 0 - v ⟨(0 : Fin (m + 1)).val - 1, by omega⟩ else 0) = 0 := by
        simp
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      rfl
  rw [hfirst, hsecond, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma precApply_inner {T : ℕ} (σb σξ : ℝ) (u v : Fin T → ℝ) :
    ∑ t : Fin T, u t * precApply σb σξ v t =
      (∑ i : Fin (T - 1),
        (u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩) *
        (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩)) / σb ^ 2 +
      (∑ t : Fin T, u t * v t) / σξ ^ 2 := by
  unfold precApply
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
  rw [neumannLaplacian_inner]

private lemma precApply_quad {T : ℕ} (σb σξ : ℝ) (h : Fin T → ℝ) :
    ∑ t : Fin T, h t * precApply σb σξ h t = baselinePrecQuad σb σξ h := by
  rw [precApply_inner]
  unfold baselinePrecQuad
  simp_rw [sq]

/-! ### Theorem 1: CTMC Block Generator `Q`, Equilibrium Flux Balance & Dimension Errata -/

/-- **Theorem 1 (CTMC Generator Conservation, Equilibrium Flux Law & Dimension Errata 1–2)**:
    For any block-partitioned continuous-time Markov chain generator `Q = ((Q_OO, Q_OC), (Q_CO, Q_CC))`
    with `nO` open states and `nC` closed states (Ullah et al. 2015, Methods):
    1. Conservation of probability gives `Q_ii = -∑_{j ≠ i} Q_ij ≤ 0` on both blocks.
    2. For any stationary distribution `(wO, wC)` (`w^T Q = 0`), total equilibrium open-to-closed
       flux equals total closed-to-open flux: `J_OC = w_O^T Q_OC u_C = w_C^T Q_CO u_O = J_CO`.
    3. When `J = J_OC > 0`, the repaired entry distributions `π_C = (w_O^T Q_OC) / J` and
       `π_O = (w_C^T Q_CO) / J` are valid probability vectors satisfying `π_C = -(w_C^T Q_CC) / J`
       and `π_O = -(w_O^T Q_OO) / J`.
    4. For mean dwell-time vectors solving `-Q_OO τ_O^{vec} = u_O` and `-Q_CC τ_C^{vec} = u_C`,
       the mean open/closed dwell times satisfy `τ_O = P_O / J`, `τ_C = P_C / J`, and the exact
       gating identity `P_O = τ_O / (τ_O + τ_C)`.
    5. **Erratum 1 (Swapped `Q_CO`/`Q_OC` dimensions)**: whenever `nO ≠ nC` (every multi-SPL pore
       model), the published dimensions `Q_CO : nO × nC`, `Q_OC : nC × nO` violate block-matrix
       conformability with `Q_OO : nO × nO` and likelihood multiplication with `Q_CC : nC × nC`,
       whereas the swapped true shapes `Q_CO : nC × nO`, `Q_OC : nO × nC` are conformable.
    6. **Erratum 2 (Diagonal matrix `W_O` vs. row vector `w_O^T`)**: whenever `2 ≤ nO`,
       treating `W_O` as an `nO × nO` diagonal matrix makes `W_O Q_OC` an `nO × nC` matrix
       (with `nO ≠ 1` rows) and `W_O Q_OC u_C` an `nO × 1` column vector rather than a scalar,
       whereas `w_O^T = u_O^T W_O` (`1 × nO`) restores scalar `J` and `1 × nC` row vector `π_C`. -/
theorem solution_ctmc_generator_equilibrium_and_dimension_errata :
    (∀ {nO nC : ℕ} (G : BlockGenerator nO nC),
      (∀ i : Fin nO,
        G.QOO i i = -(∑ j ∈ Finset.univ.erase i, G.QOO i j) - ∑ j : Fin nC, G.QOC i j ∧
        G.QOO i i ≤ 0) ∧
      (∀ i : Fin nC,
        G.QCC i i = -(∑ j ∈ Finset.univ.erase i, G.QCC i j) - ∑ j : Fin nO, G.QCO i j ∧
        G.QCC i i ≤ 0)) ∧
    (∀ {nO nC : ℕ} (G : BlockGenerator nO nC) (wO : Fin nO → ℝ) (wC : Fin nC → ℝ),
      IsStationary G wO wC → fluxOC G wO = fluxCO G wC) ∧
    (∀ {nO nC : ℕ} (G : BlockGenerator nO nC) (wO : Fin nO → ℝ) (wC : Fin nC → ℝ),
      IsStationary G wO wC → 0 < fluxOC G wO →
      (∀ j : Fin nC, 0 ≤ entryDistC G wO j) ∧
      (∑ j : Fin nC, entryDistC G wO j) = 1 ∧
      (∀ j : Fin nC, entryDistC G wO j = -(∑ i : Fin nC, wC i * G.QCC i j) / fluxOC G wO) ∧
      (∀ i : Fin nO, 0 ≤ entryDistO G wC i) ∧
      (∑ i : Fin nO, entryDistO G wC i) = 1 ∧
      (∀ i : Fin nO, entryDistO G wC i = -(∑ j : Fin nO, wO j * G.QOO j i) / fluxOC G wO)) ∧
    (∀ {nO nC : ℕ} (G : BlockGenerator nO nC) (wO : Fin nO → ℝ) (wC : Fin nC → ℝ)
      (τOvec : Fin nO → ℝ) (τCvec : Fin nC → ℝ),
      IsStationary G wO wC → 0 < fluxOC G wO →
      (∀ i : Fin nO, -(∑ j : Fin nO, G.QOO i j * τOvec j) = 1) →
      (∀ i : Fin nC, -(∑ j : Fin nC, G.QCC i j * τCvec j) = 1) →
      let τO := ∑ i : Fin nO, entryDistO G wC i * τOvec i
      let τC := ∑ j : Fin nC, entryDistC G wO j * τCvec j
      τO = totalOpenProb wO / fluxOC G wO ∧
      τC = totalClosedProb wC / fluxOC G wO ∧
      totalOpenProb wO = τO / (τO + τC) ∧
      totalClosedProb wC = τC / (τO + τC)) ∧
    (∀ nO nC : ℕ, nO ≠ nC →
      ¬ canBlockRow (nO, nO) (publishedQOCShape nO nC) ∧
      ¬ canMul (nC, nC) (publishedQCOShape nO nC) ∧
      canBlockRow (nO, nO) (trueQOCShape nO nC) ∧
      canMul (nC, nC) (trueQCOShape nO nC) ∧
      canMul (trueQCOShape nO nC) (nO, nO)) ∧
    (∀ nO nC : ℕ, 2 ≤ nO →
      (diagWOShape nO).1 ≠ 1 ∧
      canMul (rowVecWOShape nO) (trueQOCShape nO nC) ∧
      (rowVecWOShape nO).1 = 1) := by
  have hflux_eq : ∀ {nO nC : ℕ} (G : BlockGenerator nO nC) (wO : Fin nO → ℝ) (wC : Fin nC → ℝ),
      IsStationary G wO wC → fluxOC G wO = fluxCO G wC := by
    intro nO nC G wO wC ⟨_, _, _, hstatO, _⟩
    have hrow : ∑ i : Fin nO, wO i * ((∑ j : Fin nO, G.QOO i j) + ∑ j : Fin nC, G.QOC i j) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [G.rowSum_O i, mul_zero]
    have hrow2 :
        (∑ j : Fin nO, ∑ i : Fin nO, wO i * G.QOO i j) + fluxOC G wO = 0 := by
      unfold fluxOC
      have h1 : ∑ i : Fin nO, wO i * ((∑ j : Fin nO, G.QOO i j) + ∑ j : Fin nC, G.QOC i j) =
          (∑ i : Fin nO, ∑ j : Fin nO, wO i * G.QOO i j) +
          (∑ i : Fin nO, ∑ j : Fin nC, wO i * G.QOC i j) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [h1, Finset.sum_comm (f := fun i j => wO i * G.QOO i j)] at hrow
      exact hrow
    have hstat_sum :
        (∑ j : Fin nO, ∑ i : Fin nO, wO i * G.QOO i j) + fluxCO G wC = 0 := by
      unfold fluxCO
      have h0 : ∑ j : Fin nO,
          ((∑ i : Fin nO, wO i * G.QOO i j) + ∑ i : Fin nC, wC i * G.QCO i j) = 0 :=
        Finset.sum_eq_zero fun j _ => hstatO j
      rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun j i => wC i * G.QCO i j)] at h0
      exact h0
    linarith
  refine ⟨?_, hflux_eq, ?_, ?_, ?_, ?_⟩
  · intro nO nC G
    constructor
    · intro i
      have hs := G.rowSum_O i
      have her := Finset.add_sum_erase Finset.univ (fun j => G.QOO i j) (Finset.mem_univ i)
      have heq : G.QOO i i = -(∑ j ∈ Finset.univ.erase i, G.QOO i j) - ∑ j : Fin nC, G.QOC i j := by
        linarith
      refine ⟨heq, ?_⟩
      have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase i, G.QOO i j :=
        Finset.sum_nonneg fun j hj => G.nonneg_QOO_off i j (Finset.ne_of_mem_erase hj).symm
      have h2 : 0 ≤ ∑ j : Fin nC, G.QOC i j := Finset.sum_nonneg fun j _ => G.nonneg_QOC i j
      linarith
    · intro i
      have hs := G.rowSum_C i
      have her := Finset.add_sum_erase Finset.univ (fun j => G.QCC i j) (Finset.mem_univ i)
      have heq : G.QCC i i = -(∑ j ∈ Finset.univ.erase i, G.QCC i j) - ∑ j : Fin nO, G.QCO i j := by
        linarith
      refine ⟨heq, ?_⟩
      have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase i, G.QCC i j :=
        Finset.sum_nonneg fun j hj => G.nonneg_QCC_off i j (Finset.ne_of_mem_erase hj).symm
      have h2 : 0 ≤ ∑ j : Fin nO, G.QCO i j := Finset.sum_nonneg fun j _ => G.nonneg_QCO i j
      linarith
  · intro nO nC G wO wC hstat hJpos
    have hJeq := hflux_eq G wO wC hstat
    rcases hstat with ⟨hwO, hwC, _, hstatO, hstatC⟩
    have hJne : fluxOC G wO ≠ 0 := ne_of_gt hJpos
    have hJCOpos : 0 < fluxCO G wC := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      unfold entryDistC
      exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hwO i) (G.nonneg_QOC i j))
        (le_of_lt hJpos)
    · unfold entryDistC fluxOC
      rw [← Finset.sum_div, Finset.sum_comm]
      exact div_self hJne
    · intro j
      unfold entryDistC
      have h := hstatC j
      have heq : ∑ i : Fin nO, wO i * G.QOC i j = -(∑ i : Fin nC, wC i * G.QCC i j) := by linarith
      rw [heq]
    · intro i
      unfold entryDistO
      exact div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hwC j) (G.nonneg_QCO j i))
        (le_of_lt hJCOpos)
    · unfold entryDistO fluxCO
      rw [← Finset.sum_div, Finset.sum_comm]
      exact div_self (ne_of_gt hJCOpos)
    · intro i
      unfold entryDistO
      rw [← hJeq]
      have h := hstatO i
      have heq : ∑ j : Fin nC, wC j * G.QCO j i = -(∑ j : Fin nO, wO j * G.QOO j i) := by linarith
      rw [heq]
  · intro nO nC G wO wC τOvec τCvec hstat hJpos hτO hτC
    have hJeq := hflux_eq G wO wC hstat
    rcases hstat with ⟨_, _, hsum1, hstatO, hstatC⟩
    have hJne : fluxOC G wO ≠ 0 := ne_of_gt hJpos
    have hτO_eq : ∑ i : Fin nO, entryDistO G wC i * τOvec i = totalOpenProb wO / fluxOC G wO := by
      unfold entryDistO totalOpenProb
      rw [← hJeq]
      have hstep : ∀ i : Fin nO,
          (∑ j : Fin nC, wC j * G.QCO j i) / fluxOC G wO * τOvec i =
          (-(∑ j : Fin nO, wO j * G.QOO j i) * τOvec i) / fluxOC G wO := by
        intro i
        have h := hstatO i
        have heq : ∑ j : Fin nC, wC j * G.QCO j i = -(∑ j : Fin nO, wO j * G.QOO j i) := by
          linarith
        rw [heq, div_mul_eq_mul_div]
      simp_rw [hstep, ← Finset.sum_div]
      congr 1
      calc
        ∑ i : Fin nO, -(∑ j : Fin nO, wO j * G.QOO j i) * τOvec i
            = ∑ i : Fin nO, ∑ j : Fin nO, -(wO j * G.QOO j i * τOvec i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        _ = ∑ j : Fin nO, ∑ i : Fin nO, wO j * -(G.QOO j i * τOvec i) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ j : Fin nO, wO j * -(∑ i : Fin nO, G.QOO j i * τOvec i) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Finset.mul_sum, ← Finset.sum_neg_distrib]
        _ = ∑ j : Fin nO, wO j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hτO j, mul_one]
    have hτC_eq : ∑ j : Fin nC, entryDistC G wO j * τCvec j = totalClosedProb wC / fluxOC G wO := by
      unfold entryDistC totalClosedProb
      have hstep : ∀ j : Fin nC,
          (∑ i : Fin nO, wO i * G.QOC i j) / fluxOC G wO * τCvec j =
          (-(∑ i : Fin nC, wC i * G.QCC i j) * τCvec j) / fluxOC G wO := by
        intro j
        have h := hstatC j
        have heq : ∑ i : Fin nO, wO i * G.QOC i j = -(∑ i : Fin nC, wC i * G.QCC i j) := by
          linarith
        rw [heq, div_mul_eq_mul_div]
      simp_rw [hstep, ← Finset.sum_div]
      congr 1
      calc
        ∑ j : Fin nC, -(∑ i : Fin nC, wC i * G.QCC i j) * τCvec j
            = ∑ j : Fin nC, ∑ i : Fin nC, -(wC i * G.QCC i j * τCvec j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        _ = ∑ i : Fin nC, ∑ j : Fin nC, wC i * -(G.QCC i j * τCvec j) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin nC, wC i * -(∑ j : Fin nC, G.QCC i j * τCvec j) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.mul_sum, ← Finset.sum_neg_distrib]
        _ = ∑ i : Fin nC, wC i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hτC i, mul_one]
    have hsumτ :
        (∑ i : Fin nO, entryDistO G wC i * τOvec i) +
        (∑ j : Fin nC, entryDistC G wO j * τCvec j) = 1 / fluxOC G wO := by
      rw [hτO_eq, hτC_eq, ← add_div]
      unfold totalOpenProb totalClosedProb
      rw [hsum1]
    refine ⟨hτO_eq, hτC_eq, ?_, ?_⟩
    · rw [hsumτ, hτO_eq]
      field_simp [hJne]
    · rw [hsumτ, hτC_eq]
      field_simp [hJne]
  · intro nO nC hne
    unfold canBlockRow canMul publishedQOCShape publishedQCOShape trueQOCShape trueQCOShape
    refine ⟨hne, fun h => hne h.symm, rfl, rfl, rfl⟩
  · intro nO nC hnO
    unfold diagWOShape rowVecWOShape canMul trueQOCShape
    refine ⟨by omega, rfl, rfl⟩

/-! ### Theorem 2: Aβ42 Pore Dwell-Time Likelihood (Erratum 3), 3-State Linear Chain, Detailed Balance & BIC -/

/-- **Theorem 2 (Dwell-Time Likelihood Erratum 3, 3-State Type 2 Pore, Kolmogorov Cycle Law & BIC)**:
    1. **Erratum 3 (Unnormalized dwell-time likelihood RHS)**: for every 2-state channel
       `C ↔ O` (`ko, kc > 0`), the exact joint dwell PDF `f_exact(tC, tO) = ko kc exp(-ko tC - kc tO)`
       integrates over `(0, ∞)^2` to `1`, whereas the published RHS `f_pub(tC, tO) = ko exp(-ko tC - kc tO)`
       (omitting `Q_OC u_C = kc`) integrates to `1 / kc`, equaling `1` iff `kc = 1` (and at
       `kc = 35.48 s^{-1}` giving `25 / 887 < 1 / 35`).
    2. **Simplest 3-state linear Type 2 Aβ42 pore (`0 ↔ 1 ↔ 2`, Fig. 4A)**: for all
       `k01, k10, k12, k21 > 0`, `threeStateLinearStatO/C` is stationary, with exact
       `P_O = k01 (k21 + k12) / (k10 k21 + k01 (k21 + k12))`, exact mean closed dwell time
       `τ_C = 1 / k01`, and exact mean open dwell time `τ_O = (k21 + k12) / (k10 k21)`.
    3. **Kolmogorov Cycle Criterion (Detailed Balance)**: a 3-state cyclic pore admits a strictly
       positive stationary distribution satisfying pairwise detailed balance iff
       `k01 k12 k20 = k10 k21 k02`; moreover, the published unconstrained Type 2 cyclic fit rates
       strictly violate detailed balance (`k01 k12 k20 ≠ k10 k21 k02`).
    4. **Multi-Experiment Log-Likelihood & BIC Penalty**: `multiExpLogLik L = ln(∏ L_i)` for
       positive likelihoods, and adding parameters (`k1 < k2`) without increasing `ln L` strictly
       worsens (increases) `BIC` for every sample size `N > 1`. -/
theorem solution_abeta_pore_dwell_likelihood_and_detailed_balance :
    (∀ ko kc : ℝ, 0 < ko → 0 < kc →
      (∫ tC in Set.Ioi (0 : ℝ), ∫ tO in Set.Ioi (0 : ℝ), twoStateDwellExact ko kc tC tO) = 1 ∧
      (∫ tC in Set.Ioi (0 : ℝ), ∫ tO in Set.Ioi (0 : ℝ), twoStateDwellPub ko kc tC tO) = 1 / kc ∧
      ((∫ tC in Set.Ioi (0 : ℝ), ∫ tO in Set.Ioi (0 : ℝ), twoStateDwellPub ko kc tC tO) = 1 ↔
        kc = 1)) ∧
    ((1 : ℝ) / (3548 / 100) = 25 / 887 ∧ (25 / 887 : ℝ) < 1 / 35) ∧
    (∀ (k01 k10 k12 k21 : ℝ) (h01 : 0 < k01) (h10 : 0 < k10) (h12 : 0 < k12) (h21 : 0 < k21),
      let G := threeStateLinearGen k01 k10 k12 k21 (le_of_lt h01) (le_of_lt h10)
        (le_of_lt h12) (le_of_lt h21)
      let wO := threeStateLinearStatO k01 k10 k12 k21
      let wC := threeStateLinearStatC k01 k10 k12 k21
      let τOvec : Fin 2 → ℝ := ![(k21 + k12) / (k10 * k21), (k10 + k12 + k21) / (k10 * k21)]
      let τCvec : Fin 1 → ℝ := ![1 / k01]
      IsStationary G wO wC ∧
      totalOpenProb wO = k01 * (k21 + k12) / (k10 * k21 + k01 * (k21 + k12)) ∧
      (∀ i : Fin 2, -(∑ j : Fin 2, G.QOO i j * τOvec j) = 1) ∧
      (∀ i : Fin 1, -(∑ j : Fin 1, G.QCC i j * τCvec j) = 1) ∧
      (∑ i : Fin 2, entryDistO G wC i * τOvec i) = (k21 + k12) / (k10 * k21) ∧
      (∑ j : Fin 1, entryDistC G wO j * τCvec j) = 1 / k01) ∧
    (∀ r : ThreeStateCyclicRates,
      (∃ w : Fin 3 → ℝ, SatisfiesDetailedBalance3 r w) ↔
      r.k01 * r.k12 * r.k20 = r.k10 * r.k21 * r.k02) ∧
    ((1068 / 1000 : ℝ) * (5442 / 1000) * (9175 / 10 ^ 13) ≠
      (3548 / 100) * (5095 / 100) * (8916 / 10 ^ 15)) ∧
    (∀ {m : ℕ} (L : Fin m → ℝ), (∀ i : Fin m, 0 < L i) →
      multiExpLogLik L = Real.log (∏ i : Fin m, L i)) ∧
    (∀ logLik k1 k2 N : ℝ, 1 < N → k1 < k2 →
      bicScore logLik k1 N < bicScore logLik k2 N) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ko kc hko hkc
    have hexact :
        (∫ tC in Set.Ioi (0 : ℝ), ∫ tO in Set.Ioi (0 : ℝ), twoStateDwellExact ko kc tC tO) = 1 := by
      unfold twoStateDwellExact
      have hinner : ∀ tC : ℝ,
          (∫ tO in Set.Ioi (0 : ℝ), ko * Real.exp (-ko * tC) * (kc * Real.exp (-kc * tO))) =
          ko * Real.exp (-ko * tC) := fun tC => by
        rw [MeasureTheory.integral_const_mul, integral_Ioi_mul_exp_neg_mul hkc, mul_one]
      simp_rw [hinner]
      exact integral_Ioi_mul_exp_neg_mul hko
    have hpub :
        (∫ tC in Set.Ioi (0 : ℝ), ∫ tO in Set.Ioi (0 : ℝ), twoStateDwellPub ko kc tC tO) = 1 / kc := by
      unfold twoStateDwellPub
      simp_rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_mul hkc,
        MeasureTheory.integral_mul_const, integral_Ioi_mul_exp_neg_mul hko, one_mul]
    refine ⟨hexact, hpub, ?_⟩
    rw [hpub]
    have hkcne : kc ≠ 0 := ne_of_gt hkc
    constructor
    · intro h
      have h1 : (1 : ℝ) = kc := by
        calc (1 : ℝ) = (1 / kc) * kc := by field_simp [hkcne]
        _ = 1 * kc := by rw [h]
        _ = kc := one_mul kc
      exact h1.symm
    · intro h
      rw [h]
      norm_num
  · norm_num
  · intro k01 k10 k12 k21 h01 h10 h12 h21
    have hZpos : 0 < k10 * k21 + k01 * k21 + k01 * k12 := by positivity
    have hZne : k10 * k21 + k01 * k21 + k01 * k12 ≠ 0 := ne_of_gt hZpos
    have h01ne : k01 ≠ 0 := ne_of_gt h01
    have h10ne : k10 ≠ 0 := ne_of_gt h10
    have h21ne : k21 ≠ 0 := ne_of_gt h21
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i <;> simp only [threeStateLinearStatO] <;> positivity
      · intro j
        fin_cases j
        unfold threeStateLinearStatC
        positivity
      · simp [Fin.sum_univ_two, threeStateLinearStatO, threeStateLinearStatC]
        field_simp [hZne]
        ring
      · intro j
        fin_cases j <;>
          simp [Fin.sum_univ_two, threeStateLinearGen, threeStateLinearStatO,
            threeStateLinearStatC] <;> field_simp [hZne] <;> ring
      · intro j
        fin_cases j
        simp [Fin.sum_univ_two, threeStateLinearGen, threeStateLinearStatO, threeStateLinearStatC]
        field_simp [hZne]
        ring
    · unfold totalOpenProb threeStateLinearStatO
      simp [Fin.sum_univ_two]
      have hZ2 : k10 * k21 + k01 * (k21 + k12) = k10 * k21 + k01 * k21 + k01 * k12 := by ring
      rw [hZ2]
      field_simp [hZne]
    · intro i
      fin_cases i <;>
        simp [Fin.sum_univ_two, threeStateLinearGen] <;> field_simp [h10ne, h21ne] <;> ring
    · intro i
      fin_cases i
      simp [threeStateLinearGen]
      field_simp [h01ne]
    · simp [Fin.sum_univ_two, entryDistO, fluxCO, threeStateLinearGen, threeStateLinearStatC]
      have hnum : k10 * k21 / (k10 * k21 + k01 * k21 + k01 * k12) * k01 ≠ 0 := by positivity
      field_simp [hnum, h10ne, h21ne]
    · simp [Fin.sum_univ_two, entryDistC, fluxOC, threeStateLinearGen, threeStateLinearStatO]
      have hnum : k01 * k21 / (k10 * k21 + k01 * k21 + k01 * k12) * k10 ≠ 0 := by positivity
      field_simp [hnum, h01ne]
  · intro r
    constructor
    · rintro ⟨w, hwpos, _, h01, h12, h20⟩
      have hw0 : w 0 ≠ 0 := ne_of_gt (hwpos 0)
      have hw1 : w 1 ≠ 0 := ne_of_gt (hwpos 1)
      have hw2 : w 2 ≠ 0 := ne_of_gt (hwpos 2)
      have hprod : (w 0 * r.k01) * (w 1 * r.k12) * (w 2 * r.k20) =
          (w 1 * r.k10) * (w 2 * r.k21) * (w 0 * r.k02) := by
        rw [h01, h12, h20]
      have hfac : (w 0 * w 1 * w 2) * (r.k01 * r.k12 * r.k20 - r.k10 * r.k21 * r.k02) = 0 := by
        linarith
      have hwprod : w 0 * w 1 * w 2 ≠ 0 := mul_ne_zero (mul_ne_zero hw0 hw1) hw2
      rcases mul_eq_zero.mp hfac with h | h
      · exact (hwprod h).elim
      · linarith
    · intro hkolm
      let Z := r.k10 * r.k21 + r.k01 * r.k21 + r.k01 * r.k12
      have hZpos : 0 < Z := by
        dsimp [Z]
        have := r.h01; have := r.h10; have := r.h12; have := r.h21
        positivity
      have hZne : Z ≠ 0 := ne_of_gt hZpos
      let w : Fin 3 → ℝ := fun i =>
        match i.val with
        | 0 => r.k10 * r.k21 / Z
        | 1 => r.k01 * r.k21 / Z
        | _ => r.k01 * r.k12 / Z
      refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · simp only [w]
          have := r.h10; have := r.h21
          positivity
        · simp only [w]
          have := r.h01; have := r.h21
          positivity
        · simp only [w]
          have := r.h01; have := r.h12
          positivity
      · simp only [w, Fin.val_zero, Fin.val_one, Fin.val_two]
        field_simp [hZne]
        dsimp only [Z]
        ring
      · simp only [w, Fin.val_zero, Fin.val_one]
        field_simp [hZne]
      · simp only [w, Fin.val_one, Fin.val_two]
        field_simp [hZne]
      · simp only [w, Fin.val_zero, Fin.val_two]
        field_simp [hZne]
        linear_combination hkolm
  · norm_num
  · intro m L hL
    unfold multiExpLogLik
    rw [Real.log_prod fun i _ => ne_of_gt (hL i)]
  · intro logLik k1 k2 N hN hk
    unfold bicScore
    have hlogN : 0 < Real.log N := Real.log_pos hN
    nlinarith

/-! ### Theorem 3: 7-State IP3R Biphasic `[Ca2+]` Bell-Curve Global Maximum (Eq. (1)) -/

/-- **Theorem 3 (7-State IP3R Biphasic `[Ca2+]` Bell-Curve Maximum, Eq. (1))**:
    For any positive 7-state IP3R parameters `P` and fixed `[IP3] = p > 0`:
    1. Open probability is strictly bounded in `(0, K_O24 / (K_A24 + K_O24)) ⊂ (0, 1)` for all
       `c = [Ca2+] > 0`.
    2. Exact derivative: `∂P_o/∂c = K_O24 p^4 c (2 A(p) - 3 C(p) c^5) / Z(c, p)^2`.
    3. Biphasic gating: `c ↦ P_o(c, p)` is strictly increasing on `(0, c*(p)]` (activation)
       and strictly decreasing on `[c*(p), ∞)` (high-`Ca2+` inhibition, explaining the Fig. 10A
       dip near large Aβ pores), where `c*(p) = ((2/3) A(p) / C(p))^{1/5} > 0` is the unique
       global maximizer on `(0, ∞)`.
    4. Exact global peak value:
       `P_o(c*(p), p) = K_O24 p^4 / (B(p) + 5 (A(p)/3)^{3/5} (C(p)/2)^{2/5})`.
    5. Published parameter audit at `[IP3] = 100 nM = 0.1 μM` (Fig. 10A):
       `c*(0.1) ∈ (2.89, 2.90) μM`, `P_o(c*(0.1), 0.1) > 0.79`, and universal ceiling
       `K_O24 / (K_A24 + K_O24) = 912 / 1139 < 801 / 1000`. -/
theorem solution_ip3r_biphasic_bell_curve_maximum :
    (∀ (P : IP3RParams) (c p : ℝ), 0 < c → 0 < p →
      0 < ip3rPo P c p ∧ ip3rPo P c p < P.KO24 / (P.KA24 + P.KO24) ∧
      P.KO24 / (P.KA24 + P.KO24) < 1) ∧
    (∀ (P : IP3RParams) (c p : ℝ), 0 < c →
      HasDerivAt (fun x : ℝ => ip3rPo P x p)
        (P.KO24 * p ^ 4 * c * (2 * ip3rA P p - 3 * ip3rC P p * c ^ 5) / (ip3rZ P c p) ^ 2) c) ∧
    (∀ (P : IP3RParams) (p : ℝ), 0 < p →
      0 < ip3rCaPeak P p ∧
      StrictMonoOn (fun c : ℝ => ip3rPo P c p) (Set.Ioc 0 (ip3rCaPeak P p)) ∧
      StrictAntiOn (fun c : ℝ => ip3rPo P c p) (Set.Ici (ip3rCaPeak P p)) ∧
      (∀ c : ℝ, 0 < c → c ≠ ip3rCaPeak P p →
        ip3rPo P c p < ip3rPo P (ip3rCaPeak P p) p) ∧
      ip3rPo P (ip3rCaPeak P p) p =
        P.KO24 * p ^ 4 /
          (ip3rB P p + 5 * (ip3rA P p / 3) ^ ((3 : ℝ) / 5) * (ip3rC P p / 2) ^ ((2 : ℝ) / 5))) ∧
    ((289 / 100 : ℝ) < ip3rCaPeak ip3rPaperParams (1 / 10) ∧
      ip3rCaPeak ip3rPaperParams (1 / 10) < 290 / 100 ∧
      (79 / 100 : ℝ) < ip3rPo ip3rPaperParams (ip3rCaPeak ip3rPaperParams (1 / 10)) (1 / 10) ∧
      ip3rPaperParams.KO24 / (ip3rPaperParams.KA24 + ip3rPaperParams.KO24) = 912 / 1139) := by
  have hbiphasic : ∀ (P : IP3RParams) (p : ℝ), 0 < p →
      0 < ip3rCaPeak P p ∧
      StrictMonoOn (fun c : ℝ => ip3rPo P c p) (Set.Ioc 0 (ip3rCaPeak P p)) ∧
      StrictAntiOn (fun c : ℝ => ip3rPo P c p) (Set.Ici (ip3rCaPeak P p)) ∧
      (∀ c : ℝ, 0 < c → c ≠ ip3rCaPeak P p →
        ip3rPo P c p < ip3rPo P (ip3rCaPeak P p) p) ∧
      ip3rPo P (ip3rCaPeak P p) p =
        P.KO24 * p ^ 4 /
          (ip3rB P p + 5 * (ip3rA P p / 3) ^ ((3 : ℝ) / 5) * (ip3rC P p / 2) ^ ((2 : ℝ) / 5)) := by
    intro P p hp
    have hcstar_pos : 0 < ip3rCaPeak P p := ip3rCaPeak_pos P p
    have hApos := ip3rA_pos P p
    have hBpos := ip3rB_pos P p
    have hCpos := ip3rC_pos P p
    have hpow5 := ip3rCaPeak_pow_five P p
    have hcont : ContinuousOn (fun c : ℝ => ip3rPo P c p) (Set.Ioi 0) := by
      intro x hx
      exact (ip3rPo_hasDerivAt_ca P (le_of_lt hx) p).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn (fun c : ℝ => ip3rPo P c p) (Set.Ioc 0 (ip3rCaPeak P p)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioc 0 (ip3rCaPeak P p))
      · exact hcont.mono Set.Ioc_subset_Ioi_self
      · intro x hx
        rw [interior_Ioc] at hx
        have hd := ip3rPo_hasDerivAt_ca P (le_of_lt hx.1) p
        rw [hd.deriv]
        have hx5 : x ^ 5 < (ip3rCaPeak P p) ^ 5 :=
          pow_lt_pow_left₀ hx.2 (le_of_lt hx.1) (by omega)
        rw [hpow5] at hx5
        have h3C : 0 < 3 * ip3rC P p := by linarith
        have hsub : 0 < 2 * ip3rA P p - 3 * ip3rC P p * x ^ 5 := by
          have hmul := (lt_div_iff₀ h3C).mp hx5
          linarith
        have hZpos := ip3rZ_pos P (le_of_lt hx.1) p
        have hO24 := P.hO24
        have hx1 := hx.1
        positivity
    have hanti : StrictAntiOn (fun c : ℝ => ip3rPo P c p) (Set.Ici (ip3rCaPeak P p)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici (ip3rCaPeak P p))
      · exact hcont.mono (fun x hx => lt_of_lt_of_le hcstar_pos hx)
      · intro x hx
        rw [interior_Ici] at hx
        have hxpos : 0 < x := lt_trans hcstar_pos hx
        have hd := ip3rPo_hasDerivAt_ca P (le_of_lt hxpos) p
        rw [hd.deriv]
        have hx5 : (ip3rCaPeak P p) ^ 5 < x ^ 5 :=
          pow_lt_pow_left₀ hx (le_of_lt hcstar_pos) (by omega)
        rw [hpow5] at hx5
        have h3C : 0 < 3 * ip3rC P p := by linarith
        have hsub : 2 * ip3rA P p - 3 * ip3rC P p * x ^ 5 < 0 := by
          have hmul := (div_lt_iff₀ h3C).mp hx5
          linarith
        have hZpos := ip3rZ_pos P (le_of_lt hxpos) p
        have hnum_neg : P.KO24 * p ^ 4 * x * (2 * ip3rA P p - 3 * ip3rC P p * x ^ 5) < 0 :=
          mul_neg_of_pos_of_neg (by have := P.hO24; positivity) hsub
        exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hZpos)
    have hmax : ∀ c : ℝ, 0 < c → c ≠ ip3rCaPeak P p →
        ip3rPo P c p < ip3rPo P (ip3rCaPeak P p) p := by
      intro c hc hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmono ⟨hc, le_of_lt hlt⟩ ⟨hcstar_pos, le_rfl⟩ hlt
      · exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hgt)) hgt
    have hpeak : ip3rPo P (ip3rCaPeak P p) p =
        P.KO24 * p ^ 4 /
          (ip3rB P p + 5 * (ip3rA P p / 3) ^ ((3 : ℝ) / 5) * (ip3rC P p / 2) ^ ((2 : ℝ) / 5)) := by
      unfold ip3rPo
      rw [ip3rZ_eq_grouped, hpow5]
      have hCne : ip3rC P p ≠ 0 := ne_of_gt hCpos
      have hcs2_pos : 0 < (ip3rCaPeak P p) ^ 2 := sq_pos_of_pos hcstar_pos
      have hcs2_ne : (ip3rCaPeak P p) ^ 2 ≠ 0 := ne_of_gt hcs2_pos
      have hZ_simp :
          ip3rA P p + ip3rB P p * (ip3rCaPeak P p) ^ 2 +
            ip3rC P p * (2 * ip3rA P p / (3 * ip3rC P p)) =
          (ip3rB P p + (5 * (ip3rA P p / 3)) / (ip3rCaPeak P p) ^ 2) *
            (ip3rCaPeak P p) ^ 2 := by
        field_simp [hCne, hcs2_ne]
        ring
      rw [hZ_simp]
      have hratio : (5 * (ip3rA P p / 3)) / (ip3rCaPeak P p) ^ 2 =
          5 * (ip3rA P p / 3) ^ ((3 : ℝ) / 5) * (ip3rC P p / 2) ^ ((2 : ℝ) / 5) := by
        have hA3 : 0 < ip3rA P p / 3 := by linarith
        have hC2 : 0 < ip3rC P p / 2 := by linarith
        have hcs2_eq : (ip3rCaPeak P p) ^ 2 =
            (ip3rA P p / 3) ^ ((2 : ℝ) / 5) / (ip3rC P p / 2) ^ ((2 : ℝ) / 5) := by
          unfold ip3rCaPeak
          have harg : 2 * ip3rA P p / (3 * ip3rC P p) = (ip3rA P p / 3) / (ip3rC P p / 2) := by
            field_simp [hCne]
          rw [harg, Real.div_rpow (le_of_lt hA3) (le_of_lt hC2), div_pow]
          rw [← Real.rpow_natCast ((ip3rA P p / 3) ^ ((1 : ℝ) / 5)),
            ← Real.rpow_natCast ((ip3rC P p / 2) ^ ((1 : ℝ) / 5)),
            ← Real.rpow_mul (le_of_lt hA3), ← Real.rpow_mul (le_of_lt hC2)]
          norm_num
        rw [hcs2_eq]
        have hA3_split : ip3rA P p / 3 =
            (ip3rA P p / 3) ^ ((3 : ℝ) / 5) * (ip3rA P p / 3) ^ ((2 : ℝ) / 5) := by
          rw [← Real.rpow_add hA3]
          norm_num
        have hA3_25_ne : (ip3rA P p / 3) ^ ((2 : ℝ) / 5) ≠ 0 :=
          ne_of_gt (Real.rpow_pos_of_pos hA3 _)
        have hC2_25_ne : (ip3rC P p / 2) ^ ((2 : ℝ) / 5) ≠ 0 :=
          ne_of_gt (Real.rpow_pos_of_pos hC2 _)
        calc
          5 * (ip3rA P p / 3) /
              ((ip3rA P p / 3) ^ ((2 : ℝ) / 5) / (ip3rC P p / 2) ^ ((2 : ℝ) / 5))
              = 5 * ((ip3rA P p / 3) ^ ((3 : ℝ) / 5) * (ip3rA P p / 3) ^ ((2 : ℝ) / 5)) /
                ((ip3rA P p / 3) ^ ((2 : ℝ) / 5) / (ip3rC P p / 2) ^ ((2 : ℝ) / 5)) := by
                  rw [← hA3_split]
          _ = 5 * (ip3rA P p / 3) ^ ((3 : ℝ) / 5) * (ip3rC P p / 2) ^ ((2 : ℝ) / 5) := by
                  field_simp [hA3_25_ne, hC2_25_ne]
      rw [hratio]
      have hden_pos :
          0 < ip3rB P p + 5 * (ip3rA P p / 3) ^ ((3 : ℝ) / 5) * (ip3rC P p / 2) ^ ((2 : ℝ) / 5) := by
        have h1 : 0 < (ip3rA P p / 3) ^ ((3 : ℝ) / 5) :=
          Real.rpow_pos_of_pos (by linarith) _
        have h2 : 0 < (ip3rC P p / 2) ^ ((2 : ℝ) / 5) :=
          Real.rpow_pos_of_pos (by linarith) _
        positivity
      have hden_ne :
          ip3rB P p + 5 * (ip3rA P p / 3) ^ ((3 : ℝ) / 5) * (ip3rC P p / 2) ^ ((2 : ℝ) / 5) ≠ 0 :=
        ne_of_gt hden_pos
      field_simp [hcs2_ne, hden_ne]
    exact ⟨hcstar_pos, hmono, hanti, hmax, hpeak⟩
  refine ⟨?_, ?_, hbiphasic, ?_⟩
  · intro P c p hc hp
    have hZpos := ip3rZ_pos P (le_of_lt hc) p
    have hO24 := P.hO24
    have hA24 := P.hA24
    refine ⟨?_, ?_, ?_⟩
    · unfold ip3rPo
      positivity
    · unfold ip3rPo
      rw [div_lt_div_iff₀ hZpos (by linarith)]
      rw [ip3rZ_eq_grouped]
      unfold ip3rB
      have hApos := ip3rA_pos P p
      have hCpos := ip3rC_pos P p
      have hKA20 := P.hA20
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      have hc5 : 0 < c ^ 5 := pow_pos hc 5
      have hp4 : 0 < p ^ 4 := pow_pos hp 4
      nlinarith [mul_pos hO24 hApos, mul_pos hO24 (mul_pos hKA20 hc2),
        mul_pos hO24 (mul_pos hCpos hc5)]
    · rw [div_lt_one (by linarith)]
      linarith
  · intro P c p hc
    exact ip3rPo_hasDerivAt_ca P (le_of_lt hc) p
  · have h5eq : (ip3rCaPeak ip3rPaperParams (1 / 10)) ^ 5 = 5183335 / 25574 := by
      rw [ip3rCaPeak_pow_five]
      unfold ip3rA ip3rC ip3rPaperParams
      norm_num
    have hcs_pos : 0 < ip3rCaPeak ip3rPaperParams (1 / 10) := ip3rCaPeak_pos _ _
    have hlow : (289 / 100 : ℝ) < ip3rCaPeak ip3rPaperParams (1 / 10) := by
      by_contra hle
      push Not at hle
      have h5 := pow_le_pow_left₀ (le_of_lt hcs_pos) hle 5
      rw [h5eq] at h5
      norm_num at h5
    have hhigh : ip3rCaPeak ip3rPaperParams (1 / 10) < 290 / 100 := by
      by_contra hge
      push Not at hge
      have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 290 / 100) hge 5
      rw [h5eq] at h5
      norm_num at h5
    have hPo_29 : (79 / 100 : ℝ) < ip3rPo ip3rPaperParams (29 / 10) (1 / 10) := by
      unfold ip3rPo ip3rZ ip3rPaperParams
      norm_num
    have hge_29 : ip3rPo ip3rPaperParams (29 / 10) (1 / 10) ≤
        ip3rPo ip3rPaperParams (ip3rCaPeak ip3rPaperParams (1 / 10)) (1 / 10) := by
      have hne : (29 / 10 : ℝ) ≠ ip3rCaPeak ip3rPaperParams (1 / 10) := by linarith
      exact le_of_lt ((hbiphasic ip3rPaperParams (1 / 10) (by norm_num)).2.2.2.1 (29 / 10)
        (by norm_num) hne)
    refine ⟨hlow, hhigh, lt_of_lt_of_le hPo_29 hge_29, ?_⟩
    unfold ip3rPaperParams
    norm_num

/-! ### Theorem 4: IP3R `[IP3]` Monotonicity, Rightward Peak Shift & `K_I50` Unit Erratum 4 -/

/-- **Theorem 4 (IP3R `[IP3]` Monotonicity, Rightward Peak-Shift Criterion & Erratum 4)**:
    1. For every fixed `c = [Ca2+] > 0`, `p ↦ P_o(c, p)` has strictly positive derivative
       `4 K_O24 c^2 p^3 (K_R00 + K_A20 c^2 + K_I50 c^5) / Z^2 > 0`, is strictly increasing on
       `(0, ∞)`, is strictly bounded above by `P_o^∞(c)`, and converges to `P_o^∞(c)` as `p → ∞`.
    2. **Exact peak-shift criterion**: for all `0 < p1 < p2`, the optimal `[Ca2+]` concentration
       shifts rightward (`c*(p1) < c*(p2)`) iff `K_R00 K_I54 < K_R04 K_I50`.
    3. For the published Xenopus IP3R parameters, `K_R00 K_I54 < K_R04 K_I50` holds strictly
       (by 8 orders of magnitude), `c*(0.1) < c*(1.0)`, and `c*(p) < 6.19 μM` for all `p > 0`.
    4. **Erratum 4 (`K_I50` dimensional unit error)**: dimensional homogeneity of `Z` requires
       `kExp + m + n = 0`; the printed unit `μM^{-4}` on `K_I50` (`m = 5, n = 0`) leaves
       residual concentration exponent `+1 ≠ 0` (the unique valid exponent is `-5`, i.e., `μM^{-5}`),
       while all other six published units are dimensionally homogeneous. -/
theorem solution_ip3r_ip3_monotonicity_peak_shift_and_unit_erratum :
    (∀ (P : IP3RParams) (c : ℝ), 0 < c →
      (∀ p : ℝ, 0 < p →
        HasDerivAt (fun x : ℝ => ip3rPo P c x)
          (4 * P.KO24 * c ^ 2 * p ^ 3 * (P.KR00 + P.KA20 * c ^ 2 + P.KI50 * c ^ 5) /
            (ip3rZ P c p) ^ 2) p ∧
        ip3rPo P c p < ip3rPoSat P c) ∧
      StrictMonoOn (fun p : ℝ => ip3rPo P c p) (Set.Ioi 0) ∧
      Tendsto (fun p : ℝ => ip3rPo P c p) atTop (nhds (ip3rPoSat P c))) ∧
    (∀ (P : IP3RParams) (p1 p2 : ℝ), 0 < p1 → p1 < p2 →
      (ip3rCaPeak P p1 < ip3rCaPeak P p2 ↔ P.KR00 * P.KI54 < P.KR04 * P.KI50)) ∧
    (ip3rPaperParams.KR00 * ip3rPaperParams.KI54 < ip3rPaperParams.KR04 * ip3rPaperParams.KI50 ∧
      ip3rCaPeak ip3rPaperParams (1 / 10) < ip3rCaPeak ip3rPaperParams 1 ∧
      ∀ p : ℝ, 0 < p → ip3rCaPeak ip3rPaperParams p < 619 / 100) ∧
    (termConcExponent (-4) 5 0 = 1 ∧
      termConcExponent (-4) 5 0 ≠ 0 ∧
      (∀ kExp : ℤ, termConcExponent kExp 5 0 = 0 ↔ kExp = -5) ∧
      termConcExponent 0 0 0 = 0 ∧
      termConcExponent (-2) 2 0 = 0 ∧
      termConcExponent (-4) 0 4 = 0 ∧
      termConcExponent (-6) 2 4 = 0 ∧
      termConcExponent (-9) 5 4 = 0) := by
  have hshift : ∀ (P : IP3RParams) (p1 p2 : ℝ), 0 < p1 → p1 < p2 →
      (ip3rCaPeak P p1 < ip3rCaPeak P p2 ↔ P.KR00 * P.KI54 < P.KR04 * P.KI50) := by
    intro P p1 p2 hp1 hlt
    have hA1 := ip3rA_pos P p1
    have hA2 := ip3rA_pos P p2
    have hC1 := ip3rC_pos P p1
    have hC2 := ip3rC_pos P p2
    have hr1 : 0 < 2 * ip3rA P p1 / (3 * ip3rC P p1) := div_pos (by linarith) (by linarith)
    have hr2 : 0 < 2 * ip3rA P p2 / (3 * ip3rC P p2) := div_pos (by linarith) (by linarith)
    have hiff1 : ip3rCaPeak P p1 < ip3rCaPeak P p2 ↔
        2 * ip3rA P p1 / (3 * ip3rC P p1) < 2 * ip3rA P p2 / (3 * ip3rC P p2) := by
      unfold ip3rCaPeak
      exact Real.rpow_lt_rpow_iff (le_of_lt hr1) (le_of_lt hr2) (by norm_num : (0 : ℝ) < 1 / 5)
    rw [hiff1, div_lt_div_iff₀ (by linarith) (by linarith)]
    unfold ip3rA ip3rC
    have hp4_lt : p1 ^ 4 < p2 ^ 4 := pow_lt_pow_left₀ hlt (le_of_lt hp1) (by omega)
    have hp4_pos : 0 < p2 ^ 4 - p1 ^ 4 := sub_pos.mpr hp4_lt
    have hdiff :
        2 * (P.KR00 + P.KR04 * p2 ^ 4) * (3 * (P.KI50 + P.KI54 * p1 ^ 4)) -
        2 * (P.KR00 + P.KR04 * p1 ^ 4) * (3 * (P.KI50 + P.KI54 * p2 ^ 4)) =
        6 * (p2 ^ 4 - p1 ^ 4) * (P.KR04 * P.KI50 - P.KR00 * P.KI54) := by ring
    constructor
    · intro h
      have hpos : 0 < 6 * (p2 ^ 4 - p1 ^ 4) * (P.KR04 * P.KI50 - P.KR00 * P.KI54) := by linarith
      have h2 : 0 < P.KR04 * P.KI50 - P.KR00 * P.KI54 := by nlinarith
      linarith
    · intro h
      have hpos : 0 < 6 * (p2 ^ 4 - p1 ^ 4) * (P.KR04 * P.KI50 - P.KR00 * P.KI54) :=
        mul_pos (by linarith) (by linarith)
      linarith
  refine ⟨?_, hshift, ?_, ?_⟩
  · intro P c hc
    have hD0_pos : 0 < P.KR00 + P.KA20 * c ^ 2 + P.KI50 * c ^ 5 := by
      have := P.hR00; have := P.hA20; have := P.hI50; positivity
    have hD4_pos : 0 < P.KR04 + (P.KA24 + P.KO24) * c ^ 2 + P.KI54 * c ^ 5 := by
      have := P.hR04; have := P.hA24; have := P.hO24; have := P.hI54; positivity
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      refine ⟨ip3rPo_hasDerivAt_ip3 P (le_of_lt hc) p, ?_⟩
      unfold ip3rPo ip3rPoSat
      rw [div_lt_div_iff₀ (ip3rZ_pos P (le_of_lt hc) p) hD4_pos]
      have hZ_split : ip3rZ P c p =
          (P.KR00 + P.KA20 * c ^ 2 + P.KI50 * c ^ 5) +
          (P.KR04 + (P.KA24 + P.KO24) * c ^ 2 + P.KI54 * c ^ 5) * p ^ 4 := by
        unfold ip3rZ; ring
      rw [hZ_split]
      have hO24 := P.hO24
      nlinarith [mul_pos (mul_pos hO24 (sq_pos_of_pos hc)) hD0_pos]
    · apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
      · intro x hx
        exact (ip3rPo_hasDerivAt_ip3 P (le_of_lt hc) x).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        have hxpos : 0 < x := hx
        have hd := ip3rPo_hasDerivAt_ip3 P (le_of_lt hc) x
        rw [hd.deriv]
        have hZpos := ip3rZ_pos P (le_of_lt hc) x
        have hO24 := P.hO24
        have := P.hR00; have := P.hA20; have := P.hI50
        positivity
    · let D0 := P.KR00 + P.KA20 * c ^ 2 + P.KI50 * c ^ 5
      let D4 := P.KR04 + (P.KA24 + P.KO24) * c ^ 2 + P.KI54 * c ^ 5
      have hev : (fun p : ℝ => ip3rPo P c p) =ᶠ[atTop]
          fun p : ℝ => P.KO24 * c ^ 2 / (D0 / p ^ 4 + D4) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
        unfold ip3rPo ip3rZ
        dsimp [D0, D4]
        have hp4 : p ^ 4 ≠ 0 := ne_of_gt (pow_pos hp 4)
        have hden1 : P.KR00 + P.KA20 * c ^ 2 + P.KI50 * c ^ 5 + P.KR04 * p ^ 4 +
            P.KA24 * c ^ 2 * p ^ 4 + P.KO24 * c ^ 2 * p ^ 4 + P.KI54 * c ^ 5 * p ^ 4 ≠ 0 := by
          have := ip3rZ_pos P (le_of_lt hc) p
          unfold ip3rZ at this
          exact ne_of_gt this
        have hden2 : (P.KR00 + P.KA20 * c ^ 2 + P.KI50 * c ^ 5) / p ^ 4 +
            (P.KR04 + (P.KA24 + P.KO24) * c ^ 2 + P.KI54 * c ^ 5) ≠ 0 := by
          have : 0 < (P.KR00 + P.KA20 * c ^ 2 + P.KI50 * c ^ 5) / p ^ 4 +
              (P.KR04 + (P.KA24 + P.KO24) * c ^ 2 + P.KI54 * c ^ 5) :=
            add_pos (div_pos hD0_pos (pow_pos hp 4)) hD4_pos
          exact ne_of_gt this
        field_simp [hp4, hden1, hden2]
        ring
      refine Tendsto.congr' hev.symm ?_
      have hp4_top : Tendsto (fun p : ℝ => p ^ 4) atTop atTop :=
        tendsto_pow_atTop (by omega : 4 ≠ 0)
      have hdiv0 : Tendsto (fun p : ℝ => D0 / p ^ 4) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hp4_top
      have hden_lim : Tendsto (fun p : ℝ => D0 / p ^ 4 + D4) atTop (nhds (0 + D4)) :=
        hdiv0.add tendsto_const_nhds
      rw [zero_add] at hden_lim
      unfold ip3rPoSat
      exact tendsto_const_nhds.div hden_lim (ne_of_gt hD4_pos)
  · have hdisc :
        ip3rPaperParams.KR00 * ip3rPaperParams.KI54 <
        ip3rPaperParams.KR04 * ip3rPaperParams.KI50 := by
      unfold ip3rPaperParams; norm_num
    have hlt1 : ip3rCaPeak ip3rPaperParams (1 / 10) < ip3rCaPeak ip3rPaperParams 1 :=
      (hshift ip3rPaperParams (1 / 10) 1 (by norm_num) (by norm_num)).mpr hdisc
    refine ⟨hdisc, hlt1, ?_⟩
    intro p hp
    have hcs_pos := ip3rCaPeak_pos ip3rPaperParams p
    have h5lt : (ip3rCaPeak ip3rPaperParams p) ^ 5 < (619 / 100 : ℝ) ^ 5 := by
      rw [ip3rCaPeak_pow_five]
      unfold ip3rA ip3rC ip3rPaperParams
      have hp4 : 0 < p ^ 4 := pow_pos hp 4
      have hden : 0 < 3 * (10000 + 2296000 * p ^ 4) := by positivity
      rw [div_lt_iff₀ hden]
      nlinarith
    by_contra hge
    push Not at hge
    have h5ge := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 619 / 100) hge 5
    linarith
  · unfold termConcExponent
    refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, by omega, by omega⟩
    intro kExp
    omega

/-! ### Theorem 5: Hill Equations for Ca2+-Activated Cl- and BK Channels (Eqs. (2)–(3)) -/

/-- **Theorem 5 (Hill Channel Gating, Cooperativity Inflection Dichotomy & BK Voltage Shift)**:
    For any Hill response `H(c) = M / ((K_D / c)^n + 1)` with `M, K_D, n > 0`:
    1. Exact equivalence `H(c) = M c^n / (c^n + K_D^n)`, strict range `(0, M)`, unique
       half-maximal point `H(c) = M / 2 ↔ c = K_D`, and strict monotonicity on `(0, ∞)` with
       exact derivative `H'(c) = M n K_D^n c^{n-1} / (c^n + K_D^n)^2 > 0`.
    2. Exact second derivative `H''(c) = M n K_D^n c^{n-2} ((n-1) K_D^n - (n+1) c^n) / (c^n + K_D^n)^3`.
    3. **Sharp cooperativity dichotomy**:
       - If `0 < n ≤ 1`, then `H''(c) < 0` for all `c > 0` (strictly concave everywhere).
       - If `1 < n`, then `c_inf = K_D ((n - 1) / (n + 1))^{1/n} ∈ (0, K_D)` is the unique
         inflection point (`H'' > 0` on `(0, c_inf)`, `H''(c_inf) = 0`, `H'' < 0` on `(c_inf, ∞)`),
         with exact height `H(c_inf) = M (n - 1) / (2 n) < M / 2`.
    4. **Cl- and BK channel parameter audit (Eqs. (2)–(3) & Fig. 10B–D)**:
       All three channels have `n > 1` (cooperative sigmoidal activation), BK at `V = -60 mV`
       reaches `P_O(35 μM) = 0.135 > 0.13` under Aβ-pore influx, depolarization (`+40 mV`)
       strictly up-regulates BK over `-60 mV` across all physiological `[Ca2+] ≥ 10^{-5} μM`,
       while mathematically reversing below the ultra-low crossover (`c = 10^{-11} μM`) due to
       `n_{+40} = 2.25 > 1.98 = n_{-60}`. -/
theorem solution_hill_channels_inflection_convexity_and_voltage_shift :
    (∀ M KD n : ℝ, 0 < M → 0 < KD → 0 < n →
      (∀ c : ℝ, 0 < c →
        hillResponse M KD n c = M * c ^ n / (c ^ n + KD ^ n) ∧
        0 < hillResponse M KD n c ∧
        hillResponse M KD n c < M ∧
        (hillResponse M KD n c = M / 2 ↔ c = KD) ∧
        HasDerivAt (hillResponse M KD n)
          (M * n * KD ^ n * c ^ (n - 1) / (c ^ n + KD ^ n) ^ 2) c ∧
        HasDerivAt (fun x : ℝ => M * n * KD ^ n * x ^ (n - 1) / (x ^ n + KD ^ n) ^ 2)
          (M * n * KD ^ n * c ^ (n - 2) * ((n - 1) * KD ^ n - (n + 1) * c ^ n) /
            (c ^ n + KD ^ n) ^ 3) c) ∧
      StrictMonoOn (hillResponse M KD n) (Set.Ioi 0)) ∧
    (∀ M KD n c : ℝ, 0 < M → 0 < KD → 0 < n → n ≤ 1 → 0 < c →
      M * n * KD ^ n * c ^ (n - 2) * ((n - 1) * KD ^ n - (n + 1) * c ^ n) /
        (c ^ n + KD ^ n) ^ 3 < 0) ∧
    (∀ M KD n : ℝ, 0 < M → 0 < KD → 1 < n →
      let cInf := hillInflection KD n
      0 < cInf ∧ cInf < KD ∧
      hillResponse M KD n cInf = M * (n - 1) / (2 * n) ∧
      M * (n - 1) / (2 * n) < M / 2 ∧
      (n - 1) * KD ^ n - (n + 1) * cInf ^ n = 0 ∧
      (∀ c : ℝ, 0 < c → c < cInf →
        0 < M * n * KD ^ n * c ^ (n - 2) * ((n - 1) * KD ^ n - (n + 1) * c ^ n) /
          (c ^ n + KD ^ n) ^ 3) ∧
      (∀ c : ℝ, cInf < c →
        M * n * KD ^ n * c ^ (n - 2) * ((n - 1) * KD ^ n - (n + 1) * c ^ n) /
          (c ^ n + KD ^ n) ^ 3 < 0)) ∧
    (1 < clN ∧ 1 < bkLowN ∧ 1 < bkHighN ∧
      (13 / 100 : ℝ) < hillResponse bkLowMax bkLowKD bkLowN 35 ∧
      (∀ c : ℝ, (1 / 100000 : ℝ) ≤ c →
        hillResponse bkLowMax bkLowKD bkLowN c < hillResponse bkHighMax bkHighKD bkHighN c) ∧
      hillResponse bkHighMax bkHighKD bkHighN (1 / (10 : ℝ) ^ 11) <
        hillResponse bkLowMax bkLowKD bkLowN (1 / (10 : ℝ) ^ 11)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M KD n hM hKD hn
    refine ⟨?_, ?_⟩
    · intro c hc
      have halt := hillResponse_eq_alt (M := M) (n := n) hKD hc
      have hcn : 0 < c ^ n := Real.rpow_pos_of_pos hc n
      have hKDn : 0 < KD ^ n := Real.rpow_pos_of_pos hKD n
      have hden : 0 < c ^ n + KD ^ n := add_pos hcn hKDn
      refine ⟨halt, ?_, ?_, ?_, hillResponse_hasDerivAt hKD hc,
        hillResponse_secondDeriv_hasDerivAt hKD hc⟩
      · rw [halt]
        positivity
      · rw [halt, div_lt_iff₀ hden]
        nlinarith
      · rw [halt]
        have hMne : M ≠ 0 := ne_of_gt hM
        constructor
        · intro h
          have h1 : 2 * (M * c ^ n) = M * (c ^ n + KD ^ n) := by
            have := (div_eq_div_iff (ne_of_gt hden) (by norm_num : (2 : ℝ) ≠ 0)).mp h
            linarith
          have h2 : c ^ n = KD ^ n := by
            have : M * (c ^ n - KD ^ n) = 0 := by linarith
            rcases mul_eq_zero.mp this with hm | hd
            · exact (hMne hm).elim
            · linarith
          exact (Real.rpow_left_inj (le_of_lt hc) (le_of_lt hKD) (ne_of_gt hn)).mp h2
        · intro heq
          rw [heq]
          field_simp [ne_of_gt hKDn]
          ring
    · apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
      · intro x hx
        exact (hillResponse_hasDerivAt (M := M) (n := n) hKD hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        rw [(hillResponse_hasDerivAt (M := M) (n := n) hKD hx).deriv]
        have h1 : 0 < KD ^ n := Real.rpow_pos_of_pos hKD n
        have h2 : 0 < x ^ (n - 1) := Real.rpow_pos_of_pos hx (n - 1)
        have h3 : 0 < x ^ n + KD ^ n := add_pos (Real.rpow_pos_of_pos hx n) h1
        positivity
  · intro M KD n c hM hKD hn hn1 hc
    have h1 : 0 < KD ^ n := Real.rpow_pos_of_pos hKD n
    have h2 : 0 < c ^ n := Real.rpow_pos_of_pos hc n
    have h3 : 0 < c ^ (n - 2) := Real.rpow_pos_of_pos hc (n - 2)
    have hden : 0 < (c ^ n + KD ^ n) ^ 3 := pow_pos (add_pos h2 h1) 3
    have hneg : (n - 1) * KD ^ n - (n + 1) * c ^ n < 0 := by
      have ha : (n - 1) * KD ^ n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h1)
      have hb : 0 < (n + 1) * c ^ n := mul_pos (by linarith) h2
      linarith
    have hnum : M * n * KD ^ n * c ^ (n - 2) * ((n - 1) * KD ^ n - (n + 1) * c ^ n) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    exact div_neg_of_neg_of_pos hnum hden
  · intro M KD n hM hKD hn
    have hn0 : 0 < n := by linarith
    have hrat_pos : 0 < (n - 1) / (n + 1) := div_pos (by linarith) (by linarith)
    have hrat_lt1 : (n - 1) / (n + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hcInf_pos : 0 < hillInflection KD n := by
      unfold hillInflection
      exact mul_pos hKD (Real.rpow_pos_of_pos hrat_pos _)
    have hcInf_lt : hillInflection KD n < KD := by
      unfold hillInflection
      have hr : ((n - 1) / (n + 1)) ^ (1 / n) < 1 :=
        Real.rpow_lt_one (le_of_lt hrat_pos) hrat_lt1 (div_pos one_pos hn0)
      nlinarith
    have hcInf_pow : (hillInflection KD n) ^ n = KD ^ n * ((n - 1) / (n + 1)) := by
      unfold hillInflection
      rw [Real.mul_rpow (le_of_lt hKD) (le_of_lt (Real.rpow_pos_of_pos hrat_pos _)),
        ← Real.rpow_mul (le_of_lt hrat_pos), one_div_mul_cancel (ne_of_gt hn0), Real.rpow_one]
    have hzero : (n - 1) * KD ^ n - (n + 1) * (hillInflection KD n) ^ n = 0 := by
      rw [hcInf_pow]
      have hnp1 : n + 1 ≠ 0 := by linarith
      field_simp [hnp1]
      ring
    have hheight : hillResponse M KD n (hillInflection KD n) = M * (n - 1) / (2 * n) := by
      rw [hillResponse_eq_alt hKD hcInf_pos, hcInf_pow]
      have hKDn : KD ^ n ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hKD n)
      have hnp1 : n + 1 ≠ 0 := by linarith
      have hn_ne : n ≠ 0 := ne_of_gt hn0
      field_simp [hKDn, hnp1, hn_ne]
      ring
    have hlt_half : M * (n - 1) / (2 * n) < M / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    refine ⟨hcInf_pos, hcInf_lt, hheight, hlt_half, hzero, ?_, ?_⟩
    · intro c hc hlt
      have hcn_lt : c ^ n < (hillInflection KD n) ^ n :=
        Real.rpow_lt_rpow (le_of_lt hc) hlt hn0
      have hpos_fac : 0 < (n - 1) * KD ^ n - (n + 1) * c ^ n := by nlinarith
      have h1 : 0 < KD ^ n := Real.rpow_pos_of_pos hKD n
      have h2 : 0 < c ^ n := Real.rpow_pos_of_pos hc n
      have h3 : 0 < c ^ (n - 2) := Real.rpow_pos_of_pos hc (n - 2)
      positivity
    · intro c hgt
      have hc : 0 < c := lt_trans hcInf_pos hgt
      have hcn_gt : (hillInflection KD n) ^ n < c ^ n :=
        Real.rpow_lt_rpow (le_of_lt hcInf_pos) hgt hn0
      have hneg_fac : (n - 1) * KD ^ n - (n + 1) * c ^ n < 0 := by nlinarith
      have h1 : 0 < KD ^ n := Real.rpow_pos_of_pos hKD n
      have h2 : 0 < c ^ n := Real.rpow_pos_of_pos hc n
      have h3 : 0 < c ^ (n - 2) := Real.rpow_pos_of_pos hc (n - 2)
      have hden : 0 < (c ^ n + KD ^ n) ^ 3 := pow_pos (add_pos h2 h1) 3
      have hnum : M * n * KD ^ n * c ^ (n - 2) * ((n - 1) * KD ^ n - (n + 1) * c ^ n) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hneg_fac
      exact div_neg_of_neg_of_pos hnum hden
  · refine ⟨by unfold clN; norm_num, by unfold bkLowN; norm_num, by unfold bkHighN; norm_num,
      ?_, ?_, ?_⟩
    · unfold hillResponse bkLowMax bkLowKD bkLowN
      rw [div_self (by norm_num : (35 : ℝ) ≠ 0), Real.one_rpow]
      norm_num
    · intro c hc
      have hcpos : 0 < c := by linarith
      unfold hillResponse bkLowMax bkLowKD bkLowN bkHighMax bkHighKD bkHighN
      have h1 : (33 / 10 : ℝ) ^ ((9 : ℝ) / 4) < 16 :=
        rpow_lt_of_nat_pow_lt (p := 9) (q := 4) (by norm_num) (by norm_num) (by omega)
          (by norm_num)
      have h2 : (35 : ℝ) ^ ((1 : ℝ) / 50) < 2 := by
        simpa using rpow_lt_of_nat_pow_lt (x := (35 : ℝ)) (y := (2 : ℝ)) (p := 1) (q := 50)
          (by norm_num) (by norm_num) (by omega) (by norm_num)
      have h35_split : (35 : ℝ) ^ ((99 : ℝ) / 50) * (35 : ℝ) ^ ((1 : ℝ) / 50) = 1225 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 35)]
        norm_num
      have h35_low : (612 : ℝ) < (35 : ℝ) ^ ((99 : ℝ) / 50) := by
        have hpos : 0 < (35 : ℝ) ^ ((99 : ℝ) / 50) := Real.rpow_pos_of_pos (by norm_num) _
        nlinarith
      have h10_bound : (10 : ℝ) ^ ((27 : ℝ) / 20) < 32 := by
        have h10_32 : (10 : ℝ) ^ ((3 : ℝ) / 2) < 32 :=
          rpow_lt_of_nat_pow_lt (p := 3) (q := 2) (by norm_num) (by norm_num) (by omega)
            (by norm_num)
        have hmono := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10)
          (by norm_num : (27 : ℝ) / 20 < 3 / 2)
        linarith
      have hc27 : (1 / 32 : ℝ) < c ^ ((27 : ℝ) / 100) := by
        have hge : ((1 / 100000 : ℝ)) ^ ((27 : ℝ) / 100) ≤ c ^ ((27 : ℝ) / 100) :=
          Real.rpow_le_rpow (by norm_num) hc (by norm_num)
        have heq : ((1 / 100000 : ℝ)) ^ ((27 : ℝ) / 100) = ((10 : ℝ) ^ ((27 : ℝ) / 20))⁻¹ := by
          have h100k : (1 / 100000 : ℝ) = ((10 : ℝ) ^ (5 : ℝ))⁻¹ := by norm_num
          rw [h100k, Real.inv_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)),
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [heq] at hge
        have hinv : (1 / 32 : ℝ) < ((10 : ℝ) ^ ((27 : ℝ) / 20))⁻¹ := by
          rw [one_div, inv_lt_inv₀ (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)]
          exact h10_bound
        linarith
      have hratio_lt : ((33 / 10 : ℝ) / c) ^ ((225 : ℝ) / 100) <
          ((35 : ℝ) / c) ^ ((198 : ℝ) / 100) := by
        have he1 : (225 : ℝ) / 100 = (9 : ℝ) / 4 := by norm_num
        have he2 : (198 : ℝ) / 100 = (99 : ℝ) / 50 := by norm_num
        rw [he1, he2, Real.div_rpow (by norm_num) (le_of_lt hcpos),
          Real.div_rpow (by norm_num) (le_of_lt hcpos)]
        have hc94 : c ^ ((9 : ℝ) / 4) = c ^ ((99 : ℝ) / 50) * c ^ ((27 : ℝ) / 100) := by
          rw [← Real.rpow_add hcpos]
          congr 1
          norm_num
        rw [hc94]
        have hp1 : 0 < c ^ ((99 : ℝ) / 50) := Real.rpow_pos_of_pos hcpos _
        have hp2 : 0 < c ^ ((27 : ℝ) / 100) := Real.rpow_pos_of_pos hcpos _
        rw [div_lt_div_iff₀ (mul_pos hp1 hp2) hp1]
        have hkey : (33 / 10 : ℝ) ^ ((9 : ℝ) / 4) <
            (35 : ℝ) ^ ((99 : ℝ) / 50) * c ^ ((27 : ℝ) / 100) := by
          have : (612 : ℝ) * (1 / 32) < (35 : ℝ) ^ ((99 : ℝ) / 50) * c ^ ((27 : ℝ) / 100) :=
            mul_lt_mul'' h35_low hc27 (by norm_num) (by norm_num)
          linarith
        nlinarith
      have hd1 : 0 < ((35 : ℝ) / c) ^ ((198 : ℝ) / 100) + 1 :=
        add_pos (Real.rpow_pos_of_pos (div_pos (by norm_num) hcpos) _) one_pos
      have hd2 : 0 < ((33 / 10 : ℝ) / c) ^ ((225 : ℝ) / 100) + 1 :=
        add_pos (Real.rpow_pos_of_pos (div_pos (by norm_num) hcpos) _) one_pos
      rw [div_lt_div_iff₀ hd1 hd2]
      nlinarith
    · unfold hillResponse bkLowMax bkLowKD bkLowN bkHighMax bkHighKD bkHighN
      have hA_low : (6 : ℝ) * (10 : ℝ) ^ (25 : ℝ) <
          ((33 / 10 : ℝ) / (1 / (10 : ℝ) ^ 11)) ^ ((225 : ℝ) / 100) := by
        have hbase : (3 : ℝ) * (10 : ℝ) ^ (11 : ℝ) < (33 / 10 : ℝ) / (1 / (10 : ℝ) ^ 11) := by
          norm_num
        have hstep1 : ((3 : ℝ) * (10 : ℝ) ^ (11 : ℝ)) ^ ((225 : ℝ) / 100) <
            ((33 / 10 : ℝ) / (1 / (10 : ℝ) ^ 11)) ^ ((225 : ℝ) / 100) :=
          Real.rpow_lt_rpow (by positivity) hbase (by norm_num)
        have hstep2 : ((3 : ℝ) * (10 : ℝ) ^ (11 : ℝ)) ^ ((225 : ℝ) / 100) =
            (3 : ℝ) ^ ((9 : ℝ) / 4) * ((10 : ℝ) ^ (11 : ℝ)) ^ ((9 : ℝ) / 4) := by
          have he : (225 : ℝ) / 100 = (9 : ℝ) / 4 := by norm_num
          rw [he, Real.mul_rpow (by norm_num) (by positivity)]
        have h6_lt : (6 : ℝ) * (10 : ℝ) ^ ((1 : ℝ) / 4) < (3 : ℝ) ^ ((9 : ℝ) / 4) := by
          have hpow : ((6 : ℝ) * (10 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) <
              ((3 : ℝ) ^ ((9 : ℝ) / 4)) ^ (4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity),
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
            norm_num
          exact (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 4)).mp hpow
        have h10_25 : (10 : ℝ) ^ (25 : ℝ) =
            (10 : ℝ) ^ ((1 : ℝ) / 4) * ((10 : ℝ) ^ (11 : ℝ)) ^ ((9 : ℝ) / 4) := by
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          norm_num
        have hpos10 : 0 < ((10 : ℝ) ^ (11 : ℝ)) ^ ((9 : ℝ) / 4) := by positivity
        calc
          (6 : ℝ) * (10 : ℝ) ^ (25 : ℝ)
              = ((6 : ℝ) * (10 : ℝ) ^ ((1 : ℝ) / 4)) * ((10 : ℝ) ^ (11 : ℝ)) ^ ((9 : ℝ) / 4) := by
                rw [h10_25]; ring
          _ < (3 : ℝ) ^ ((9 : ℝ) / 4) * ((10 : ℝ) ^ (11 : ℝ)) ^ ((9 : ℝ) / 4) :=
                mul_lt_mul_of_pos_right h6_lt hpos10
          _ = ((3 : ℝ) * (10 : ℝ) ^ (11 : ℝ)) ^ ((225 : ℝ) / 100) := hstep2.symm
          _ < ((33 / 10 : ℝ) / (1 / (10 : ℝ) ^ 11)) ^ ((225 : ℝ) / 100) := hstep1
      have hB_high : ((35 : ℝ) / (1 / (10 : ℝ) ^ 11)) ^ ((198 : ℝ) / 100) <
          (8 / 5 : ℝ) * (10 : ℝ) ^ (25 : ℝ) := by
        have hbase : (35 : ℝ) / (1 / (10 : ℝ) ^ 11) < (4 : ℝ) * (10 : ℝ) ^ (12 : ℝ) := by norm_num
        have h1 : ((35 : ℝ) / (1 / (10 : ℝ) ^ 11)) ^ ((198 : ℝ) / 100) <
            ((4 : ℝ) * (10 : ℝ) ^ (12 : ℝ)) ^ ((198 : ℝ) / 100) :=
          Real.rpow_lt_rpow (by positivity) hbase (by norm_num)
        have h2 : ((4 : ℝ) * (10 : ℝ) ^ (12 : ℝ)) ^ ((198 : ℝ) / 100) <
            ((4 : ℝ) * (10 : ℝ) ^ (12 : ℝ)) ^ (2 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        have h3 : ((4 : ℝ) * (10 : ℝ) ^ (12 : ℝ)) ^ (2 : ℝ) = (8 / 5 : ℝ) * (10 : ℝ) ^ (25 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num)]
          have h25 : (10 : ℝ) ^ (25 : ℝ) = (10 : ℝ) * (10 : ℝ) ^ (24 : ℝ) := by
            have := Real.rpow_add (by norm_num : (0 : ℝ) < 10) 1 24
            norm_num at this
            linarith
          rw [h25]
          norm_num
        linarith
      have hd1 : 0 < ((33 / 10 : ℝ) / (1 / (10 : ℝ) ^ 11)) ^ ((225 : ℝ) / 100) + 1 := by positivity
      have hd2 : 0 < ((35 : ℝ) / (1 / (10 : ℝ) ^ 11)) ^ ((198 : ℝ) / 100) + 1 := by positivity
      rw [div_lt_div_iff₀ hd1 hd2]
      have h10_25_pos : (10 : ℝ) < (10 : ℝ) ^ (25 : ℝ) := by
        have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10)
          (by norm_num : (1 : ℝ) < 25)
        simpa using this
      nlinarith

/-! ### Theorem 6: Bayesian MAP Baseline-Drift Hamiltonian — Precision Matrix & Maximum Principle -/

/-- **Theorem 6 (Bayesian MAP Baseline-Drift Quadratic Hamiltonian, Eqs. (4)–(5))**:
    For every trace length `T`, baseline-walk noise `σb > 0`, white noise `σξ > 0`,
    fluorescence record `d`, SPL trace `n`, and quantal flux `f`:
    1. **Exact Tridiagonal Neumann Precision Operator**: `∑_t u_t (A_T v)_t` is symmetric and
       `∑_t h_t (A_T h)_t = baselinePrecQuad σb σξ h`.
    2. **Sharp Spectral Bounds & Strict Positive Definiteness**:
       `σ_ξ^{-2} ‖h‖_2^2 ≤ baselinePrecQuad σb σξ h ≤ (σ_ξ^{-2} + 4 σ_b^{-2}) ‖h‖_2^2`,
       strictly positive for every `h ≠ 0`, with the lower eigenvalue `σ_ξ^{-2}` **attained
       exactly** on every constant vector `h ≡ c`.
    3. **Exact Completing-the-Square & Unique Global MAP Baseline**: if `b*` solves the
       tridiagonal normal equations `A_T b* = σ_ξ^{-2} (d - f n)`, then for ALL `b : Fin T → ℝ`:
       `H_corr(b) = H_corr(b*) + (1/2) Q_prec(b - b*)`, making `b*` the unique global minimizer
       of `H_corr` (unique MAP baseline estimator).
    4. **Exact Mean Conservation**: `∑_t b*_t = ∑_t (d_t - f n_t)`.
    5. **Discrete Maximum & Minimum Principle**: if `0 < T` and `m ≤ d_t - f n_t ≤ M` for all `t`,
       then `m ≤ b*_t ≤ M` for all `t`. -/
theorem solution_baseline_hamiltonian_pd_unique_map_and_maximum_principle :
    (∀ {T : ℕ} (σb σξ : ℝ) (u v : Fin T → ℝ),
      (∑ t : Fin T, u t * precApply σb σξ v t) = (∑ t : Fin T, v t * precApply σb σξ u t) ∧
      (∑ t : Fin T, u t * precApply σb σξ u t) = baselinePrecQuad σb σξ u) ∧
    (∀ {T : ℕ} (σb σξ : ℝ) (h : Fin T → ℝ), 0 < σb → 0 < σξ →
      (∑ t : Fin T, (h t) ^ 2) / σξ ^ 2 ≤ baselinePrecQuad σb σξ h ∧
      baselinePrecQuad σb σξ h ≤ (1 / σξ ^ 2 + 4 / σb ^ 2) * (∑ t : Fin T, (h t) ^ 2) ∧
      ((∃ t : Fin T, h t ≠ 0) → 0 < baselinePrecQuad σb σξ h) ∧
      (∀ c : ℝ, baselinePrecQuad σb σξ (fun _ : Fin T => c) = (∑ _ : Fin T, c ^ 2) / σξ ^ 2)) ∧
    (∀ {T : ℕ} (σb σξ f : ℝ) (d n bStar : Fin T → ℝ), 0 < σb → 0 < σξ →
      (∀ t : Fin T, precApply σb σξ bStar t = (d t - f * n t) / σξ ^ 2) →
      (∀ b : Fin T → ℝ,
        hamiltonianCorr σb σξ f d n b =
        hamiltonianCorr σb σξ f d n bStar +
          baselinePrecQuad σb σξ (fun t => b t - bStar t) / 2) ∧
      (∀ b : Fin T → ℝ, b ≠ bStar →
        hamiltonianCorr σb σξ f d n bStar < hamiltonianCorr σb σξ f d n b) ∧
      (∑ t : Fin T, bStar t) = (∑ t : Fin T, (d t - f * n t)) ∧
      (∀ m : ℝ, (∀ t : Fin T, m ≤ d t - f * n t) → ∀ t : Fin T, m ≤ bStar t) ∧
      (∀ M : ℝ, (∀ t : Fin T, d t - f * n t ≤ M) → ∀ t : Fin T, bStar t ≤ M)) := by
  have hpd : ∀ {T : ℕ} (σb σξ : ℝ) (h : Fin T → ℝ), 0 < σb → 0 < σξ →
      (∑ t : Fin T, (h t) ^ 2) / σξ ^ 2 ≤ baselinePrecQuad σb σξ h ∧
      baselinePrecQuad σb σξ h ≤ (1 / σξ ^ 2 + 4 / σb ^ 2) * (∑ t : Fin T, (h t) ^ 2) ∧
      ((∃ t : Fin T, h t ≠ 0) → 0 < baselinePrecQuad σb σξ h) ∧
      (∀ c : ℝ, baselinePrecQuad σb σξ (fun _ : Fin T => c) = (∑ _ : Fin T, c ^ 2) / σξ ^ 2) := by
    intro T σb σξ h hσb hσξ
    have hlow : (∑ t : Fin T, (h t) ^ 2) / σξ ^ 2 ≤ baselinePrecQuad σb σξ h := by
      unfold baselinePrecQuad
      have hnn : 0 ≤ (∑ t : Fin (T - 1), (h ⟨t.val + 1, by omega⟩ - h ⟨t.val, by omega⟩) ^ 2) /
          σb ^ 2 :=
        div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      linarith
    have hup : baselinePrecQuad σb σξ h ≤ (1 / σξ ^ 2 + 4 / σb ^ 2) * (∑ t : Fin T, (h t) ^ 2) := by
      unfold baselinePrecQuad
      have hdiff_le :
          ∑ t : Fin (T - 1), (h ⟨t.val + 1, by omega⟩ - h ⟨t.val, by omega⟩) ^ 2 ≤
          4 * ∑ t : Fin T, (h t) ^ 2 := by
        have hstep1 :
            ∑ t : Fin (T - 1), (h ⟨t.val + 1, by omega⟩ - h ⟨t.val, by omega⟩) ^ 2 ≤
            ∑ t : Fin (T - 1), (2 * (h ⟨t.val + 1, by omega⟩) ^ 2 + 2 * (h ⟨t.val, by omega⟩) ^ 2) :=
          Finset.sum_le_sum fun t _ => by nlinarith [sq_nonneg (h ⟨t.val + 1, by omega⟩ + h ⟨t.val, by omega⟩)]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hstep1
        have hsub1 : ∑ t : Fin (T - 1), (h ⟨t.val + 1, by omega⟩) ^ 2 ≤ ∑ t : Fin T, (h t) ^ 2 := by
          cases T with
          | zero => simp
          | succ m =>
            rw [Fin.sum_univ_succ]
            have h0 : 0 ≤ (h 0) ^ 2 := sq_nonneg _
            have heq : ∑ t : Fin (m + 1 - 1), (h ⟨t.val + 1, by omega⟩) ^ 2 =
                ∑ t : Fin m, (h t.succ) ^ 2 := rfl
            rw [heq]
            linarith
        have hsub2 : ∑ t : Fin (T - 1), (h ⟨t.val, by omega⟩) ^ 2 ≤ ∑ t : Fin T, (h t) ^ 2 := by
          cases T with
          | zero => simp
          | succ m =>
            rw [Fin.sum_univ_castSucc]
            have hlast : 0 ≤ (h (Fin.last m)) ^ 2 := sq_nonneg _
            have heq : ∑ t : Fin (m + 1 - 1), (h ⟨t.val, by omega⟩) ^ 2 =
                ∑ t : Fin m, (h t.castSucc) ^ 2 := rfl
            rw [heq]
            linarith
        linarith
      have hdiv : (∑ t : Fin (T - 1), (h ⟨t.val + 1, by omega⟩ - h ⟨t.val, by omega⟩) ^ 2) / σb ^ 2 ≤
          4 * (∑ t : Fin T, (h t) ^ 2) / σb ^ 2 :=
        div_le_div_of_nonneg_right hdiff_le (sq_nonneg σb)
      have hrhs : (1 / σξ ^ 2 + 4 / σb ^ 2) * (∑ t : Fin T, (h t) ^ 2) =
          4 * (∑ t : Fin T, (h t) ^ 2) / σb ^ 2 + (∑ t : Fin T, (h t) ^ 2) / σξ ^ 2 := by ring
      linarith
    refine ⟨hlow, hup, ?_, ?_⟩
    · rintro ⟨t0, ht0⟩
      have hsq : 0 < (h t0) ^ 2 := sq_pos_of_ne_zero ht0
      have hsum_pos : 0 < ∑ t : Fin T, (h t) ^ 2 :=
        lt_of_lt_of_le hsq (Finset.single_le_sum (fun t _ => sq_nonneg (h t)) (Finset.mem_univ t0))
      have hpos : 0 < (∑ t : Fin T, (h t) ^ 2) / σξ ^ 2 := div_pos hsum_pos (sq_pos_of_pos hσξ)
      linarith
    · intro c
      unfold baselinePrecQuad
      simp
  refine ⟨?_, hpd, ?_⟩
  · intro T σb σξ u v
    refine ⟨?_, precApply_quad σb σξ u⟩
    rw [precApply_inner, precApply_inner]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    · congr 1
      refine Finset.sum_congr rfl fun t _ => by ring
  · intro T σb σξ f d n bStar hσb hσξ hnorm
    have hcts : ∀ b : Fin T → ℝ,
        hamiltonianCorr σb σξ f d n b =
        hamiltonianCorr σb σξ f d n bStar +
          baselinePrecQuad σb σξ (fun t => b t - bStar t) / 2 := by
      intro b
      let h : Fin T → ℝ := fun t => b t - bStar t
      have hb_eq : ∀ t : Fin T, b t = bStar t + h t := fun t => by dsimp [h]; ring
      have h1 :
          ∑ t : Fin (T - 1), (b ⟨t.val + 1, by omega⟩ - b ⟨t.val, by omega⟩) ^ 2 =
          (∑ t : Fin (T - 1), (bStar ⟨t.val + 1, by omega⟩ - bStar ⟨t.val, by omega⟩) ^ 2) +
          2 * (∑ t : Fin (T - 1),
            (h ⟨t.val + 1, by omega⟩ - h ⟨t.val, by omega⟩) *
            (bStar ⟨t.val + 1, by omega⟩ - bStar ⟨t.val, by omega⟩)) +
          (∑ t : Fin (T - 1), (h ⟨t.val + 1, by omega⟩ - h ⟨t.val, by omega⟩) ^ 2) := by
        calc
          ∑ t : Fin (T - 1), (b ⟨t.val + 1, by omega⟩ - b ⟨t.val, by omega⟩) ^ 2
              = ∑ t : Fin (T - 1),
                  ((bStar ⟨t.val + 1, by omega⟩ - bStar ⟨t.val, by omega⟩) ^ 2 +
                   2 * ((h ⟨t.val + 1, by omega⟩ - h ⟨t.val, by omega⟩) *
                     (bStar ⟨t.val + 1, by omega⟩ - bStar ⟨t.val, by omega⟩)) +
                   (h ⟨t.val + 1, by omega⟩ - h ⟨t.val, by omega⟩) ^ 2) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [hb_eq ⟨t.val + 1, by omega⟩, hb_eq ⟨t.val, by omega⟩]
                ring
          _ = _ := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h2 :
          ∑ t : Fin T, (d t - b t - f * n t) ^ 2 =
          (∑ t : Fin T, (d t - bStar t - f * n t) ^ 2) +
          2 * (∑ t : Fin T, h t * bStar t) -
          2 * (∑ t : Fin T, h t * (d t - f * n t)) +
          (∑ t : Fin T, (h t) ^ 2) := by
        calc
          ∑ t : Fin T, (d t - b t - f * n t) ^ 2
              = ∑ t : Fin T,
                  (((d t - bStar t - f * n t) ^ 2 + 2 * (h t * bStar t)) -
                   2 * (h t * (d t - f * n t)) + (h t) ^ 2) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [hb_eq t]
                ring
          _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hcross :
          (∑ t : Fin (T - 1),
            (h ⟨t.val + 1, by omega⟩ - h ⟨t.val, by omega⟩) *
            (bStar ⟨t.val + 1, by omega⟩ - bStar ⟨t.val, by omega⟩)) / σb ^ 2 +
          (∑ t : Fin T, h t * bStar t) / σξ ^ 2 =
          (∑ t : Fin T, h t * (d t - f * n t)) / σξ ^ 2 := by
        rw [← precApply_inner]
        have heq : ∑ t : Fin T, h t * precApply σb σξ bStar t =
            ∑ t : Fin T, h t * ((d t - f * n t) / σξ ^ 2) :=
          Finset.sum_congr rfl fun t _ => by rw [hnorm t]
        rw [heq]
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
      unfold hamiltonianCorr baselinePrecQuad
      rw [h1, h2]
      have hσb2 : σb ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσb)
      have hσξ2 : σξ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσξ)
      have hcross_scaled :
          (2 * ∑ t : Fin (T - 1),
            (h ⟨t.val + 1, by omega⟩ - h ⟨t.val, by omega⟩) *
            (bStar ⟨t.val + 1, by omega⟩ - bStar ⟨t.val, by omega⟩)) / (2 * σb ^ 2) +
          (2 * ∑ t : Fin T, h t * bStar t - 2 * ∑ t : Fin T, h t * (d t - f * n t)) /
            (2 * σξ ^ 2) = 0 := by
        have hstep :
            (2 * ∑ t : Fin (T - 1),
              (h ⟨t.val + 1, by omega⟩ - h ⟨t.val, by omega⟩) *
              (bStar ⟨t.val + 1, by omega⟩ - bStar ⟨t.val, by omega⟩)) / (2 * σb ^ 2) +
            (2 * ∑ t : Fin T, h t * bStar t - 2 * ∑ t : Fin T, h t * (d t - f * n t)) /
              (2 * σξ ^ 2) =
            ((∑ t : Fin (T - 1),
              (h ⟨t.val + 1, by omega⟩ - h ⟨t.val, by omega⟩) *
              (bStar ⟨t.val + 1, by omega⟩ - bStar ⟨t.val, by omega⟩)) / σb ^ 2 +
            (∑ t : Fin T, h t * bStar t) / σξ ^ 2) -
            (∑ t : Fin T, h t * (d t - f * n t)) / σξ ^ 2 := by
          field_simp [hσb2, hσξ2]
          ring
        rw [hstep, hcross, sub_self]
      dsimp only [h] at hcross_scaled ⊢
      have hsplit :
          ((∑ t : Fin (T - 1), (bStar ⟨t.val + 1, by omega⟩ - bStar ⟨t.val, by omega⟩) ^ 2) +
            2 * (∑ t : Fin (T - 1),
              ((b ⟨t.val + 1, by omega⟩ - bStar ⟨t.val + 1, by omega⟩) -
                (b ⟨t.val, by omega⟩ - bStar ⟨t.val, by omega⟩)) *
              (bStar ⟨t.val + 1, by omega⟩ - bStar ⟨t.val, by omega⟩)) +
            (∑ t : Fin (T - 1),
              ((b ⟨t.val + 1, by omega⟩ - bStar ⟨t.val + 1, by omega⟩) -
                (b ⟨t.val, by omega⟩ - bStar ⟨t.val, by omega⟩)) ^ 2)) / (2 * σb ^ 2) +
          ((∑ t : Fin T, (d t - bStar t - f * n t) ^ 2) +
            2 * (∑ t : Fin T, (b t - bStar t) * bStar t) -
            2 * (∑ t : Fin T, (b t - bStar t) * (d t - f * n t)) +
            (∑ t : Fin T, (b t - bStar t) ^ 2)) / (2 * σξ ^ 2) =
          ((∑ t : Fin (T - 1), (bStar ⟨t.val + 1, by omega⟩ - bStar ⟨t.val, by omega⟩) ^ 2) /
              (2 * σb ^ 2) +
            (∑ t : Fin T, (d t - bStar t - f * n t) ^ 2) / (2 * σξ ^ 2)) +
          (((∑ t : Fin (T - 1),
              ((b ⟨t.val + 1, by omega⟩ - bStar ⟨t.val + 1, by omega⟩) -
                (b ⟨t.val, by omega⟩ - bStar ⟨t.val, by omega⟩)) ^ 2) / σb ^ 2 +
            (∑ t : Fin T, (b t - bStar t) ^ 2) / σξ ^ 2) / 2) +
          ((2 * ∑ t : Fin (T - 1),
              ((b ⟨t.val + 1, by omega⟩ - bStar ⟨t.val + 1, by omega⟩) -
                (b ⟨t.val, by omega⟩ - bStar ⟨t.val, by omega⟩)) *
              (bStar ⟨t.val + 1, by omega⟩ - bStar ⟨t.val, by omega⟩)) / (2 * σb ^ 2) +
            (2 * ∑ t : Fin T, (b t - bStar t) * bStar t -
              2 * ∑ t : Fin T, (b t - bStar t) * (d t - f * n t)) / (2 * σξ ^ 2)) := by
        ring
      rw [hsplit, hcross_scaled, add_zero]
    refine ⟨hcts, ?_, ?_, ?_, ?_⟩
    · intro b hne
      rw [hcts b]
      have hex : ∃ t : Fin T, b t - bStar t ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        funext t
        linarith [hall t]
      have hqpos := (hpd σb σξ (fun t => b t - bStar t) hσb hσξ).2.2.1 hex
      linarith
    · have hsum_lap : ∑ t : Fin T, neumannLaplacianApply bStar t = 0 := by
        have h1 := neumannLaplacian_inner (fun _ : Fin T => (1 : ℝ)) bStar
        simp at h1
        exact h1
      have hsum_norm : ∑ t : Fin T, precApply σb σξ bStar t =
          ∑ t : Fin T, (d t - f * n t) / σξ ^ 2 :=
        Finset.sum_congr rfl fun t _ => hnorm t
      unfold precApply at hsum_norm
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div,
        hsum_lap, zero_div, zero_add] at hsum_norm
      have hσξ2 : σξ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσξ)
      exact (div_left_inj' hσξ2).mp hsum_norm
    · intro m hm t
      have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨t, Finset.mem_univ t⟩
      obtain ⟨tmin, _, hmin⟩ := Finset.exists_min_image Finset.univ bStar hne
      have hlap_le : neumannLaplacianApply bStar tmin ≤ 0 := by
        unfold neumannLaplacianApply
        have ha : (if h1 : tmin.val + 1 < T then bStar tmin - bStar ⟨tmin.val + 1, h1⟩ else 0) ≤ 0 := by
          split_ifs with h1
          · linarith [hmin ⟨tmin.val + 1, h1⟩ (Finset.mem_univ _)]
          · exact le_rfl
        have hb : (if h0 : 0 < tmin.val then bStar tmin - bStar ⟨tmin.val - 1, by omega⟩ else 0) ≤ 0 := by
          split_ifs with h0
          · linarith [hmin ⟨tmin.val - 1, by omega⟩ (Finset.mem_univ _)]
          · exact le_rfl
        linarith
      have hne_tmin := hnorm tmin
      unfold precApply at hne_tmin
      have hlap_div : neumannLaplacianApply bStar tmin / σb ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hlap_le (sq_nonneg σb)
      have h1 : m / σξ ^ 2 ≤ bStar tmin / σξ ^ 2 := by
        have hm' : m / σξ ^ 2 ≤ (d tmin - f * n tmin) / σξ ^ 2 :=
          div_le_div_of_nonneg_right (hm tmin) (sq_nonneg σξ)
        linarith
      have h2 : m ≤ bStar tmin := (div_le_div_iff_of_pos_right (sq_pos_of_pos hσξ)).mp h1
      exact le_trans h2 (hmin t (Finset.mem_univ t))
    · intro M hM t
      have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨t, Finset.mem_univ t⟩
      obtain ⟨tmax, _, hmax⟩ := Finset.exists_max_image Finset.univ bStar hne
      have hlap_ge : 0 ≤ neumannLaplacianApply bStar tmax := by
        unfold neumannLaplacianApply
        have ha : 0 ≤ (if h1 : tmax.val + 1 < T then bStar tmax - bStar ⟨tmax.val + 1, h1⟩ else 0) := by
          split_ifs with h1
          · linarith [hmax ⟨tmax.val + 1, h1⟩ (Finset.mem_univ _)]
          · exact le_rfl
        have hb : 0 ≤ (if h0 : 0 < tmax.val then bStar tmax - bStar ⟨tmax.val - 1, by omega⟩ else 0) := by
          split_ifs with h0
          · linarith [hmax ⟨tmax.val - 1, by omega⟩ (Finset.mem_univ _)]
          · exact le_rfl
        linarith
      have hne_tmax := hnorm tmax
      unfold precApply at hne_tmax
      have hlap_div : 0 ≤ neumannLaplacianApply bStar tmax / σb ^ 2 :=
        div_nonneg hlap_ge (sq_nonneg σb)
      have h1 : bStar tmax / σξ ^ 2 ≤ M / σξ ^ 2 := by
        have hM' : (d tmax - f * n tmax) / σξ ^ 2 ≤ M / σξ ^ 2 :=
          div_le_div_of_nonneg_right (hM tmax) (sq_nonneg σξ)
        linarith
      have h2 : bStar tmax ≤ M := (div_le_div_iff_of_pos_right (sq_pos_of_pos hσξ)).mp h1
      exact le_trans (hmax t (Finset.mem_univ t)) h2

/-! ### Theorem 7: Eq. (5) Index-Truncation Erratum 5, Noise Collision Erratum 6 & Pore Toxicity -/

/-- **Theorem 7 (Eq. (5) Truncation Erratum 5, Noise Symbol Collision Erratum 6 & Toxicity Flux)**:
    1. **Erratum 5a (`T = 1` degeneracy)**: published Eq. (5) gives `H_pub(b) = 0` identically
       (zero precision, non-unique minimizer), whereas `H_corr(b) = (d_0 - b_0 - f n_0)^2 / (2 σ_ξ^2)`.
    2. **Erratum 5b (`t = T` unidentifiability for all `T ≥ 2`)**: `H_pub` is strictly invariant
       under arbitrary perturbations of `(d_{T-1}, n_{T-1})`.
    3. **Erratum 5c (Exact `T = 2` MAP comparison & endpoint bias)**: for all `σb, σξ > 0` and
       `(d, n) : Fin 2 → ℝ`, `mapBaseline2` solves the exact normal equations `A_2 b* = σ_ξ^{-2} y`
       (unique minimizer of `H_corr`), whereas `bPub = (y_0, y_0)` uniquely minimizes `H_pub`,
       producing exact endpoint bias `b*_1 - bPub_1 = (1 + λ)/(1 + 2λ) (y_1 - y_0)` (with
       `λ = σ_ξ^2 / σ_b^2`) and mean-sum discrepancy `(b*_0 + b*_1) - (bPub_0 + bPub_1) = y_1 - y_0`.
    4. **Erratum 6 (Noise symbol collision `ξ_t` in baseline random walk)**: reusing `ξ_t` in
       both observation and baseline-walk equations gives correlation `ρ = 1` and singular
       covariance determinant `det Σ = 0`, whereas independent noises (`ρ = 0`) yield
       `det Σ = σ_ξ^2 σ_b^2 > 0`.
    5. **Type 5 SPL1 flux dominance & Table 1 maturation**: Type 5 pores achieve weighted flux
       `0.18380`, with SPL 1 contributing `> 71%` of total Ca2+ influx and `> 19×` more cumulative
       influx than SPL 5; Table 1 conserves `484` tracked pores at `t = 20, 25, 30 min` while the
       mean peak permeability `SPL_M` increases strictly over time. -/
theorem solution_hamiltonian_eq5_truncation_and_noise_collision_errata :
    (∀ (σb σξ f : ℝ) (d n b : Fin 1 → ℝ),
      hamiltonianPub σb σξ f d n b = 0 ∧
      hamiltonianCorr σb σξ f d n b = (d 0 - b 0 - f * n 0) ^ 2 / (2 * σξ ^ 2)) ∧
    (∀ {T : ℕ} (σb σξ f : ℝ) (d1 d2 n1 n2 b : Fin T → ℝ),
      (∀ t : Fin (T - 1), d1 ⟨t.val, by omega⟩ = d2 ⟨t.val, by omega⟩) →
      (∀ t : Fin (T - 1), n1 ⟨t.val, by omega⟩ = n2 ⟨t.val, by omega⟩) →
      hamiltonianPub σb σξ f d1 n1 b = hamiltonianPub σb σξ f d2 n2 b) ∧
    (∀ (σb σξ f : ℝ) (d n : Fin 2 → ℝ), 0 < σb → 0 < σξ →
      let bStar := mapBaseline2 σb σξ f d n
      let bPub : Fin 2 → ℝ := fun _ => d 0 - f * n 0
      let lam := σξ ^ 2 / σb ^ 2
      (∀ t : Fin 2, precApply σb σξ bStar t = (d t - f * n t) / σξ ^ 2) ∧
      (∀ b : Fin 2 → ℝ, b ≠ bPub →
        hamiltonianPub σb σξ f d n bPub < hamiltonianPub σb σξ f d n b) ∧
      bStar 1 - bPub 1 =
        (1 + lam) / (1 + 2 * lam) * ((d 1 - f * n 1) - (d 0 - f * n 0)) ∧
      (bStar 0 + bStar 1) - (bPub 0 + bPub 1) = (d 1 - f * n 1) - (d 0 - f * n 0)) ∧
    (∀ σξ σb : ℝ, 0 < σξ → 0 < σb →
      noiseCovDet σξ σb 1 = 0 ∧
      noiseCovDet σξ σb 0 = σξ ^ 2 * σb ^ 2 ∧
      0 < noiseCovDet σξ σb 0) ∧
    (weightedCaFlux type5Occ = 18380 / 100000 ∧
      (71 / 100 : ℝ) < type5Occ 0 / weightedCaFlux type5Occ ∧
      19 * (5 * type5Occ 4) < type5Occ 0 ∧
      (∑ i : Fin 5, table1At20 i) = 484 ∧
      (∑ i : Fin 5, table1At25 i) = 484 ∧
      (∑ i : Fin 5, table1At30 i) = 484 ∧
      (∑ i : Fin 5, (i.val + 1) * table1At20 i) < (∑ i : Fin 5, (i.val + 1) * table1At25 i) ∧
      (∑ i : Fin 5, (i.val + 1) * table1At25 i) < (∑ i : Fin 5, (i.val + 1) * table1At30 i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σb σξ f d n b
    unfold hamiltonianPub hamiltonianCorr
    simp
  · intro T σb σξ f d1 d2 n1 n2 b hd hn
    unfold hamiltonianPub
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hd t, hn t]
  · intro σb σξ f d n hσb hσξ
    have hσb2 : σb ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσb)
    have hσξ2 : σξ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσξ)
    have hlam_pos : 0 < σξ ^ 2 / σb ^ 2 := div_pos (sq_pos_of_pos hσξ) (sq_pos_of_pos hσb)
    have hden_ne : 1 + 2 * (σξ ^ 2 / σb ^ 2) ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      fin_cases t
      · simp [precApply, neumannLaplacianApply, mapBaseline2]
        field_simp [hσb2, hσξ2, hden_ne]
        ring
      · simp [precApply, neumannLaplacianApply, mapBaseline2]
        field_simp [hσb2, hσξ2, hden_ne]
        ring
    · intro b hne
      have hpub0 : hamiltonianPub σb σξ f d n (fun _ => d 0 - f * n 0) = 0 := by
        unfold hamiltonianPub
        simp
      rw [hpub0]
      unfold hamiltonianPub
      simp only [Nat.reduceSub, Fin.sum_univ_one]
      have ha : 0 ≤ (b 1 - b 0) ^ 2 / (2 * σb ^ 2) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hb : 0 ≤ (d 0 - b 0 - f * n 0) ^ 2 / (2 * σξ ^ 2) :=
        div_nonneg (sq_nonneg _) (by positivity)
      by_cases h0 : b 0 = d 0 - f * n 0
      · have h1 : b 1 ≠ b 0 := by
          intro heq
          apply hne
          funext t
          fin_cases t
          · exact h0
          · simpa [heq] using h0
        have hpos : 0 < (b 1 - b 0) ^ 2 / (2 * σb ^ 2) :=
          div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h1)) (by positivity)
        have heq_idx : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 ∧
            (⟨(0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := ⟨rfl, rfl⟩
        simp only [heq_idx.1, heq_idx.2]
        linarith
      · have hpos : 0 < (d 0 - b 0 - f * n 0) ^ 2 / (2 * σξ ^ 2) :=
          div_pos (sq_pos_of_ne_zero (by intro h; apply h0; linarith)) (by positivity)
        have heq_idx : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 ∧
            (⟨(0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := ⟨rfl, rfl⟩
        simp only [heq_idx.1, heq_idx.2]
        linarith
    · simp [mapBaseline2]
      field_simp [hden_ne]
      ring
    · simp [mapBaseline2]
      field_simp [hden_ne]
      ring
  · intro σξ σb hσξ hσb
    unfold noiseCovDet
    refine ⟨by ring, by ring, by simp; positivity⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold weightedCaFlux type5Occ
      simp [Fin.sum_univ_five]
      norm_num
    · unfold weightedCaFlux type5Occ
      simp [Fin.sum_univ_five]
      norm_num
    · have h0 : type5Occ 0 = 1311 / 10000 := rfl
      have h4 : type5Occ 4 = 132 / 100000 := rfl
      rw [h0, h4]
      norm_num
    · simp [Fin.sum_univ_five, table1At20]
    · simp [Fin.sum_univ_five, table1At25]
    · simp [Fin.sum_univ_five, table1At30]
    · simp [Fin.sum_univ_five, table1At20, table1At25]
    · simp [Fin.sum_univ_five, table1At25, table1At30]

end

end BioProblems.AmyloidBetaPoreMarkovKinetics
