import BioProblems.Statements.BalancedEISpikingQIFMeanField
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for Asynchronous and Coherent Dynamics in Balanced Excitatory-Inhibitory Spiking Networks

Complete machine-verified Lean 4 proofs for the 4-ODE effective neural mass model of
Bi, di Volo & Torcini (2021), *Frontiers in Systems Neuroscience* 15:752261
(`DOI:10.3389/fnsys.2021.752261`, `PMC8702645`, `PMID:34955768`), Eqs. (1)–(20).
-/

namespace BioProblems.BalancedEISpikingQIFMeanField

noncomputable section

/-! ### Private helper lemmas for algebraic reductions and quartic Routh-Hurwitz -/

private lemma dampE_pos {P : BalancedEIParams} (hP : ParamsPos P) : 0 < dampE P := by
  unfold dampE
  rcases hP with ⟨_, hgee, _, _, _, _, _, hD0ee, _, _⟩
  exact div_pos (mul_pos hgee hD0ee) Real.pi_pos

private lemma dampI_pos {P : BalancedEIParams} (hP : ParamsPos P) : 0 < dampI P := by
  unfold dampI
  rcases hP with ⟨_, _, _, _, hgii, _, _, _, hD0ii, _⟩
  exact div_pos (mul_pos hgii hD0ii) Real.pi_pos

private lemma epsK_pos {P : BalancedEIParams} (hP : ParamsPos P) : 0 < epsK P := by
  unfold epsK
  exact div_pos zero_lt_one (Real.sqrt_pos.mpr hP.2.2.2.2.2.2.2.2.2)

private lemma mul_sqrt_epsK {P : BalancedEIParams} (hP : ParamsPos P) :
    Real.sqrt P.K * epsK P = 1 := by
  unfold epsK
  have hs : Real.sqrt P.K ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hP.2.2.2.2.2.2.2.2.2)
  field_simp [hs]

private lemma quartic_rh_sufficiency {c1 c2 c3 c4 : ℝ}
    (hc1 : 0 < c1) (hc3 : 0 < c3) (hc4 : 0 < c4)
    (hH3 : 0 < c1 * c2 * c3 - c3 ^ 2 - c1 ^ 2 * c4)
    {z : ℂ} (hz : z ^ 4 + (c1 : ℂ) * z ^ 3 + (c2 : ℂ) * z ^ 2 + (c3 : ℂ) * z + (c4 : ℂ) = 0) :
    z.re < 0 := by
  rcases z with ⟨u, v⟩
  change u < 0
  by_contra hge
  push Not at hge
  have hc2 : 0 < c2 := by
    have hprod : 0 < c1 * c2 * c3 := by nlinarith [sq_nonneg c3, sq_nonneg c1]
    have h13 : 0 < c1 * c3 := mul_pos hc1 hc3
    nlinarith
  have hz2 : (⟨u, v⟩ : ℂ) ^ 2 = ⟨u ^ 2 - v ^ 2, 2 * u * v⟩ := by
    apply Complex.ext
    · simp [sq]
    · simp [sq]; ring
  have hz3 : (⟨u, v⟩ : ℂ) ^ 3 = ⟨u ^ 3 - 3 * u * v ^ 2, 3 * u ^ 2 * v - v ^ 3⟩ := by
    rw [show (⟨u, v⟩ : ℂ) ^ 3 = (⟨u, v⟩ : ℂ) ^ 2 * ⟨u, v⟩ by ring, hz2]
    apply Complex.ext <;> (simp; ring)
  have hz4 : (⟨u, v⟩ : ℂ) ^ 4 = ⟨u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4, 4 * u ^ 3 * v - 4 * u * v ^ 3⟩ := by
    rw [show (⟨u, v⟩ : ℂ) ^ 4 = (⟨u, v⟩ : ℂ) ^ 2 * (⟨u, v⟩ : ℂ) ^ 2 by ring, hz2]
    apply Complex.ext <;> (simp; ring)
  rw [hz4, hz3, hz2] at hz
  have hre : u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4 + c1 * (u ^ 3 - 3 * u * v ^ 2) +
      c2 * (u ^ 2 - v ^ 2) + c3 * u + c4 = 0 := by
    have h0 := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re] at h0
    linarith [h0]
  have him : v * (4 * u ^ 3 - 4 * u * v ^ 2 + 3 * c1 * u ^ 2 - c1 * v ^ 2 +
      2 * c2 * u + c3) = 0 := by
    have h0 := congrArg Complex.im hz
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im] at h0
    linarith [h0]
  by_cases hv : v = 0
  · subst hv
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have hu3 : 0 ≤ c1 * u ^ 3 := by positivity
    have hu2 : 0 ≤ c2 * u ^ 2 := by positivity
    have hu1 : 0 ≤ c3 * u := by positivity
    linarith
  · have him0 : 4 * u ^ 3 - 4 * u * v ^ 2 + 3 * c1 * u ^ 2 - c1 * v ^ 2 +
        2 * c2 * u + c3 = 0 := (mul_eq_zero.mp him).resolve_left hv
    have hden : 0 < 4 * u + c1 := by linarith
    have hv2 : v ^ 2 = (4 * u ^ 3 + 3 * c1 * u ^ 2 + 2 * c2 * u + c3) / (4 * u + c1) := by
      have hne : 4 * u + c1 ≠ 0 := ne_of_gt hden
      field_simp [hne]
      linarith
    have hv4 : v ^ 4 = (v ^ 2) ^ 2 := by ring
    set H : ℝ := c1 * c2 * c3 - c3 ^ 2 - c1 ^ 2 * c4
    have hH : 0 < H := hH3
    have hc2_eq : c2 = (H + c3 ^ 2 + c1 ^ 2 * c4) / (c1 * c3) := by
      have hne : c1 * c3 ≠ 0 := ne_of_gt (mul_pos hc1 hc3)
      field_simp [hne]
      linarith [show H = c1 * c2 * c3 - c3 ^ 2 - c1 ^ 2 * c4 from rfl]
    have hkey : (4 * u + c1) ^ 2 * (c1 ^ 2 * c3 ^ 2) *
        (u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4 + c1 * (u ^ 3 - 3 * u * v ^ 2) +
          c2 * (u ^ 2 - v ^ 2) + c3 * u + c4) =
        -(64 * c1 ^ 2 * c3 ^ 2 * u ^ 6 +
          96 * c1 ^ 3 * c3 ^ 2 * u ^ 5 +
          c1 * c3 * (32 * H + 48 * c1 ^ 3 * c3 + 32 * c1 ^ 2 * c4 + 32 * c3 ^ 2) * u ^ 4 +
          c1 ^ 2 * c3 * (32 * H + 8 * c1 ^ 3 * c3 + 32 * c1 ^ 2 * c4 + 32 * c3 ^ 2) * u ^ 3 +
          (4 * H ^ 2 + 8 * H * c1 ^ 3 * c3 + 8 * H * c1 ^ 2 * c4 + 8 * H * c3 ^ 2 +
            8 * c1 ^ 5 * c3 * c4 + 12 * c1 ^ 3 * c3 ^ 3 + 4 * (c1 ^ 2 * c4 - c3 ^ 2) ^ 2) * u ^ 2 +
          c1 * (2 * H ^ 2 + 4 * H * c1 ^ 2 * c4 + 4 * H * c3 ^ 2 + 2 * c1 ^ 3 * c3 ^ 3 +
            2 * (c1 ^ 2 * c4 - c3 ^ 2) ^ 2) * u +
          c1 ^ 2 * c3 ^ 2 * H) := by
      rw [hv4, hv2, hc2_eq]
      have hne1 : 4 * u + c1 ≠ 0 := ne_of_gt hden
      have hne2 : c1 * c3 ≠ 0 := ne_of_gt (mul_pos hc1 hc3)
      field_simp [hne1, hne2]
      ring
    rw [hre, mul_zero] at hkey
    have hpos_const : 0 < c1 ^ 2 * c3 ^ 2 * H := by positivity
    have hnonneg_rest : 0 ≤
        64 * c1 ^ 2 * c3 ^ 2 * u ^ 6 +
        96 * c1 ^ 3 * c3 ^ 2 * u ^ 5 +
        c1 * c3 * (32 * H + 48 * c1 ^ 3 * c3 + 32 * c1 ^ 2 * c4 + 32 * c3 ^ 2) * u ^ 4 +
        c1 ^ 2 * c3 * (32 * H + 8 * c1 ^ 3 * c3 + 32 * c1 ^ 2 * c4 + 32 * c3 ^ 2) * u ^ 3 +
        (4 * H ^ 2 + 8 * H * c1 ^ 3 * c3 + 8 * H * c1 ^ 2 * c4 + 8 * H * c3 ^ 2 +
          8 * c1 ^ 5 * c3 * c4 + 12 * c1 ^ 3 * c3 ^ 3 + 4 * (c1 ^ 2 * c4 - c3 ^ 2) ^ 2) * u ^ 2 +
        c1 * (2 * H ^ 2 + 4 * H * c1 ^ 2 * c4 + 4 * H * c3 ^ 2 + 2 * c1 ^ 3 * c3 ^ 3 +
          2 * (c1 ^ 2 * c4 - c3 ^ 2) ^ 2) * u := by
      positivity
    linarith

private lemma quartic_rh_necessity_factored {p1 q1 p2 q2 : ℝ}
    (hp1 : 0 < p1) (hq1 : 0 < q1) (hp2 : 0 < p2) (hq2 : 0 < q2) :
    let c1 := p1 + p2
    let c2 := q1 + q2 + p1 * p2
    let c3 := p1 * q2 + p2 * q1
    let c4 := q1 * q2
    0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
    c1 * c2 * c3 - c3 ^ 2 - c1 ^ 2 * c4 =
      p1 * p2 * ((q1 - q2) ^ 2 + (p1 + p2) * (p1 * q2 + p2 * q1)) ∧
    0 < c1 * c2 * c3 - c3 ^ 2 - c1 ^ 2 * c4 := by
  dsimp only
  have hid : (p1 + p2) * (q1 + q2 + p1 * p2) * (p1 * q2 + p2 * q1) -
      (p1 * q2 + p2 * q1) ^ 2 - (p1 + p2) ^ 2 * (q1 * q2) =
      p1 * p2 * ((q1 - q2) ^ 2 + (p1 + p2) * (p1 * q2 + p2 * q1)) := by ring
  refine ⟨by linarith, by positivity, by positivity, by positivity, hid, ?_⟩
  rw [hid]
  have h1 : 0 < p1 * p2 := mul_pos hp1 hp2
  have h2 : 0 ≤ (q1 - q2) ^ 2 := sq_nonneg _
  have h3 : 0 < (p1 + p2) * (p1 * q2 + p2 * q1) := by positivity
  nlinarith

private lemma sum_cauchy_even (a : ℕ → ℝ) (j : ℕ) :
    (∑ m ∈ Finset.range (2 * j), a m * a (2 * j - 1 - m)) =
      2 * ∑ k ∈ Finset.range j, a k * a (2 * j - 1 - k) := by
  have hsplit : 2 * j = j + j := by omega
  rw [hsplit, Finset.sum_range_add]
  have hrev :
      (∑ x ∈ Finset.range j, a (j + x) * a (j + j - 1 - (j + x))) =
        ∑ k ∈ Finset.range j, a k * a (j + j - 1 - k) := by
    rw [← Finset.sum_range_reflect (fun k => a k * a (j + j - 1 - k)) j]
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hxj : x < j := Finset.mem_range.mp hx
    have h1 : j + j - 1 - (j + x) = j - 1 - x := by omega
    have h2 : j + j - 1 - (j - 1 - x) = j + x := by omega
    rw [h1, h2, mul_comm]
  rw [hrev]
  ring

private lemma sum_cauchy_odd (a : ℕ → ℝ) (j : ℕ) :
    (∑ m ∈ Finset.range (2 * j + 1), a m * a (2 * j - m)) =
      2 * (∑ k ∈ Finset.range j, a k * a (2 * j - k)) + (a j) ^ 2 := by
  have hsplit : 2 * j + 1 = (j + 1) + j := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ]
  have hmid : 2 * j - j = j := by omega
  have hrev :
      (∑ x ∈ Finset.range j, a (j + 1 + x) * a (2 * j - (j + 1 + x))) =
        ∑ k ∈ Finset.range j, a k * a (2 * j - k) := by
    rw [← Finset.sum_range_reflect (fun k => a k * a (2 * j - k)) j]
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hxj : x < j := Finset.mem_range.mp hx
    have h1 : 2 * j - (j + 1 + x) = j - 1 - x := by omega
    have h2 : 2 * j - (j - 1 - x) = j + 1 + x := by omega
    rw [h1, h2, mul_comm]
  rw [hmid, hrev]
  ring

/-! ### Theorem 1: Stationary Manifold, Extinction Invariance & Universal Contraction Identity -/

/-- **Theorem 1 (Stationary Manifold, Extinction Invariance & Universal Divergence Identity)**:
    1. The extinction hyperplanes `{R^(e) = 0}` and `{R^(i) = 0}` are invariant for Eqs. (6a), (6c).
    2. Every strictly positive equilibrium uniquely fixes `V^(e) = Vbar^(e) < 0` and
       `V^(i) = Vbar^(i) < 0` (Eq. 7) independently of `(K, I_0^(e), I_0^(i), g_0^(ei), g_0^(ie))`,
       and reduces Eqs. (6b), (6d) to the exact coupled quadratic system Eqs. (8a)–(8b).
    3. At every positive state `(Re, Ve, Ri, Vi)` with `Re > 0, Ri > 0`, the 4D divergence obeys
       `div_4 = 2 (rhsRe / Re) + 2 (rhsRi / Ri) - (a_e + a_i) / τ_m`, and the weighted divergence
       `∇ · ((Re Ri)^(-2) F)` equals `-((Re Ri)^2)⁻¹ (a_e + a_i) / τ_m < 0` everywhere, proving
       universal phase-space contraction and constancy of the Lyapunov-exponent sum across fixed
       points, limit cycles, and chaotic attractors. -/
theorem solution_stationary_manifold_and_positivity (P : BalancedEIParams) (hP : ParamsPos P) :
    (∀ Ve : ℝ, rhsRe P 0 Ve = 0) ∧
    (∀ Vi : ℝ, rhsRi P 0 Vi = 0) ∧
    (∀ Re Ve Ri Vi : ℝ, IsPositiveEq P Re Ve Ri Vi →
      Ve = VbarE P ∧ Ve < 0 ∧ Vi = VbarI P ∧ Vi < 0 ∧
      P.gee * Re * P.tauM - P.gei * Ri * P.tauM =
        -P.I0e + epsK P * ((Real.pi * Re * P.tauM) ^ 2 - (VbarE P) ^ 2) ∧
      P.gie * Re * P.tauM - P.gii * Ri * P.tauM =
        -P.I0i + epsK P * ((Real.pi * Ri * P.tauM) ^ 2 - (VbarI P) ^ 2)) ∧
    (∀ Re Ve Ri Vi : ℝ, 0 < Re → 0 < Ri →
      div4 P Ve Vi =
        2 * (rhsRe P Re Ve / Re) + 2 * (rhsRi P Ri Vi / Ri) - (dampE P + dampI P) / P.tauM ∧
      ∃ d1 d2 d3 d4 : ℝ,
        HasDerivAt (fun x => (x * Ri) ^ (-2 : ℤ) * rhsRe P x Ve) d1 Re ∧
        HasDerivAt (fun y => (Re * Ri) ^ (-2 : ℤ) * rhsVe P Re y Ri) d2 Ve ∧
        HasDerivAt (fun x => (Re * x) ^ (-2 : ℤ) * rhsRi P x Vi) d3 Ri ∧
        HasDerivAt (fun y => (Re * Ri) ^ (-2 : ℤ) * rhsVi P Re Ri y) d4 Vi ∧
        d1 + d2 + d3 + d4 = -((Re * Ri) ^ 2)⁻¹ * ((dampE P + dampI P) / P.tauM) ∧
        d1 + d2 + d3 + d4 < 0) := by
  have htau : 0 < P.tauM := hP.1
  have htau_ne : P.tauM ≠ 0 := ne_of_gt htau
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have hsK : 0 < Real.sqrt P.K := Real.sqrt_pos.mpr hP.2.2.2.2.2.2.2.2.2
  have hsK_ne : Real.sqrt P.K ≠ 0 := ne_of_gt hsK
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ve; unfold rhsRe; simp
  · intro Vi; unfold rhsRi; simp
  · intro Re Ve Ri Vi ⟨hRe, hRi, h1, h2, h3, h4⟩
    have hVe : Ve = VbarE P := by
      unfold rhsRe at h1
      rw [div_eq_zero_iff] at h1
      have hfac := h1.resolve_right htau_ne
      have hbr := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hRe)
      unfold VbarE
      field_simp [hpi_ne] at hbr ⊢
      linarith
    have hVi : Vi = VbarI P := by
      unfold rhsRi at h3
      rw [div_eq_zero_iff] at h3
      have hfac := h3.resolve_right htau_ne
      have hbr := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hRi)
      unfold VbarI
      field_simp [hpi_ne] at hbr ⊢
      linarith
    have hVe_neg : Ve < 0 := by
      rw [hVe]; unfold VbarE
      have hnum : 0 < P.gee * P.D0ee := mul_pos hP.2.1 hP.2.2.2.2.2.2.2.1
      have hden : 0 < 2 * Real.pi := by positivity
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
    have hVi_neg : Vi < 0 := by
      rw [hVi]; unfold VbarI
      have hnum : 0 < P.gii * P.D0ii := mul_pos hP.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.1
      have hden : 0 < 2 * Real.pi := by positivity
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
    have heq8a : P.gee * Re * P.tauM - P.gei * Ri * P.tauM =
        -P.I0e + epsK P * ((Real.pi * Re * P.tauM) ^ 2 - (VbarE P) ^ 2) := by
      unfold rhsVe at h2
      rw [div_eq_zero_iff] at h2
      have h2' := h2.resolve_right htau_ne
      rw [hVe] at h2'
      unfold epsK
      field_simp [hsK_ne]
      linarith
    have heq8b : P.gie * Re * P.tauM - P.gii * Ri * P.tauM =
        -P.I0i + epsK P * ((Real.pi * Ri * P.tauM) ^ 2 - (VbarI P) ^ 2) := by
      unfold rhsVi at h4
      rw [div_eq_zero_iff] at h4
      have h4' := h4.resolve_right htau_ne
      rw [hVi] at h4'
      unfold epsK
      field_simp [hsK_ne]
      linarith
    exact ⟨hVe, hVe_neg, hVi, hVi_neg, heq8a, heq8b⟩
  · intro Re Ve Ri Vi hRe hRi
    have hRe_ne : Re ≠ 0 := ne_of_gt hRe
    have hRi_ne : Ri ≠ 0 := ne_of_gt hRi
    have hdiv : div4 P Ve Vi =
        2 * (rhsRe P Re Ve / Re) + 2 * (rhsRi P Ri Vi / Ri) - (dampE P + dampI P) / P.tauM := by
      unfold div4 rhsRe rhsRi dampE dampI
      field_simp [htau_ne, hRe_ne, hRi_ne, hpi_ne]
      ring
    refine ⟨hdiv, ?_⟩
    set cE : ℝ := (2 * Ve + P.gee * P.D0ee / Real.pi) / P.tauM
    set cI : ℝ := (2 * Vi + P.gii * P.D0ii / Real.pi) / P.tauM
    set w : ℝ := ((Re * Ri) ^ 2)⁻¹
    refine ⟨-(w * cE), w * (2 * Ve / P.tauM), -(w * cI), w * (2 * Vi / P.tauM),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hfn : (fun x => (x * Ri) ^ (-2 : ℤ) * rhsRe P x Ve) =
          (fun x => (cE / Ri ^ 2) * x⁻¹) := by
        ext x
        by_cases hx : x = 0
        · subst hx; unfold rhsRe; simp
        · unfold rhsRe cE
          rw [zpow_neg, zpow_two]
          field_simp [hx, hRi_ne, htau_ne]
      rw [hfn]
      have hd := (hasDerivAt_inv hRe_ne).const_mul (cE / Ri ^ 2)
      refine hd.congr_deriv ?_
      unfold w
      rw [mul_pow, mul_inv, div_eq_mul_inv]
      ring
    · have hfn : (fun y => (Re * Ri) ^ (-2 : ℤ) * rhsVe P Re y Ri) =
          (fun y => w * (y ^ 2 / P.tauM +
            (-(Real.pi * Re * P.tauM) ^ 2 +
              Real.sqrt P.K * (P.I0e + (P.gee * Re - P.gei * Ri) * P.tauM)) / P.tauM)) := by
        ext y; unfold rhsVe w; rw [zpow_neg, zpow_two]; ring
      rw [hfn]
      have hd : HasDerivAt (fun y : ℝ => y ^ 2 / P.tauM +
          (-(Real.pi * Re * P.tauM) ^ 2 +
            Real.sqrt P.K * (P.I0e + (P.gee * Re - P.gei * Ri) * P.tauM)) / P.tauM)
          (2 * Ve / P.tauM) Ve := by
        have h1 := ((hasDerivAt_pow 2 Ve).div_const P.tauM).add
          (hasDerivAt_const Ve ((-(Real.pi * Re * P.tauM) ^ 2 +
            Real.sqrt P.K * (P.I0e + (P.gee * Re - P.gei * Ri) * P.tauM)) / P.tauM))
        refine h1.congr_deriv ?_; ring
      exact hd.const_mul w
    · have hfn : (fun x => (Re * x) ^ (-2 : ℤ) * rhsRi P x Vi) =
          (fun x => (cI / Re ^ 2) * x⁻¹) := by
        ext x
        by_cases hx : x = 0
        · subst hx; unfold rhsRi; simp
        · unfold rhsRi cI
          rw [zpow_neg, zpow_two]
          field_simp [hx, hRe_ne, htau_ne]
      rw [hfn]
      have hd := (hasDerivAt_inv hRi_ne).const_mul (cI / Re ^ 2)
      refine hd.congr_deriv ?_
      unfold w
      rw [mul_pow, mul_inv, div_eq_mul_inv]
      ring
    · have hfn : (fun y => (Re * Ri) ^ (-2 : ℤ) * rhsVi P Re Ri y) =
          (fun y => w * (y ^ 2 / P.tauM +
            (-(Real.pi * Ri * P.tauM) ^ 2 +
              Real.sqrt P.K * (P.I0i + (P.gie * Re - P.gii * Ri) * P.tauM)) / P.tauM)) := by
        ext y; unfold rhsVi w; rw [zpow_neg, zpow_two]; ring
      rw [hfn]
      have hd : HasDerivAt (fun y : ℝ => y ^ 2 / P.tauM +
          (-(Real.pi * Ri * P.tauM) ^ 2 +
            Real.sqrt P.K * (P.I0i + (P.gie * Re - P.gii * Ri) * P.tauM)) / P.tauM)
          (2 * Vi / P.tauM) Vi := by
        have h1 := ((hasDerivAt_pow 2 Vi).div_const P.tauM).add
          (hasDerivAt_const Vi ((-(Real.pi * Ri * P.tauM) ^ 2 +
            Real.sqrt P.K * (P.I0i + (P.gie * Re - P.gii * Ri) * P.tauM)) / P.tauM))
        refine h1.congr_deriv ?_; ring
      exact hd.const_mul w
    · unfold w cE cI dampE dampI
      field_simp [htau_ne, hpi_ne]
      ring
    · have hw : 0 < w := by unfold w; positivity
      have hdamp : 0 < (dampE P + dampI P) / P.tauM :=
        div_pos (add_pos (dampE_pos hP) (dampI_pos hP)) htau
      have hsum : -(w * cE) + w * (2 * Ve / P.tauM) + -(w * cI) + w * (2 * Vi / P.tauM) =
          -w * ((dampE P + dampI P) / P.tauM) := by
        unfold cE cI dampE dampI; field_simp [htau_ne, hpi_ne]; ring
      rw [hsum]
      nlinarith

/-! ### Theorem 2: Exact E-I Balance Criterion (Eq. 12) & Collapse of Eq. (14) -/

/-- **Theorem 2 (Exact E-I Balance Criterion & Asymptotic Effective Current Collapse)**:
    1. For `det_G ≠ 0`, `(R_0^(e) > 0 ∧ R_0^(i) > 0)` holds iff one of the two strict chain
       inequalities of Eq. (12) holds.
    2. Eq. (14) collapses identically without solving for `R_1`: `I_a^(e) = (π x_0^(e))^2 - (Vbar^(e))^2`
       and `I_a^(i) = (π x_0^(i))^2 - (Vbar^(i))^2`; similarly at any exact finite-`K` positive
       equilibrium, `I_eff^(α) = (π τ_m R^(α))^2 - (Vbar^(α))^2`.
    3. Exact supra- vs. sub-threshold heterogeneity transition: `I_a^(e) > 0 ↔ g_0^(ee) Δ_0^(ee) <
       2 π^2 x_0^(e)` (and identically for `I_a^(i)`). -/
theorem solution_balance_criterion_and_asymptotic_currents (P : BalancedEIParams)
    (hP : ParamsPos P) (hdet : detG P ≠ 0) :
    ((0 < R0e P ∧ 0 < R0i P) ↔
      ((P.I0e / P.I0i > P.gei / P.gii ∧ P.gei / P.gii > P.gee / P.gie) ∨
       (P.I0e / P.I0i < P.gei / P.gii ∧ P.gei / P.gii < P.gee / P.gie))) ∧
    IaE P = (Real.pi * x0e P) ^ 2 - (VbarE P) ^ 2 ∧
    IaI P = (Real.pi * x0i P) ^ 2 - (VbarI P) ^ 2 ∧
    (∀ Re Ve Ri Vi : ℝ, IsPositiveEq P Re Ve Ri Vi →
      IeffE P Re Ri = (Real.pi * Re * P.tauM) ^ 2 - (VbarE P) ^ 2 ∧
      IeffI P Re Ri = (Real.pi * Ri * P.tauM) ^ 2 - (VbarI P) ^ 2) ∧
    (0 < x0e P → (0 < IaE P ↔ P.gee * P.D0ee < 2 * Real.pi ^ 2 * x0e P) ∧
      (IaE P < 0 ↔ 2 * Real.pi ^ 2 * x0e P < P.gee * P.D0ee)) ∧
    (0 < x0i P → (0 < IaI P ↔ P.gii * P.D0ii < 2 * Real.pi ^ 2 * x0i P) ∧
      (IaI P < 0 ↔ 2 * Real.pi ^ 2 * x0i P < P.gii * P.D0ii)) := by
  rcases hP with ⟨htau, hgee, hgei, hgie, hgii, hI0e, hI0i, hD0ee, hD0ii, hK⟩
  have htau_ne : P.tauM ≠ 0 := ne_of_gt htau
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have hIaE : IaE P = (Real.pi * x0e P) ^ 2 - (VbarE P) ^ 2 := by
    unfold IaE R1e R1i x1e x1i N1e N1i
    field_simp [htau_ne, hdet]
    unfold detG; ring
  have hIaI : IaI P = (Real.pi * x0i P) ^ 2 - (VbarI P) ^ 2 := by
    unfold IaI R1e R1i x1e x1i N1e N1i
    field_simp [htau_ne, hdet]
    unfold detG; ring
  refine ⟨?_, hIaE, hIaI, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨hRe, hRi⟩
      have hx0e : 0 < x0e P := by unfold R0e at hRe; exact (div_pos_iff_of_pos_right htau).mp hRe
      have hx0i : 0 < x0i P := by unfold R0i at hRi; exact (div_pos_iff_of_pos_right htau).mp hRi
      rcases lt_or_gt_of_ne hdet with hdneg | hdpos
      · right
        have h1 : P.I0e * P.gii - P.I0i * P.gei < 0 := by
          unfold x0e at hx0e
          rcases div_pos_iff.mp hx0e with ⟨_, hbad⟩ | ⟨hneg, _⟩
          · linarith
          · exact hneg
        have hdet_lt : P.gei * P.gie < P.gee * P.gii := by unfold detG at hdneg; linarith
        refine ⟨?_, ?_⟩
        · rw [div_lt_div_iff₀ hI0i hgii]; linarith
        · rw [div_lt_div_iff₀ hgii hgie]; linarith
      · left
        have h1 : 0 < P.I0e * P.gii - P.I0i * P.gei := by
          unfold x0e at hx0e; exact (div_pos_iff_of_pos_right hdpos).mp hx0e
        have hdet_gt : P.gee * P.gii < P.gei * P.gie := by unfold detG at hdpos; linarith
        refine ⟨?_, ?_⟩
        · rw [gt_iff_lt, div_lt_div_iff₀ hgii hI0i]; linarith
        · rw [gt_iff_lt, div_lt_div_iff₀ hgie hgii]; linarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have h1' : P.I0i * P.gei < P.I0e * P.gii := by
          rw [gt_iff_lt, div_lt_div_iff₀ hgii hI0i] at h1; linarith
        have h2' : P.gee * P.gii < P.gei * P.gie := by
          rw [gt_iff_lt, div_lt_div_iff₀ hgie hgii] at h2; linarith
        have hdpos : 0 < detG P := by unfold detG; linarith
        have h3' : P.I0i * P.gee < P.I0e * P.gie := by
          have hlt : P.gee / P.gie < P.I0e / P.I0i := lt_trans h2 h1
          rw [div_lt_div_iff₀ hgie hI0i] at hlt; linarith
        refine ⟨?_, ?_⟩
        · unfold R0e x0e; exact div_pos (div_pos (by linarith) hdpos) htau
        · unfold R0i x0i; exact div_pos (div_pos (by linarith) hdpos) htau
      · have h1' : P.I0e * P.gii < P.I0i * P.gei := by
          rw [div_lt_div_iff₀ hI0i hgii] at h1; linarith
        have h2' : P.gei * P.gie < P.gee * P.gii := by
          rw [div_lt_div_iff₀ hgii hgie] at h2; linarith
        have hdneg : detG P < 0 := by unfold detG; linarith
        have h3' : P.I0e * P.gie < P.I0i * P.gee := by
          have hlt : P.I0e / P.I0i < P.gee / P.gie := lt_trans h1 h2
          rw [div_lt_div_iff₀ hI0i hgie] at hlt; linarith
        refine ⟨?_, ?_⟩
        · unfold R0e x0e; exact div_pos (div_pos_of_neg_of_neg (by linarith) hdneg) htau
        · unfold R0i x0i; exact div_pos (div_pos_of_neg_of_neg (by linarith) hdneg) htau
  · intro Re Ve Ri Vi hEq
    have hP' : ParamsPos P := ⟨htau, hgee, hgei, hgie, hgii, hI0e, hI0i, hD0ee, hD0ii, hK⟩
    have hst := (solution_stationary_manifold_and_positivity P hP').2.2.1 Re Ve Ri Vi hEq
    have hVe := hst.1
    have hVi := hst.2.2.1
    rcases hEq with ⟨_, _, _, h2, _, h4⟩
    unfold rhsVe at h2; rw [div_eq_zero_iff] at h2; have h2' := h2.resolve_right htau_ne
    unfold rhsVi at h4; rw [div_eq_zero_iff] at h4; have h4' := h4.resolve_right htau_ne
    rw [hVe] at h2'; rw [hVi] at h4'
    constructor
    · unfold IeffE; linarith
    · unfold IeffI; linarith
  · intro hx0e
    rw [hIaE]; unfold VbarE
    have hfac : (Real.pi * x0e P) ^ 2 - (-(P.gee * P.D0ee) / (2 * Real.pi)) ^ 2 =
        (2 * Real.pi ^ 2 * x0e P - P.gee * P.D0ee) *
        (2 * Real.pi ^ 2 * x0e P + P.gee * P.D0ee) / (4 * Real.pi ^ 2) := by
      field_simp [hpi_ne]; ring
    have hsum_pos : 0 < 2 * Real.pi ^ 2 * x0e P + P.gee * P.D0ee := by positivity
    have hden_pos : 0 < 4 * Real.pi ^ 2 := by positivity
    rw [hfac]
    constructor
    · rw [div_pos_iff_of_pos_right hden_pos, mul_pos_iff_of_pos_right hsum_pos]
      constructor <;> intro h <;> linarith
    · rw [div_neg_iff]
      constructor
      · intro h; rcases h with ⟨_, hbad⟩ | ⟨hnum, _⟩
        · linarith
        · nlinarith
      · intro h; right; exact ⟨by nlinarith, hden_pos⟩
  · intro hx0i
    rw [hIaI]; unfold VbarI
    have hfac : (Real.pi * x0i P) ^ 2 - (-(P.gii * P.D0ii) / (2 * Real.pi)) ^ 2 =
        (2 * Real.pi ^ 2 * x0i P - P.gii * P.D0ii) *
        (2 * Real.pi ^ 2 * x0i P + P.gii * P.D0ii) / (4 * Real.pi ^ 2) := by
      field_simp [hpi_ne]; ring
    have hsum_pos : 0 < 2 * Real.pi ^ 2 * x0i P + P.gii * P.D0ii := by positivity
    have hden_pos : 0 < 4 * Real.pi ^ 2 := by positivity
    rw [hfac]
    constructor
    · rw [div_pos_iff_of_pos_right hden_pos, mul_pos_iff_of_pos_right hsum_pos]
      constructor <;> intro h <;> linarith
    · rw [div_neg_iff]
      constructor
      · intro h; rcases h with ⟨_, hbad⟩ | ⟨hnum, _⟩
        · linarith
        · nlinarith
      · intro h; right; exact ⟨by nlinarith, hden_pos⟩

/-! ### Theorem 3: Finite-`K` Perturbative Expansion & Eq. (1) Factor-of-2 Audit -/

/-- **Theorem 3 (Perturbative Expansion Eqs. 9–11c & Eq. 1 Factor-of-2 Audit)**:
    1. The second-order truncated `ε`-expansion `x_e^{(2)} = x_0^(e) + ε x_1^(e) + ε^2 x_2^(e)`
       from Eqs. (10)–(11b) cancels Eqs. (8a)–(8b) identically through `O(ε^2)`, leaving exact
       `O(ε^3)` remainder `-ε^3 π^2 (2 x_1 x_2 + ε x_2^2)`.
    2. For arbitrary order `j ≥ 1`, the Cauchy square coefficients of `(∑ R_m ε^m)^2` match
       Eqs. (11b)–(11c) identically.
    3. **Eq. (1a)–(1b) `2 τ_m` Factor Audit**: Under standard Dirac-delta normalization `∫ δ = 1`,
       the literal factor `2 τ_m` in Eqs. (1a)–(1b) doubles all effective synaptic couplings
       `g_0 ↦ 2 g_0` relative to Eqs. (5b), (6b), (6d), (13), and (20), multiplying `det_G` by `4`,
       doubling `Vbar^(α)`, halving `R_0^(α)`, and scaling `Δ I_eff^(α)` by `sqrt(2)`. -/
theorem solution_perturbative_expansion_and_eq1_factor_audit (P : BalancedEIParams)
    (hP : ParamsPos P) (hdet : detG P ≠ 0) :
    let eps := epsK P
    let xe2 := x0e P + eps * x1e P + eps ^ 2 * x2e P
    let xi2 := x0i P + eps * x1i P + eps ^ 2 * x2i P
    (P.gee * xe2 - P.gei * xi2) - (-P.I0e + eps * ((Real.pi * xe2) ^ 2 - (VbarE P) ^ 2)) =
      -(eps ^ 3 * Real.pi ^ 2 *
        (2 * x0e P * x2e P + (x1e P) ^ 2 + 2 * eps * x1e P * x2e P + eps ^ 2 * (x2e P) ^ 2)) ∧
    (P.gie * xe2 - P.gii * xi2) - (-P.I0i + eps * ((Real.pi * xi2) ^ 2 - (VbarI P) ^ 2)) =
      -(eps ^ 3 * Real.pi ^ 2 *
        (2 * x0i P * x2i P + (x1i P) ^ 2 + 2 * eps * x1i P * x2i P + eps ^ 2 * (x2i P) ^ 2)) ∧
    (∀ (a : ℕ → ℝ) (j : ℕ),
      (∑ m ∈ Finset.range (2 * j), a m * a (2 * j - 1 - m)) =
        2 * ∑ k ∈ Finset.range j, a k * a (2 * j - 1 - k) ∧
      (∑ m ∈ Finset.range (2 * j + 1), a m * a (2 * j - m)) =
        2 * (∑ k ∈ Finset.range j, a k * a (2 * j - k)) + (a j) ^ 2) ∧
    (let P2 := scaleCouplings 2 P
     detG P2 = 4 * detG P ∧
     VbarE P2 = 2 * VbarE P ∧
     VbarI P2 = 2 * VbarI P ∧
     R0e P2 = R0e P / 2 ∧
     R0i P2 = R0i P / 2 ∧
     (0 ≤ R0e P → 0 ≤ R0i P →
       fluctIeffE P2 (R0e P2) (R0i P2) = Real.sqrt 2 * fluctIeffE P (R0e P) (R0i P))) := by
  dsimp only
  have hlin0e : P.gee * x0e P - P.gei * x0i P = -P.I0e := by
    unfold x0e x0i; field_simp [hdet]; unfold detG; ring
  have hlin0i : P.gie * x0e P - P.gii * x0i P = -P.I0i := by
    unfold x0e x0i; field_simp [hdet]; unfold detG; ring
  have hlin1e : P.gee * x1e P - P.gei * x1i P = -N1e P := by
    unfold x1e x1i; field_simp [hdet]; unfold detG; ring
  have hlin1i : P.gie * x1e P - P.gii * x1i P = -N1i P := by
    unfold x1e x1i; field_simp [hdet]; unfold detG; ring
  have hlin2e : P.gee * x2e P - P.gei * x2i P = -N2e P := by
    unfold x2e x2i; field_simp [hdet]; unfold detG; ring
  have hlin2i : P.gie * x2e P - P.gii * x2i P = -N2i P := by
    unfold x2e x2i; field_simp [hdet]; unfold detG; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : P.gee * (x0e P + epsK P * x1e P + epsK P ^ 2 * x2e P) -
        P.gei * (x0i P + epsK P * x1i P + epsK P ^ 2 * x2i P) =
        -P.I0e + epsK P * (-N1e P) + epsK P ^ 2 * (-N2e P) := by
      linear_combination hlin0e + epsK P * hlin1e + epsK P ^ 2 * hlin2e
    rw [h1]; unfold N1e N2e; ring
  · have h1 : P.gie * (x0e P + epsK P * x1e P + epsK P ^ 2 * x2e P) -
        P.gii * (x0i P + epsK P * x1i P + epsK P ^ 2 * x2i P) =
        -P.I0i + epsK P * (-N1i P) + epsK P ^ 2 * (-N2i P) := by
      linear_combination hlin0i + epsK P * hlin1i + epsK P ^ 2 * hlin2i
    rw [h1]; unfold N1i N2i; ring
  · intro a j; exact ⟨sum_cauchy_even a j, sum_cauchy_odd a j⟩
  · have hdet2 : detG (scaleCouplings 2 P) = 4 * detG P := by
      unfold detG scaleCouplings; ring
    have hV2e : VbarE (scaleCouplings 2 P) = 2 * VbarE P := by
      unfold VbarE scaleCouplings; ring
    have hV2i : VbarI (scaleCouplings 2 P) = 2 * VbarI P := by
      unfold VbarI scaleCouplings; ring
    have hR2e : R0e (scaleCouplings 2 P) = R0e P / 2 := by
      unfold R0e x0e; rw [hdet2]; unfold scaleCouplings
      have htau_ne : P.tauM ≠ 0 := ne_of_gt hP.1
      field_simp [hdet, htau_ne]; ring
    have hR2i : R0i (scaleCouplings 2 P) = R0i P / 2 := by
      unfold R0i x0i; rw [hdet2]; unfold scaleCouplings
      have htau_ne : P.tauM ≠ 0 := ne_of_gt hP.1
      field_simp [hdet, htau_ne]; ring
    refine ⟨hdet2, hV2e, hV2i, hR2e, hR2i, ?_⟩
    intro hRe0 hRi0
    rw [hR2e, hR2i]
    unfold fluctIeffE scaleCouplings
    have hrad : P.tauM * ((2 * P.gee) ^ 2 * (R0e P / 2) + (2 * P.gei) ^ 2 * (R0i P / 2)) =
        2 * (P.tauM * (P.gee ^ 2 * R0e P + P.gei ^ 2 * R0i P)) := by ring
    rw [hrad, Real.sqrt_mul (by norm_num)]

/-! ### Theorem 4: Finite-`K` Equilibrium Existence via IVT -/

/-- **Theorem 4 (Existence of a Positive Finite-`K` Stationary Solution of Eqs. 8a–8b)**:
    For any admissible parameters `P` satisfying the explicit finite-`K` inhibition-balance
    condition `c_I < g_0^(ii) ψ_0 + ε π^2 ψ_0^2` (where `ψ_0 = c_E / g_0^(ei)`), the coupled
    quadratic stationary system Eqs. (8a)–(8b) admits at least one strictly positive equilibrium
    `(Re, Vbar^(e), Ri, Vbar^(i))` with `Re > 0, Ri > 0`. Moreover, this hypothesis holds
    unconditionally for ALL `K > 0` whenever `I_0^(e)/I_0^(i) > g_0^(ei)/g_0^(ii)` and
    `g_0^(ii) (Vbar^(e))^2 ≥ g_0^(ei) (Vbar^(i))^2`. -/
theorem solution_finite_K_equilibrium_existence (P : BalancedEIParams) (hP : ParamsPos P) :
    let eps := epsK P
    let cE := P.I0e + eps * (VbarE P) ^ 2
    let cI := P.I0i + eps * (VbarI P) ^ 2
    let psi0 := cE / P.gei
    ((P.I0e / P.I0i > P.gei / P.gii ∧ P.gii * (VbarE P) ^ 2 ≥ P.gei * (VbarI P) ^ 2) →
      cI < P.gii * psi0 + eps * Real.pi ^ 2 * psi0 ^ 2) ∧
    (cI < P.gii * psi0 + eps * Real.pi ^ 2 * psi0 ^ 2 →
      ∃ Re Ri : ℝ, IsPositiveEq P Re (VbarE P) Ri (VbarI P)) := by
  dsimp only
  have heps : 0 < epsK P := epsK_pos hP
  rcases hP with ⟨htau, hgee, hgei, hgie, hgii, hI0e, hI0i, hD0ee, hD0ii, hK⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have htau_ne : P.tauM ≠ 0 := ne_of_gt htau
  have hsK : 0 < Real.sqrt P.K := Real.sqrt_pos.mpr hK
  have hsK_ne : Real.sqrt P.K ≠ 0 := ne_of_gt hsK
  set eps := epsK P
  set cE := P.I0e + eps * (VbarE P) ^ 2
  set cI := P.I0i + eps * (VbarI P) ^ 2
  set psi0 := cE / P.gei
  have hcE : 0 < cE := by positivity
  have hcI : 0 < cI := by positivity
  have hpsi0 : 0 < psi0 := div_pos hcE hgei
  constructor
  · rintro ⟨hrat, hV⟩
    have h1 : P.I0i * P.gei < P.I0e * P.gii := by
      rw [gt_iff_lt, div_lt_div_iff₀ hgii hI0i] at hrat; linarith
    have h2 : P.gei * cI < P.gii * cE := by
      unfold cI cE; nlinarith
    have h3 : cI < P.gii * psi0 := by
      unfold psi0
      rw [mul_div_assoc', lt_div_iff₀ hgei]
      linarith
    have h4 : 0 < eps * Real.pi ^ 2 * psi0 ^ 2 := by positivity
    linarith
  · intro hcond
    set A : ℝ := eps * Real.pi ^ 2
    have hA : 0 < A := by positivity
    set disc : ℝ := P.gee ^ 2 + 4 * A * cE
    have hdisc : 0 < disc := by positivity
    set xeMax : ℝ := (P.gee + Real.sqrt disc) / (2 * A)
    have hxeMax_pos : 0 < xeMax := by
      have hsq : 0 < Real.sqrt disc := Real.sqrt_pos.mpr hdisc
      exact div_pos (by linarith) (by linarith)
    set psi : ℝ → ℝ := fun x => (cE + P.gee * x - A * x ^ 2) / P.gei
    set G : ℝ → ℝ := fun x => P.gie * x + cI - P.gii * psi x - A * (psi x) ^ 2
    have hpsi_max : psi xeMax = 0 := by
      unfold psi xeMax
      have hsq : (Real.sqrt disc) ^ 2 = disc := Real.sq_sqrt (le_of_lt hdisc)
      have hA_ne : A ≠ 0 := ne_of_gt hA
      have hgei_ne : P.gei ≠ 0 := ne_of_gt hgei
      have hnum : cE + P.gee * ((P.gee + Real.sqrt disc) / (2 * A)) -
          A * ((P.gee + Real.sqrt disc) / (2 * A)) ^ 2 = 0 := by
        field_simp [hA_ne]
        nlinarith [hsq, show disc = P.gee ^ 2 + 4 * A * cE from rfl]
      rw [hnum, zero_div]
    have hG0 : G 0 < 0 := by
      have h0 : psi 0 = psi0 := by unfold psi psi0; ring
      unfold G; rw [h0]; linarith
    have hGmax : 0 < G xeMax := by
      unfold G; rw [hpsi_max]; nlinarith
    have hGcont : ContinuousOn G (Set.Icc 0 xeMax) := by
      unfold G psi
      fun_prop
    have h0mem : (0 : ℝ) ∈ Set.Icc (G 0) (G xeMax) := ⟨le_of_lt hG0, le_of_lt hGmax⟩
    rcases intermediate_value_Icc (le_of_lt hxeMax_pos) hGcont h0mem with ⟨xe, ⟨hxe0, hxele⟩, hGxe⟩
    have hxe_pos : 0 < xe := by
      rcases lt_or_eq_of_le hxe0 with hlt | heq
      · exact hlt
      · subst heq; linarith
    have hxe_lt : xe < xeMax := by
      rcases lt_or_eq_of_le hxele with hlt | heq
      · exact hlt
      · subst heq; linarith
    set xi : ℝ := psi xe
    have hxi_pos : 0 < xi := by
      unfold xi psi
      apply div_pos _ hgei
      have hsq : (Real.sqrt disc) ^ 2 = disc := Real.sq_sqrt (le_of_lt hdisc)
      have hfac : cE + P.gee * xe - A * xe ^ 2 =
          A * (xeMax - xe) * (xe + (Real.sqrt disc - P.gee) / (2 * A)) := by
        unfold xeMax
        have hA_ne : A ≠ 0 := ne_of_gt hA
        field_simp [hA_ne]
        nlinarith [hsq, show disc = P.gee ^ 2 + 4 * A * cE from rfl]
      rw [hfac]
      have hroot2 : 0 < Real.sqrt disc - P.gee := by
        have : P.gee < Real.sqrt disc := by
          rw [← Real.sqrt_sq (le_of_lt hgee)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by unfold disc; nlinarith)
        linarith
      have hf1 : 0 < xeMax - xe := sub_pos.mpr hxe_lt
      have hf2 : 0 < xe + (Real.sqrt disc - P.gee) / (2 * A) := by positivity
      positivity
    refine ⟨xe / P.tauM, xi / P.tauM, div_pos hxe_pos htau, div_pos hxi_pos htau, ?_, ?_, ?_, ?_⟩
    · unfold rhsRe VbarE; field_simp [htau_ne, hpi_ne]; ring
    · unfold rhsVe
      have h1 : P.gei * xi = cE + P.gee * xe - A * xe ^ 2 := by
        unfold xi psi; field_simp [ne_of_gt hgei]
      have heps_mul : Real.sqrt P.K * eps = 1 := by
        unfold eps epsK; field_simp [hsK_ne]
      have h2 : (VbarE P) ^ 2 - (Real.pi * (xe / P.tauM) * P.tauM) ^ 2 +
          Real.sqrt P.K * (P.I0e + (P.gee * (xe / P.tauM) - P.gei * (xi / P.tauM)) * P.tauM) = 0 := by
        have hsimp : (P.gee * (xe / P.tauM) - P.gei * (xi / P.tauM)) * P.tauM =
            P.gee * xe - P.gei * xi := by field_simp [htau_ne]
        have hsimp2 : Real.pi * (xe / P.tauM) * P.tauM = Real.pi * xe := by field_simp [htau_ne]
        rw [hsimp, hsimp2, h1]
        unfold cE A
        linear_combination -((VbarE P) ^ 2 - Real.pi ^ 2 * xe ^ 2) * heps_mul
      rw [h2, zero_div]
    · unfold rhsRi VbarI; field_simp [htau_ne, hpi_ne]; ring
    · unfold rhsVi
      have heps_mul : Real.sqrt P.K * eps = 1 := by
        unfold eps epsK; field_simp [hsK_ne]
      have h2 : (VbarI P) ^ 2 - (Real.pi * (xi / P.tauM) * P.tauM) ^ 2 +
          Real.sqrt P.K * (P.I0i + (P.gie * (xe / P.tauM) - P.gii * (xi / P.tauM)) * P.tauM) = 0 := by
        have hsimp : (P.gie * (xe / P.tauM) - P.gii * (xi / P.tauM)) * P.tauM =
            P.gie * xe - P.gii * xi := by field_simp [htau_ne]
        have hsimp2 : Real.pi * (xi / P.tauM) * P.tauM = Real.pi * xi := by field_simp [htau_ne]
        rw [hsimp, hsimp2]
        have hG' : P.gie * xe + (P.I0i + eps * (VbarI P) ^ 2) - P.gii * xi -
            (eps * Real.pi ^ 2) * xi ^ 2 = 0 := hGxe
        linear_combination Real.sqrt P.K * hG' - ((VbarI P) ^ 2 - Real.pi ^ 2 * xi ^ 2) * heps_mul
      rw [h2, zero_div]

/-! ### Theorem 5: Exact 4×4 Jacobian, Quartic Characteristic Polynomial & Hopf Criterion -/

/-- **Theorem 5 (Exact 4×4 Jacobian, Quartic Characteristic Polynomial & Routh-Hurwitz Hopf Criterion)**:
    1. Exact trace `tr(M) = -c_1 = 2 (Vbar^(e) + Vbar^(i)) < 0` and exact block-elimination
       determinant `det(μ I - M) = (μ^2 + a_e μ + Ω_e)(μ^2 + a_i μ + Ω_i) + C_ei
       = μ^4 + c_1 μ^3 + c_2 μ^2 + c_3 μ + c_4`.
    2. Exact Orlando / Routh-Hurwitz Hopf discriminant identity:
       `H_3 = a_e a_i [(Ω_e - Ω_i)^2 + (a_e + a_i)(a_i Ω_e + a_e Ω_i)] - (a_e + a_i)^2 C_ei`.
    3. Exact Hopf factorization at `H_3 = 0` (`c_1, c_3 > 0`): `P(z) = (z^2 + ω_H^2)(z^2 + c_1 z + c_1 c_4/c_3)`
       with `ω_H = sqrt(c_3 / c_1)`, giving exact purely imaginary Hopf eigenvalues `± i ω_H` and
       strictly stable secondary eigenvalues when `c_4 > 0`.
    4. Complete quartic Routh-Hurwitz criterion over `ℂ`: `(c_1 > 0 ∧ c_3 > 0 ∧ c_4 > 0 ∧ H_3 > 0)`
       guarantees every complex eigenvalue has `Re(z) < 0`; conversely, any real factored Hurwitz
       quartic satisfies `c_1, c_2, c_3, c_4, H_3 > 0`. -/
theorem solution_exact_quartic_charpoly_and_hopf_factorization (P : BalancedEIParams)
    (hP : ParamsPos P) (xe xi : ℝ) :
    Matrix.trace (jac4Dimless P xe xi) = -charC1 P ∧
    -charC1 P = 2 * (VbarE P + VbarI P) ∧
    (∀ μ : ℝ,
      Matrix.det (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - jac4Dimless P xe xi) =
        (μ ^ 2 + dampE P * μ + omegaE P xe) * (μ ^ 2 + dampI P * μ + omegaI P xi) +
          couplingEI P xe xi ∧
      (μ ^ 2 + dampE P * μ + omegaE P xe) * (μ ^ 2 + dampI P * μ + omegaI P xi) +
          couplingEI P xe xi =
        μ ^ 4 + charC1 P * μ ^ 3 + charC2 P xe xi * μ ^ 2 + charC3 P xe xi * μ + charC4 P xe xi) ∧
    routhH3 P xe xi =
      dampE P * dampI P * ((omegaE P xe - omegaI P xi) ^ 2 +
        (dampE P + dampI P) * (dampI P * omegaE P xe + dampE P * omegaI P xi)) -
      (dampE P + dampI P) ^ 2 * couplingEI P xe xi ∧
    (routhH3 P xe xi = 0 → 0 < charC3 P xe xi →
      let wH := Real.sqrt (charC3 P xe xi / charC1 P)
      (∀ z : ℂ,
        z ^ 4 + (charC1 P : ℂ) * z ^ 3 + (charC2 P xe xi : ℂ) * z ^ 2 +
          (charC3 P xe xi : ℂ) * z + (charC4 P xe xi : ℂ) =
        (z ^ 2 + (wH : ℂ) ^ 2) *
          (z ^ 2 + (charC1 P : ℂ) * z + ((charC1 P * charC4 P xe xi / charC3 P xe xi : ℝ) : ℂ))) ∧
      0 < wH) ∧
    (0 < charC3 P xe xi → 0 < charC4 P xe xi → 0 < routhH3 P xe xi →
      ∀ z : ℂ,
        z ^ 4 + (charC1 P : ℂ) * z ^ 3 + (charC2 P xe xi : ℂ) * z ^ 2 +
          (charC3 P xe xi : ℂ) * z + (charC4 P xe xi : ℂ) = 0 →
        z.re < 0) ∧
    (∀ p1 q1 p2 q2 : ℝ, 0 < p1 → 0 < q1 → 0 < p2 → 0 < q2 →
      0 < (p1 + p2) * (q1 + q2 + p1 * p2) * (p1 * q2 + p2 * q1) -
        (p1 * q2 + p2 * q1) ^ 2 - (p1 + p2) ^ 2 * (q1 * q2)) := by
  have hK : 0 ≤ P.K := le_of_lt hP.2.2.2.2.2.2.2.2.2
  have hc1 : 0 < charC1 P := add_pos (dampE_pos hP) (dampI_pos hP)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, jac4Dimless, charC1]
    ring
  · unfold charC1 dampE dampI VbarE VbarI
    ring
  · intro μ
    have hsqK : Real.sqrt P.K ^ 2 = P.K := Real.sq_sqrt hK
    constructor
    · rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      dsimp only [Fin.succAbove]
      norm_num [Fin.lt_def]
      simp [jac4Dimless, omegaE, omegaI, couplingEI]
      linear_combination (4 * P.gei * P.gie * xe * xi) * hsqK
    · unfold charC1 charC2 charC3 charC4
      ring
  · unfold routhH3 charC1 charC2 charC3 charC4
    ring
  · intro hH0 hc3
    have hc1_ne : charC1 P ≠ 0 := ne_of_gt hc1
    have hc3_ne : charC3 P xe xi ≠ 0 := ne_of_gt hc3
    have hw_pos : 0 < Real.sqrt (charC3 P xe xi / charC1 P) :=
      Real.sqrt_pos.mpr (div_pos hc3 hc1)
    have hw_sq : (Real.sqrt (charC3 P xe xi / charC1 P)) ^ 2 = charC3 P xe xi / charC1 P :=
      Real.sq_sqrt (le_of_lt (div_pos hc3 hc1))
    refine ⟨?_, hw_pos⟩
    intro z
    have hc2_eq : charC2 P xe xi =
        charC3 P xe xi / charC1 P + charC1 P * charC4 P xe xi / charC3 P xe xi := by
      unfold routhH3 at hH0
      field_simp [hc1_ne, hc3_ne]
      linarith
    have hw_sq_c : ((Real.sqrt (charC3 P xe xi / charC1 P) : ℝ) : ℂ) ^ 2 =
        ((charC3 P xe xi / charC1 P : ℝ) : ℂ) := by
      exact_mod_cast hw_sq
    rw [hw_sq_c, hc2_eq]
    push_cast
    have hc1_c : (charC1 P : ℂ) ≠ 0 := by exact_mod_cast hc1_ne
    have hc3_c : (charC3 P xe xi : ℂ) ≠ 0 := by exact_mod_cast hc3_ne
    field_simp [hc1_c, hc3_c]
    ring
  · intro hc3 hc4 hH3 z hz
    exact quartic_rh_sufficiency hc1 hc3 hc4 hH3 hz
  · intro p1 q1 p2 q2 hp1 hq1 hp2 hq2
    exact (quartic_rh_necessity_factored hp1 hq1 hp2 hq2).2.2.2.2.2

/-! ### Theorem 6: Large-`K` Eigenvalue Classification (Eqs. 17–19) & Eq. (12) Branch-2 Instability -/

/-- **Theorem 6 (Large-`K` Eigenvalue Classification & Eq. 12 Second-Branch Instability Audit)**:
    For the large-`K` linearized system Eqs. (17a)–(17d), the dimensionless squared eigenvalues
    `λ = (τ_m Λ)^2` satisfy the exact quadratic
    `λ^2 + 2 sqrt(K) (B_0 - A_0) λ + 4 K x_0^(e) x_0^(i) det_G = 0`, matching Eq. (18):
    1. **Eq. (12) Second-Branch Instability Audit**: On the second inequality branch of Eq. (12)
       (`det_G < 0` with `x_0^(e), x_0^(i) > 0`), `largeKDisc > (B_0 - A_0)^2 ≥ 0`, giving a
       strictly positive real root `λ_+ > 0` and hence a strictly positive unstable real eigenvalue
       `Λ_+ = sqrt(λ_+) / τ_m ∝ K^{1/4} > 0`; moreover, in the full finite-`K` Jacobian,
       `charC4 = det(M) < 0` whenever `K` exceeds the explicit threshold below.
    2. **Oscillatory Regime (Eqs. 18–19)**: When `det_G > 0`, `B_0 > A_0`, and `largeKDisc ≥ 0`,
       BOTH roots `λ_±` are strictly negative real (`λ_- ≤ λ_+ < 0`), yielding two purely imaginary
       frequency pairs scaling identically as `K^{1/4} (I_0^(e))^{1/2}` under proportional drive
       `I_0^(i) = κ I_0^(e)`.
    3. **Large-`K` Instability under `A_0 > B_0` or `largeKDisc < 0`**: Whenever `det_G > 0` and
       either `B_0 < A_0` or `largeKDisc < 0`, the biquadratic admits a root `μ ∈ ℂ` with `Re(μ) > 0`. -/
theorem solution_large_K_eigenvalue_classification_and_eq12_second_branch_instability
    (P : BalancedEIParams) (hP : ParamsPos P) (hx0e : 0 < x0e P) (hx0i : 0 < x0i P) :
    let A0 := largeKA0 P
    let B0 := largeKB0 P
    let D0 := largeKDisc P
    let sK := Real.sqrt P.K
    (D0 = (A0 - B0) ^ 2 - 4 * x0e P * x0i P * detG P) ∧
    (detG P < 0 →
      0 < D0 ∧
      let lamPlus := sK * ((A0 - B0) + Real.sqrt D0)
      let lamMinus := sK * ((A0 - B0) - Real.sqrt D0)
      0 < lamPlus ∧ lamMinus < 0 ∧
      lamPlus ^ 2 + 2 * sK * (B0 - A0) * lamPlus + 4 * P.K * x0e P * x0i P * detG P = 0 ∧
      (∀ xe xi : ℝ, 0 < xe → 0 < xi →
        4 * Real.pi ^ 4 * xe * xi + 2 * Real.pi ^ 2 * sK * (P.gii * xe - P.gee * xi) <
          P.K * (-detG P) →
        charC4 P xe xi < 0)) ∧
    (0 < detG P → A0 < B0 → 0 ≤ D0 →
      let lamPlus := sK * ((A0 - B0) + Real.sqrt D0)
      let lamMinus := sK * ((A0 - B0) - Real.sqrt D0)
      lamMinus ≤ lamPlus ∧ lamPlus < 0 ∧
      lamPlus ^ 2 + 2 * sK * (B0 - A0) * lamPlus + 4 * P.K * x0e P * x0i P * detG P = 0 ∧
      lamMinus ^ 2 + 2 * sK * (B0 - A0) * lamMinus + 4 * P.K * x0e P * x0i P * detG P = 0) ∧
    (0 < detG P → (B0 < A0 ∨ D0 < 0) →
      ∃ μ : ℂ, 0 < μ.re ∧
        μ ^ 4 + ((2 * sK * (B0 - A0) : ℝ) : ℂ) * μ ^ 2 +
          ((4 * P.K * x0e P * x0i P * detG P : ℝ) : ℂ) = 0) := by
  dsimp only
  have hsK : 0 < Real.sqrt P.K := Real.sqrt_pos.mpr hP.2.2.2.2.2.2.2.2.2
  have hsqK : Real.sqrt P.K ^ 2 = P.K := Real.sq_sqrt (le_of_lt hP.2.2.2.2.2.2.2.2.2)
  have hD_id : largeKDisc P = (largeKA0 P - largeKB0 P) ^ 2 - 4 * x0e P * x0i P * detG P := by
    unfold largeKDisc largeKA0 largeKB0 largeKC0 detG; ring
  refine ⟨hD_id, ?_, ?_, ?_⟩
  · intro hdet_neg
    have hD_gt : (largeKA0 P - largeKB0 P) ^ 2 < largeKDisc P := by
      rw [hD_id]; nlinarith [mul_pos hx0e hx0i]
    have hD_pos : 0 < largeKDisc P := lt_of_le_of_lt (sq_nonneg _) hD_gt
    have habs : |largeKA0 P - largeKB0 P| < Real.sqrt (largeKDisc P) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hD_gt
    have h1 : -(largeKA0 P - largeKB0 P) < Real.sqrt (largeKDisc P) :=
      lt_of_le_of_lt (neg_le_abs _) habs
    have h2 : largeKA0 P - largeKB0 P < Real.sqrt (largeKDisc P) :=
      lt_of_le_of_lt (le_abs_self _) habs
    refine ⟨hD_pos, mul_pos hsK (by linarith), mul_neg_of_pos_of_neg hsK (by linarith), ?_, ?_⟩
    · have hsqD : Real.sqrt (largeKDisc P) ^ 2 = largeKDisc P := Real.sq_sqrt (le_of_lt hD_pos)
      have hfac :
          (Real.sqrt P.K * (largeKA0 P - largeKB0 P + Real.sqrt (largeKDisc P))) ^ 2 +
            2 * Real.sqrt P.K * (largeKB0 P - largeKA0 P) *
              (Real.sqrt P.K * (largeKA0 P - largeKB0 P + Real.sqrt (largeKDisc P))) +
            4 * P.K * x0e P * x0i P * detG P =
          (Real.sqrt P.K) ^ 2 * ((Real.sqrt (largeKDisc P)) ^ 2 - (largeKA0 P - largeKB0 P) ^ 2) +
            4 * P.K * x0e P * x0i P * detG P := by ring
      rw [hfac, hsqK, hsqD, hD_id]; ring
    · intro xe xi hxe hxi hbound
      have hc4_id : charC4 P xe xi = 4 * xe * xi *
          (4 * Real.pi ^ 4 * xe * xi + 2 * Real.pi ^ 2 * Real.sqrt P.K * (P.gii * xe - P.gee * xi) +
            P.K * detG P) := by
        unfold charC4 omegaE omegaI couplingEI detG
        linear_combination -(4 * P.gee * P.gii * xe * xi) * hsqK
      rw [hc4_id]
      have hpos : 0 < 4 * xe * xi := by positivity
      nlinarith
  · intro hdet_pos hAB hD_nn
    have hD_lt : largeKDisc P < (largeKB0 P - largeKA0 P) ^ 2 := by
      rw [hD_id]; nlinarith [mul_pos hx0e hx0i]
    have hsqrt_lt : Real.sqrt (largeKDisc P) < largeKB0 P - largeKA0 P := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ largeKB0 P - largeKA0 P)]
      exact Real.sqrt_lt_sqrt hD_nn hD_lt
    have hsqD : Real.sqrt (largeKDisc P) ^ 2 = largeKDisc P := Real.sq_sqrt hD_nn
    have hsqrt_nn : 0 ≤ Real.sqrt (largeKDisc P) := Real.sqrt_nonneg _
    refine ⟨by nlinarith, mul_neg_of_pos_of_neg hsK (by linarith), ?_, ?_⟩
    · have hfac :
          (Real.sqrt P.K * (largeKA0 P - largeKB0 P + Real.sqrt (largeKDisc P))) ^ 2 +
            2 * Real.sqrt P.K * (largeKB0 P - largeKA0 P) *
              (Real.sqrt P.K * (largeKA0 P - largeKB0 P + Real.sqrt (largeKDisc P))) +
            4 * P.K * x0e P * x0i P * detG P =
          (Real.sqrt P.K) ^ 2 * ((Real.sqrt (largeKDisc P)) ^ 2 - (largeKA0 P - largeKB0 P) ^ 2) +
            4 * P.K * x0e P * x0i P * detG P := by ring
      rw [hfac, hsqK, hsqD, hD_id]; ring
    · have hfac :
          (Real.sqrt P.K * (largeKA0 P - largeKB0 P - Real.sqrt (largeKDisc P))) ^ 2 +
            2 * Real.sqrt P.K * (largeKB0 P - largeKA0 P) *
              (Real.sqrt P.K * (largeKA0 P - largeKB0 P - Real.sqrt (largeKDisc P))) +
            4 * P.K * x0e P * x0i P * detG P =
          (Real.sqrt P.K) ^ 2 * ((Real.sqrt (largeKDisc P)) ^ 2 - (largeKA0 P - largeKB0 P) ^ 2) +
            4 * P.K * x0e P * x0i P * detG P := by ring
      rw [hfac, hsqK, hsqD, hD_id]; ring
  · intro hdet_pos hcase
    set b : ℝ := Real.sqrt P.K * (largeKB0 P - largeKA0 P)
    set c : ℝ := 4 * P.K * x0e P * x0i P * detG P
    have hc_pos : 0 < c := by
      have hK : 0 < P.K := hP.2.2.2.2.2.2.2.2.2
      positivity
    have hdisc_eq : b ^ 2 - c = P.K * largeKDisc P := by
      unfold b c; rw [hD_id]
      linear_combination (largeKB0 P - largeKA0 P) ^ 2 * hsqK
    by_cases hD : 0 ≤ largeKDisc P
    · -- Then B0 < A0 (so b < 0) and b^2 - c >= 0, giving a positive real root lam = -b + sqrt(b^2 - c) > 0
      have hBA : largeKB0 P < largeKA0 P := hcase.resolve_right (not_lt.mpr hD)
      have hb_neg : b < 0 := mul_neg_of_pos_of_neg hsK (by linarith)
      have hbc_nn : 0 ≤ b ^ 2 - c := by rw [hdisc_eq]; exact mul_nonneg (le_of_lt hP.2.2.2.2.2.2.2.2.2) hD
      set lam : ℝ := -b + Real.sqrt (b ^ 2 - c)
      have hlam_pos : 0 < lam := by linarith [Real.sqrt_nonneg (b ^ 2 - c)]
      refine ⟨(Real.sqrt lam : ℂ), by simp [Real.sqrt_pos.mpr hlam_pos], ?_⟩
      have hsq1 : ((Real.sqrt lam : ℝ) : ℂ) ^ 2 = (lam : ℂ) := by
        exact_mod_cast Real.sq_sqrt (le_of_lt hlam_pos)
      have hsq2 : ((Real.sqrt lam : ℝ) : ℂ) ^ 4 = (lam : ℂ) ^ 2 := by
        calc ((Real.sqrt lam : ℝ) : ℂ) ^ 4 = (((Real.sqrt lam : ℝ) : ℂ) ^ 2) ^ 2 := by ring
          _ = (lam : ℂ) ^ 2 := by rw [hsq1]
      rw [hsq2, hsq1]
      have hreal : lam ^ 2 + 2 * b * lam + c = 0 := by
        unfold lam
        nlinarith [Real.sq_sqrt hbc_nn]
      have hreal_c : (lam : ℂ) ^ 2 + ((2 * b : ℝ) : ℂ) * (lam : ℂ) + (c : ℂ) = 0 := by
        exact_mod_cast hreal
      simpa [b, c, mul_assoc] using hreal_c
    · -- D0 < 0, so c - b^2 > 0; pick μ = u + i v with u = sqrt((sqrt(c) - b)/2) > 0, v = sqrt((sqrt(c) + b)/2)
      push Not at hD
      have hcb_pos : 0 < c - b ^ 2 := by
        have hK : 0 < P.K := hP.2.2.2.2.2.2.2.2.2
        nlinarith [hdisc_eq]
      have hsc_gt : |b| < Real.sqrt c := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)
      have h1 : 0 < (Real.sqrt c - b) / 2 := by linarith [le_abs_self b]
      have h2 : 0 < (Real.sqrt c + b) / 2 := by linarith [neg_le_abs b]
      set u : ℝ := Real.sqrt ((Real.sqrt c - b) / 2)
      set v : ℝ := Real.sqrt ((Real.sqrt c + b) / 2)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr h1
      have hv_pos : 0 < v := Real.sqrt_pos.mpr h2
      have hu2 : u ^ 2 = (Real.sqrt c - b) / 2 := Real.sq_sqrt (le_of_lt h1)
      have hv2 : v ^ 2 = (Real.sqrt c + b) / 2 := Real.sq_sqrt (le_of_lt h2)
      have huv : (u * v) ^ 2 = (c - b ^ 2) / 4 := by
        calc (u * v) ^ 2 = u ^ 2 * v ^ 2 := by ring
          _ = ((Real.sqrt c - b) / 2) * ((Real.sqrt c + b) / 2) := by rw [hu2, hv2]
          _ = ((Real.sqrt c) ^ 2 - b ^ 2) / 4 := by ring
          _ = (c - b ^ 2) / 4 := by rw [Real.sq_sqrt (le_of_lt hc_pos)]
      have huv_diff : u ^ 2 - v ^ 2 + b = 0 := by linarith [hu2, hv2]
      have h2uv : (⟨u, v⟩ : ℂ) ^ 2 = ⟨u ^ 2 - v ^ 2, 2 * u * v⟩ := by
        apply Complex.ext
        · simp [sq]
        · simp [sq]; ring
      have h4uv : (⟨u, v⟩ : ℂ) ^ 4 = ⟨u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4, 4 * u ^ 3 * v - 4 * u * v ^ 3⟩ := by
        rw [show (⟨u, v⟩ : ℂ) ^ 4 = (⟨u, v⟩ : ℂ) ^ 2 * (⟨u, v⟩ : ℂ) ^ 2 by ring, h2uv]
        apply Complex.ext <;> (simp; ring)
      refine ⟨⟨u, v⟩, hu_pos, ?_⟩
      rw [h4uv, h2uv]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re]
        have hre0 : u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4 + 2 * b * (u ^ 2 - v ^ 2) + c = 0 := by
          linear_combination (u ^ 2 - v ^ 2 + b) * huv_diff - 4 * huv
        unfold b c at hre0
        linarith [hre0]
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_im]
        have him0 : 4 * u ^ 3 * v - 4 * u * v ^ 3 + 2 * b * (2 * u * v) = 0 := by
          linear_combination 4 * u * v * huv_diff
        unfold b at him0
        linarith [him0]

/-! ### Theorem 7: Exact `K → ∞` Neural-Mass Stability Window (Scale-Invariant in `I_0^(e)`) -/

/-- **Theorem 7 (Exact `K → ∞` Asymptotic Neural-Mass Stability Phase Boundary)**:
    For any admissible parameters with `det_G > 0`, `x_0^(e) > 0`, `x_0^(i) > 0`, and
    inhibition-dominated self-loop `B_0 > A_0`:
    1. `H_3^(K) > 0` automatically implies BOTH `largeKDisc > 0` (two distinct oscillatory
       relaxation modes) AND `c_3^(K) = a_e B_0 - a_i A_0 > 0` (via the exact algebraic
       factorization `a_e a_i (A_0 + B_0)^2 - (a_e + a_i)^2 A_0 B_0 = (a_e B_0 - a_i A_0)(a_i B_0 - a_e A_0)`).
    2. Matched damping (`a_e = a_i`, i.e. `Vbar^(e) = Vbar^(i)`) gives `H_3^(K) = a_e^2 D_0`,
       maximizing stability unconditionally whenever `D_0 > 0`.
    3. Exact symmetric reciprocal damping-ratio window: setting `r = a_e / a_i > 0`,
       `H_3^(K) > 0 ↔ r + 1/r + 2 < (A_0 + B_0)^2 / C_0`, which is strictly scale-invariant
       under `(I_0^(e), I_0^(i)) ↦ (s I_0^(e), s I_0^(i))` (`s > 0`).
    4. Exact `O(1)` asymptotic eigenvalue real parts `σ_± = -(a_e + a_i)/4 ∓ (a_e - a_i)(A_0 + B_0)/(4 sqrt(D_0))`
       satisfy `σ_+ + σ_- = -(a_e + a_i)/2` and `(σ_+ < 0 ∧ σ_- < 0) ↔ H_3^(K) > 0`. -/
theorem solution_asymptotic_large_K_stability_window (P : BalancedEIParams) (hP : ParamsPos P)
    (hdet : 0 < detG P) (hx0e : 0 < x0e P) (hx0i : 0 < x0i P)
    (hAB : largeKA0 P < largeKB0 P) :
    let ae := dampE P
    let ai := dampI P
    let A0 := largeKA0 P
    let B0 := largeKB0 P
    let C0 := largeKC0 P
    let D0 := largeKDisc P
    (0 < largeKH3 P → 0 < D0 ∧ 0 < largeKC3 P) ∧
    (ae = ai → largeKH3 P = ae ^ 2 * D0) ∧
    (0 < largeKH3 P ↔ ae / ai + ai / ae + 2 < (A0 + B0) ^ 2 / C0) ∧
    (∀ s : ℝ, 0 < s →
      let Ps : BalancedEIParams := { P with I0e := s * P.I0e, I0i := s * P.I0i }
      largeKH3 Ps = s ^ 2 * largeKH3 P) ∧
    (0 < D0 →
      let sigPlus := -(ae + ai) / 4 - (ae - ai) * (A0 + B0) / (4 * Real.sqrt D0)
      let sigMinus := -(ae + ai) / 4 + (ae - ai) * (A0 + B0) / (4 * Real.sqrt D0)
      sigPlus + sigMinus = -(ae + ai) / 2 ∧
      ((sigPlus < 0 ∧ sigMinus < 0) ↔ 0 < largeKH3 P)) := by
  dsimp only
  have hae : 0 < dampE P := dampE_pos hP
  have hai : 0 < dampI P := dampI_pos hP
  have hA0 : 0 < largeKA0 P := mul_pos hP.2.1 hx0e
  have hB0 : 0 < largeKB0 P := mul_pos hP.2.2.2.2.1 hx0i
  have hC0 : 0 < largeKC0 P := by
    unfold largeKC0; exact mul_pos (mul_pos (mul_pos hP.2.2.1 hP.2.2.2.1) hx0e) hx0i
  have hC0_gt : largeKA0 P * largeKB0 P < largeKC0 P := by
    have hdiff : largeKC0 P - largeKA0 P * largeKB0 P = x0e P * x0i P * detG P := by
      unfold largeKC0 largeKA0 largeKB0 detG; ring
    have : 0 < x0e P * x0i P * detG P := mul_pos (mul_pos hx0e hx0i) hdet
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hH3
    have hD0 : 0 < largeKDisc P := by
      unfold largeKH3 at hH3
      unfold largeKDisc
      have hamgm : 4 * (dampE P * dampI P) ≤ (dampE P + dampI P) ^ 2 := by
        nlinarith [sq_nonneg (dampE P - dampI P)]
      have h1 : 4 * (dampE P * dampI P) * largeKC0 P ≤ (dampE P + dampI P) ^ 2 * largeKC0 P :=
        mul_le_mul_of_nonneg_right hamgm (le_of_lt hC0)
      have h2 : 0 < dampE P * dampI P * ((largeKA0 P + largeKB0 P) ^ 2 - 4 * largeKC0 P) := by
        nlinarith
      exact (mul_pos_iff_of_pos_left (mul_pos hae hai)).mp h2
    have hC3 : 0 < largeKC3 P := by
      unfold largeKH3 at hH3
      have hfac : dampE P * dampI P * (largeKA0 P + largeKB0 P) ^ 2 -
          (dampE P + dampI P) ^ 2 * (largeKA0 P * largeKB0 P) =
          (dampE P * largeKB0 P - dampI P * largeKA0 P) *
          (dampI P * largeKB0 P - dampE P * largeKA0 P) := by ring
      have hpos_prod : 0 < (dampE P * largeKB0 P - dampI P * largeKA0 P) *
          (dampI P * largeKB0 P - dampE P * largeKA0 P) := by
        rw [← hfac]
        have hsq : 0 < (dampE P + dampI P) ^ 2 := by positivity
        nlinarith
      unfold largeKC3
      by_contra hle
      push Not at hle
      have hother : dampI P * largeKB0 P - dampE P * largeKA0 P < 0 := by
        nlinarith
      -- Now ae*B0 <= ai*A0 and ai*B0 < ae*A0 => (ae + ai)*B0 < (ae + ai)*A0 => B0 < A0, contradiction!
      have : (dampE P + dampI P) * largeKB0 P < (dampE P + dampI P) * largeKA0 P := by linarith
      nlinarith
    exact ⟨hD0, hC3⟩
  · intro heq
    unfold largeKH3 largeKDisc
    rw [heq]; ring
  · have hae_ne : dampE P ≠ 0 := ne_of_gt hae
    have hai_ne : dampI P ≠ 0 := ne_of_gt hai
    have hC0_ne : largeKC0 P ≠ 0 := ne_of_gt hC0
    have hrat_id : dampE P / dampI P + dampI P / dampE P + 2 =
        (dampE P + dampI P) ^ 2 / (dampE P * dampI P) := by
      field_simp [hae_ne, hai_ne]; ring
    rw [hrat_id, div_lt_div_iff₀ (mul_pos hae hai) hC0]
    unfold largeKH3
    constructor <;> intro h <;> linarith
  · intro s _
    unfold largeKH3 dampE dampI largeKA0 largeKB0 largeKC0 x0e x0i detG
    dsimp only
    ring
  · intro hD0
    have hsqD : 0 < Real.sqrt (largeKDisc P) := Real.sqrt_pos.mpr hD0
    have hsqD_sq : Real.sqrt (largeKDisc P) ^ 2 = largeKDisc P := Real.sq_sqrt (le_of_lt hD0)
    refine ⟨by ring, ?_⟩
    have hden : 0 < 4 * Real.sqrt (largeKDisc P) := by positivity
    have h1 : -(dampE P + dampI P) / 4 - (dampE P - dampI P) * (largeKA0 P + largeKB0 P) /
          (4 * Real.sqrt (largeKDisc P)) < 0 ∧
        -(dampE P + dampI P) / 4 + (dampE P - dampI P) * (largeKA0 P + largeKB0 P) /
          (4 * Real.sqrt (largeKDisc P)) < 0 ↔
        |(dampE P - dampI P) * (largeKA0 P + largeKB0 P)| <
          (dampE P + dampI P) * Real.sqrt (largeKDisc P) := by
      rw [abs_lt]
      have hmul : ∀ x : ℝ, (-(dampE P + dampI P) / 4 - x / (4 * Real.sqrt (largeKDisc P)) < 0 ↔
          -((dampE P + dampI P) * Real.sqrt (largeKDisc P)) < x) := by
        intro x
        have heq : -(dampE P + dampI P) / 4 - x / (4 * Real.sqrt (largeKDisc P)) =
            -((dampE P + dampI P) * Real.sqrt (largeKDisc P) + x) / (4 * Real.sqrt (largeKDisc P)) := by
          field_simp [ne_of_gt hsqD]; ring
        rw [heq, div_neg_iff]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
        · intro h; right; exact ⟨by linarith, hden⟩
      have hmul2 : ∀ x : ℝ, (-(dampE P + dampI P) / 4 + x / (4 * Real.sqrt (largeKDisc P)) < 0 ↔
          x < (dampE P + dampI P) * Real.sqrt (largeKDisc P)) := by
        intro x
        have heq : -(dampE P + dampI P) / 4 + x / (4 * Real.sqrt (largeKDisc P)) =
            (x - (dampE P + dampI P) * Real.sqrt (largeKDisc P)) / (4 * Real.sqrt (largeKDisc P)) := by
          field_simp [ne_of_gt hsqD]; ring
        rw [heq, div_neg_iff]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
        · intro h; right; exact ⟨by linarith, hden⟩
      rw [hmul, hmul2]
    rw [h1]
    have hrhs_nn : 0 ≤ (dampE P + dampI P) * Real.sqrt (largeKDisc P) := by positivity
    rw [← sq_lt_sq₀ (abs_nonneg _) hrhs_nn, sq_abs]
    have hsq_rhs : ((dampE P + dampI P) * Real.sqrt (largeKDisc P)) ^ 2 =
        (dampE P + dampI P) ^ 2 * largeKDisc P := by
      rw [mul_pow, hsqD_sq]
    rw [hsq_rhs]
    have hdiff : (dampE P + dampI P) ^ 2 * largeKDisc P -
        ((dampE P - dampI P) * (largeKA0 P + largeKB0 P)) ^ 2 =
        4 * largeKH3 P := by
      unfold largeKDisc largeKH3; ring
    constructor <;> intro h <;> linarith

/-! ### Theorem 8: Verified Cortical Witnesses & Finite-`K` / Large-`K` Hopf Regimes -/

/-- **Theorem 8 (Cortical Quantitative Witnesses, Large-`K` Instability & Finite-`K` Hopf Crossing)**:
    At Bi, di Volo & Torcini (2021)'s cortical coupling parameters (`g_0^(ee) = 0.27`,
    `g_0^(ii) = 0.953939`, `g_0^(ie) = 0.3`, `g_0^(ei) = 0.96286`, `I_0^(i) = I_0^(e)/1.02`):
    1. **Fig. 2 Quantitative Verification**: `R_0^(e) ∈ (3.18, 3.19)` Hz, `R_0^(i) ∈ (11.27, 11.29)` Hz,
       and both asymptotic effective currents are strictly supra-threshold (`I_a^(e) > 0`, `I_a^(i) > 0`).
    2. **Large-`K` Stability Window Verification**: `fig2Params` (`Δ_0^(ee) = 2.5, Δ_0^(ii) = 1.0`)
       lies strictly inside the `K → ∞` stability window (`H_3^(K) > 0`, `c_3^(K) > 0`), whereas
       both low excitatory heterogeneity (`Δ_0^(ee) = 0.05, Δ_0^(ii) = 0.3`) and high excitatory
       heterogeneity (`Δ_0^(ee) = 12, Δ_0^(ii) = 0.3`) violate `H_3^(K) > 0` (`H_3^(K) < 0`),
       proving persistent large-`K` Hopf instability outside the exact window.
    3. **Finite-`K` (`K = 1024`) Transverse Hopf Sign Change**: On the `Δ_0^(ee) = 2, Δ_0^(ii) = 0.3`
       slice, `(x_e, x_i) = (1/100, 3/250)` is an exact positive equilibrium with `H_3 > 0` (locally
       asymptotically stable focus), whereas `(x_e, x_i) = (12, 23/2)` is an exact positive
       equilibrium with `H_3 < 0` (Hopf-unstable near E-I 1:1 frequency resonance). -/
theorem solution_cortical_witnesses_and_hopf_bracket :
    (318 / 100 < R0e fig2Params ∧ R0e fig2Params < 319 / 100 ∧
     1127 / 100 < R0i fig2Params ∧ R0i fig2Params < 1129 / 100 ∧
     0 < IaE fig2Params ∧ 0 < IaI fig2Params) ∧
    (0 < largeKH3 fig2Params ∧ 0 < largeKC3 fig2Params) ∧
    (largeKH3 { fig2Params with D0ee := 1 / 20, D0ii := 3 / 10 } < 0) ∧
    (largeKH3 { fig2Params with D0ee := 12, D0ii := 3 / 10 } < 0) ∧
    (let Pstable := corticalExactEqParams 2 (3 / 10) (1 / 100) (3 / 250)
     let Punstable := corticalExactEqParams 2 (3 / 10) 12 (23 / 2)
     ParamsPos Pstable ∧
     IsPositiveEq Pstable ((1 / 100) / Pstable.tauM) (VbarE Pstable) ((3 / 250) / Pstable.tauM) (VbarI Pstable) ∧
     0 < charC3 Pstable (1 / 100) (3 / 250) ∧
     0 < charC4 Pstable (1 / 100) (3 / 250) ∧
     0 < routhH3 Pstable (1 / 100) (3 / 250) ∧
     ParamsPos Punstable ∧
     IsPositiveEq Punstable (12 / Punstable.tauM) (VbarE Punstable) ((23 / 2) / Punstable.tauM) (VbarI Punstable) ∧
     routhH3 Punstable 12 (23 / 2) < 0) := by
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hpi2_gt : (985 / 100 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi2_lt : Real.pi ^ 2 < (993 / 100 : ℝ) := by nlinarith
  have hsqrt1024 : Real.sqrt (1024 : ℝ) = 32 := by
    rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfig2_det : detG fig2Params ≠ 0 := by unfold detG fig2Params; norm_num
  have hfig2_pos : ParamsPos fig2Params := nonvacuous.1
  have hIa := solution_balance_criterion_and_asymptotic_currents fig2Params hfig2_pos hfig2_det
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by unfold R0e x0e detG fig2Params; norm_num,
            by unfold R0e x0e detG fig2Params; norm_num,
            by unfold R0i x0i detG fig2Params; norm_num,
            by unfold R0i x0i detG fig2Params; norm_num, ?_, ?_⟩
    · rw [hIa.2.1]
      unfold x0e detG VbarE fig2Params
      have h1 : (985 / 100 : ℝ) < Real.pi ^ 2 := hpi2_gt
      have h2 : (1 / 20 : ℝ) < ((1 / 5 * (953939 / 1000000) - 10 / 51 * (96286 / 100000)) /
          (96286 / 100000 * (3 / 10) - 27 / 100 * (953939 / 1000000))) := by norm_num
      have h3 : (-(27 / 100 * (5 / 2)) / (2 * Real.pi)) ^ 2 < 1 / 50 := by
        rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 2)]
        nlinarith
      nlinarith
    · rw [hIa.2.2.1]
      unfold x0i detG VbarI fig2Params
      have h2 : (1 / 5 : ℝ) < ((1 / 5 * (3 / 10) - 10 / 51 * (27 / 100)) /
          (96286 / 100000 * (3 / 10) - 27 / 100 * (953939 / 1000000))) := by norm_num
      have h3 : (-(953939 / 1000000 * 1) / (2 * Real.pi)) ^ 2 < 1 / 25 := by
        rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 2)]
        nlinarith
      nlinarith
  · constructor
    · unfold largeKH3 dampE dampI largeKA0 largeKB0 largeKC0 x0e x0i detG fig2Params
      have hnum : (0 : ℝ) <
          (27 / 100 * (5 / 2)) * (953939 / 1000000 * 1) *
            (27 / 100 * ((1 / 5 * (953939 / 1000000) - 10 / 51 * (96286 / 100000)) /
              (96286 / 100000 * (3 / 10) - 27 / 100 * (953939 / 1000000))) +
             953939 / 1000000 * ((1 / 5 * (3 / 10) - 10 / 51 * (27 / 100)) /
              (96286 / 100000 * (3 / 10) - 27 / 100 * (953939 / 1000000)))) ^ 2 -
          (27 / 100 * (5 / 2) + 953939 / 1000000 * 1) ^ 2 *
            (96286 / 100000 * (3 / 10) *
              ((1 / 5 * (953939 / 1000000) - 10 / 51 * (96286 / 100000)) /
                (96286 / 100000 * (3 / 10) - 27 / 100 * (953939 / 1000000))) *
              ((1 / 5 * (3 / 10) - 10 / 51 * (27 / 100)) /
                (96286 / 100000 * (3 / 10) - 27 / 100 * (953939 / 1000000)))) := by norm_num
      have hfac : ∀ a b X Y : ℝ,
          a / Real.pi * (b / Real.pi) * X - (a / Real.pi + b / Real.pi) ^ 2 * Y =
            (a * b * X - (a + b) ^ 2 * Y) / Real.pi ^ 2 := by
        intro a b X Y; field_simp [hpi_ne]
      rw [hfac]
      exact div_pos hnum (by positivity)
    · unfold largeKC3 dampE dampI largeKA0 largeKB0 x0e x0i detG fig2Params
      have hfac : ∀ a b X Y : ℝ,
          a / Real.pi * X - b / Real.pi * Y = (a * X - b * Y) / Real.pi := by
        intro a b X Y; ring
      rw [hfac]
      exact div_pos (by norm_num) hpi_pos
  · unfold largeKH3 dampE dampI largeKA0 largeKB0 largeKC0 x0e x0i detG fig2Params
    dsimp only
    have hfac : ∀ a b X Y : ℝ,
        a / Real.pi * (b / Real.pi) * X - (a / Real.pi + b / Real.pi) ^ 2 * Y =
          (a * b * X - (a + b) ^ 2 * Y) / Real.pi ^ 2 := by
      intro a b X Y; field_simp [hpi_ne]
    rw [hfac]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  · unfold largeKH3 dampE dampI largeKA0 largeKB0 largeKC0 x0e x0i detG fig2Params
    dsimp only
    have hfac : ∀ a b X Y : ℝ,
        a / Real.pi * (b / Real.pi) * X - (a / Real.pi + b / Real.pi) ^ 2 * Y =
          (a * b * X - (a + b) ^ 2 * Y) / Real.pi ^ 2 := by
      intro a b X Y; field_simp [hpi_ne]
    rw [hfac]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  · dsimp only
    have hEqGen : ∀ D0ee D0ii xe xi : ℝ, 0 < xe → 0 < xi →
        let Q := corticalExactEqParams D0ee D0ii xe xi
        IsPositiveEq Q (xe / Q.tauM) (VbarE Q) (xi / Q.tauM) (VbarI Q) := by
      intro D0ee D0ii xe xi hxe hxi
      dsimp only
      refine ⟨by unfold corticalExactEqParams; positivity,
              by unfold corticalExactEqParams; positivity, ?_, ?_, ?_, ?_⟩
      · unfold rhsRe VbarE corticalExactEqParams; field_simp [hpi_ne]; ring
      · unfold rhsVe VbarE corticalExactEqParams; rw [hsqrt1024]; field_simp [hpi_ne]; ring
      · unfold rhsRi VbarI corticalExactEqParams; field_simp [hpi_ne]; ring
      · unfold rhsVi VbarI corticalExactEqParams; rw [hsqrt1024]; field_simp [hpi_ne]; ring
    set Ps := corticalExactEqParams 2 (3 / 10) (1 / 100) (3 / 250)
    set Pu := corticalExactEqParams 2 (3 / 10) 12 (23 / 2)
    have hPs_pos : ParamsPos Ps := by
      unfold ParamsPos Ps corticalExactEqParams
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_,
        by norm_num, by norm_num, by norm_num⟩
      · have hsq : (-(27 / 100) * 2 / (2 * Real.pi)) ^ 2 < 1 / 100 := by
          rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 2)]; nlinarith
        nlinarith [sq_nonneg (Real.pi * (1 / 100 : ℝ))]
      · have hsq : (-(953939 / 1000000) * (3 / 10) / (2 * Real.pi)) ^ 2 < 1 / 100 := by
          rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 2)]; nlinarith
        nlinarith [sq_nonneg (Real.pi * (3 / 250 : ℝ))]
    have hPu_pos : ParamsPos Pu := by
      unfold ParamsPos Pu corticalExactEqParams
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_,
        by norm_num, by norm_num, by norm_num⟩
      · have hsq : (-(27 / 100) * 2 / (2 * Real.pi)) ^ 2 < 1 / 100 := by
          rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 2)]; nlinarith
        nlinarith
      · have hsq : (-(953939 / 1000000) * (3 / 10) / (2 * Real.pi)) ^ 2 < 1 / 100 := by
          rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 2)]; nlinarith
        nlinarith
    have hPs_c3 : 0 < charC3 Ps (1 / 100) (3 / 250) := by
      unfold charC3 dampE dampI omegaE omegaI Ps corticalExactEqParams
      rw [hsqrt1024]
      have hfac : ∀ a b X Y : ℝ, a / Real.pi * X + b / Real.pi * Y = (a * X + b * Y) / Real.pi := by
        intro a b X Y; ring
      rw [hfac]
      apply div_pos _ hpi_pos
      nlinarith
    have hPs_c4 : 0 < charC4 Ps (1 / 100) (3 / 250) := by
      unfold charC4 omegaE omegaI couplingEI Ps corticalExactEqParams
      rw [hsqrt1024]
      nlinarith
    have hPs_H3 : 0 < routhH3 Ps (1 / 100) (3 / 250) := by
      have hid := (solution_exact_quartic_charpoly_and_hopf_factorization Ps hPs_pos (1 / 100) (3 / 250)).2.2.2.1
      rw [hid]
      unfold dampE dampI omegaE omegaI couplingEI Ps corticalExactEqParams
      rw [hsqrt1024]
      set OmE := 4 * Real.pi ^ 2 * (1 / 100 : ℝ) ^ 2 - 2 * 32 * (27 / 100) * (1 / 100)
      set OmI := 4 * Real.pi ^ 2 * (3 / 250 : ℝ) ^ 2 + 2 * 32 * (953939 / 1000000) * (3 / 250)
      set C := (4 : ℝ) * 1024 * (96286 / 100000) * (3 / 10) * (1 / 100) * (3 / 250)
      set a := (27 / 100 : ℝ) * 2
      set b := (953939 / 1000000 : ℝ) * (3 / 10)
      have hOmE_lo : (-17 / 100 : ℝ) < OmE := by unfold OmE; linarith only [hpi2_gt]
      have hOmE_hi : OmE < (-16 / 100 : ℝ) := by unfold OmE; linarith only [hpi2_lt]
      have hOmI_lo : (73 / 100 : ℝ) < OmI := by unfold OmI; linarith only [hpi2_gt]
      have hOmI_hi : OmI < (74 / 100 : ℝ) := by unfold OmI; linarith only [hpi2_lt]
      have hC_hi : C < 143 / 1000 := by unfold C; norm_num
      have hdiff_lo : (89 / 100 : ℝ) ^ 2 < (OmE - OmI) ^ 2 := by nlinarith only [hOmE_hi, hOmI_lo]
      have ha_eq : a = 54 / 100 := by unfold a; norm_num
      have hb_lo : 286 / 1000 < b := by unfold b; norm_num
      have hb_hi : b < 287 / 1000 := by unfold b; norm_num
      have hfac :
          a / Real.pi * (b / Real.pi) * ((OmE - OmI) ^ 2 + (a / Real.pi + b / Real.pi) *
            (b / Real.pi * OmE + a / Real.pi * OmI)) - (a / Real.pi + b / Real.pi) ^ 2 * C =
          (a * b * ((OmE - OmI) ^ 2 + (a + b) * (b * OmE + a * OmI) / Real.pi ^ 2) -
            (a + b) ^ 2 * C) / Real.pi ^ 2 := by
        field_simp [hpi_ne]
      rw [hfac]
      apply div_pos _ (by positivity)
      have hlin_pos : 0 < (a + b) * (b * OmE + a * OmI) := by
        have h1 : 0 < a + b := by unfold a b; norm_num
        have h2a : (-1 / 10 : ℝ) < b * OmE := by
          have : -(287 / 1000 : ℝ) * (17 / 100) < b * OmE := by
            nlinarith only [hb_lo, hb_hi, hOmE_lo, hOmE_hi]
          exact lt_trans (by norm_num) this
        have h2b : (3 / 10 : ℝ) < a * OmI := by
          rw [ha_eq]; linarith only [hOmI_lo]
        have h2 : 0 < b * OmE + a * OmI :=
          lt_trans (by norm_num : (0 : ℝ) < (-1 / 10 : ℝ) + 3 / 10) (add_lt_add h2a h2b)
        exact mul_pos h1 h2
      have hterm2 : 0 < (a + b) * (b * OmE + a * OmI) / Real.pi ^ 2 :=
        div_pos hlin_pos (by positivity)
      have hab_lo : 154 / 1000 < a * b := by unfold a b; norm_num
      have hsq_hi : (a + b) ^ 2 < 69 / 100 := by unfold a b; norm_num
      nlinarith only [hab_lo, hdiff_lo, hterm2, hsq_hi, hC_hi]
    have hPu_H3 : routhH3 Pu 12 (23 / 2) < 0 := by
      have hid := (solution_exact_quartic_charpoly_and_hopf_factorization Pu hPu_pos 12 (23 / 2)).2.2.2.1
      rw [hid]
      unfold dampE dampI omegaE omegaI couplingEI Pu corticalExactEqParams
      rw [hsqrt1024]
      set OmE := 4 * Real.pi ^ 2 * (12 : ℝ) ^ 2 - 2 * 32 * (27 / 100) * 12
      set OmI := 4 * Real.pi ^ 2 * (23 / 2 : ℝ) ^ 2 + 2 * 32 * (953939 / 1000000) * (23 / 2)
      set C := (4 : ℝ) * 1024 * (96286 / 100000) * (3 / 10) * 12 * (23 / 2)
      set a := (27 / 100 : ℝ) * 2
      set b := (953939 / 1000000 : ℝ) * (3 / 10)
      have hOmE_lo : 0 < OmE := by unfold OmE; linarith only [hpi2_gt]
      have hOmE_hi : OmE < 5600 := by unfold OmE; linarith only [hpi2_lt]
      have hOmI_lo : 0 < OmI := by unfold OmI; linarith only [hpi2_gt]
      have hOmI_hi : OmI < 6000 := by unfold OmI; linarith only [hpi2_lt]
      have hd1 : -600 < OmE - OmI := by unfold OmE OmI; linarith only [hpi2_gt, hpi2_lt]
      have hd2 : OmE - OmI < 600 := by unfold OmE OmI; linarith only [hpi2_gt, hpi2_lt]
      have hOmDiff : (OmE - OmI) ^ 2 < 600 ^ 2 := by nlinarith only [hd1, hd2]
      have hC_lo : 160000 < C := by unfold C; norm_num
      have ha_eq : a = 54 / 100 := by unfold a; norm_num
      have hb_hi : b < 287 / 1000 := by unfold b; norm_num
      have hfac :
          a / Real.pi * (b / Real.pi) * ((OmE - OmI) ^ 2 + (a / Real.pi + b / Real.pi) *
            (b / Real.pi * OmE + a / Real.pi * OmI)) - (a / Real.pi + b / Real.pi) ^ 2 * C =
          (a * b * ((OmE - OmI) ^ 2 + (a + b) * (b * OmE + a * OmI) / Real.pi ^ 2) -
            (a + b) ^ 2 * C) / Real.pi ^ 2 := by
        field_simp [hpi_ne]
      rw [hfac]
      apply div_neg_of_neg_of_pos _ (by positivity)
      have hlin_num : (a + b) * (b * OmE + a * OmI) < 4200 := by
        have h1 : a + b < 83 / 100 := by unfold a b; norm_num
        have h2a : b * OmE < 1700 := by
          have : b * OmE < (287 / 1000 : ℝ) * 5600 :=
            mul_lt_mul' (le_of_lt hb_hi) hOmE_hi (le_of_lt hOmE_lo) (by norm_num)
          exact lt_trans this (by norm_num)
        have h2b : a * OmI < 3300 := by
          rw [ha_eq]; linarith only [hOmI_hi]
        have h2 : b * OmE + a * OmI < 5000 := by linarith only [h2a, h2b]
        have h2pos : 0 < b * OmE + a * OmI := by
          have ha_pos : 0 < a := by unfold a; norm_num
          have hb_pos : 0 < b := by unfold b; norm_num
          nlinarith only [ha_pos, hb_pos, hOmE_lo, hOmI_lo]
        have hprod : (a + b) * (b * OmE + a * OmI) < (83 / 100) * 5000 :=
          mul_lt_mul' (le_of_lt h1) h2 (le_of_lt h2pos) (by norm_num)
        exact lt_trans hprod (by norm_num)
      have hlin_hi : (a + b) * (b * OmE + a * OmI) / Real.pi ^ 2 < 500 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith only [hlin_num, hpi2_gt]
      have hab_hi : a * b < 16 / 100 := by unfold a b; norm_num
      have hab_pos : 0 < a * b := by unfold a b; norm_num
      have hsq_lo : 68 / 100 < (a + b) ^ 2 := by unfold a b; norm_num
      nlinarith only [hab_hi, hab_pos, hOmDiff, hlin_hi, hsq_lo, hC_lo]
    exact ⟨hPs_pos, hEqGen 2 (3 / 10) (1 / 100) (3 / 250) (by norm_num) (by norm_num),
      hPs_c3, hPs_c4, hPs_H3,
      hPu_pos, hEqGen 2 (3 / 10) 12 (23 / 2) (by norm_num) (by norm_num),
      hPu_H3⟩

end

end BioProblems.BalancedEISpikingQIFMeanField
