import BioProblems.Statements.OptimalControlDrugRegimen

/-!
# Verified Proofs: Optimal Control of CML Combination Drug Regimens

Machine-verified Lean 4.33.1 + Mathlib proofs of all four target theorems in
`BioProblems.Statements.OptimalControlDrugRegimen` for Moore (2018),
*Journal of Pharmacokinetics and Pharmacodynamics* 45, 127–137
(DOI: `10.1007/s10928-018-9568-y`).
-/

namespace BioProblems.Proofs.OptimalControlDrugRegimen

open BioProblems.Statements.OptimalControlDrugRegimen
open MeasureTheory Set

private lemma hasDerivAt_michaelis (eta C : ℝ) (hC : 0 < C) (heta : 0 < eta) :
    HasDerivAt (fun x : ℝ => x / (x + eta)) (eta / (C + eta) ^ 2) C := by
  have hden : C + eta ≠ 0 := by linarith
  have h := (hasDerivAt_id C).fun_div ((hasDerivAt_id C).add_const eta) hden
  refine h.congr_deriv ?_
  simp only [id_eq]
  field_simp [hden]
  ring

private lemma hasDerivAt_gompertz_core (C_max C : ℝ) (hCm : 0 < C_max) (hC : 0 < C) :
    HasDerivAt (fun x : ℝ => x * Real.log (C_max / x)) (Real.log (C_max / C) - 1) C := by
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hCm_ne : C_max ≠ 0 := ne_of_gt hCm
  have hdiv_ne : C_max / C ≠ 0 := ne_of_gt (div_pos hCm hC)
  have hquot : HasDerivAt (fun x : ℝ => C_max / x) ((0 * C - C_max * 1) / C ^ 2) C :=
    (hasDerivAt_const C C_max).fun_div (hasDerivAt_id C) hC_ne
  have hlog : HasDerivAt (fun x : ℝ => Real.log (C_max / x))
      (((0 * C - C_max * 1) / C ^ 2) / (C_max / C)) C :=
    hquot.log hdiv_ne
  have hprod := (hasDerivAt_id C).fun_mul hlog
  refine hprod.congr_deriv ?_
  simp only [id_eq]
  field_simp [hC_ne, hCm_ne]
  ring

theorem solution_pontryagin_adjoint_and_transversality :
    TargetPontryaginAdjointAndTransversality := by
  intro p hp Tn Te C l1 l2 l3 u1 u2 hC
  rcases hp with ⟨_, _, _, heta, _, _, _, _, _, hCm, _, _, _, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ∂H / ∂T_n = -adj1
    unfold hamiltonian fTn fTe fC adj1
    have h1 : HasDerivAt (fun x : ℝ => p.s_n - u2 * p.d_n * x - p.k_n * x * (C / (C + p.eta)))
        (0 - u2 * p.d_n * 1 - p.k_n * 1 * (C / (C + p.eta))) Tn :=
      ((hasDerivAt_const Tn p.s_n).fun_sub ((hasDerivAt_id Tn).const_mul (u2 * p.d_n))).fun_sub
        (((hasDerivAt_id Tn).const_mul p.k_n).mul_const (C / (C + p.eta)))
    have h2 : HasDerivAt (fun x : ℝ =>
          p.alpha_n * p.k_n * x * (C / (C + p.eta)) +
            p.alpha_e * Te * (C / (C + p.eta)) - u2 * p.d_e * Te - p.gamma_e * C * Te)
        (p.alpha_n * p.k_n * 1 * (C / (C + p.eta))) Tn :=
      ((((hasDerivAt_id Tn).const_mul (p.alpha_n * p.k_n)).mul_const (C / (C + p.eta))).add_const
        (p.alpha_e * Te * (C / (C + p.eta)))).sub_const (u2 * p.d_e * Te) |>.sub_const
        (p.gamma_e * C * Te)
    have htot :=
      (((hasDerivAt_const Tn (C + p.B1 / 2 * u1 ^ 2 + p.B2 / 2 * u2 ^ 2)).fun_add
        (h1.const_mul l1)).fun_add (h2.const_mul l2)).add_const
        (l3 * ((1 - u1) * p.r_c * C * Real.log (p.C_max / C) -
          u2 * p.d_c * C - p.gamma_c * C * Te))
    refine htot.congr_deriv ?_
    ring
  · -- ∂H / ∂T_e = -adj2
    unfold hamiltonian fTn fTe fC adj2
    have h2 : HasDerivAt (fun x : ℝ =>
          p.alpha_n * p.k_n * Tn * (C / (C + p.eta)) +
            p.alpha_e * x * (C / (C + p.eta)) - u2 * p.d_e * x - p.gamma_e * C * x)
        ((0 + p.alpha_e * 1 * (C / (C + p.eta)) - u2 * p.d_e * 1) - p.gamma_e * C * 1) Te :=
      (((hasDerivAt_const Te (p.alpha_n * p.k_n * Tn * (C / (C + p.eta)))).fun_add
        (((hasDerivAt_id Te).const_mul p.alpha_e).mul_const (C / (C + p.eta)))).fun_sub
        ((hasDerivAt_id Te).const_mul (u2 * p.d_e))).fun_sub
        ((hasDerivAt_id Te).const_mul (p.gamma_e * C))
    have h3 : HasDerivAt (fun x : ℝ =>
          (1 - u1) * p.r_c * C * Real.log (p.C_max / C) - u2 * p.d_c * C - p.gamma_c * C * x)
        (0 - p.gamma_c * C * 1) Te :=
      (hasDerivAt_const Te
        ((1 - u1) * p.r_c * C * Real.log (p.C_max / C) - u2 * p.d_c * C)).fun_sub
        ((hasDerivAt_id Te).const_mul (p.gamma_c * C))
    have htot :=
      ((hasDerivAt_const Te
        (C + p.B1 / 2 * u1 ^ 2 + p.B2 / 2 * u2 ^ 2 +
          l1 * (p.s_n - u2 * p.d_n * Tn - p.k_n * Tn * (C / (C + p.eta))))).fun_add
        (h2.const_mul l2)).fun_add (h3.const_mul l3)
    refine htot.congr_deriv ?_
    ring
  · -- ∂H / ∂C = -adj3
    unfold hamiltonian fTn fTe fC adj3
    have hm := hasDerivAt_michaelis p.eta C hC heta
    have hg := hasDerivAt_gompertz_core p.C_max C hCm hC
    have hbase : HasDerivAt (fun x : ℝ => x + p.B1 / 2 * u1 ^ 2 + p.B2 / 2 * u2 ^ 2) 1 C :=
      ((hasDerivAt_id C).add_const (p.B1 / 2 * u1 ^ 2)).add_const (p.B2 / 2 * u2 ^ 2)
    have h1 : HasDerivAt (fun x : ℝ => p.s_n - u2 * p.d_n * Tn - p.k_n * Tn * (x / (x + p.eta)))
        (0 - p.k_n * Tn * (p.eta / (C + p.eta) ^ 2)) C :=
      (hasDerivAt_const C (p.s_n - u2 * p.d_n * Tn)).fun_sub (hm.const_mul (p.k_n * Tn))
    have h2 : HasDerivAt (fun x : ℝ =>
          p.alpha_n * p.k_n * Tn * (x / (x + p.eta)) +
            p.alpha_e * Te * (x / (x + p.eta)) - u2 * p.d_e * Te - p.gamma_e * x * Te)
        ((p.alpha_n * p.k_n * Tn * (p.eta / (C + p.eta) ^ 2) +
          p.alpha_e * Te * (p.eta / (C + p.eta) ^ 2)) - p.gamma_e * 1 * Te) C :=
      (((hm.const_mul (p.alpha_n * p.k_n * Tn)).fun_add
        (hm.const_mul (p.alpha_e * Te))).sub_const (u2 * p.d_e * Te)).fun_sub
        (((hasDerivAt_id C).const_mul p.gamma_e).mul_const Te)
    have h3 : HasDerivAt (fun x : ℝ =>
          (1 - u1) * p.r_c * x * Real.log (p.C_max / x) - u2 * p.d_c * x - p.gamma_c * x * Te)
        (((1 - u1) * p.r_c * (Real.log (p.C_max / C) - 1) - u2 * p.d_c * 1) -
          p.gamma_c * 1 * Te) C := by
      have hg' : HasDerivAt (fun x : ℝ => (1 - u1) * p.r_c * x * Real.log (p.C_max / x))
          ((1 - u1) * p.r_c * (Real.log (p.C_max / C) - 1)) C := by
        simpa [mul_assoc] using hg.const_mul ((1 - u1) * p.r_c)
      exact (hg'.fun_sub ((hasDerivAt_id C).const_mul (u2 * p.d_c))).fun_sub
        (((hasDerivAt_id C).const_mul p.gamma_c).mul_const Te)
    have htot := ((hbase.fun_add (h1.const_mul l1)).fun_add (h2.const_mul l2)).fun_add (h3.const_mul l3)
    refine htot.congr_deriv ?_
    ring
  · -- ∂φ / ∂T_n = -B4
    unfold terminalPayoff
    have h := (hasDerivAt_const Tn (p.B3 * C)).fun_sub ((hasDerivAt_id Tn).const_mul p.B4)
    refine h.congr_deriv ?_
    ring
  · -- ∂φ / ∂T_e = 0
    unfold terminalPayoff
    exact hasDerivAt_const Te (p.B3 * C - p.B4 * Tn)
  · -- ∂φ / ∂C = B3
    unfold terminalPayoff
    have h := ((hasDerivAt_id C).const_mul p.B3).sub_const (p.B4 * Tn)
    refine h.congr_deriv ?_
    ring

private lemma quad_clamp_gap (a b x u : ℝ) (hab : a ≤ b) (hau : a ≤ u) (hub : u ≤ b) :
    (u - clamp a b x) ^ 2 ≤ (u - x) ^ 2 - (clamp a b x - x) ^ 2 := by
  unfold clamp
  have hprod : 0 ≤ (u - min b (max a x)) * (min b (max a x) - x) := by
    by_cases hxa : x ≤ a
    · have h1 : max a x = a := max_eq_left hxa
      have h2 : min b a = a := min_eq_right hab
      rw [h1, h2]
      exact mul_nonneg (by linarith) (by linarith)
    · push Not at hxa
      have h1 : max a x = x := max_eq_right (le_of_lt hxa)
      rw [h1]
      by_cases hxb : x ≤ b
      · rw [min_eq_right hxb]
        simp
      · push Not at hxb
        rw [min_eq_left (le_of_lt hxb)]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  nlinarith

theorem solution_strong_convexity_box_projection_and_terminal_switching :
    TargetStrongConvexityBoxProjectionAndTerminalSwitching := by
  intro p hp Tn Te C l1 l2 l3 hC
  rcases hp with ⟨_, hdn, _, _, _, _, _, _, hrc, _, hdc, _, hB1, hB2, hB3, hB4⟩
  have hB1_ne : p.B1 ≠ 0 := ne_of_gt hB1
  have hB2_ne : p.B2 ≠ 0 := ne_of_gt hB2
  have hquad : ∀ u1 u2 : ℝ,
      hamiltonian p Tn Te C l1 l2 l3 u1 u2 -
        hamiltonian p Tn Te C l1 l2 l3 (u1Star p C l3) (u2Star p Tn Te C l1 l2 l3) =
      (p.B1 / 2) * (u1 - u1Star p C l3) ^ 2 +
        (p.B2 / 2) * (u2 - u2Star p Tn Te C l1 l2 l3) ^ 2 := by
    intro u1 u2
    unfold hamiltonian fTn fTe fC u1Star u2Star
    field_simp [hB1_ne, hB2_ne]
    ring
  refine ⟨?_, hquad, ?_, ?_, ?_, ?_⟩
  · -- Stationarity derivatives Eqs. (10)–(11)
    intro u1 u2
    constructor
    · unfold hamiltonian fTn fTe fC
      have hsq : HasDerivAt (fun v : ℝ => (p.B1 / 2) * v ^ 2)
          ((p.B1 / 2) * (2 * u1 ^ (2 - 1))) u1 :=
        (hasDerivAt_pow 2 u1).const_mul (p.B1 / 2)
      have hbase := ((hasDerivAt_const u1 C).fun_add hsq).add_const ((p.B2 / 2) * u2 ^ 2)
      have hf3 : HasDerivAt (fun v : ℝ =>
            (1 - v) * p.r_c * C * Real.log (p.C_max / C) - u2 * p.d_c * C - p.gamma_c * C * Te)
          ((0 - 1) * p.r_c * C * Real.log (p.C_max / C)) u1 := by
        have h1v : HasDerivAt (fun v : ℝ => 1 - v) (0 - 1) u1 :=
          (hasDerivAt_const u1 (1 : ℝ)).fun_sub (hasDerivAt_id u1)
        exact (((h1v.mul_const p.r_c).mul_const C).mul_const (Real.log (p.C_max / C))).sub_const
          (u2 * p.d_c * C) |>.sub_const (p.gamma_c * C * Te)
      have htot := ((hbase.add_const (l1 * (p.s_n - u2 * p.d_n * Tn - p.k_n * Tn * (C / (C + p.eta))))).add_const
        (l2 * (p.alpha_n * p.k_n * Tn * (C / (C + p.eta)) +
          p.alpha_e * Te * (C / (C + p.eta)) - u2 * p.d_e * Te - p.gamma_e * C * Te))).fun_add
        (hf3.const_mul l3)
      refine htot.congr_deriv ?_
      ring
    · unfold hamiltonian fTn fTe fC
      have hsq : HasDerivAt (fun v : ℝ => (p.B2 / 2) * v ^ 2)
          ((p.B2 / 2) * (2 * u2 ^ (2 - 1))) u2 :=
        (hasDerivAt_pow 2 u2).const_mul (p.B2 / 2)
      have hbase := (hasDerivAt_const u2 (C + (p.B1 / 2) * u1 ^ 2)).fun_add hsq
      have hf1 : HasDerivAt (fun v : ℝ => p.s_n - v * p.d_n * Tn - p.k_n * Tn * (C / (C + p.eta)))
          (0 - 1 * p.d_n * Tn) u2 :=
        ((hasDerivAt_const u2 p.s_n).fun_sub
          (((hasDerivAt_id u2).mul_const p.d_n).mul_const Tn)).sub_const
          (p.k_n * Tn * (C / (C + p.eta)))
      have hf2 : HasDerivAt (fun v : ℝ =>
            p.alpha_n * p.k_n * Tn * (C / (C + p.eta)) +
              p.alpha_e * Te * (C / (C + p.eta)) - v * p.d_e * Te - p.gamma_e * C * Te)
          (0 - 1 * p.d_e * Te) u2 :=
        ((hasDerivAt_const u2
          (p.alpha_n * p.k_n * Tn * (C / (C + p.eta)) +
            p.alpha_e * Te * (C / (C + p.eta)))).fun_sub
          (((hasDerivAt_id u2).mul_const p.d_e).mul_const Te)).sub_const (p.gamma_e * C * Te)
      have hf3 : HasDerivAt (fun v : ℝ =>
            (1 - u1) * p.r_c * C * Real.log (p.C_max / C) - v * p.d_c * C - p.gamma_c * C * Te)
          (0 - 1 * p.d_c * C) u2 :=
        ((hasDerivAt_const u2 ((1 - u1) * p.r_c * C * Real.log (p.C_max / C))).fun_sub
          (((hasDerivAt_id u2).mul_const p.d_c).mul_const C)).sub_const (p.gamma_c * C * Te)
      have htot := ((hbase.fun_add (hf1.const_mul l1)).fun_add (hf2.const_mul l2)).fun_add
        (hf3.const_mul l3)
      refine htot.congr_deriv ?_
      ring
  · -- Unique unconstrained global minimizer
    intro u1 u2
    have hq := hquad u1 u2
    have hs1 : 0 ≤ (u1 - u1Star p C l3) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (u2 - u2Star p Tn Te C l1 l2 l3) ^ 2 := sq_nonneg _
    constructor
    · nlinarith
    · constructor
      · intro heq
        have hsum0 : (p.B1 / 2) * (u1 - u1Star p C l3) ^ 2 +
            (p.B2 / 2) * (u2 - u2Star p Tn Te C l1 l2 l3) ^ 2 = 0 := by linarith
        have h1 : (u1 - u1Star p C l3) ^ 2 = 0 := by nlinarith
        have h2 : (u2 - u2Star p Tn Te C l1 l2 l3) ^ 2 = 0 := by nlinarith
        exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
      · rintro ⟨rfl, rfl⟩
        rfl
  · -- Box-constrained Pontryagin projection global optimality
    intro a1 b1 a2 b2 hab1 hab2
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold clamp; exact le_min hab1 (le_max_left _ _)
    · unfold clamp; exact min_le_left _ _
    · unfold clamp; exact le_min hab2 (le_max_left _ _)
    · unfold clamp; exact min_le_left _ _
    · intro u1 u2 ha1 hb1 ha2 hb2
      have hq_u := hquad u1 u2
      have hq_hat := hquad (clamp a1 b1 (u1Star p C l3)) (clamp a2 b2 (u2Star p Tn Te C l1 l2 l3))
      have hg1 := quad_clamp_gap a1 b1 (u1Star p C l3) u1 hab1 ha1 hb1
      have hg2 := quad_clamp_gap a2 b2 (u2Star p Tn Te C l1 l2 l3) u2 hab2 ha2 hb2
      nlinarith
  · -- Terminal-time u1*(tf) > 0 for 0 < C < C_max
    intro hC_lt
    unfold u1Star
    have hratio : 1 < p.C_max / C := (one_lt_div hC).mpr hC_lt
    have hlog : 0 < Real.log (p.C_max / C) := Real.log_pos hratio
    exact div_pos (mul_pos (mul_pos (mul_pos hB3 hrc) hC) hlog) hB1
  · -- Terminal-time u2*(tf) switching threshold
    intro hTn
    unfold u2Star
    have hden : 0 < p.B3 * p.d_c := mul_pos hB3 hdc
    rw [div_pos_iff_of_pos_right hB2, div_lt_div_iff₀ hden hTn]
    constructor <;> intro h <;> nlinarith

theorem solution_autonomous_hamiltonian_conservation_and_cml_dynamics :
    TargetAutonomousHamiltonianConservationAndCMLDynamics := by
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Autonomous Pontryagin Hamiltonian conservation law: dH/dt = 0
    intro p hp Tn Te C l1 l2 l3 u1 u2 t d_u1 d_u2 hCt
      hTn hTe hC hl1 hl2 hl3 hu1 hu2 hu1_opt hu2_opt
    rcases hp with ⟨_, _, _, heta, _, _, _, _, _, hCm, _, _, hB1, hB2, _, _⟩
    have hC_ne : C t ≠ 0 := ne_of_gt hCt
    have hCm_ne : p.C_max ≠ 0 := ne_of_gt hCm
    have hden : C t + p.eta ≠ 0 := by linarith
    have hdiv_ne : p.C_max / C t ≠ 0 := ne_of_gt (div_pos hCm hCt)
    have hB1_ne : p.B1 ≠ 0 := ne_of_gt hB1
    have hB2_ne : p.B2 ≠ 0 := ne_of_gt hB2
    have hMM : HasDerivAt (fun s => C s / (C s + p.eta))
        ((fC p (Te t) (C t) (u1 t) (u2 t) * (C t + p.eta) -
          C t * fC p (Te t) (C t) (u1 t) (u2 t)) / (C t + p.eta) ^ 2) t :=
      hC.fun_div (hC.add_const p.eta) hden
    have hQ : HasDerivAt (fun s => p.C_max / C s)
        ((0 * C t - p.C_max * fC p (Te t) (C t) (u1 t) (u2 t)) / (C t) ^ 2) t :=
      (hasDerivAt_const t p.C_max).fun_div hC hC_ne
    have hLog : HasDerivAt (fun s => Real.log (p.C_max / C s))
        (((0 * C t - p.C_max * fC p (Te t) (C t) (u1 t) (u2 t)) / (C t) ^ 2) /
          (p.C_max / C t)) t :=
      hQ.log hdiv_ne
    have hf1 : HasDerivAt (fun s => fTn p (Tn s) (C s) (u2 s))
        (0 - ((d_u2 * p.d_n) * Tn t + (u2 t * p.d_n) * fTn p (Tn t) (C t) (u2 t)) -
          ((p.k_n * fTn p (Tn t) (C t) (u2 t)) * (C t / (C t + p.eta)) +
            (p.k_n * Tn t) *
              ((fC p (Te t) (C t) (u1 t) (u2 t) * (C t + p.eta) -
                C t * fC p (Te t) (C t) (u1 t) (u2 t)) / (C t + p.eta) ^ 2))) t := by
      unfold fTn
      exact ((hasDerivAt_const t p.s_n).fun_sub ((hu2.mul_const p.d_n).fun_mul hTn)).fun_sub
        ((hTn.const_mul p.k_n).fun_mul hMM)
    have hf2 : HasDerivAt (fun s => fTe p (Tn s) (Te s) (C s) (u2 s))
        (((p.alpha_n * p.k_n * fTn p (Tn t) (C t) (u2 t)) * (C t / (C t + p.eta)) +
            (p.alpha_n * p.k_n * Tn t) *
              ((fC p (Te t) (C t) (u1 t) (u2 t) * (C t + p.eta) -
                C t * fC p (Te t) (C t) (u1 t) (u2 t)) / (C t + p.eta) ^ 2)) +
          ((p.alpha_e * fTe p (Tn t) (Te t) (C t) (u2 t)) * (C t / (C t + p.eta)) +
            (p.alpha_e * Te t) *
              ((fC p (Te t) (C t) (u1 t) (u2 t) * (C t + p.eta) -
                C t * fC p (Te t) (C t) (u1 t) (u2 t)) / (C t + p.eta) ^ 2)) -
          ((d_u2 * p.d_e) * Te t + (u2 t * p.d_e) * fTe p (Tn t) (Te t) (C t) (u2 t)) -
          ((p.gamma_e * fC p (Te t) (C t) (u1 t) (u2 t)) * Te t +
            (p.gamma_e * C t) * fTe p (Tn t) (Te t) (C t) (u2 t))) t := by
      unfold fTe
      exact ((((hTn.const_mul (p.alpha_n * p.k_n)).fun_mul hMM).fun_add
        ((hTe.const_mul p.alpha_e).fun_mul hMM)).fun_sub
        ((hu2.mul_const p.d_e).fun_mul hTe)).fun_sub
        ((hC.const_mul p.gamma_e).fun_mul hTe)
    have hf3 : HasDerivAt (fun s => fC p (Te s) (C s) (u1 s) (u2 s))
        ((((((0 - d_u1) * p.r_c) * C t + ((1 - u1 t) * p.r_c) * fC p (Te t) (C t) (u1 t) (u2 t)) *
            Real.log (p.C_max / C t) +
          ((1 - u1 t) * p.r_c * C t) *
            (((0 * C t - p.C_max * fC p (Te t) (C t) (u1 t) (u2 t)) / (C t) ^ 2) /
              (p.C_max / C t))) -
          ((d_u2 * p.d_c) * C t + (u2 t * p.d_c) * fC p (Te t) (C t) (u1 t) (u2 t))) -
          ((p.gamma_c * fC p (Te t) (C t) (u1 t) (u2 t)) * Te t +
            (p.gamma_c * C t) * fTe p (Tn t) (Te t) (C t) (u2 t))) t := by
      unfold fC
      have h1u : HasDerivAt (fun s => 1 - u1 s) (0 - d_u1) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_sub hu1
      exact ((((h1u.mul_const p.r_c).fun_mul hC).fun_mul hLog).fun_sub
        ((hu2.mul_const p.d_c).fun_mul hC)).fun_sub
        ((hC.const_mul p.gamma_c).fun_mul hTe)
    have hu1sq : HasDerivAt (fun s => (p.B1 / 2) * (u1 s) ^ 2)
        ((p.B1 / 2) * (2 * u1 t ^ (2 - 1) * d_u1)) t :=
      (hu1.pow 2).const_mul (p.B1 / 2)
    have hu2sq : HasDerivAt (fun s => (p.B2 / 2) * (u2 s) ^ 2)
        ((p.B2 / 2) * (2 * u2 t ^ (2 - 1) * d_u2)) t :=
      (hu2.pow 2).const_mul (p.B2 / 2)
    have hH := (((((hC.fun_add hu1sq).fun_add hu2sq).fun_add (hl1.fun_mul hf1)).fun_add
      (hl2.fun_mul hf2)).fun_add (hl3.fun_mul hf3))
    unfold hamiltonian
    refine hH.congr_deriv ?_
    rw [hu1_opt, hu2_opt]
    unfold adj1 adj2 adj3 u1Star u2Star fTn fTe fC
    simp only [Nat.reduceSub, pow_one]
    field_simp [hC_ne, hCm_ne, hden, hB1_ne, hB2_ne]
    ring
  · -- (b) Untreated Gompertz growth derivatives, concavity & unique peak at C_max / e
    intro r_c C_max hrc hCm
    dsimp only
    have he_gt1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hCpeak_pos : 0 < C_max / Real.exp 1 := div_pos hCm he_pos
    have hCpeak_lt : C_max / Real.exp 1 < C_max := (div_lt_iff₀ he_pos).mpr (by nlinarith)
    refine ⟨hCpeak_pos, hCpeak_lt, ?_, ?_⟩
    · unfold gompertzGrowth
      have harg : C_max / (C_max / Real.exp 1) = Real.exp 1 := by
        field_simp [ne_of_gt hCm, ne_of_gt he_pos]
      rw [harg, Real.log_exp]
      ring
    · intro C hC
      have hC_ne : C ≠ 0 := ne_of_gt hC
      have hCm_ne : C_max ≠ 0 := ne_of_gt hCm
      have hdiv_ne : C_max / C ≠ 0 := ne_of_gt (div_pos hCm hC)
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold gompertzGrowth
        have hg := (hasDerivAt_gompertz_core C_max C hCm hC).const_mul r_c
        simpa [mul_assoc] using hg
      · have hquot : HasDerivAt (fun x : ℝ => C_max / x) ((0 * C - C_max * 1) / C ^ 2) C :=
          (hasDerivAt_const C C_max).fun_div (hasDerivAt_id C) hC_ne
        have hlog := (hquot.log hdiv_ne).sub_const 1
        have hmul := hlog.const_mul r_c
        refine hmul.congr_deriv ?_
        field_simp [hC_ne, hCm_ne]
        ring
      · unfold gompertzGrowth
        set u := C_max / (Real.exp 1 * C)
        have hu_pos : 0 < u := div_pos hCm (mul_pos he_pos hC)
        have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
        have hlog_eq : Real.log u = Real.log (C_max / C) - 1 := by
          have hrewrite : u = (C_max / C) / Real.exp 1 := by
            dsimp only [u]; field_simp [hC_ne, ne_of_gt he_pos]
          rw [hrewrite, Real.log_div hdiv_ne (ne_of_gt he_pos), Real.log_exp]
        have hbound : Real.log (C_max / C) ≤ C_max / (Real.exp 1 * C) := by
          dsimp only [u] at hlog_u hlog_eq
          linarith
        have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt (mul_pos hrc hC))
        have hrhs : r_c * C * (C_max / (Real.exp 1 * C)) = r_c * C_max / Real.exp 1 := by
          field_simp [hC_ne, ne_of_gt he_pos]
        linarith
      · unfold gompertzGrowth
        constructor
        · intro heq
          by_contra hne
          set u := C_max / (Real.exp 1 * C)
          have hu_pos : 0 < u := div_pos hCm (mul_pos he_pos hC)
          have hu_ne1 : u ≠ 1 := by
            intro h1
            apply hne
            dsimp only [u] at h1
            have h2 : C_max = Real.exp 1 * C := (div_eq_one_iff_eq (ne_of_gt (mul_pos he_pos hC))).mp h1
            field_simp [ne_of_gt he_pos]
            linarith
          have hlog_lt : Real.log u < u - 1 := Real.log_lt_sub_one_of_pos hu_pos hu_ne1
          have hlog_eq : Real.log u = Real.log (C_max / C) - 1 := by
            have hrewrite : u = (C_max / C) / Real.exp 1 := by
              dsimp only [u]; field_simp [hC_ne, ne_of_gt he_pos]
            rw [hrewrite, Real.log_div hdiv_ne (ne_of_gt he_pos), Real.log_exp]
          have hlt : Real.log (C_max / C) < C_max / (Real.exp 1 * C) := by
            dsimp only [u] at hlog_lt hlog_eq
            linarith
          have hmul := mul_lt_mul_of_pos_left hlt (mul_pos hrc hC)
          have hrhs : r_c * C * (C_max / (Real.exp 1 * C)) = r_c * C_max / Real.exp 1 := by
            field_simp [hC_ne, ne_of_gt he_pos]
          linarith
        · intro hCeq
          rw [hCeq]
          have harg : C_max / (C_max / Real.exp 1) = Real.exp 1 := by
            field_simp [hCm_ne, ne_of_gt he_pos]
          rw [harg, Real.log_exp]
          ring
  · -- (c) Biological boundary invariance & unique disease-free equilibrium
    intro p hp
    rcases hp with ⟨hsn, hdn, hkn, heta, han, _, hde, _, _, hCm, hdc, hgc, _, _, _, _⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro C u2
      unfold fTn
      exact ⟨by ring, by linarith⟩
    · intro Tn C u2 hTn hC
      unfold fTe
      have hden : 0 < C + p.eta := by linarith
      have hterm : 0 ≤ p.alpha_n * p.k_n * Tn * (C / (C + p.eta)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt han) (le_of_lt hkn)) hTn)
          (div_nonneg hC (le_of_lt hden))
      linarith
    · intro Te u1 u2 hTe hu2
      unfold fC
      rw [div_self (ne_of_gt hCm), Real.log_one]
      have h1 : 0 ≤ u2 * p.d_c * p.C_max :=
        mul_nonneg (mul_nonneg hu2 (le_of_lt hdc)) (le_of_lt hCm)
      have h2 : 0 ≤ p.gamma_c * p.C_max * Te :=
        mul_nonneg (mul_nonneg (le_of_lt hgc) (le_of_lt hCm)) hTe
      linarith
    · intro Te C u2 hC hTe hu2
      unfold fC
      have h1 : 0 ≤ u2 * p.d_c * C :=
        mul_nonneg (mul_nonneg hu2 (le_of_lt hdc)) (le_of_lt hC)
      have h2 : 0 ≤ p.gamma_c * C * Te :=
        mul_nonneg (mul_nonneg (le_of_lt hgc) (le_of_lt hC)) hTe
      linarith
    · intro Tn Te u2 hu2
      unfold fTn fTe
      simp only [zero_div, mul_zero, sub_zero, zero_add, add_zero]
      have hudn : 0 < u2 * p.d_n := mul_pos hu2 hdn
      have hude : 0 < u2 * p.d_e := mul_pos hu2 hde
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · field_simp [ne_of_gt hudn]
          linarith
        · have hmul : (u2 * p.d_e) * Te = 0 := by linarith
          exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hude)
      · rintro ⟨hTn, hTe⟩
        subst hTe
        refine ⟨?_, by ring⟩
        rw [hTn]
        field_simp [ne_of_gt hudn]
        ring

private lemma thresholdIndicator_intervalIntegrable (tf c : ℝ) (htf : 0 < tf) (u : ℝ → ℝ)
    (hu : ContinuousOn u (Set.Icc 0 tf)) :
    IntervalIntegrable (fun t => thresholdIndicator c (u t)) volume 0 tf := by
  have hsub : Continuous ((Set.Icc 0 tf).domRestrict u) :=
    continuousOn_iff_continuous_domRestrict.mp hu
  have hopen_sub : IsOpen (((Set.Icc 0 tf).domRestrict u) ⁻¹' Set.Ioi c) :=
    isOpen_Ioi.preimage hsub
  rw [isOpen_induced_iff] at hopen_sub
  rcases hopen_sub with ⟨U, hU_open, hU_eq⟩
  have hset_eq : Set.Icc 0 tf ∩ {t : ℝ | c < u t} = Set.Icc 0 tf ∩ U := by
    ext t
    constructor
    · rintro ⟨ht, hlt⟩
      have hmem : (⟨t, ht⟩ : Set.Icc 0 tf) ∈ ((Set.Icc 0 tf).domRestrict u) ⁻¹' Set.Ioi c := hlt
      rw [← hU_eq] at hmem
      exact ⟨ht, hmem⟩
    · rintro ⟨ht, hU⟩
      have hmem : (⟨t, ht⟩ : Set.Icc 0 tf) ∈ ((↑) : Set.Icc 0 tf → ℝ) ⁻¹' U := hU
      rw [hU_eq] at hmem
      exact ⟨ht, hmem⟩
  have hmeas : MeasurableSet (Set.Icc 0 tf ∩ {t : ℝ | c < u t}) := by
    rw [hset_eq]
    exact measurableSet_Icc.inter hU_open.measurableSet
  have hint : IntegrableOn ((Set.Icc 0 tf ∩ {t : ℝ | c < u t}).indicator (fun _ => (1 : ℝ)))
      (Set.Ioc 0 tf) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hmeas
  have hcongr : Set.EqOn ((Set.Icc 0 tf ∩ {t : ℝ | c < u t}).indicator (fun _ => (1 : ℝ)))
      (fun t => thresholdIndicator c (u t)) (Set.Ioc 0 tf) := by
    intro t ht
    have ht_icc : t ∈ Set.Icc 0 tf := Set.Ioc_subset_Icc_self ht
    dsimp only [thresholdIndicator]
    by_cases hlt : c < u t
    · have hmem : t ∈ Set.Icc 0 tf ∩ {x : ℝ | c < u x} := ⟨ht_icc, hlt⟩
      rw [Set.indicator_of_mem hmem, if_pos hlt]
    · have hnot : t ∉ Set.Icc 0 tf ∩ {x : ℝ | c < u x} := fun h => hlt h.2
      rw [Set.indicator_of_notMem hnot, if_neg hlt]
  have hint2 : IntegrableOn (fun t => thresholdIndicator c (u t)) (Set.Ioc 0 tf) volume :=
    hint.congr_fun hcongr measurableSet_Ioc
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt htf)).mpr hint2

theorem solution_toxicity_penalty_inequalities_and_constant_auc :
    TargetToxicityPenaltyInequalitiesAndConstantAUC := by
  have hpt : ∀ c u : ℝ, 0 < c → 0 ≤ u →
      c * thresholdIndicator c u ≤ u ∧ c ^ 2 * thresholdIndicator c u ≤ u ^ 2 := by
    intro c u hc hu
    unfold thresholdIndicator
    split_ifs with hlt
    · exact ⟨by linarith, by nlinarith⟩
    · exact ⟨by linarith, by nlinarith⟩
  refine ⟨hpt, ?_⟩
  intro tf u htf hu
  dsimp only
  set auc := ∫ t in (0 : ℝ)..tf, u t
  set meanDose := auc / tf
  have htf_ne : tf ≠ 0 := ne_of_gt htf
  have hle : (0 : ℝ) ≤ tf := le_of_lt htf
  have hi_u : IntervalIntegrable u volume 0 tf := hu.intervalIntegrable_of_Icc hle
  have hi_u2 : IntervalIntegrable (fun t => (u t) ^ 2) volume 0 tf :=
    (hu.pow 2).intervalIntegrable_of_Icc hle
  have hi_const : IntervalIntegrable (fun _ : ℝ => meanDose ^ 2) volume 0 tf :=
    intervalIntegrable_const
  have hi_lin : IntervalIntegrable (fun t => 2 * meanDose * u t) volume 0 tf :=
    hi_u.const_mul (2 * meanDose)
  have hgap : (∫ t in (0 : ℝ)..tf, (u t) ^ 2) - auc ^ 2 / tf =
      ∫ t in (0 : ℝ)..tf, (u t - meanDose) ^ 2 := by
    have hexp : (fun t => (u t - meanDose) ^ 2) =
        (fun t => ((u t) ^ 2 - 2 * meanDose * u t) + meanDose ^ 2) := by
      ext t; ring
    rw [hexp, intervalIntegral.integral_add (hi_u2.sub hi_lin) hi_const,
      intervalIntegral.integral_sub hi_u2 hi_lin,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul]
    dsimp only [meanDose, auc]
    field_simp [htf_ne]
    ring
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..tf, (u t - meanDose) ^ 2 :=
    intervalIntegral.integral_nonneg hle (fun _ _ => sq_nonneg _)
  refine ⟨hgap, by linarith, ?_, ?_⟩
  · -- Equality iff u is constant on [0, tf]
    constructor
    · intro heq
      have hzero : ∫ t in (0 : ℝ)..tf, (u t - meanDose) ^ 2 = 0 := by linarith
      intro t ht
      by_contra hne
      have hcont_sq : ContinuousOn (fun x => (u x - meanDose) ^ 2) (Set.Icc 0 tf) :=
        (hu.sub continuousOn_const).pow 2
      have hpos : 0 < ∫ x in (0 : ℝ)..tf, (u x - meanDose) ^ 2 :=
        intervalIntegral.integral_pos htf hcont_sq (fun _ _ => sq_nonneg _)
          ⟨t, ht, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
      linarith
    · intro hconst
      have hzero : ∫ t in (0 : ℝ)..tf, (u t - meanDose) ^ 2 = 0 := by
        have hcongr : ∫ t in (0 : ℝ)..tf, (u t - meanDose) ^ 2 = ∫ _ in (0 : ℝ)..tf, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hle] at ht
          rw [hconst t ht, sub_self, zero_pow (by norm_num)]
        rw [hcongr, intervalIntegral.integral_zero]
      linarith
  · -- Continuous-time Markov bounds on Eq. (14) threshold-exceedance time
    intro c hc hu_nn
    have hi_ind : IntervalIntegrable (fun t => thresholdIndicator c (u t)) volume 0 tf :=
      thresholdIndicator_intervalIntegrable tf c htf u hu
    constructor
    · have hmono : ∫ t in (0 : ℝ)..tf, c * thresholdIndicator c (u t) ≤
          ∫ t in (0 : ℝ)..tf, u t :=
        intervalIntegral.integral_mono_on hle (hi_ind.const_mul c) hi_u
          (fun t ht => (hpt c (u t) hc (hu_nn t ht)).1)
      rwa [intervalIntegral.integral_const_mul] at hmono
    · have hmono : ∫ t in (0 : ℝ)..tf, c ^ 2 * thresholdIndicator c (u t) ≤
          ∫ t in (0 : ℝ)..tf, (u t) ^ 2 :=
        intervalIntegral.integral_mono_on hle (hi_ind.const_mul (c ^ 2)) hi_u2
          (fun t ht => (hpt c (u t) hc (hu_nn t ht)).2)
      rwa [intervalIntegral.integral_const_mul] at hmono

/- PMC5847021 · Moore, Eqs. (1)–(14) and Table 1, existing global uniqueness branch · https://pmc.ncbi.nlm.nih.gov/articles/PMC5847021/ -/
open Filter Topology NNReal

theorem solution_horizon_gain (t a b c d e f g X Y U V : ℝ)
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (ha : t*a<1) (hd : t*d<1)
    (hx : X ≤ t*(a*X+b*U)) (hy : Y ≤ t*(c*X+d*Y+e*U)) (hv : V ≤ f*X+g*Y) :
    V ≤ sweepFactor t a b c d e f g * U := by
  have h1 : X ≤ stateFactor t a b * U := by
    rw [stateFactor,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr ha)]
    linarith
  have h2 : Y ≤ adjointFactor t a b c d e * U := by
    rw [adjointFactor,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hd)]
    linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg ht hc)]
  unfold sweepFactor
  linarith [mul_le_mul_of_nonneg_left h1 hf,mul_le_mul_of_nonneg_left h2 hg]

theorem solution_sweep_limit {α : Type} [MetricSpace α] [Nonempty α] [CompleteSpace α]
    (S : α → α) (t a b c d e f g : ℝ)
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (ha : t*a<1) (hd : t*d<1)
    (hn : 0 ≤ sweepFactor t a b c d e f g) (hk : sweepFactor t a b c d e f g < 1)
    (bounds : ∀ u v, ∃ X Y : ℝ, X ≤ t*(a*X+b*dist u v) ∧
      Y ≤ t*(c*X+d*Y+e*dist u v) ∧ dist (S u) (S v) ≤ f*X+g*Y) :
    ∃ z, S z=z ∧ (∀ y, S y=y → y=z) ∧
      (∀ x, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 z)) ∧
      (∀ x, dist x z ≤ dist x (S x) / (1-sweepFactor t a b c d e f g)) := by
  let K : ℝ≥0 := ⟨sweepFactor t a b c d e f g,hn⟩
  have hs : ContractingWith K S := by
    refine ⟨show K<1 from hk,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    obtain ⟨X,Y,hx,hy,hv⟩ := bounds x y
    exact solution_horizon_gain t a b c d e f g X Y _ _ ht hc hf hg ha hd hx hy hv
  exact ⟨ContractingWith.fixedPoint S hs,hs.fixedPoint_isFixedPt,fun _ hy =>
    hs.fixedPoint_unique hy,hs.tendsto_iterate_fixedPoint,hs.dist_fixedPoint_le⟩

theorem solution_pk_bound (k t : ℝ) (hk : 0 < k) (ht : 0 ≤ t) :
    0 ≤ (1-Real.exp (-k*t))/k ∧ (1-Real.exp (-k*t))/k ≤ t := by
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht))) hk.le
  · rw [div_le_iff₀ hk]
    linarith [Real.add_one_le_exp (-k*t)]

theorem solution_horizon_sharp (t a b c d e f g : ℝ)
    (ha : t*a<1) (hd : t*d<1) (h : 1 ≤ sweepFactor t a b c d e f g) :
    (∀ u v : ℝ, ∃ X Y : ℝ, X=t*(a*X+b*dist u v) ∧
      Y=t*(c*X+d*Y+e*dist u v) ∧ dist (id u) (id v) ≤ f*X+g*Y) ∧
      (id (0:ℝ)=0 ∧ id (1:ℝ)=1 ∧ (0:ℝ)≠1) := by
  refine ⟨?_,by norm_num⟩
  intro u v
  have h1 := (sub_pos.mpr ha).ne'
  have h2 := (sub_pos.mpr hd).ne'
  refine ⟨stateFactor t a b * dist u v,adjointFactor t a b c d e * dist u v,?_,?_,?_⟩
  · unfold stateFactor
    field_simp
    ring
  · unfold adjointFactor
    field_simp
    ring
  · change dist u v ≤ _
    unfold sweepFactor at h
    linarith [mul_le_mul_of_nonneg_right h (dist_nonneg (x:=u) (y:=v))]

theorem solution_mesh_projection {ι : Type} (I : Finset ι) (w x y : ι → ℝ)
    (a b E : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i=1)
    (he : 0 ≤ E) (hh : ∀ i ∈ I, |x i-y i| ≤ E) :
    |min b (max a (∑ i ∈ I, w i*x i)) - min b (max a (∑ i ∈ I, w i*y i))| ≤ E := by
  have h : |(∑ i ∈ I, w i*x i)-(∑ i ∈ I, w i*y i)| ≤ E := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ i ∈ I, w i * E := by
        refine Finset.sum_le_sum ?_
        intro i hi
        rw [← mul_sub, abs_mul,abs_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (hh i hi) (hw i hi)
      _ = E := by rw [← Finset.sum_mul,hs,one_mul]
  rw [abs_le] at h ⊢
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

theorem solution_saturation_bound (x y k : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 < k) :
    |x/(x+k)-y/(y+k)| ≤ |x-y|/k := by
  have he : x/(x+k)-y/(y+k)=(x-y)*k/((x+k)*(y+k)) := by
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_of_pos hk,
    abs_of_pos (by positivity : 0 < (x+k)*(y+k)),div_le_div_iff₀ (by positivity) hk,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hx hy,mul_nonneg hx hk.le, mul_nonneg hy hk.le]) (abs_nonneg _)

theorem solution_robust_limit {α : Type} [MetricSpace α] (S P : α → α)
    (K ε : ℝ) (hk : K < 1) (hu : ∀ u v, dist (S u) (S v) ≤ K * dist u v)
    (x y : α) (hx : S x=x) (hy : P y=y) (hd : dist (S y) (P y) ≤ ε) :
    dist x y ≤ ε/(1-K) := by
  rw [le_div_iff₀ (sub_pos.mpr hk)]
  have h := hu x y
  rw [hx] at h
  rw [hy] at hd
  linarith [dist_triangle x (S y) y]

end BioProblems.Proofs.OptimalControlDrugRegimen
