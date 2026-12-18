import BioProblems.Statements.TabuLearningTwoNeuronMultistability
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for Multistability and Circuit Implementation of a Tabu Learning Two-Neuron Model

Proves the complete analytical theory and published-errata audit of Doubla IS et al. (2021),
*Neural Computing & Applications* 33(21):14945–14973 (`PMC8199851`, DOI `10.1007/s00521-021-06130-3`):
1. `solution_activation_deriv_bounds_and_eq14_erratum`: exact derivative, odd/even symmetries,
   sharp global amplitude & slope bounds for Eq. (3), plus counterexample and exact discrepancy
   for the published Eq. (14) derivative sign error.
2. `solution_equilibrium_reduction_and_symmetry`: exact 4D-to-1D equilibrium reduction (Eqs. 7–10),
   antipodal equilibrium symmetry, and spatio-temporal half-period inversion symmetry of the full
   non-autonomous sinusoidal ODE (Eq. 4).
3. `solution_jacobian_charpoly_schur_and_eq13_erratum`: exact 4×4 Jacobian characteristic polynomial
   and Schur-complement factorization (Eqs. 11–13), exact discrepancy (`+156.8` at `P0, d1 = 0.196`)
   for the published Eq. (13) `alpha_1` sign error, exact decoupling at `g1 = 0`, and the exact
   identity `S'(x1) = -det(J) / (a2 c1 c2)`.
4. `solution_routh_hurwitz_quartic_and_stability_region`: elementary algebraic proof of the
   4th-degree complex Routh-Hurwitz theorem, instability criterion (`alpha_0 < 0 ⇒ ∃ λ > 0`),
   global benchmark Hurwitz stability region (`d1 ∈ [9/500, 1], g1 ≥ -1/1000, g2 ≤ 0`), exact
   origin pitchfork threshold `d1 = 1711 / 99000`, unstable `P_{3,4}` region, and proof that
   erroneous Eq. (14) slopes force `alpha_0 < 0`.
5. `solution_seven_equilibria_and_table2_stability_refutation`: IVT proof of ≥ 5 distinct
   equilibria at `d1 = 0.01 < 0.0283` (refuting Section 2.2's "three intersections" claim), IVT
   proof of all 7 distinct equilibria at `d1 = 0.196` (Table 2), proof that 4 of 7 (`P1, P2, P5, P6`)
   are strictly Hurwitz stable while 3 of 7 (`P0, P3, P4`) are unstable (directly refuting Table 2
   and Section 2.2's "all equilibria are unstable" claim), and proof that replacing `f'` with
   erroneous Eq. (14) manufactures spurious positive real eigenvalues at `P1, P2, P5, P6`.
6. `solution_nonautonomous_global_dissipativity`: global ultimate boundedness and explicit
   compact forward-invariant absorbing hyperrectangle for the non-autonomous sinusoidal 4D ODE (4).
7. `solution_analog_circuit_equivalence_and_eq16_errata`: exact chain-rule ODE equivalence of
   analog circuit Eq. (15) with Eq. (4) under `t = τ R C`, plus exact verification of the two
   factor-of-10 published arithmetic errors in Eq. (16) (`R9 = 100/3 kΩ ≠ 3.33 kΩ`,
   `f1 = 2 kHz ≠ 20 kHz`).
-/

namespace BioProblems.TabuLearningTwoNeuronMultistability

/-! ### Elementary exponential, calculus, and 4×4 determinant helpers -/

private lemma hasDerivAt_activation (eta sig x : ℝ) (hsig : sig ≠ 0) :
    HasDerivAt (activation eta sig) (activationDeriv eta sig x) x := by
  unfold activation activationDeriv
  have h1 : HasDerivAt (fun t : ℝ => eta * t) eta x := by
    simpa using (hasDerivAt_id x).const_mul eta
  have h2 : HasDerivAt (fun t : ℝ => eta * t / sig) (eta / sig) x := by
    simpa using h1.div_const sig
  have h3 : HasDerivAt (fun t : ℝ => (eta * t / sig) ^ 2)
      (2 * (eta * x / sig) ^ (2 - 1) * (eta / sig)) x :=
    h2.pow 2
  have h4 : HasDerivAt (fun t : ℝ => -((eta * t / sig) ^ 2))
      (-(2 * (eta * x / sig) ^ (2 - 1) * (eta / sig))) x :=
    h3.neg
  have h5 : HasDerivAt (fun t : ℝ => Real.exp (-((eta * t / sig) ^ 2)))
      (Real.exp (-((eta * x / sig) ^ 2)) * (-(2 * (eta * x / sig) ^ (2 - 1) * (eta / sig)))) x :=
    h4.exp
  have hmul : HasDerivAt (fun t : ℝ => (eta * t) * Real.exp (-((eta * t / sig) ^ 2)))
      (eta * Real.exp (-((eta * x / sig) ^ 2)) +
        (eta * x) * (Real.exp (-((eta * x / sig) ^ 2)) *
          (-(2 * (eta * x / sig) ^ (2 - 1) * (eta / sig))))) x :=
    h1.mul h5
  convert hmul using 1
  norm_num
  field_simp [hsig]
  ring

private lemma hasDerivAt_const_sub_id (c u : ℝ) :
    HasDerivAt (fun v : ℝ => c - v) (-1) u := by
  have h := (hasDerivAt_id u).const_sub c
  simpa using h

private lemma exp_neg_ge_poly (s : ℝ) (hs : 0 ≤ s) :
    1 - s + s ^ 2 / 2 - s ^ 3 / 6 ≤ Real.exp (-s) := by
  have h1 : ∀ t : ℝ, 1 - t ≤ Real.exp (-t) := fun t => by
    have := Real.add_one_le_exp (-t)
    linarith
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; norm_num
    · have hlt : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      let g : ℝ → ℝ := fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2)
      have hg : ∀ u : ℝ, HasDerivAt g (-Real.exp (-u) + 1 - u) u := by
        intro u
        have he : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-u)) u := by
          simpa using (hasDerivAt_id u).neg.exp
        have ha : HasDerivAt (fun v : ℝ => (1 : ℝ) - v) (-1) u := hasDerivAt_const_sub_id 1 u
        have hb : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
          have hpow : HasDerivAt (fun v : ℝ => v ^ 2 / 2) (((2 : ℕ) : ℝ) * u ^ (2 - 1) * 1 / 2) u :=
            ((hasDerivAt_id u).pow 2).div_const (2 : ℝ)
          convert hpow using 1
          norm_num
        have hp : HasDerivAt (fun v : ℝ => 1 - v + v ^ 2 / 2) (-1 + u) u := ha.add hb
        have hsub : HasDerivAt (fun v : ℝ => Real.exp (-v) - (1 - v + v ^ 2 / 2))
            (-Real.exp (-u) - (-1 + u)) u := he.sub hp
        convert hsub using 1; ring
      obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope g hlt
        (fun u _ => (hg u).continuousAt.continuousWithinAt)
        (fun u _ => (hg u).differentiableAt.differentiableWithinAt)
      rw [(hg c).deriv] at hc
      have hdg : -Real.exp (-c) + 1 - c ≤ 0 := by linarith [h1 c]
      have hgt0 : g t - g 0 ≤ 0 := by
        have hslope : (g t - g 0) / (t - 0) ≤ 0 := by linarith
        have := mul_nonpos_of_nonpos_of_nonneg hslope (le_of_lt hlt)
        have hne : t ≠ 0 := ne_of_gt hlt
        have hdiv : (g t - g 0) / (t - 0) * t = g t - g 0 := by field_simp [hne]; ring
        linarith
      simp only [g, neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, add_zero, sub_self] at hgt0
      linarith
  by_cases hs0 : s = 0
  · subst hs0; norm_num
  · have hlt : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    let g : ℝ → ℝ := fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
    have hg : ∀ u : ℝ, HasDerivAt g (-Real.exp (-u) + (1 - u + u ^ 2 / 2)) u := by
      intro u
      have he : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      have ha : HasDerivAt (fun v : ℝ => (1 : ℝ) - v) (-1) u := hasDerivAt_const_sub_id 1 u
      have hb : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
        have hpow : HasDerivAt (fun v : ℝ => v ^ 2 / 2) (((2 : ℕ) : ℝ) * u ^ (2 - 1) * 1 / 2) u :=
          ((hasDerivAt_id u).pow 2).div_const (2 : ℝ)
        convert hpow using 1; norm_num
      have hc' : HasDerivAt (fun v : ℝ => v ^ 3 / 6) (u ^ 2 / 2) u := by
        have hpow : HasDerivAt (fun v : ℝ => v ^ 3 / 6) (((3 : ℕ) : ℝ) * u ^ (3 - 1) * 1 / 6) u :=
          ((hasDerivAt_id u).pow 3).div_const (6 : ℝ)
        convert hpow using 1; norm_num; ring
      have hp : HasDerivAt (fun v : ℝ => 1 - v + v ^ 2 / 2 - v ^ 3 / 6)
          (-1 + u - u ^ 2 / 2) u := (ha.add hb).sub hc'
      have hsub : HasDerivAt (fun v : ℝ => Real.exp (-v) - (1 - v + v ^ 2 / 2 - v ^ 3 / 6))
          (-Real.exp (-u) - (-1 + u - u ^ 2 / 2)) u := he.sub hp
      convert hsub using 1; ring
    obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope g hlt
      (fun u _ => (hg u).continuousAt.continuousWithinAt)
      (fun u _ => (hg u).differentiableAt.differentiableWithinAt)
    rw [(hg c).deriv] at hc
    have hdg : 0 ≤ -Real.exp (-c) + (1 - c + c ^ 2 / 2) := by
      linarith [h2 c (le_of_lt hc_mem.1)]
    have hgt0 : 0 ≤ g s - g 0 := by
      have hslope : 0 ≤ (g s - g 0) / (s - 0) := by linarith
      have := mul_nonneg hslope (le_of_lt hlt)
      have hne : s ≠ 0 := ne_of_gt hlt
      have hdiv : (g s - g 0) / (s - 0) * s = g s - g 0 := by field_simp [hne]; ring
      linarith
    simp only [g, neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, add_zero, sub_self] at hgt0
    linarith

private lemma exp_neg_le_poly (s : ℝ) (hs : 0 ≤ s) :
    Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 := by
  by_cases hs0 : s = 0
  · subst hs0; norm_num
  · have hlt : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    let g : ℝ → ℝ := fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24)
    have hg : ∀ u : ℝ, HasDerivAt g (-Real.exp (-u) + (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) u := by
      intro u
      have he : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      have ha : HasDerivAt (fun v : ℝ => (1 : ℝ) - v) (-1) u := hasDerivAt_const_sub_id 1 u
      have hb : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
        have hpow : HasDerivAt (fun v : ℝ => v ^ 2 / 2) (((2 : ℕ) : ℝ) * u ^ (2 - 1) * 1 / 2) u :=
          ((hasDerivAt_id u).pow 2).div_const (2 : ℝ)
        convert hpow using 1; norm_num
      have hc' : HasDerivAt (fun v : ℝ => v ^ 3 / 6) (u ^ 2 / 2) u := by
        have hpow : HasDerivAt (fun v : ℝ => v ^ 3 / 6) (((3 : ℕ) : ℝ) * u ^ (3 - 1) * 1 / 6) u :=
          ((hasDerivAt_id u).pow 3).div_const (6 : ℝ)
        convert hpow using 1; norm_num; ring
      have hd' : HasDerivAt (fun v : ℝ => v ^ 4 / 24) (u ^ 3 / 6) u := by
        have hpow : HasDerivAt (fun v : ℝ => v ^ 4 / 24) (((4 : ℕ) : ℝ) * u ^ (4 - 1) * 1 / 24) u :=
          ((hasDerivAt_id u).pow 4).div_const (24 : ℝ)
        convert hpow using 1; norm_num; ring
      have hp : HasDerivAt (fun v : ℝ => 1 - v + v ^ 2 / 2 - v ^ 3 / 6 + v ^ 4 / 24)
          (-1 + u - u ^ 2 / 2 + u ^ 3 / 6) u := ((ha.add hb).sub hc').add hd'
      have hsub : HasDerivAt (fun v : ℝ => Real.exp (-v) -
          (1 - v + v ^ 2 / 2 - v ^ 3 / 6 + v ^ 4 / 24))
          (-Real.exp (-u) - (-1 + u - u ^ 2 / 2 + u ^ 3 / 6)) u := he.sub hp
      convert hsub using 1; ring
    obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope g hlt
      (fun u _ => (hg u).continuousAt.continuousWithinAt)
      (fun u _ => (hg u).differentiableAt.differentiableWithinAt)
    rw [(hg c).deriv] at hc
    have hdg : -Real.exp (-c) + (1 - c + c ^ 2 / 2 - c ^ 3 / 6) ≤ 0 := by
      linarith [exp_neg_ge_poly c (le_of_lt hc_mem.1)]
    have hgt0 : g s - g 0 ≤ 0 := by
      have hslope : (g s - g 0) / (s - 0) ≤ 0 := by linarith
      have := mul_nonpos_of_nonpos_of_nonneg hslope (le_of_lt hlt)
      have hne : s ≠ 0 := ne_of_gt hlt
      have hdiv : (g s - g 0) / (s - 0) * s = g s - g 0 := by field_simp [hne]; ring
      linarith
    simp only [g, neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, add_zero, sub_self] at hgt0
    linarith

private lemma exp_neg_ge_split (t : ℝ) (m : ℕ) (hm : 0 < m) (ht : 0 ≤ t)
    (hnonneg : 0 ≤ 1 - (t / m) + (t / m) ^ 2 / 2 - (t / m) ^ 3 / 6) :
    (1 - (t / m) + (t / m) ^ 2 / 2 - (t / m) ^ 3 / 6) ^ m ≤ Real.exp (-t) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hs : 0 ≤ t / m := div_nonneg ht (Nat.cast_nonneg m)
  have hbase : 1 - (t / m) + (t / m) ^ 2 / 2 - (t / m) ^ 3 / 6 ≤ Real.exp (-(t / m)) :=
    exp_neg_ge_poly (t / m) hs
  calc (1 - (t / m) + (t / m) ^ 2 / 2 - (t / m) ^ 3 / 6) ^ m
      ≤ (Real.exp (-(t / m))) ^ m := pow_le_pow_left₀ hnonneg hbase m
    _ = Real.exp ((m : ℝ) * (-(t / m))) := (Real.exp_nat_mul _ m).symm
    _ = Real.exp (-t) := by congr 1; field_simp [hm_ne]

private lemma exp_neg_le_split (t : ℝ) (m : ℕ) (hm : 0 < m) (ht : 0 ≤ t) :
    Real.exp (-t) ≤ (1 - (t / m) + (t / m) ^ 2 / 2 - (t / m) ^ 3 / 6 + (t / m) ^ 4 / 24) ^ m := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hs : 0 ≤ t / m := div_nonneg ht (Nat.cast_nonneg m)
  have hbase : Real.exp (-(t / m)) ≤
      1 - (t / m) + (t / m) ^ 2 / 2 - (t / m) ^ 3 / 6 + (t / m) ^ 4 / 24 :=
    exp_neg_le_poly (t / m) hs
  calc Real.exp (-t)
      = Real.exp ((m : ℝ) * (-(t / m))) := by congr 1; field_simp [hm_ne]
    _ = (Real.exp (-(t / m))) ^ m := Real.exp_nat_mul _ m
    _ ≤ (1 - (t / m) + (t / m) ^ 2 / 2 - (t / m) ^ 3 / 6 + (t / m) ^ 4 / 24) ^ m :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hbase m

private lemma exp_neg_le_inv_two_pow (t : ℝ) (n : ℕ) (hn : (n : ℝ) ≤ t) :
    Real.exp (-t) ≤ (1 : ℝ) / (2 : ℝ) ^ n := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2e n
      _ = Real.exp ((n : ℝ) * 1) := (Real.exp_nat_mul 1 n).symm
      _ = Real.exp (n : ℝ) := by rw [mul_one]
  have hle : (2 : ℝ) ^ n ≤ Real.exp t := le_trans hpow (Real.exp_le_exp.mpr hn)
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [one_div]
  exact inv_anti₀ hpos hle

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  have h2 : (Fin.castSucc 2 : Fin 4) = 2 := rfl
  simp only [h3, h2]
  norm_num
  ring

/-! ### Solution 1: Compound activation function (Eq. 3) & Eq. (14) published erratum -/

/-- Solution 1 (Eqs. 3 & 14):
    Establishes the exact derivative, odd/even symmetries, sharp global amplitude bound
    `|f(x)| ≤ sig / sqrt(2 e)`, sharp global slope bounds `-2 eta exp(-3/2) ≤ f'(x) ≤ eta`
    (with exact attainment), and formally proves Published Erratum #1 in Eq. (14):
    `paperActivationDeriv` differs from `f'(x)` by `+4 eta (eta x / sig)^2 exp(-(eta x / sig)^2) > 0`
    for all `x ≠ 0`, remains strictly positive everywhere on `ℝ` whereas `f'(x) < 0` for
    `|x| > sig / (sqrt 2 * eta)`, with explicit counterexample at `x = sig / eta`. -/
theorem solution_activation_deriv_bounds_and_eq14_erratum
    (eta sig : ℝ) (heta : 0 < eta) (hsig : 0 < sig) :
    (∀ x : ℝ, HasDerivAt (activation eta sig) (activationDeriv eta sig x) x) ∧
    (∀ x : ℝ, activation eta sig (-x) = -activation eta sig x ∧
      activationDeriv eta sig (-x) = activationDeriv eta sig x) ∧
    (∀ x : ℝ, |activation eta sig x| ≤ sig / Real.sqrt (2 * Real.exp 1)) ∧
    activation eta sig (sig / (Real.sqrt 2 * eta)) = sig / Real.sqrt (2 * Real.exp 1) ∧
    (∀ x : ℝ, -2 * eta * Real.exp (-(3 / 2 : ℝ)) ≤ activationDeriv eta sig x ∧
      activationDeriv eta sig x ≤ eta) ∧
    activationDeriv eta sig 0 = eta ∧
    activationDeriv eta sig (Real.sqrt (3 / 2) * sig / eta) = -2 * eta * Real.exp (-(3 / 2 : ℝ)) ∧
    (∀ x : ℝ, paperActivationDeriv eta sig x - activationDeriv eta sig x =
      4 * eta * (eta * x / sig) ^ 2 * Real.exp (-((eta * x / sig) ^ 2))) ∧
    (∀ x : ℝ, 0 < paperActivationDeriv eta sig x) ∧
    (∀ x : ℝ, x ≠ 0 → activationDeriv eta sig x < paperActivationDeriv eta sig x) ∧
    (activationDeriv eta sig (sig / eta) = -eta * Real.exp (-1) ∧
      activationDeriv eta sig (sig / eta) < 0 ∧
      0 < paperActivationDeriv eta sig (sig / eta) ∧
      paperActivationDeriv eta sig (sig / eta) = 3 * eta * Real.exp (-1)) := by
  have heta_ne : eta ≠ 0 := ne_of_gt heta
  have hsig_ne : sig ≠ 0 := ne_of_gt hsig
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact hasDerivAt_activation eta sig x hsig_ne
  · intro x
    simp only [activation, activationDeriv]
    have hsq : (eta * -x / sig) ^ 2 = (eta * x / sig) ^ 2 := by ring
    rw [hsq]
    constructor <;> ring
  · intro x
    unfold activation
    set u := eta * x / sig
    have hu_eq : eta * x = sig * u := by simp only [u]; field_simp [hsig_ne]
    rw [hu_eq, mul_assoc, abs_mul, abs_of_pos hsig, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsq_bound : (|u| * Real.exp (-(u ^ 2))) ^ 2 ≤ (1 / Real.sqrt (2 * Real.exp 1)) ^ 2 := by
      have h2e : 0 < 2 * Real.exp 1 := by positivity
      have hrhs : (1 / Real.sqrt (2 * Real.exp 1)) ^ 2 = 1 / (2 * Real.exp 1) := by
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt h2e)]
      rw [hrhs]
      have hkey : 2 * u ^ 2 ≤ Real.exp (2 * u ^ 2 - 1) := by
        linarith [Real.add_one_le_exp (2 * u ^ 2 - 1)]
      have hexp_mul : Real.exp (2 * u ^ 2 - 1) = Real.exp (2 * u ^ 2) * Real.exp (-1) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      rw [hexp_mul, Real.exp_neg] at hkey
      have hstep : 2 * u ^ 2 * Real.exp (-(2 * u ^ 2)) ≤ (Real.exp 1)⁻¹ := by
        have hp : 0 < Real.exp (-(2 * u ^ 2)) := Real.exp_pos _
        have hm := mul_le_mul_of_nonneg_right hkey (le_of_lt hp)
        have hcancel : Real.exp (2 * u ^ 2) * (Real.exp 1)⁻¹ * Real.exp (-(2 * u ^ 2)) =
            (Real.exp 1)⁻¹ := by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        linarith
      have hsq_lhs : (|u| * Real.exp (-(u ^ 2))) ^ 2 = u ^ 2 * Real.exp (-(2 * u ^ 2)) := by
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
        congr 2; ring
      rw [hsq_lhs, one_div, mul_inv]
      linarith
    have hnonneg : 0 ≤ 1 / Real.sqrt (2 * Real.exp 1) := by positivity
    have habs_le : |u| * Real.exp (-(u ^ 2)) ≤ 1 / Real.sqrt (2 * Real.exp 1) := by
      nlinarith [mul_nonneg (abs_nonneg u) (le_of_lt (Real.exp_pos (-(u ^ 2)))), hsq_bound, hnonneg]
    calc sig * (|u| * Real.exp (-(u ^ 2)))
        ≤ sig * (1 / Real.sqrt (2 * Real.exp 1)) := mul_le_mul_of_nonneg_left habs_le (le_of_lt hsig)
      _ = sig / Real.sqrt (2 * Real.exp 1) := by ring
  · unfold activation
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hu : eta * (sig / (Real.sqrt 2 * eta)) / sig = 1 / Real.sqrt 2 := by
      field_simp [heta_ne, hsig_ne, hsqrt2_ne]
    rw [hu]
    have hu2 : -((1 / Real.sqrt 2) ^ 2) = -(1 / 2 : ℝ) := by
      rw [div_pow, one_pow, hsq2]
    rw [hu2]
    have hexp_half : Real.exp (-(1 / 2 : ℝ)) = 1 / Real.sqrt (Real.exp 1) := by
      rw [one_div (Real.sqrt (Real.exp 1))]
      apply eq_inv_of_mul_eq_one_left
      have hpos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
      have hsq_prod : (Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (Real.exp 1)) ^ 2 = 1 := by
        rw [mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt (le_of_lt (Real.exp_pos 1))]
        rw [← Real.exp_add]
        norm_num
      have hprod_pos : 0 < Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (Real.exp 1) := by positivity
      nlinarith [sq_nonneg (Real.exp (-(1 / 2 : ℝ)) * Real.sqrt (Real.exp 1) - 1)]
    rw [hexp_half, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [heta_ne, hsqrt2_ne, ne_of_gt (Real.sqrt_pos.mpr (Real.exp_pos 1))]
  · intro x
    unfold activationDeriv
    set u := eta * x / sig
    constructor
    · have hkey : u ^ 2 - 1 / 2 ≤ Real.exp (u ^ 2 - 3 / 2) := by
        linarith [Real.add_one_le_exp (u ^ 2 - 3 / 2)]
      have hsplit : Real.exp (u ^ 2 - 3 / 2) = Real.exp (u ^ 2) * Real.exp (-(3 / 2 : ℝ)) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      rw [hsplit] at hkey
      have hm := mul_le_mul_of_nonneg_right hkey (le_of_lt (Real.exp_pos (-(u ^ 2))))
      have hcancel : Real.exp (u ^ 2) * Real.exp (-(3 / 2 : ℝ)) * Real.exp (-(u ^ 2)) =
          Real.exp (-(3 / 2 : ℝ)) := by
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [hcancel] at hm
      have h2 : (2 * u ^ 2 - 1) * Real.exp (-(u ^ 2)) ≤ 2 * Real.exp (-(3 / 2 : ℝ)) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt heta)
      linarith
    · have hkey : 1 - 2 * u ^ 2 ≤ Real.exp (u ^ 2) := by
        have := Real.add_one_le_exp (u ^ 2)
        nlinarith [sq_nonneg u]
      have hm := mul_le_mul_of_nonneg_right hkey (le_of_lt (Real.exp_pos (-(u ^ 2))))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
      have h3 := mul_le_mul_of_nonneg_left hm (le_of_lt heta)
      linarith
  · simp [activationDeriv]
  · unfold activationDeriv
    have hsq32 : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have hu : eta * (Real.sqrt (3 / 2) * sig / eta) / sig = Real.sqrt (3 / 2) := by
      field_simp [heta_ne, hsig_ne]
    rw [hu, hsq32]
    ring
  · intro x
    unfold paperActivationDeriv activationDeriv
    ring
  · intro x
    unfold paperActivationDeriv
    have h1 : 0 < eta + 2 * eta * (eta * x / sig) ^ 2 := by positivity
    exact mul_pos h1 (Real.exp_pos _)
  · intro x hx
    have hdiff : paperActivationDeriv eta sig x - activationDeriv eta sig x =
        4 * eta * (eta * x / sig) ^ 2 * Real.exp (-((eta * x / sig) ^ 2)) := by
      unfold paperActivationDeriv activationDeriv; ring
    have hpos : 0 < 4 * eta * (eta * x / sig) ^ 2 * Real.exp (-((eta * x / sig) ^ 2)) := by
      have hu : eta * x / sig ≠ 0 := div_ne_zero (mul_ne_zero heta_ne hx) hsig_ne
      have hu2 : 0 < (eta * x / sig) ^ 2 := sq_pos_of_ne_zero hu
      positivity
    linarith
  · unfold activationDeriv paperActivationDeriv
    have hu : eta * (sig / eta) / sig = 1 := by field_simp [heta_ne, hsig_ne]
    rw [hu]
    have h1 : (eta - 2 * eta * 1 ^ 2) * Real.exp (-(1 ^ 2)) = -eta * Real.exp (-1) := by ring
    have h2 : (eta + 2 * eta * 1 ^ 2) * Real.exp (-(1 ^ 2)) = 3 * eta * Real.exp (-1) := by ring
    rw [h1, h2]
    refine ⟨rfl, ?_, ?_, rfl⟩
    · have : 0 < eta * Real.exp (-1) := mul_pos heta (Real.exp_pos _)
      linarith
    · positivity

/-! ### Solution 2: Equilibrium reduction (Eqs. 7–10) & spatio-temporal inversion symmetry -/

/-- Solution 2 (Eqs. 4, 7–10):
    (1) Proves the exact equivalence between the 4D autonomous equilibrium system (Eq. 7) and the
        1D reduced equation `eqCurveS P x1 = 0` paired with Eq. (8) whenever `b12 ≠ 0`.
    (2) Proves odd symmetry `eqX2 P (-x1) = -eqX2 P x1`, `eqCurveS P (-x1) = -eqCurveS P x1`,
        origin equilibrium `P_0 = (0,0,0,0)`, and antipodal equilibrium pairing `P ↦ -P`.
    (3) Proves exact spatio-temporal half-period inversion symmetry
        `(x1, x2, y1, y2)(τ) ↦ (-x1, -x2, -y1, -y2)(τ + 1 / (2 F1))`
        for the full non-autonomous sinusoidal 4D TLTN ODE (Eq. 4) with `I1(τ) = Im sin(2π F1 τ)`. -/
theorem solution_equilibrium_reduction_and_symmetry
    (P : TLTNParams) (hb12 : P.b12 ≠ 0) :
    (∀ x1 x2 y1 y2 : ℝ,
      IsEquilibrium P x1 x2 y1 y2 ↔
        (x2 = eqX2 P x1 ∧ y1 = eqY1 P x1 ∧ y2 = eqY2 P x2 ∧ eqCurveS P x1 = 0)) ∧
    (∀ x1 : ℝ, eqX2 P (-x1) = -eqX2 P x1 ∧ eqCurveS P (-x1) = -eqCurveS P x1) ∧
    IsEquilibrium P 0 0 0 0 ∧
    (∀ x1 x2 y1 y2 : ℝ, IsEquilibrium P x1 x2 y1 y2 →
      IsEquilibrium P (-x1) (-x2) (-y1) (-y2)) ∧
    (∀ (Im F1 : ℝ), F1 ≠ 0 → ∀ (x1 x2 y1 y2 : ℝ → ℝ),
      (∀ τ : ℝ,
        HasDerivAt x1 (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
          (x1 τ) (x2 τ) (y1 τ) (y2 τ)).1 τ ∧
        HasDerivAt x2 (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
          (x1 τ) (x2 τ) (y1 τ) (y2 τ)).2.1 τ ∧
        HasDerivAt y1 (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
          (x1 τ) (x2 τ) (y1 τ) (y2 τ)).2.2.1 τ ∧
        HasDerivAt y2 (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
          (x1 τ) (x2 τ) (y1 τ) (y2 τ)).2.2.2 τ) →
      let T2 := 1 / (2 * F1)
      let x1' := fun τ => -x1 (τ + T2)
      let x2' := fun τ => -x2 (τ + T2)
      let y1' := fun τ => -y1 (τ + T2)
      let y2' := fun τ => -y2 (τ + T2)
      ∀ τ : ℝ,
        HasDerivAt x1' (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
          (x1' τ) (x2' τ) (y1' τ) (y2' τ)).1 τ ∧
        HasDerivAt x2' (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
          (x1' τ) (x2' τ) (y1' τ) (y2' τ)).2.1 τ ∧
        HasDerivAt y1' (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
          (x1' τ) (x2' τ) (y1' τ) (y2' τ)).2.2.1 τ ∧
        HasDerivAt y2' (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
          (x1' τ) (x2' τ) (y1' τ) (y2' τ)).2.2.2 τ) := by
  have ha2 : P.a2 ≠ 0 := ne_of_gt P.ha2
  have hc1 : P.c1 ≠ 0 := ne_of_gt P.hc1
  have hc2 : P.c2 ≠ 0 := ne_of_gt P.hc2
  have hodd : ∀ u : ℝ, activation P.eta P.sig (-u) = -activation P.eta P.sig u := by
    intro u; simp only [activation]
    have hsq : (P.eta * -u / P.sig) ^ 2 = (P.eta * u / P.sig) ^ 2 := by ring
    rw [hsq]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x1 x2 y1 y2
    unfold IsEquilibrium tltnRhs eqY1 eqY2 eqCurveS
    simp only [Prod.mk.injEq, add_zero]
    set f1 := activation P.eta P.sig x1
    set f2 := activation P.eta P.sig x2
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hy1 : y1 = -(P.d1 / P.c1) * f1 := by
        have : P.c1 * y1 = -P.d1 * f1 := by linarith
        field_simp [hc1]; linarith
      have hy2 : y2 = -(P.d2 / P.c2) * f2 := by
        have : P.c2 * y2 = -P.d2 * f2 := by linarith
        field_simp [hc2]; linarith
      have hx2 : x2 = eqX2 P x1 := by
        unfold eqX2
        rw [hy1] at h1
        rw [hy2] at h2
        have hcomb : P.b12 * (-P.a2 * x2 + P.b21 * f1 + P.b22 * f2 + -(P.d2 / P.c2) * f2) -
            (P.b22 - P.d2 / P.c2) * (-P.a1 * x1 + P.b11 * f1 + P.b12 * f2 + -(P.d1 / P.c1) * f1) = 0 := by
          rw [h2, h1]; ring
        field_simp [ha2, hb12, hc1, hc2] at hcomb ⊢
        linarith
      refine ⟨hx2, hy1, hy2, ?_⟩
      rw [← hx2]
      rw [hy1] at h1
      linarith
    · rintro ⟨hx2, hy1, hy2, hS⟩
      rw [← hx2] at hS
      have h1 : -P.a1 * x1 + P.b11 * f1 + P.b12 * f2 + y1 = 0 := by
        rw [hy1]; linarith
      have h3 : -P.c1 * y1 - P.d1 * f1 = 0 := by
        rw [hy1]; field_simp [hc1]; ring
      have h4 : -P.c2 * y2 - P.d2 * f2 = 0 := by
        rw [hy2]; field_simp [hc2]; ring
      have h2 : -P.a2 * x2 + P.b21 * f1 + P.b22 * f2 + y2 = 0 := by
        have hid : -P.a2 * x2 + P.b21 * f1 + P.b22 * f2 + y2 =
            ((P.b22 - P.d2 / P.c2) / P.b12) *
              (-P.a1 * x1 + P.b11 * f1 + P.b12 * f2 - P.d1 / P.c1 * f1) := by
          rw [hx2, hy2]
          unfold eqX2
          field_simp [ha2, hb12, hc1, hc2]
          ring
        rw [hid, hS, mul_zero]
      exact ⟨h1, h2, h3, h4⟩
  · intro x1
    have hx2_odd : eqX2 P (-x1) = -eqX2 P x1 := by
      unfold eqX2
      rw [hodd x1]
      ring
    refine ⟨hx2_odd, ?_⟩
    unfold eqCurveS
    rw [hodd x1, hx2_odd, hodd (eqX2 P x1)]
    ring
  · simp [IsEquilibrium, tltnRhs, activation]
  · intro x1 x2 y1 y2 heq
    unfold IsEquilibrium tltnRhs at heq ⊢
    simp only [Prod.mk.injEq, add_zero] at heq ⊢
    rw [hodd x1, hodd x2]
    rcases heq with ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro Im F1 hF1 x1 x2 y1 y2 hsol T2 x1' x2' y1' y2' τ
    have hshift : HasDerivAt (fun t : ℝ => t + T2) 1 τ := by
      simpa using (hasDerivAt_id τ).add_const T2
    have hsin : Real.sin (2 * Real.pi * F1 * (τ + T2)) = -Real.sin (2 * Real.pi * F1 * τ) := by
      have hang : 2 * Real.pi * F1 * (τ + T2) = 2 * Real.pi * F1 * τ + Real.pi := by
        simp only [T2]; field_simp [hF1]
      rw [hang, Real.sin_add_pi]
    rcases hsol (τ + T2) with ⟨hd1, hd2, hd3, hd4⟩
    have hc1' : HasDerivAt x1' (-(tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * (τ + T2))) 0
        (x1 (τ + T2)) (x2 (τ + T2)) (y1 (τ + T2)) (y2 (τ + T2))).1) τ := by
      have h1 : HasDerivAt (fun t : ℝ => x1 (t + T2))
          ((tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * (τ + T2))) 0
            (x1 (τ + T2)) (x2 (τ + T2)) (y1 (τ + T2)) (y2 (τ + T2))).1 * 1) τ :=
        hd1.comp τ hshift
      rw [mul_one] at h1
      exact h1.neg
    have hc2' : HasDerivAt x2' (-(tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * (τ + T2))) 0
        (x1 (τ + T2)) (x2 (τ + T2)) (y1 (τ + T2)) (y2 (τ + T2))).2.1) τ := by
      have h2 : HasDerivAt (fun t : ℝ => x2 (t + T2))
          ((tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * (τ + T2))) 0
            (x1 (τ + T2)) (x2 (τ + T2)) (y1 (τ + T2)) (y2 (τ + T2))).2.1 * 1) τ :=
        hd2.comp τ hshift
      rw [mul_one] at h2
      exact h2.neg
    have hc3' : HasDerivAt y1' (-(tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * (τ + T2))) 0
        (x1 (τ + T2)) (x2 (τ + T2)) (y1 (τ + T2)) (y2 (τ + T2))).2.2.1) τ := by
      have h3 : HasDerivAt (fun t : ℝ => y1 (t + T2))
          ((tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * (τ + T2))) 0
            (x1 (τ + T2)) (x2 (τ + T2)) (y1 (τ + T2)) (y2 (τ + T2))).2.2.1 * 1) τ :=
        hd3.comp τ hshift
      rw [mul_one] at h3
      exact h3.neg
    have hc4' : HasDerivAt y2' (-(tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * (τ + T2))) 0
        (x1 (τ + T2)) (x2 (τ + T2)) (y1 (τ + T2)) (y2 (τ + T2))).2.2.2) τ := by
      have h4 : HasDerivAt (fun t : ℝ => y2 (t + T2))
          ((tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * (τ + T2))) 0
            (x1 (τ + T2)) (x2 (τ + T2)) (y1 (τ + T2)) (y2 (τ + T2))).2.2.2 * 1) τ :=
        hd4.comp τ hshift
      rw [mul_one] at h4
      exact h4.neg
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert hc1' using 1
      simp only [tltnRhs, x1', x2', y1', y2', hodd, hsin]; ring
    · convert hc2' using 1
      simp only [tltnRhs, x1', x2', y1', y2', hodd]; ring
    · convert hc3' using 1
      simp only [tltnRhs, x1', x2', y1', y2', hodd]; ring
    · convert hc4' using 1
      simp only [tltnRhs, x1', x2', y1', y2', hodd]; ring

/-! ### Solution 3: Jacobian characteristic polynomial, Schur factorization, Eq. (13) erratum & `S'(x1)` identity -/

/-- Solution 3 (Eqs. 11–13):
    (1) Proves `det(J - λ I_4)` equals both the exact Schur-complement factorization and the
        expanded monic quartic `charPolyReal (charAlpha3 ...) (charAlpha2 ...) (charAlpha1 ...) (charAlpha0 ...) λ`.
    (2) Proves **Published Erratum #2 (Eq. 13 `alpha_1` sign error)**:
        `paperAlpha1 P g1 g2 - charAlpha1 P g1 g2 = 2 * P.b22 * P.d1 * g1 * g2`, with concrete
        benchmark counterexample `= 784 / 5 = 156.8 ≠ 0` at `P0, d1 = 0.196`.
    (3) Proves exact decoupling at `g1 = 0`:
        `det(J(0, g2) - λ I_4) = (λ + a1)(λ + c1)[(λ + a2 - b22 g2)(λ + c2) + d2 g2]`.
    (4) Proves the exact equilibrium-slope / Jacobian-determinant identity:
        `HasDerivAt (eqCurveS P) (-(tltnJacobian P g1 g2).det / (P.a2 * P.c1 * P.c2)) x1`. -/
theorem solution_jacobian_charpoly_schur_and_eq13_erratum
    (P : TLTNParams) (g1 g2 lam : ℝ) :
    (tltnJacobian P g1 g2 - lam • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
      ((lam + P.a1 - P.b11 * g1) * (lam + P.c1) + P.d1 * g1) *
      ((lam + P.a2 - P.b22 * g2) * (lam + P.c2) + P.d2 * g2) -
      P.b12 * P.b21 * g1 * g2 * (lam + P.c1) * (lam + P.c2) ∧
    (tltnJacobian P g1 g2 - lam • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
      charPolyReal (charAlpha3 P g1 g2) (charAlpha2 P g1 g2)
        (charAlpha1 P g1 g2) (charAlpha0 P g1 g2) lam ∧
    (tltnJacobian P g1 g2).det = charAlpha0 P g1 g2 ∧
    paperAlpha1 P g1 g2 - charAlpha1 P g1 g2 = 2 * P.b22 * P.d1 * g1 * g2 ∧
    paperAlpha1 sampleParams 10 10 - charAlpha1 sampleParams 10 10 = 784 / 5 ∧
    (tltnJacobian P 0 g2 - lam • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
      (lam + P.a1) * (lam + P.c1) * ((lam + P.a2 - P.b22 * g2) * (lam + P.c2) + P.d2 * g2) ∧
    (P.b12 ≠ 0 → ∀ x1 : ℝ,
      let g1x := activationDeriv P.eta P.sig x1
      let g2x := activationDeriv P.eta P.sig (eqX2 P x1)
      HasDerivAt (eqCurveS P) (-(tltnJacobian P g1x g2x).det / (P.a2 * P.c1 * P.c2)) x1) := by
  have hdet_schur : ∀ u1 u2 l : ℝ,
      (tltnJacobian P u1 u2 - l • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
      ((l + P.a1 - P.b11 * u1) * (l + P.c1) + P.d1 * u1) *
      ((l + P.a2 - P.b22 * u2) * (l + P.c2) + P.d2 * u2) -
      P.b12 * P.b21 * u1 * u2 * (l + P.c1) * (l + P.c2) := by
    intro u1 u2 l
    rw [det_fin_four]
    simp only [tltnJacobian, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  have hschur_poly :
      ((lam + P.a1 - P.b11 * g1) * (lam + P.c1) + P.d1 * g1) *
      ((lam + P.a2 - P.b22 * g2) * (lam + P.c2) + P.d2 * g2) -
      P.b12 * P.b21 * g1 * g2 * (lam + P.c1) * (lam + P.c2) =
      charPolyReal (charAlpha3 P g1 g2) (charAlpha2 P g1 g2)
        (charAlpha1 P g1 g2) (charAlpha0 P g1 g2) lam := by
    unfold charPolyReal charAlpha3 charAlpha2 charAlpha1 charAlpha0
    ring
  have hdet0 : ∀ u1 u2 : ℝ, (tltnJacobian P u1 u2).det = charAlpha0 P u1 u2 := by
    intro u1 u2
    have h := hdet_schur u1 u2 0
    simp only [zero_smul, sub_zero] at h
    rw [h]
    unfold charAlpha0
    ring
  refine ⟨hdet_schur g1 g2 lam, (hdet_schur g1 g2 lam).trans hschur_poly, hdet0 g1 g2, ?_, ?_, ?_, ?_⟩
  · unfold paperAlpha1 charAlpha1; ring
  · simp only [paperAlpha1, charAlpha1, sampleParams, paperParams]; norm_num
  · rw [hdet_schur 0 g2 lam]; ring
  · intro hb12 x1
    dsimp only
    have ha2 : P.a2 ≠ 0 := ne_of_gt P.ha2
    have hc1 : P.c1 ≠ 0 := ne_of_gt P.hc1
    have hc2 : P.c2 ≠ 0 := ne_of_gt P.hc2
    have hsig_ne : P.sig ≠ 0 := ne_of_gt P.hsig
    have hf1 : HasDerivAt (activation P.eta P.sig) (activationDeriv P.eta P.sig x1) x1 :=
      hasDerivAt_activation P.eta P.sig x1 hsig_ne
    have hx2_deriv : HasDerivAt (eqX2 P)
        ((P.a1 / (P.a2 * P.b12)) * (P.b22 - P.d2 / P.c2) -
          (activationDeriv P.eta P.sig x1 / (P.a2 * P.b12)) *
            ((P.b11 - P.d1 / P.c1) * (P.b22 - P.d2 / P.c2) - P.b12 * P.b21)) x1 := by
      unfold eqX2
      have ha : HasDerivAt (fun t : ℝ => P.a1 / (P.a2 * P.b12) * (P.b22 - P.d2 / P.c2) * t)
          (P.a1 / (P.a2 * P.b12) * (P.b22 - P.d2 / P.c2)) x1 := by
        simpa using (hasDerivAt_id x1).const_mul (P.a1 / (P.a2 * P.b12) * (P.b22 - P.d2 / P.c2))
      have hb : HasDerivAt (fun t : ℝ => activation P.eta P.sig t / (P.a2 * P.b12) *
            ((P.b11 - P.d1 / P.c1) * (P.b22 - P.d2 / P.c2) - P.b12 * P.b21))
          (activationDeriv P.eta P.sig x1 / (P.a2 * P.b12) *
            ((P.b11 - P.d1 / P.c1) * (P.b22 - P.d2 / P.c2) - P.b12 * P.b21)) x1 :=
        (hf1.div_const (P.a2 * P.b12)).mul_const _
      exact ha.sub hb
    have hf2 : HasDerivAt (fun t : ℝ => activation P.eta P.sig (eqX2 P t))
        (activationDeriv P.eta P.sig (eqX2 P x1) *
          ((P.a1 / (P.a2 * P.b12)) * (P.b22 - P.d2 / P.c2) -
            (activationDeriv P.eta P.sig x1 / (P.a2 * P.b12)) *
              ((P.b11 - P.d1 / P.c1) * (P.b22 - P.d2 / P.c2) - P.b12 * P.b21))) x1 :=
      (hasDerivAt_activation P.eta P.sig (eqX2 P x1) hsig_ne).comp x1 hx2_deriv
    have hS : HasDerivAt (eqCurveS P)
        (-P.a1 + P.b11 * activationDeriv P.eta P.sig x1 +
          P.b12 * (activationDeriv P.eta P.sig (eqX2 P x1) *
            ((P.a1 / (P.a2 * P.b12)) * (P.b22 - P.d2 / P.c2) -
              (activationDeriv P.eta P.sig x1 / (P.a2 * P.b12)) *
                ((P.b11 - P.d1 / P.c1) * (P.b22 - P.d2 / P.c2) - P.b12 * P.b21))) -
          (P.d1 / P.c1) * activationDeriv P.eta P.sig x1) x1 := by
      unfold eqCurveS
      have t1 : HasDerivAt (fun t : ℝ => -P.a1 * t) (-P.a1) x1 := by
        simpa using (hasDerivAt_id x1).const_mul (-P.a1)
      have t2 : HasDerivAt (fun t : ℝ => P.b11 * activation P.eta P.sig t)
          (P.b11 * activationDeriv P.eta P.sig x1) x1 := hf1.const_mul P.b11
      have t3 : HasDerivAt (fun t : ℝ => P.b12 * activation P.eta P.sig (eqX2 P t)) _ x1 :=
        hf2.const_mul P.b12
      have t4 : HasDerivAt (fun t : ℝ => P.d1 / P.c1 * activation P.eta P.sig t)
          (P.d1 / P.c1 * activationDeriv P.eta P.sig x1) x1 := hf1.const_mul (P.d1 / P.c1)
      exact ((t1.add t2).add t3).sub t4
    convert hS using 1
    rw [hdet0]
    unfold charAlpha0
    field_simp [ha2, hb12, hc1, hc2]
    ring

/-! ### Solution 4: 4th-degree Complex Routh-Hurwitz theorem & benchmark stability regions -/

private lemma routh_hurwitz_quartic (a3 a2 a1 a0 : ℝ)
    (ha3 : 0 < a3) (ha1 : 0 < a1) (ha0 : 0 < a0)
    (hD3 : 0 < hurwitzDelta3 a3 a2 a1 a0) :
    IsHurwitzQuartic a3 a2 a1 a0 := by
  intro z hz
  by_contra hge
  push Not at hge
  set u := z.re
  set v := z.im
  set D2 := a3 * a2 - a1
  set D3 := hurwitzDelta3 a3 a2 a1 a0
  have hD2_pos : 0 < D2 := by
    have hmul : a1 * D2 = D3 + a3 ^ 2 * a0 := by simp only [D2, D3, hurwitzDelta3]; ring
    have hpos : 0 < a1 * D2 := by nlinarith [sq_pos_of_pos ha3]
    nlinarith
  have ha2_pos : 0 < a2 := by
    have : a3 * a2 = D2 + a1 := by simp only [D2]; ring
    nlinarith
  have hre : u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4 + a3 * (u ^ 3 - 3 * u * v ^ 2) +
      a2 * (u ^ 2 - v ^ 2) + a1 * u + a0 = 0 := by
    have := congrArg Complex.re hz
    simp only [charPoly, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, pow_succ, pow_zero, Complex.one_re, Complex.one_im] at this
    change u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4 + a3 * (u ^ 3 - 3 * u * v ^ 2) +
      a2 * (u ^ 2 - v ^ 2) + a1 * u + a0 = 0
    have heq : u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4 + a3 * (u ^ 3 - 3 * u * v ^ 2) +
        a2 * (u ^ 2 - v ^ 2) + a1 * u + a0 =
        (((1 * z.re - 0 * z.im) * z.re - (1 * z.im + 0 * z.re) * z.im) * z.re -
          ((1 * z.re - 0 * z.im) * z.im + (1 * z.im + 0 * z.re) * z.re) * z.im) * z.re -
          ((((1 * z.re - 0 * z.im) * z.re - (1 * z.im + 0 * z.re) * z.im) * z.im +
            ((1 * z.re - 0 * z.im) * z.im + (1 * z.im + 0 * z.re) * z.re) * z.re) * z.im) +
        (a3 * (((1 * z.re - 0 * z.im) * z.re - (1 * z.im + 0 * z.re) * z.im) * z.re -
          ((1 * z.re - 0 * z.im) * z.im + (1 * z.im + 0 * z.re) * z.re) * z.im) -
          0 * (((1 * z.re - 0 * z.im) * z.re - (1 * z.im + 0 * z.re) * z.im) * z.im +
            ((1 * z.re - 0 * z.im) * z.im + (1 * z.im + 0 * z.re) * z.re) * z.re)) +
        (a2 * ((1 * z.re - 0 * z.im) * z.re - (1 * z.im + 0 * z.re) * z.im) -
          0 * ((1 * z.re - 0 * z.im) * z.im + (1 * z.im + 0 * z.re) * z.re)) +
        (a1 * z.re - 0 * z.im) + a0 := by simp only [u, v]; ring
    rw [heq]; exact this
  have him : v * (4 * u ^ 3 - 4 * u * v ^ 2 + 3 * a3 * u ^ 2 - a3 * v ^ 2 +
      2 * a2 * u + a1) = 0 := by
    have := congrArg Complex.im hz
    simp only [charPoly, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, pow_succ, pow_zero, Complex.one_re, Complex.one_im] at this
    have heq : v * (4 * u ^ 3 - 4 * u * v ^ 2 + 3 * a3 * u ^ 2 - a3 * v ^ 2 +
        2 * a2 * u + a1) =
        (((1 * z.re - 0 * z.im) * z.re - (1 * z.im + 0 * z.re) * z.im) * z.re -
          ((1 * z.re - 0 * z.im) * z.im + (1 * z.im + 0 * z.re) * z.re) * z.im) * z.im +
          ((((1 * z.re - 0 * z.im) * z.re - (1 * z.im + 0 * z.re) * z.im) * z.im +
            ((1 * z.re - 0 * z.im) * z.im + (1 * z.im + 0 * z.re) * z.re) * z.re) * z.re) +
        (a3 * (((1 * z.re - 0 * z.im) * z.re - (1 * z.im + 0 * z.re) * z.im) * z.im +
          ((1 * z.re - 0 * z.im) * z.im + (1 * z.im + 0 * z.re) * z.re) * z.re) +
          0 * (((1 * z.re - 0 * z.im) * z.re - (1 * z.im + 0 * z.re) * z.im) * z.re -
            ((1 * z.re - 0 * z.im) * z.im + (1 * z.im + 0 * z.re) * z.re) * z.im)) +
        (a2 * ((1 * z.re - 0 * z.im) * z.im + (1 * z.im + 0 * z.re) * z.re) +
          0 * ((1 * z.re - 0 * z.im) * z.re - (1 * z.im + 0 * z.re) * z.im)) +
        (a1 * z.im + 0 * z.re) + 0 := by simp only [u, v]; ring
    rw [heq]; exact this
  by_cases hv : v = 0
  · rw [hv] at hre
    have hsum : u ^ 4 + a3 * u ^ 3 + a2 * u ^ 2 + a1 * u + a0 = 0 := by linarith
    have hpos : 0 < u ^ 4 + a3 * u ^ 3 + a2 * u ^ 2 + a1 * u + a0 := by positivity
    linarith
  · have him0 : 4 * u ^ 3 - 4 * u * v ^ 2 + 3 * a3 * u ^ 2 - a3 * v ^ 2 +
        2 * a2 * u + a1 = 0 := (mul_eq_zero.mp him).resolve_left hv
    have h4u_pos : 0 < 4 * u + a3 := by linarith
    have hv2 : (4 * u + a3) * v ^ 2 = 4 * u ^ 3 + 3 * a3 * u ^ 2 + 2 * a2 * u + a1 := by linarith
    have helim :
        64 * a3 ^ 2 * u ^ 6 + 96 * a3 ^ 3 * u ^ 5 +
        (32 * D2 * a3 + 32 * a1 * a3 + 48 * a3 ^ 4) * u ^ 4 +
        (32 * D2 * a3 ^ 2 + 32 * a1 * a3 ^ 2 + 8 * a3 ^ 5) * u ^ 3 +
        (4 * (D2 - a1) ^ 2 + 8 * D2 * a3 ^ 3 + 16 * D3 + 12 * a1 * a3 ^ 3) * u ^ 2 +
        (2 * a3 * (D2 - a1) ^ 2 + 8 * D3 * a3 + 2 * a1 * a3 ^ 4) * u +
        D3 * a3 ^ 2 = 0 := by
      have h4u_ne : 4 * u + a3 ≠ 0 := ne_of_gt h4u_pos
      have hv2_eq : v ^ 2 = (4 * u ^ 3 + 3 * a3 * u ^ 2 + 2 * a2 * u + a1) / (4 * u + a3) := by
        rw [eq_div_iff h4u_ne]; linarith
      have hsub := hre
      rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hv2_eq] at hsub
      have hmul0 : -a3 ^ 2 * (4 * u + a3) ^ 2 *
          (u ^ 4 - 6 * u ^ 2 * ((4 * u ^ 3 + 3 * a3 * u ^ 2 + 2 * a2 * u + a1) / (4 * u + a3)) +
            ((4 * u ^ 3 + 3 * a3 * u ^ 2 + 2 * a2 * u + a1) / (4 * u + a3)) ^ 2 +
            a3 * (u ^ 3 - 3 * u * ((4 * u ^ 3 + 3 * a3 * u ^ 2 + 2 * a2 * u + a1) / (4 * u + a3))) +
            a2 * (u ^ 2 - (4 * u ^ 3 + 3 * a3 * u ^ 2 + 2 * a2 * u + a1) / (4 * u + a3)) +
            a1 * u + a0) = 0 := by rw [hsub, mul_zero]
      have hpoly_eq :
          64 * a3 ^ 2 * u ^ 6 + 96 * a3 ^ 3 * u ^ 5 +
          (32 * D2 * a3 + 32 * a1 * a3 + 48 * a3 ^ 4) * u ^ 4 +
          (32 * D2 * a3 ^ 2 + 32 * a1 * a3 ^ 2 + 8 * a3 ^ 5) * u ^ 3 +
          (4 * (D2 - a1) ^ 2 + 8 * D2 * a3 ^ 3 + 16 * D3 + 12 * a1 * a3 ^ 3) * u ^ 2 +
          (2 * a3 * (D2 - a1) ^ 2 + 8 * D3 * a3 + 2 * a1 * a3 ^ 4) * u +
          D3 * a3 ^ 2 =
          -a3 ^ 2 * (4 * u + a3) ^ 2 *
          (u ^ 4 - 6 * u ^ 2 * ((4 * u ^ 3 + 3 * a3 * u ^ 2 + 2 * a2 * u + a1) / (4 * u + a3)) +
            ((4 * u ^ 3 + 3 * a3 * u ^ 2 + 2 * a2 * u + a1) / (4 * u + a3)) ^ 2 +
            a3 * (u ^ 3 - 3 * u * ((4 * u ^ 3 + 3 * a3 * u ^ 2 + 2 * a2 * u + a1) / (4 * u + a3))) +
            a2 * (u ^ 2 - (4 * u ^ 3 + 3 * a3 * u ^ 2 + 2 * a2 * u + a1) / (4 * u + a3)) +
            a1 * u + a0) := by
        simp only [D2, D3, hurwitzDelta3]
        field_simp [h4u_ne]
        ring
      rw [hpoly_eq, hmul0]
    have hpos :
        0 < 64 * a3 ^ 2 * u ^ 6 + 96 * a3 ^ 3 * u ^ 5 +
        (32 * D2 * a3 + 32 * a1 * a3 + 48 * a3 ^ 4) * u ^ 4 +
        (32 * D2 * a3 ^ 2 + 32 * a1 * a3 ^ 2 + 8 * a3 ^ 5) * u ^ 3 +
        (4 * (D2 - a1) ^ 2 + 8 * D2 * a3 ^ 3 + 16 * D3 + 12 * a1 * a3 ^ 3) * u ^ 2 +
        (2 * a3 * (D2 - a1) ^ 2 + 8 * D3 * a3 + 2 * a1 * a3 ^ 4) * u +
        D3 * a3 ^ 2 := by
      positivity
    linarith

private lemma exists_pos_real_root_of_alpha0_neg (a3 a2 a1 a0 : ℝ) (ha0 : a0 < 0) :
    ∃ lam : ℝ, 0 < lam ∧ charPolyReal a3 a2 a1 a0 lam = 0 := by
  let S : ℝ := |a3| + |a2| + |a1| + |a0|
  let R : ℝ := 1 + S
  have hS_nn : 0 ≤ S := by positivity
  have hR_ge1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have h0 : charPolyReal a3 a2 a1 a0 0 < 0 := by
    simpa [charPolyReal] using ha0
  have hR : 0 < charPolyReal a3 a2 a1 a0 R := by
    unfold charPolyReal
    have hR3_pos : 0 < R ^ 3 := pow_pos hR_pos 3
    have hR2_le : R ^ 2 ≤ R ^ 3 := by
      calc R ^ 2 = R ^ 2 * 1 := (mul_one _).symm
        _ ≤ R ^ 2 * R := mul_le_mul_of_nonneg_left hR_ge1 (sq_nonneg R)
        _ = R ^ 3 := by ring
    have hR1_le : R ≤ R ^ 3 := le_trans (by
      calc R = R * 1 := (mul_one _).symm
        _ ≤ R * R := mul_le_mul_of_nonneg_left hR_ge1 (le_of_lt hR_pos)
        _ = R ^ 2 := by ring) hR2_le
    have hR0_le : 1 ≤ R ^ 3 := le_trans hR_ge1 hR1_le
    have h1 : -(|a3| * R ^ 3) ≤ a3 * R ^ 3 :=
      by simpa [neg_mul] using mul_le_mul_of_nonneg_right (neg_abs_le a3) (le_of_lt hR3_pos)
    have h2 : -(|a2| * R ^ 3) ≤ a2 * R ^ 2 := by
      have ha := mul_le_mul_of_nonneg_right (neg_abs_le a2) (sq_nonneg R)
      have hb := mul_le_mul_of_nonneg_left hR2_le (abs_nonneg a2)
      linarith
    have h3 : -(|a1| * R ^ 3) ≤ a1 * R := by
      have ha := mul_le_mul_of_nonneg_right (neg_abs_le a1) (le_of_lt hR_pos)
      have hb := mul_le_mul_of_nonneg_left hR1_le (abs_nonneg a1)
      linarith
    have h4 : -(|a0| * R ^ 3) ≤ a0 := by
      have ha := neg_abs_le a0
      have hb := mul_le_mul_of_nonneg_left hR0_le (abs_nonneg a0)
      linarith
    have hpow4 : R ^ 4 - S * R ^ 3 = R ^ 3 := by simp only [R]; ring
    have hsum : -(S * R ^ 3) ≤ a3 * R ^ 3 + a2 * R ^ 2 + a1 * R + a0 := by
      have hS_mul : S * R ^ 3 = |a3| * R ^ 3 + |a2| * R ^ 3 + |a1| * R ^ 3 + |a0| * R ^ 3 := by
        simp only [S]; ring
      linarith
    linarith
  have hcont : ContinuousOn (charPolyReal a3 a2 a1 a0) (Set.Icc 0 R) := by
    unfold charPolyReal
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (charPolyReal a3 a2 a1 a0 0) (charPolyReal a3 a2 a1 a0 R) :=
    ⟨le_of_lt h0, le_of_lt hR⟩
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc (le_of_lt hR_pos) hcont hmem
  have hlam_pos : 0 < lam := by
    by_contra hle
    have hzero : lam = 0 := le_antisymm (not_lt.mp hle) hlam_mem.1
    rw [hzero] at hlam_eq
    linarith
  exact ⟨lam, hlam_pos, hlam_eq⟩

private lemma hurwitz_scaled_pos (s h w z : ℝ)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hw : 0 ≤ w) (hz : 0 ≤ z) (hwz : w + z = 1) :
    let A3 : ℝ := 3999 + 40000 * h + 1000 * s
    let A2 : ℝ := 29485 * z + 29976 * w + 449940 * h * z + 449940 * h * w +
      515000 * s * z + 24000 * s * w + 60000 * s * h * z + 60000 * s * h * w
    let A1 : ℝ := 18985 * z + 19967 * w + 280030 * h * z + 299670 * h * w +
      1015000 * s * z + 33000 * s * w + 19970000 * s * h * z + 330000 * s * h * w
    let A0 : ℝ := 4495 * z + 4986 * w + 45090 * h * z + 50000 * h * w +
      505000 * s * z + 14000 * s * w + 4910000 * s * h * z
    0 < A3 * A2 * A1 - 1000 * A1 ^ 2 - 5 * A3 ^ 2 * A0 * (w + z) := by
  dsimp only
  let B0 : ℝ := (759340339900 : ℝ) * z ^ 2 + (798081481639 : ℝ) * w ^ 2
  let B1 : ℝ :=
    (1556939900620 : ℝ) * w * z +
    (34070477139550 : ℝ) * h * z ^ 2 +
    (69985877116220 : ℝ) * h * w * z +
    (35925038395050 : ℝ) * h * w ^ 2 +
    (494654924600900 : ℝ) * h ^ 2 * z ^ 2 +
    (1018756690991000 : ℝ) * h ^ 2 * w * z +
    (524101766390100 : ℝ) * h ^ 2 * w ^ 2 +
    (2339573964000000 : ℝ) * h ^ 3 * z ^ 2 +
    (4836244360000000 : ℝ) * h ^ 3 * w * z +
    (2496670396000000 : ℝ) * h ^ 3 * w ^ 2
  let B2 : ℝ :=
    (40119580300000 : ℝ) * s * z ^ 2 +
    (43000218140000 : ℝ) * s * w * z +
    (1917037083000 : ℝ) * s * w ^ 2 +
    (1918250881350000 : ℝ) * s * h * z ^ 2 +
    (2012446111340000 : ℝ) * s * h * w * z +
    (74923214850000 : ℝ) * s * h * w ^ 2 +
    (30331651397300000 : ℝ) * s * h ^ 2 * z ^ 2 +
    (31229618627000000 : ℝ) * s * h ^ 2 * w * z +
    (897967229700000 : ℝ) * s * h ^ 2 * w ^ 2 +
    (160402072000000000 : ℝ) * s * h ^ 3 * z ^ 2 +
    (163731280000000000 : ℝ) * s * h ^ 3 * w * z +
    (3329208000000000 : ℝ) * s * h ^ 3 * w ^ 2
  let B3 : ℝ :=
    (539819700000000 : ℝ) * s ^ 2 * z ^ 2 +
    (59861860000000 : ℝ) * s ^ 2 * w * z +
    (1480917000000 : ℝ) * s ^ 2 * w ^ 2 +
    (11266818650000000 : ℝ) * s ^ 2 * h * z ^ 2 +
    (1676428660000000 : ℝ) * s ^ 2 * h * w * z +
    (38385150000000 : ℝ) * s ^ 2 * h * w ^ 2 +
    (13423402700000000 : ℝ) * s ^ 2 * h ^ 2 * z ^ 2 +
    (13689773000000000 : ℝ) * s ^ 2 * h ^ 2 * w * z +
    (266370300000000 : ℝ) * s ^ 2 * h ^ 2 * w ^ 2 +
    (23964000000000000 : ℝ) * s ^ 2 * h ^ 3 * z ^ 2 +
    (24360000000000000 : ℝ) * s ^ 2 * h ^ 3 * w * z +
    (396000000000000 : ℝ) * s ^ 2 * h ^ 3 * w ^ 2
  let B4 : ℝ :=
    (260100000000000 : ℝ) * s ^ 3 * z ^ 2 +
    (19380000000000 : ℝ) * s ^ 3 * w * z +
    (361000000000 : ℝ) * s ^ 3 * w ^ 2 +
    (5160450000000000 : ℝ) * s ^ 3 * h * z ^ 2 +
    (343780000000000 : ℝ) * s ^ 3 * h * w * z +
    (4950000000000 : ℝ) * s ^ 3 * h * w ^ 2 +
    (599100000000000 : ℝ) * s ^ 3 * h ^ 2 * z ^ 2 +
    (609000000000000 : ℝ) * s ^ 3 * h ^ 2 * w * z +
    (9900000000000 : ℝ) * s ^ 3 * h ^ 2 * w ^ 2
  have h2B : (3999 + 40000 * h + 1000 * s) *
      (29485 * z + 29976 * w + 449940 * h * z + 449940 * h * w +
        515000 * s * z + 24000 * s * w + 60000 * s * h * z + 60000 * s * h * w) *
      (18985 * z + 19967 * w + 280030 * h * z + 299670 * h * w +
        1015000 * s * z + 33000 * s * w + 19970000 * s * h * z + 330000 * s * h * w) -
      1000 * (18985 * z + 19967 * w + 280030 * h * z + 299670 * h * w +
        1015000 * s * z + 33000 * s * w + 19970000 * s * h * z + 330000 * s * h * w) ^ 2 -
      5 * (3999 + 40000 * h + 1000 * s) ^ 2 *
      (4495 * z + 4986 * w + 45090 * h * z + 50000 * h * w +
        505000 * s * z + 14000 * s * w + 4910000 * s * h * z) * (w + z) =
      2 * (B0 + B1 + B2 + B3 + B4) := by
    dsimp only [B0, B1, B2, B3, B4]
    ring
  have hwz_sq : 1 / 2 ≤ w ^ 2 + z ^ 2 := by nlinarith [sq_nonneg (w - z), hwz]
  have hB0 : 0 < B0 := by
    dsimp only [B0]
    have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
    have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
    linarith
  have hB1 : 0 ≤ B1 := by dsimp only [B1]; positivity
  have hB2 : 0 ≤ B2 := by dsimp only [B2]; positivity
  have hB3 : 0 ≤ B3 := by dsimp only [B3]; positivity
  have hB4 : 0 ≤ B4 := by dsimp only [B4]; positivity
  linarith

private lemma benchmark_hurwitz_box (d1 g1 g2 : ℝ)
    (hd1_lo : 9 / 500 ≤ d1) (hd1_hi : d1 ≤ 1)
    (hg1 : -(1 / 1000) ≤ g1) (hg2 : g2 ≤ 0) :
    let P := paperParams d1 (by linarith)
    IsHurwitzQuartic (charAlpha3 P g1 g2) (charAlpha2 P g1 g2)
      (charAlpha1 P g1 g2) (charAlpha0 P g1 g2) := by
  dsimp only
  set P := paperParams d1 (by linarith)
  set s := g1 + 1 / 1000
  set h := -g2
  set w := (1 - d1) / (1 - 9 / 500)
  set z := (d1 - 9 / 500) / (1 - 9 / 500)
  have hs : 0 ≤ s := by simp only [s]; linarith
  have hh : 0 ≤ h := by simp only [h]; linarith
  have hw : 0 ≤ w := div_nonneg (by linarith) (by norm_num)
  have hz : 0 ≤ z := div_nonneg (by linarith) (by norm_num)
  have hwz : w + z = 1 := by simp only [w, z]; ring
  have hd1_eq : d1 = (9 / 500 : ℝ) * w + z := by simp only [w, z]; ring
  have hg1_eq : g1 = s - 1 / 1000 := by simp only [s]; ring
  have hg2_eq : g2 = -h := by simp only [h]; ring
  have ha3_eq : charAlpha3 P g1 g2 = (3999 / 10000 : ℝ) + 4 * h + (1 / 10 : ℝ) * s := by
    simp only [charAlpha3, P, paperParams, hg1_eq, hg2_eq]; ring
  have ha2_eq : charAlpha2 P g1 g2 =
      (5897 / 100000 : ℝ) * z + (3747 / 62500 : ℝ) * w +
      (22497 / 25000 : ℝ) * h * z + (22497 / 25000 : ℝ) * h * w +
      (103 / 100 : ℝ) * s * z + (6 / 125 : ℝ) * s * w +
      (3 / 25 : ℝ) * s * h * z + (3 / 25 : ℝ) * s * h * w := by
    simp only [charAlpha2, P, paperParams, hd1_eq, hg1_eq, hg2_eq]
    have hz_eq : z = 1 - w := by linarith
    rw [hz_eq]; ring
  have ha1_eq : charAlpha1 P g1 g2 =
      (3797 / 1000000 : ℝ) * z + (19967 / 5000000 : ℝ) * w +
      (28003 / 500000 : ℝ) * h * z + (29967 / 500000 : ℝ) * h * w +
      (203 / 1000 : ℝ) * s * z + (33 / 5000 : ℝ) * s * w +
      (1997 / 500 : ℝ) * s * h * z + (33 / 500 : ℝ) * s * h * w := by
    simp only [charAlpha1, P, paperParams, hd1_eq, hg1_eq, hg2_eq]
    have hz_eq : z = 1 - w := by linarith
    rw [hz_eq]; ring
  have ha0_eq : charAlpha0 P g1 g2 =
      (899 / 10000000 : ℝ) * z + (2493 / 25000000 : ℝ) * w +
      (4509 / 5000000 : ℝ) * h * z + (1 / 1000 : ℝ) * h * w +
      (101 / 10000 : ℝ) * s * z + (7 / 25000 : ℝ) * s * w +
      (491 / 5000 : ℝ) * s * h * z := by
    simp only [charAlpha0, P, paperParams, hd1_eq, hg1_eq, hg2_eq]
    have hz_eq : z = 1 - w := by linarith
    rw [hz_eq]; ring
  have ha3 : 0 < charAlpha3 P g1 g2 := by rw [ha3_eq]; positivity
  have ha1 : 0 < charAlpha1 P g1 g2 := by
    rw [ha1_eq]
    have hrest : 0 ≤ (28003 / 500000 : ℝ) * h * z + (29967 / 500000 : ℝ) * h * w +
        (203 / 1000 : ℝ) * s * z + (33 / 5000 : ℝ) * s * w +
        (1997 / 500 : ℝ) * s * h * z + (33 / 500 : ℝ) * s * h * w := by positivity
    linarith
  have ha0 : 0 < charAlpha0 P g1 g2 := by
    rw [ha0_eq]
    have hrest : 0 ≤ (4509 / 5000000 : ℝ) * h * z + (1 / 1000 : ℝ) * h * w +
        (101 / 10000 : ℝ) * s * z + (7 / 25000 : ℝ) * s * w +
        (491 / 5000 : ℝ) * s * h * z := by positivity
    linarith
  have hD3 : 0 < hurwitzDelta3 (charAlpha3 P g1 g2) (charAlpha2 P g1 g2)
      (charAlpha1 P g1 g2) (charAlpha0 P g1 g2) := by
    have hA3 : (10000 : ℝ) * charAlpha3 P g1 g2 = 3999 + 40000 * h + 1000 * s := by
      rw [ha3_eq]; ring
    have hA2 : (500000 : ℝ) * charAlpha2 P g1 g2 =
        29485 * z + 29976 * w + 449940 * h * z + 449940 * h * w +
        515000 * s * z + 24000 * s * w + 60000 * s * h * z + 60000 * s * h * w := by
      rw [ha2_eq]; ring
    have hA1 : (5000000 : ℝ) * charAlpha1 P g1 g2 =
        18985 * z + 19967 * w + 280030 * h * z + 299670 * h * w +
        1015000 * s * z + 33000 * s * w + 19970000 * s * h * z + 330000 * s * h * w := by
      rw [ha1_eq]; ring
    have hA0 : (50000000 : ℝ) * charAlpha0 P g1 g2 =
        4495 * z + 4986 * w + 45090 * h * z + 50000 * h * w +
        505000 * s * z + 14000 * s * w + 4910000 * s * h * z := by
      rw [ha0_eq]; ring
    have hscale : (25000000000000000 : ℝ) *
        hurwitzDelta3 (charAlpha3 P g1 g2) (charAlpha2 P g1 g2)
          (charAlpha1 P g1 g2) (charAlpha0 P g1 g2) =
        (3999 + 40000 * h + 1000 * s) *
        (29485 * z + 29976 * w + 449940 * h * z + 449940 * h * w +
          515000 * s * z + 24000 * s * w + 60000 * s * h * z + 60000 * s * h * w) *
        (18985 * z + 19967 * w + 280030 * h * z + 299670 * h * w +
          1015000 * s * z + 33000 * s * w + 19970000 * s * h * z + 330000 * s * h * w) -
        1000 * (18985 * z + 19967 * w + 280030 * h * z + 299670 * h * w +
          1015000 * s * z + 33000 * s * w + 19970000 * s * h * z + 330000 * s * h * w) ^ 2 -
        5 * (3999 + 40000 * h + 1000 * s) ^ 2 *
        (4495 * z + 4986 * w + 45090 * h * z + 50000 * h * w +
          505000 * s * z + 14000 * s * w + 4910000 * s * h * z) * (w + z) := by
      rw [hwz, mul_one, ← hA3, ← hA2, ← hA1, ← hA0]
      unfold hurwitzDelta3
      ring
    have hpos := hurwitz_scaled_pos s h w z hs hh hw hz hwz
    dsimp only at hpos
    linarith
  exact routh_hurwitz_quartic _ _ _ _ ha3 ha1 ha0 hD3

/-- Solution 4 (Routh-Hurwitz & Stability Regions):
    (1) 4th-degree Complex Routh-Hurwitz theorem: `a3 > 0 ∧ a1 > 0 ∧ a0 > 0 ∧ Δ3 > 0 → IsHurwitzQuartic`.
    (2) Real instability criterion: `a0 < 0 → ∃ λ > 0, charPolyReal a3 a2 a1 a0 λ = 0`.
    (3) Global Hurwitz stability region for Eqs. (5)–(6): for all `d1 ∈ [9/500, 1]`,
        `g1 ≥ -1/1000`, `g2 ≤ 0`, the exact Jacobian is strictly Hurwitz stable.
    (4) Exact origin `P0` instability & pitchfork threshold: `charAlpha3 = -193/5 < 0` and
        `charAlpha0 = (1711 - 99000 * d1) / 10000` (vanishing at `d1 = 1711 / 99000`, strictly
        negative with a positive real eigenvalue for `d1 > 1711 / 99000`).
    (5) Unstable `P_{3,4}` slope region (`d1 ≥ 3/20, g1 ≤ -1/10, g2 ≤ 0`): `charAlpha0 < 0`.
    (6) Erroneous Eq. (14) spurious instability (`d1 ≥ 3/20, 0 ≤ g1, 1/5 ≤ g2`): `charAlpha0 < 0`. -/
theorem solution_routh_hurwitz_quartic_and_stability_region :
    (∀ a3 a2 a1 a0 : ℝ, 0 < a3 → 0 < a1 → 0 < a0 → 0 < hurwitzDelta3 a3 a2 a1 a0 →
      IsHurwitzQuartic a3 a2 a1 a0) ∧
    (∀ a3 a2 a1 a0 : ℝ, a0 < 0 → ∃ lam : ℝ, 0 < lam ∧ charPolyReal a3 a2 a1 a0 lam = 0) ∧
    (∀ d1 g1 g2 : ℝ, (hd1_lo : 9 / 500 ≤ d1) → d1 ≤ 1 → -(1 / 1000) ≤ g1 → g2 ≤ 0 →
      let P := paperParams d1 (by linarith)
      IsHurwitzQuartic (charAlpha3 P g1 g2) (charAlpha2 P g1 g2)
        (charAlpha1 P g1 g2) (charAlpha0 P g1 g2)) ∧
    (∀ d1 : ℝ, (hd1 : 0 ≤ d1) →
      let P := paperParams d1 hd1
      charAlpha3 P 10 10 = -(193 / 5) ∧
      charAlpha0 P 10 10 = (1711 - 99000 * d1) / 10000 ∧
      (1711 / 99000 < d1 → ∃ lam : ℝ, 0 < lam ∧
        charPolyReal (charAlpha3 P 10 10) (charAlpha2 P 10 10)
          (charAlpha1 P 10 10) (charAlpha0 P 10 10) lam = 0)) ∧
    (∀ d1 g1 g2 : ℝ, (hd1 : 3 / 20 ≤ d1) → g1 ≤ -(1 / 10) → g2 ≤ 0 →
      let P := paperParams d1 (by linarith)
      charAlpha0 P g1 g2 < 0 ∧
      ∃ lam : ℝ, 0 < lam ∧
        charPolyReal (charAlpha3 P g1 g2) (charAlpha2 P g1 g2)
          (charAlpha1 P g1 g2) (charAlpha0 P g1 g2) lam = 0) ∧
    (∀ d1 g1 g2 : ℝ, (hd1 : 3 / 20 ≤ d1) → 0 ≤ g1 → 1 / 5 ≤ g2 →
      let P := paperParams d1 (by linarith)
      charAlpha0 P g1 g2 < 0 ∧
      ∃ lam : ℝ, 0 < lam ∧
        charPolyReal (charAlpha3 P g1 g2) (charAlpha2 P g1 g2)
          (charAlpha1 P g1 g2) (charAlpha0 P g1 g2) lam = 0) := by
  refine ⟨routh_hurwitz_quartic, exists_pos_real_root_of_alpha0_neg,
    benchmark_hurwitz_box, ?_, ?_, ?_⟩
  · intro d1 hd1
    dsimp only
    have h3 : charAlpha3 (paperParams d1 hd1) 10 10 = -(193 / 5) := by
      simp only [charAlpha3, paperParams]; norm_num
    have h0 : charAlpha0 (paperParams d1 hd1) 10 10 = (1711 - 99000 * d1) / 10000 := by
      simp only [charAlpha0, paperParams]; ring
    refine ⟨h3, h0, ?_⟩
    intro hgt
    apply exists_pos_real_root_of_alpha0_neg
    rw [h0]
    linarith
  · intro d1 g1 g2 hd1 hg1 hg2
    dsimp only
    have ha0 : charAlpha0 (paperParams d1 (by linarith)) g1 g2 < 0 := by
      have hid : charAlpha0 (paperParams d1 (by linarith)) g1 g2 =
          ((d1 / 100 + 1 / 10000) * g1 + 1 / 10000) +
          (-g2) * ((d1 / 10 - 9 / 5000) * g1 + 1 / 1000) := by
        simp only [charAlpha0, paperParams]; ring
      rw [hid]
      have ht1 : (d1 / 100 + 1 / 10000) * g1 + 1 / 10000 < 0 := by nlinarith
      have ht2 : (d1 / 10 - 9 / 5000) * g1 + 1 / 1000 ≤ 0 := by nlinarith
      have ht3 : (-g2) * ((d1 / 10 - 9 / 5000) * g1 + 1 / 1000) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) ht2
      linarith
    exact ⟨ha0, exists_pos_real_root_of_alpha0_neg _ _ _ _ ha0⟩
  · intro d1 g1 g2 hd1 hg1 hg2
    dsimp only
    have ha0 : charAlpha0 (paperParams d1 (by linarith)) g1 g2 < 0 := by
      have hid : charAlpha0 (paperParams d1 (by linarith)) g1 g2 =
          -(g1 * ((d1 / 10 - 9 / 5000) * g2 - (d1 / 100 + 1 / 10000))) -
          (10 * g2 - 1) / 10000 := by
        simp only [charAlpha0, paperParams]; ring
      rw [hid]
      have ht1 : 0 ≤ (d1 / 10 - 9 / 5000) * g2 - (d1 / 100 + 1 / 10000) := by nlinarith
      have ht2 : 0 ≤ g1 * ((d1 / 10 - 9 / 5000) * g2 - (d1 / 100 + 1 / 10000)) :=
        mul_nonneg hg1 ht1
      linarith
    exact ⟨ha0, exists_pos_real_root_of_alpha0_neg _ _ _ _ ha0⟩

/-! ### Solution 5: Rigorous IVT equilibrium counts (5 at `d1=0.01`, 7 at `d1=0.196`) & Table 2 refutation -/

private lemma benchmark_activation_eq (x : ℝ) :
    activation 10 (Real.sqrt (1 / 5)) x = 10 * x * Real.exp (-(500 * x ^ 2)) := by
  unfold activation
  congr 2
  have hsq : Real.sqrt (1 / 5) ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  rw [div_pow, hsq]
  ring

private lemma benchmark_activationDeriv_eq (x : ℝ) :
    activationDeriv 10 (Real.sqrt (1 / 5)) x =
      10 * (1 - 1000 * x ^ 2) * Real.exp (-(500 * x ^ 2)) := by
  unfold activationDeriv
  have hsq : Real.sqrt (1 / 5) ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  have hu : (10 * x / Real.sqrt (1 / 5)) ^ 2 = 500 * x ^ 2 := by
    rw [div_pow, hsq]; ring
  rw [hu]; ring

private lemma benchmark_paperActivationDeriv_eq (x : ℝ) :
    paperActivationDeriv 10 (Real.sqrt (1 / 5)) x =
      10 * (1 + 1000 * x ^ 2) * Real.exp (-(500 * x ^ 2)) := by
  unfold paperActivationDeriv
  have hsq : Real.sqrt (1 / 5) ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  have hu : (10 * x / Real.sqrt (1 / 5)) ^ 2 = 500 * x ^ 2 := by
    rw [div_pow, hsq]; ring
  rw [hu]; ring

private lemma benchmark_eqX2_eq (d1 : ℝ) (hd1 : 0 ≤ d1) (x1 : ℝ) :
    eqX2 (paperParams d1 hd1) x1 =
      (5 / 14 : ℝ) * x1 + (25 / 7 : ℝ) * (10 * d1 - 9 / 50) *
        activation 10 (Real.sqrt (1 / 5)) x1 := by
  simp only [eqX2, paperParams]
  ring

private lemma benchmark_eqCurveS_eq (d1 : ℝ) (hd1 : 0 ≤ d1) (x1 : ℝ) :
    eqCurveS (paperParams d1 hd1) x1 =
      -(1 / 10 : ℝ) * x1 - (1 / 10 + 10 * d1) * activation 10 (Real.sqrt (1 / 5)) x1 +
        (14 / 5 : ℝ) * activation 10 (Real.sqrt (1 / 5)) (eqX2 (paperParams d1 hd1) x1) := by
  simp only [eqCurveS, paperParams]
  ring

private lemma benchmark_eqCurveS_continuous (d1 : ℝ) (hd1 : 0 ≤ d1) :
    Continuous (eqCurveS (paperParams d1 hd1)) := by
  have hact : Continuous (activation 10 (Real.sqrt (1 / 5))) := by
    have : activation 10 (Real.sqrt (1 / 5)) = fun x => 10 * x * Real.exp (-(500 * x ^ 2)) :=
      funext benchmark_activation_eq
    rw [this]; fun_prop
  have hx2 : Continuous (eqX2 (paperParams d1 hd1)) := by
    have : eqX2 (paperParams d1 hd1) = fun x =>
        (5 / 14 : ℝ) * x + (25 / 7 : ℝ) * (10 * d1 - 9 / 50) *
          activation 10 (Real.sqrt (1 / 5)) x :=
      funext (benchmark_eqX2_eq d1 hd1)
    rw [this]; fun_prop
  have hS : eqCurveS (paperParams d1 hd1) = fun x =>
      -(1 / 10 : ℝ) * x - (1 / 10 + 10 * d1) * activation 10 (Real.sqrt (1 / 5)) x +
        (14 / 5 : ℝ) * activation 10 (Real.sqrt (1 / 5)) (eqX2 (paperParams d1 hd1) x) :=
    funext (benchmark_eqCurveS_eq d1 hd1)
  rw [hS]
  fun_prop

private lemma act_pos_bounds (x : ℝ) (hx : 0 < x) (m : ℕ) (hm : 0 < m)
    (lo hi : ℝ)
    (hnonneg : 0 ≤ 1 - (500 * x ^ 2 / m) + (500 * x ^ 2 / m) ^ 2 / 2 -
      (500 * x ^ 2 / m) ^ 3 / 6)
    (hlo : lo ≤ 10 * x * (1 - (500 * x ^ 2 / m) + (500 * x ^ 2 / m) ^ 2 / 2 -
      (500 * x ^ 2 / m) ^ 3 / 6) ^ m)
    (hhi : 10 * x * (1 - (500 * x ^ 2 / m) + (500 * x ^ 2 / m) ^ 2 / 2 -
      (500 * x ^ 2 / m) ^ 3 / 6 + (500 * x ^ 2 / m) ^ 4 / 24) ^ m ≤ hi) :
    lo ≤ activation 10 (Real.sqrt (1 / 5)) x ∧ activation 10 (Real.sqrt (1 / 5)) x ≤ hi := by
  rw [benchmark_activation_eq]
  have ht : 0 ≤ 500 * x ^ 2 := by positivity
  have hel := exp_neg_ge_split (500 * x ^ 2) m hm ht hnonneg
  have heh := exp_neg_le_split (500 * x ^ 2) m hm ht
  constructor
  · exact le_trans hlo (mul_le_mul_of_nonneg_left hel (by positivity))
  · exact le_trans (mul_le_mul_of_nonneg_left heh (by positivity)) hhi

private lemma act_interval_bounds (u a b : ℝ) (ha : 0 ≤ a) (hua : a ≤ u) (hub : u ≤ b)
    (m : ℕ) (hm : 0 < m) (lo hi : ℝ)
    (hnonneg : 0 ≤ 1 - (500 * b ^ 2 / m) + (500 * b ^ 2 / m) ^ 2 / 2 -
      (500 * b ^ 2 / m) ^ 3 / 6)
    (hlo : lo ≤ 10 * a * (1 - (500 * b ^ 2 / m) + (500 * b ^ 2 / m) ^ 2 / 2 -
      (500 * b ^ 2 / m) ^ 3 / 6) ^ m)
    (hhi : 10 * b * (1 - (500 * a ^ 2 / m) + (500 * a ^ 2 / m) ^ 2 / 2 -
      (500 * a ^ 2 / m) ^ 3 / 6 + (500 * a ^ 2 / m) ^ 4 / 24) ^ m ≤ hi) :
    lo ≤ activation 10 (Real.sqrt (1 / 5)) u ∧ activation 10 (Real.sqrt (1 / 5)) u ≤ hi := by
  rw [benchmark_activation_eq]
  have hu0 : 0 ≤ u := le_trans ha hua
  have hb0 : 0 ≤ b := le_trans hu0 hub
  have hsq_lo : 500 * a ^ 2 ≤ 500 * u ^ 2 := by nlinarith
  have hsq_hi : 500 * u ^ 2 ≤ 500 * b ^ 2 := by nlinarith
  have hel : (1 - (500 * b ^ 2 / m) + (500 * b ^ 2 / m) ^ 2 / 2 -
      (500 * b ^ 2 / m) ^ 3 / 6) ^ m ≤ Real.exp (-(500 * u ^ 2)) :=
    le_trans (exp_neg_ge_split (500 * b ^ 2) m hm (by positivity) hnonneg)
      (Real.exp_le_exp.mpr (by linarith))
  have heh : Real.exp (-(500 * u ^ 2)) ≤
      (1 - (500 * a ^ 2 / m) + (500 * a ^ 2 / m) ^ 2 / 2 -
      (500 * a ^ 2 / m) ^ 3 / 6 + (500 * a ^ 2 / m) ^ 4 / 24) ^ m :=
    le_trans (Real.exp_le_exp.mpr (by linarith))
      (exp_neg_le_split (500 * a ^ 2) m hm (by positivity))
  constructor
  · calc lo ≤ 10 * a * (1 - (500 * b ^ 2 / m) + (500 * b ^ 2 / m) ^ 2 / 2 -
          (500 * b ^ 2 / m) ^ 3 / 6) ^ m := hlo
      _ ≤ 10 * a * Real.exp (-(500 * u ^ 2)) :=
          mul_le_mul_of_nonneg_left hel (by positivity)
      _ ≤ 10 * u * Real.exp (-(500 * u ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
  · calc 10 * u * Real.exp (-(500 * u ^ 2))
        ≤ 10 * b * Real.exp (-(500 * u ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
      _ ≤ 10 * b * (1 - (500 * a ^ 2 / m) + (500 * a ^ 2 / m) ^ 2 / 2 -
          (500 * a ^ 2 / m) ^ 3 / 6 + (500 * a ^ 2 / m) ^ 4 / 24) ^ m :=
          mul_le_mul_of_nonneg_left heh (by positivity)
      _ ≤ hi := hhi

private lemma benchmark_paper_g2_ge (u : ℝ) (hu_lo : 6 / 100 ≤ u) (hu_hi : u ≤ 11 / 100) :
    (1 / 5 : ℝ) ≤ paperActivationDeriv sampleParams.eta sampleParams.sig u := by
  simp only [sampleParams, paperParams]
  rw [benchmark_paperActivationDeriv_eq]
  by_cases hmid : u ≤ 9 / 100
  · have hfac : (46 : ℝ) ≤ 10 * (1 + 1000 * u ^ 2) := by nlinarith
    have he : (1 / 100 : ℝ) ≤ Real.exp (-(500 * u ^ 2)) := by
      have h405 : (1 / 100 : ℝ) ≤ Real.exp (-(81 / 20 : ℝ)) := by
        have := exp_neg_ge_split (81 / 20) 8 (by norm_num) (by norm_num) (by norm_num)
        linarith
      exact le_trans h405 (Real.exp_le_exp.mpr (by nlinarith))
    exact le_trans (by norm_num : (1 / 5 : ℝ) ≤ 46 * (1 / 100))
      (mul_le_mul hfac he (by norm_num) (by linarith))
  · have hu_ge : (9 / 100 : ℝ) ≤ u := le_of_not_ge hmid
    have hfac : (91 : ℝ) ≤ 10 * (1 + 1000 * u ^ 2) := by nlinarith
    have he : (22 / 10000 : ℝ) ≤ Real.exp (-(500 * u ^ 2)) := by
      have h605 : (22 / 10000 : ℝ) ≤ Real.exp (-(121 / 20 : ℝ)) := by
        have := exp_neg_ge_split (121 / 20) 12 (by norm_num) (by norm_num) (by norm_num)
        linarith
      exact le_trans h605 (Real.exp_le_exp.mpr (by nlinarith))
    exact le_trans (by norm_num : (1 / 5 : ℝ) ≤ 91 * (22 / 10000))
      (mul_le_mul hfac he (by norm_num) (by linarith))

private lemma S_d1_001_signs :
    let P := paperParams (1 / 100) (by norm_num)
    eqCurveS P (1 / 100) < 0 ∧
    0 < eqCurveS P (1 / 10) ∧
    eqCurveS P (3 / 10) < 0 := by
  dsimp only
  set P := paperParams (1 / 100) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hf1 := act_pos_bounds (1 / 100) (by norm_num) 1 (by norm_num) (95 / 1000) (96 / 1000)
      (by norm_num) (by norm_num) (by norm_num)
    have hx2 : eqX2 P (1 / 100) < 0 := by
      rw [benchmark_eqX2_eq]; linarith
    have hf2 : activation 10 (Real.sqrt (1 / 5)) (eqX2 P (1 / 100)) < 0 := by
      rw [benchmark_activation_eq]
      exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
    rw [benchmark_eqCurveS_eq]
    linarith
  · have hf1 := act_pos_bounds (1 / 10) (by norm_num) 8 (by norm_num) (61 / 10000) (69 / 10000)
      (by norm_num) (by norm_num) (by norm_num)
    have hx2_lo : (336 / 10000 : ℝ) ≤ eqX2 P (1 / 10) := by
      rw [benchmark_eqX2_eq]; linarith
    have hx2_hi : eqX2 P (1 / 10) ≤ (340 / 10000 : ℝ) := by
      rw [benchmark_eqX2_eq]; linarith
    have hf2 := act_interval_bounds (eqX2 P (1 / 10)) (336 / 10000) (340 / 10000)
      (by norm_num) hx2_lo hx2_hi 4 (by norm_num) (18 / 100) (25 / 100)
      (by norm_num) (by norm_num) (by norm_num)
    rw [benchmark_eqCurveS_eq]
    linarith
  · have hf1_lo : 0 ≤ activation 10 (Real.sqrt (1 / 5)) (3 / 10) := by
      rw [benchmark_activation_eq]; positivity
    have hf1_hi : activation 10 (Real.sqrt (1 / 5)) (3 / 10) ≤ 1 / 1000000 := by
      rw [benchmark_activation_eq]
      have he := exp_neg_le_inv_two_pow (500 * (3 / 10 : ℝ) ^ 2) 45 (by norm_num)
      have := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 10 * (3 / 10))
      linarith
    have hx2_lo : (107 / 1000 : ℝ) ≤ eqX2 P (3 / 10) := by
      rw [benchmark_eqX2_eq]; linarith
    have hx2_hi : eqX2 P (3 / 10) ≤ (108 / 1000 : ℝ) := by
      rw [benchmark_eqX2_eq]; linarith
    have hf2 := act_interval_bounds (eqX2 P (3 / 10)) (107 / 1000) (108 / 1000)
      (by norm_num) hx2_lo hx2_hi 8 (by norm_num) 0 (4 / 1000)
      (by norm_num) (by norm_num) (by norm_num)
    rw [benchmark_eqCurveS_eq]
    linarith

private lemma S_d1_196_signs :
    0 < eqCurveS sampleParams (1 / 1000) ∧
    eqCurveS sampleParams (17 / 10000) < 0 ∧
    eqCurveS sampleParams (9 / 100) < 0 ∧
    0 < eqCurveS sampleParams (1 / 10) ∧
    0 < eqCurveS sampleParams (25 / 100) ∧
    eqCurveS sampleParams (28 / 100) < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hf1 := act_pos_bounds (1 / 1000) (by norm_num) 1 (by norm_num) (999 / 100000) (1 / 100)
      (by norm_num) (by norm_num) (by norm_num)
    have hx2_lo : (638 / 10000 : ℝ) ≤ eqX2 sampleParams (1 / 1000) := by
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hx2_hi : eqX2 sampleParams (1 / 1000) ≤ (640 / 10000 : ℝ) := by
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hf2 := act_interval_bounds (eqX2 sampleParams (1 / 1000)) (638 / 10000) (640 / 10000)
      (by norm_num) hx2_lo hx2_hi 4 (by norm_num) (8 / 100) (2 / 10)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [sampleParams] at hf2 ⊢
    rw [benchmark_eqCurveS_eq]
    linarith
  · have hf1 := act_pos_bounds (17 / 10000) (by norm_num) 1 (by norm_num) (169 / 10000) (17 / 1000)
      (by norm_num) (by norm_num) (by norm_num)
    have hx2_lo : (108 / 1000 : ℝ) ≤ eqX2 sampleParams (17 / 10000) := by
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hx2_hi : eqX2 sampleParams (17 / 10000) ≤ (109 / 1000 : ℝ) := by
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hf2 := act_interval_bounds (eqX2 sampleParams (17 / 10000)) (108 / 1000) (109 / 1000)
      (by norm_num) hx2_lo hx2_hi 8 (by norm_num) 0 (4 / 1000)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [sampleParams] at hf2 ⊢
    rw [benchmark_eqCurveS_eq]
    linarith
  · have hf1 := act_pos_bounds (9 / 100) (by norm_num) 8 (by norm_num) (151 / 10000) (158 / 10000)
      (by norm_num) (by norm_num) (by norm_num)
    have hx2_lo : (128 / 1000 : ℝ) ≤ eqX2 sampleParams (9 / 100) := by
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hx2_hi : eqX2 sampleParams (9 / 100) ≤ (134 / 1000 : ℝ) := by
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hf2 := act_interval_bounds (eqX2 sampleParams (9 / 100)) (128 / 1000) (134 / 1000)
      (by norm_num) hx2_lo hx2_hi 12 (by norm_num) 0 (2 / 1000)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [sampleParams] at hf2 ⊢
    rw [benchmark_eqCurveS_eq]
    linarith
  · have hf1 := act_pos_bounds (1 / 10) (by norm_num) 8 (by norm_num) (61 / 10000) (69 / 10000)
      (by norm_num) (by norm_num) (by norm_num)
    have hx2_lo : (74 / 1000 : ℝ) ≤ eqX2 sampleParams (1 / 10) := by
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hx2_hi : eqX2 sampleParams (1 / 10) ≤ (80 / 1000 : ℝ) := by
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hf2 := act_interval_bounds (eqX2 sampleParams (1 / 10)) (74 / 1000) (80 / 1000)
      (by norm_num) hx2_lo hx2_hi 8 (by norm_num) (25 / 1000) (6 / 100)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [sampleParams] at hf2 ⊢
    rw [benchmark_eqCurveS_eq]
    linarith
  · have hf1_lo : 0 ≤ activation 10 (Real.sqrt (1 / 5)) (25 / 100) := by
      rw [benchmark_activation_eq]; positivity
    have hf1_hi : activation 10 (Real.sqrt (1 / 5)) (25 / 100) ≤ 1 / 1000000 := by
      rw [benchmark_activation_eq]
      have he := exp_neg_le_inv_two_pow (500 * (25 / 100 : ℝ) ^ 2) 31 (by norm_num)
      have := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 10 * (25 / 100))
      linarith
    have hx2_lo : (89 / 1000 : ℝ) ≤ eqX2 sampleParams (25 / 100) := by
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hx2_hi : eqX2 sampleParams (25 / 100) ≤ (90 / 1000 : ℝ) := by
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hf2 := act_interval_bounds (eqX2 sampleParams (25 / 100)) (89 / 1000) (90 / 1000)
      (by norm_num) hx2_lo hx2_hi 8 (by norm_num) (15 / 1000) (25 / 1000)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [sampleParams] at hf2 ⊢
    rw [benchmark_eqCurveS_eq]
    linarith
  · have hf1_lo : 0 ≤ activation 10 (Real.sqrt (1 / 5)) (28 / 100) := by
      rw [benchmark_activation_eq]; positivity
    have hf1_hi : activation 10 (Real.sqrt (1 / 5)) (28 / 100) ≤ 1 / 1000000 := by
      rw [benchmark_activation_eq]
      have he := exp_neg_le_inv_two_pow (500 * (28 / 100 : ℝ) ^ 2) 39 (by norm_num)
      have := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 10 * (28 / 100))
      linarith
    have hx2_lo : (1 / 10 : ℝ) ≤ eqX2 sampleParams (28 / 100) := by
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hx2_hi : eqX2 sampleParams (28 / 100) ≤ (1001 / 10000 : ℝ) := by
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hf2 := act_interval_bounds (eqX2 sampleParams (28 / 100)) (1 / 10) (1001 / 10000)
      (by norm_num) hx2_lo hx2_hi 8 (by norm_num) 0 (7 / 1000)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [sampleParams] at hf2 ⊢
    rw [benchmark_eqCurveS_eq]
    linarith

/-- Solution 5 (Published Erratum #3 & Downstream Impact of Erratum #1 on Table 2):
    (1) **Refutation of Section 2.2 equilibrium-count claim ("three intersections for d1 < 0.0283")**:
        At `d1 = 0.01 < 0.0283`, proves existence of two strictly positive roots `0 < q1 < q2`
        of `eqCurveS`, yielding at least **five** strictly distinct equilibria `0, ±Q1, ±Q2` of
        the autonomous 4D TLTN ODE (Eq. 7).
    (2) **Complete existence & stability classification of all seven equilibria at `d1 = 0.196`
        (Table 2 Row 1), refuting Section 2.2's "all equilibria are unstable" claim**:
        Proves existence of three positive roots `r5 ∈ (0.001, 0.0017)`, `r3 ∈ (0.09, 0.10)`,
        `r1 ∈ (0.25, 0.28)` yielding seven strictly distinct equilibria `P0, ±P5, ±P3, ±P1` such that:
        - `P0, P3, P4` (3 equilibria) are **unstable** (each admits a positive real eigenvalue);
        - `P1, P2, P5, P6` (4 equilibria) are **strictly Hurwitz stable** (`IsHurwitzQuartic`,
          every complex eigenvalue satisfies `Re(z) < 0`), refuting Table 2;
        - Replacing the exact derivative `activationDeriv` with the published erroneous Eq. (14)
          formula `paperActivationDeriv` at `P1, P2, P5, P6` yields `charAlpha0 < 0` and a
          spurious positive real eigenvalue, explaining Table 2's erroneous classifications. -/
theorem solution_seven_equilibria_and_table2_stability_refutation :
    (let P01 := paperParams (1 / 100) (by norm_num)
     ∃ q1 q2 : ℝ, 1 / 100 < q1 ∧ q1 < 1 / 10 ∧ 1 / 10 < q2 ∧ q2 < 3 / 10 ∧
       IsEquilibrium P01 0 0 0 0 ∧
       IsEquilibrium P01 q1 (eqX2 P01 q1) (eqY1 P01 q1) (eqY2 P01 (eqX2 P01 q1)) ∧
       IsEquilibrium P01 (-q1) (eqX2 P01 (-q1)) (eqY1 P01 (-q1)) (eqY2 P01 (eqX2 P01 (-q1))) ∧
       IsEquilibrium P01 q2 (eqX2 P01 q2) (eqY1 P01 q2) (eqY2 P01 (eqX2 P01 q2)) ∧
       IsEquilibrium P01 (-q2) (eqX2 P01 (-q2)) (eqY1 P01 (-q2)) (eqY2 P01 (eqX2 P01 (-q2)))) ∧
    (∃ r5 r3 r1 : ℝ,
      1 / 1000 < r5 ∧ r5 < 17 / 10000 ∧
      9 / 100 < r3 ∧ r3 < 1 / 10 ∧
      25 / 100 < r1 ∧ r1 < 28 / 100 ∧
      IsEquilibrium sampleParams 0 0 0 0 ∧
      IsEquilibrium sampleParams r5 (eqX2 sampleParams r5) (eqY1 sampleParams r5)
        (eqY2 sampleParams (eqX2 sampleParams r5)) ∧
      IsEquilibrium sampleParams (-r5) (eqX2 sampleParams (-r5)) (eqY1 sampleParams (-r5))
        (eqY2 sampleParams (eqX2 sampleParams (-r5))) ∧
      IsEquilibrium sampleParams r3 (eqX2 sampleParams r3) (eqY1 sampleParams r3)
        (eqY2 sampleParams (eqX2 sampleParams r3)) ∧
      IsEquilibrium sampleParams (-r3) (eqX2 sampleParams (-r3)) (eqY1 sampleParams (-r3))
        (eqY2 sampleParams (eqX2 sampleParams (-r3))) ∧
      IsEquilibrium sampleParams r1 (eqX2 sampleParams r1) (eqY1 sampleParams r1)
        (eqY2 sampleParams (eqX2 sampleParams r1)) ∧
      IsEquilibrium sampleParams (-r1) (eqX2 sampleParams (-r1)) (eqY1 sampleParams (-r1))
        (eqY2 sampleParams (eqX2 sampleParams (-r1))) ∧
      (∀ s ∈ ({r5, -r5, r1, -r1} : Set ℝ),
        let g1 := activationDeriv sampleParams.eta sampleParams.sig s
        let g2 := activationDeriv sampleParams.eta sampleParams.sig (eqX2 sampleParams s)
        IsHurwitzQuartic (charAlpha3 sampleParams g1 g2) (charAlpha2 sampleParams g1 g2)
          (charAlpha1 sampleParams g1 g2) (charAlpha0 sampleParams g1 g2)) ∧
      (∀ s ∈ ({(0 : ℝ), r3, -r3} : Set ℝ),
        let g1 := activationDeriv sampleParams.eta sampleParams.sig s
        let g2 := activationDeriv sampleParams.eta sampleParams.sig (eqX2 sampleParams s)
        ∃ lam : ℝ, 0 < lam ∧
          charPolyReal (charAlpha3 sampleParams g1 g2) (charAlpha2 sampleParams g1 g2)
            (charAlpha1 sampleParams g1 g2) (charAlpha0 sampleParams g1 g2) lam = 0) ∧
      (∀ s ∈ ({r5, -r5, r1, -r1} : Set ℝ),
        let g1p := paperActivationDeriv sampleParams.eta sampleParams.sig s
        let g2p := paperActivationDeriv sampleParams.eta sampleParams.sig (eqX2 sampleParams s)
        charAlpha0 sampleParams g1p g2p < 0 ∧
        ∃ lam : ℝ, 0 < lam ∧
          charPolyReal (charAlpha3 sampleParams g1p g2p) (charAlpha2 sampleParams g1p g2p)
            (charAlpha1 sampleParams g1p g2p) (charAlpha0 sampleParams g1p g2p) lam = 0)) := by
  have hred : ∀ (d1 : ℝ) (hd1 : 0 ≤ d1) (x : ℝ),
      eqCurveS (paperParams d1 hd1) x = 0 →
      IsEquilibrium (paperParams d1 hd1) x (eqX2 (paperParams d1 hd1) x)
        (eqY1 (paperParams d1 hd1) x) (eqY2 (paperParams d1 hd1) (eqX2 (paperParams d1 hd1) x)) := by
    intro d1 hd1 x hx
    have hb12 : (paperParams d1 hd1).b12 ≠ 0 := by simp only [paperParams]; norm_num
    exact ((solution_equilibrium_reduction_and_symmetry (paperParams d1 hd1) hb12).1
      x (eqX2 (paperParams d1 hd1) x) (eqY1 (paperParams d1 hd1) x)
      (eqY2 (paperParams d1 hd1) (eqX2 (paperParams d1 hd1) x))).2 ⟨rfl, rfl, rfl, hx⟩
  have hoddS : ∀ (d1 : ℝ) (hd1 : 0 ≤ d1) (x : ℝ),
      eqCurveS (paperParams d1 hd1) x = 0 → eqCurveS (paperParams d1 hd1) (-x) = 0 := by
    intro d1 hd1 x hx
    have hb12 : (paperParams d1 hd1).b12 ≠ 0 := by simp only [paperParams]; norm_num
    rw [((solution_equilibrium_reduction_and_symmetry (paperParams d1 hd1) hb12).2.1 x).2, hx, neg_zero]
  constructor
  · dsimp only
    set P01 := paperParams (1 / 100) (by norm_num)
    have hcont := benchmark_eqCurveS_continuous (1 / 100) (by norm_num)
    rcases S_d1_001_signs with ⟨hs1, hs2, hs3⟩
    obtain ⟨q1, hq1_mem, hq1_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 100 : ℝ) ≤ 1 / 10)
      hcont.continuousOn ⟨le_of_lt hs1, le_of_lt hs2⟩
    obtain ⟨q2, hq2_mem, hq2_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 10 : ℝ) ≤ 3 / 10)
      hcont.continuousOn ⟨le_of_lt hs3, le_of_lt hs2⟩
    have hq1_lo : 1 / 100 < q1 := lt_of_le_of_ne hq1_mem.1 (by intro h; rw [← h] at hq1_eq; linarith)
    have hq1_hi : q1 < 1 / 10 := lt_of_le_of_ne hq1_mem.2 (by intro h; rw [h] at hq1_eq; linarith)
    have hq2_lo : 1 / 10 < q2 := lt_of_le_of_ne hq2_mem.1 (by intro h; rw [← h] at hq2_eq; linarith)
    have hq2_hi : q2 < 3 / 10 := lt_of_le_of_ne hq2_mem.2 (by intro h; rw [h] at hq2_eq; linarith)
    refine ⟨q1, q2, hq1_lo, hq1_hi, hq2_lo, hq2_hi, ?_,
      hred _ _ q1 hq1_eq, hred _ _ (-q1) (hoddS _ _ q1 hq1_eq),
      hred _ _ q2 hq2_eq, hred _ _ (-q2) (hoddS _ _ q2 hq2_eq)⟩
    simp [IsEquilibrium, tltnRhs, activation]
  · have hcont : Continuous (eqCurveS sampleParams) :=
      benchmark_eqCurveS_continuous (196 / 1000) (by norm_num)
    rcases S_d1_196_signs with ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨r5, hr5_mem, hr5_eq⟩ := intermediate_value_Icc'
      (by norm_num : (1 / 1000 : ℝ) ≤ 17 / 10000) hcont.continuousOn ⟨le_of_lt h2, le_of_lt h1⟩
    obtain ⟨r3, hr3_mem, hr3_eq⟩ := intermediate_value_Icc
      (by norm_num : (9 / 100 : ℝ) ≤ 1 / 10) hcont.continuousOn ⟨le_of_lt h3, le_of_lt h4⟩
    obtain ⟨r1, hr1_mem, hr1_eq⟩ := intermediate_value_Icc'
      (by norm_num : (25 / 100 : ℝ) ≤ 28 / 100) hcont.continuousOn ⟨le_of_lt h6, le_of_lt h5⟩
    have hr5_lo : 1 / 1000 < r5 := lt_of_le_of_ne hr5_mem.1 (by intro h; rw [← h] at hr5_eq; linarith)
    have hr5_hi : r5 < 17 / 10000 := lt_of_le_of_ne hr5_mem.2 (by intro h; rw [h] at hr5_eq; linarith)
    have hr3_lo : 9 / 100 < r3 := lt_of_le_of_ne hr3_mem.1 (by intro h; rw [← h] at hr3_eq; linarith)
    have hr3_hi : r3 < 1 / 10 := lt_of_le_of_ne hr3_mem.2 (by intro h; rw [h] at hr3_eq; linarith)
    have hr1_lo : 25 / 100 < r1 := lt_of_le_of_ne hr1_mem.1 (by intro h; rw [← h] at hr1_eq; linarith)
    have hr1_hi : r1 < 28 / 100 := lt_of_le_of_ne hr1_mem.2 (by intro h; rw [h] at hr1_eq; linarith)
    have hb12 : sampleParams.b12 ≠ 0 := by simp only [sampleParams, paperParams]; norm_num
    have h_even_true : ∀ u : ℝ,
        activationDeriv sampleParams.eta sampleParams.sig (-u) =
          activationDeriv sampleParams.eta sampleParams.sig u := fun u =>
      ((solution_activation_deriv_bounds_and_eq14_erratum sampleParams.eta sampleParams.sig
        sampleParams.heta sampleParams.hsig).2.1 u).2
    have h_even_paper : ∀ u : ℝ,
        paperActivationDeriv sampleParams.eta sampleParams.sig (-u) =
          paperActivationDeriv sampleParams.eta sampleParams.sig u := by
      intro u; simp only [paperActivationDeriv]
      have hsq : (sampleParams.eta * -u / sampleParams.sig) ^ 2 =
          (sampleParams.eta * u / sampleParams.sig) ^ 2 := by ring
      rw [hsq]
    have hx2_odd : ∀ u : ℝ, eqX2 sampleParams (-u) = -eqX2 sampleParams u := fun u =>
      ((solution_equilibrium_reduction_and_symmetry sampleParams hb12).2.1 u).1
    have hr5_x2_lo : (6 / 100 : ℝ) ≤ eqX2 sampleParams r5 := by
      have hf5_lo : (99 / 10000 : ℝ) ≤ activation 10 (Real.sqrt (1 / 5)) r5 :=
        (act_interval_bounds r5 (1 / 1000) (17 / 10000) (by norm_num)
          (le_of_lt hr5_lo) (le_of_lt hr5_hi) 1 (by norm_num) (99 / 10000) (2 / 100)
          (by norm_num) (by norm_num) (by norm_num)).1
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hr5_x2_hi : eqX2 sampleParams r5 ≤ (11 / 100 : ℝ) := by
      have hf5_hi : activation 10 (Real.sqrt (1 / 5)) r5 ≤ (17 / 1000 : ℝ) :=
        (act_interval_bounds r5 (1 / 1000) (17 / 10000) (by norm_num)
          (le_of_lt hr5_lo) (le_of_lt hr5_hi) 1 (by norm_num) (99 / 10000) (17 / 1000)
          (by norm_num) (by norm_num) (by norm_num)).2
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hr5_g1 : -(1 / 1000 : ℝ) ≤ activationDeriv sampleParams.eta sampleParams.sig r5 := by
      have heta_eq : sampleParams.eta = 10 := rfl
      have hsig_eq : sampleParams.sig = Real.sqrt (1 / 5) := rfl
      rw [heta_eq, hsig_eq, benchmark_activationDeriv_eq]
      have h1 : 0 < 1 - 1000 * r5 ^ 2 := by nlinarith
      have hpos : 0 < 10 * (1 - 1000 * r5 ^ 2) * Real.exp (-(500 * r5 ^ 2)) :=
        mul_pos (by linarith) (Real.exp_pos _)
      linarith
    have hr5_g2 : activationDeriv sampleParams.eta sampleParams.sig (eqX2 sampleParams r5) ≤ 0 := by
      have heta_eq : sampleParams.eta = 10 := rfl
      have hsig_eq : sampleParams.sig = Real.sqrt (1 / 5) := rfl
      rw [heta_eq, hsig_eq, benchmark_activationDeriv_eq]
      have hneg : 1 - 1000 * (eqX2 sampleParams r5) ^ 2 ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
    have hr1_x2_lo : (89 / 1000 : ℝ) ≤ eqX2 sampleParams r1 := by
      have hf1_nn : 0 ≤ activation 10 (Real.sqrt (1 / 5)) r1 := by
        rw [benchmark_activation_eq]; positivity
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hr1_x2_hi : eqX2 sampleParams r1 ≤ (101 / 1000 : ℝ) := by
      have hf1_hi : activation 10 (Real.sqrt (1 / 5)) r1 ≤ 1 / 1000000 := by
        rw [benchmark_activation_eq]
        have he := exp_neg_le_inv_two_pow (500 * r1 ^ 2) 31 (by norm_num; nlinarith)
        have := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 10 * r1)
        nlinarith
      simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
    have hr1_g1 : -(1 / 1000 : ℝ) ≤ activationDeriv sampleParams.eta sampleParams.sig r1 := by
      have heta_eq : sampleParams.eta = 10 := rfl
      have hsig_eq : sampleParams.sig = Real.sqrt (1 / 5) := rfl
      rw [heta_eq, hsig_eq, benchmark_activationDeriv_eq]
      have he := exp_neg_le_inv_two_pow (500 * r1 ^ 2) 31 (by norm_num; nlinarith)
      have hbound : 10 * (1000 * r1 ^ 2 - 1) * Real.exp (-(500 * r1 ^ 2)) ≤ 1 / 1000 := by
        have hfac_hi : 10 * (1000 * r1 ^ 2 - 1) ≤ 800 := by nlinarith
        have := mul_le_mul hfac_hi he (le_of_lt (Real.exp_pos _)) (by norm_num)
        linarith
      linarith
    have hr1_g2 : activationDeriv sampleParams.eta sampleParams.sig (eqX2 sampleParams r1) ≤ 0 := by
      have heta_eq : sampleParams.eta = 10 := rfl
      have hsig_eq : sampleParams.sig = Real.sqrt (1 / 5) := rfl
      rw [heta_eq, hsig_eq, benchmark_activationDeriv_eq]
      have hneg : 1 - 1000 * (eqX2 sampleParams r1) ^ 2 ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
    have hr3_g1 : activationDeriv sampleParams.eta sampleParams.sig r3 ≤ -(1 / 10) := by
      have heta_eq : sampleParams.eta = 10 := rfl
      have hsig_eq : sampleParams.sig = Real.sqrt (1 / 5) := rfl
      rw [heta_eq, hsig_eq, benchmark_activationDeriv_eq]
      have h1 : 10 * (1 - 1000 * r3 ^ 2) ≤ -71 := by nlinarith
      have he : (1 / 200 : ℝ) ≤ Real.exp (-(500 * r3 ^ 2)) := by
        have h5 : (1 / 200 : ℝ) ≤ Real.exp (-5) := by
          have := exp_neg_ge_split 5 8 (by norm_num) (by norm_num) (by norm_num)
          linarith
        exact le_trans h5 (Real.exp_le_exp.mpr (by nlinarith))
      have hmul : 10 * (1 - 1000 * r3 ^ 2) * Real.exp (-(500 * r3 ^ 2)) ≤ -71 * (1 / 200) := by
        calc 10 * (1 - 1000 * r3 ^ 2) * Real.exp (-(500 * r3 ^ 2))
            ≤ -71 * Real.exp (-(500 * r3 ^ 2)) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
          _ ≤ -71 * (1 / 200) := by linarith
      linarith
    have hr3_g2 : activationDeriv sampleParams.eta sampleParams.sig (eqX2 sampleParams r3) ≤ 0 := by
      have hf3_nn : 0 ≤ activation 10 (Real.sqrt (1 / 5)) r3 := by
        rw [benchmark_activation_eq]; positivity
      have hx2_lo : (9 / 280 : ℝ) ≤ eqX2 sampleParams r3 := by
        simp only [sampleParams]; rw [benchmark_eqX2_eq]; linarith
      have heta_eq : sampleParams.eta = 10 := rfl
      have hsig_eq : sampleParams.sig = Real.sqrt (1 / 5) := rfl
      rw [heta_eq, hsig_eq, benchmark_activationDeriv_eq]
      have hneg : 1 - 1000 * (eqX2 sampleParams r3) ^ 2 ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
    refine ⟨r5, r3, r1, hr5_lo, hr5_hi, hr3_lo, hr3_hi, hr1_lo, hr1_hi,
      nonvacuous.2.1,
      hred _ _ r5 hr5_eq, hred _ _ (-r5) (hoddS _ _ r5 hr5_eq),
      hred _ _ r3 hr3_eq, hred _ _ (-r3) (hoddS _ _ r3 hr3_eq),
      hred _ _ r1 hr1_eq, hred _ _ (-r1) (hoddS _ _ r1 hr1_eq), ?_, ?_, ?_⟩
    · intro s hs
      dsimp only
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact benchmark_hurwitz_box (196 / 1000) _ _ (by norm_num) (by norm_num) hr5_g1 hr5_g2
      · rw [h_even_true, hx2_odd, h_even_true]
        exact benchmark_hurwitz_box (196 / 1000) _ _ (by norm_num) (by norm_num) hr5_g1 hr5_g2
      · exact benchmark_hurwitz_box (196 / 1000) _ _ (by norm_num) (by norm_num) hr1_g1 hr1_g2
      · rw [h_even_true, hx2_odd, h_even_true]
        exact benchmark_hurwitz_box (196 / 1000) _ _ (by norm_num) (by norm_num) hr1_g1 hr1_g2
    · intro s hs
      dsimp only
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · have hx20 : eqX2 sampleParams 0 = 0 := by simp [eqX2, activation]
        rw [hx20, nonvacuous.2.2.1]
        exact (solution_routh_hurwitz_quartic_and_stability_region.2.2.2.1 (196 / 1000)
          (by norm_num)).2.2 (by norm_num)
      · exact (solution_routh_hurwitz_quartic_and_stability_region.2.2.2.2.1 (196 / 1000) _ _
          (by norm_num) hr3_g1 hr3_g2).2
      · rw [h_even_true, hx2_odd, h_even_true]
        exact (solution_routh_hurwitz_quartic_and_stability_region.2.2.2.2.1 (196 / 1000) _ _
          (by norm_num) hr3_g1 hr3_g2).2
    · intro s hs
      dsimp only
      have hgp_nn : ∀ u : ℝ, 0 ≤ paperActivationDeriv sampleParams.eta sampleParams.sig u := fun u =>
        le_of_lt ((solution_activation_deriv_bounds_and_eq14_erratum sampleParams.eta sampleParams.sig
          sampleParams.heta sampleParams.hsig).2.2.2.2.2.2.2.2.1 u)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact solution_routh_hurwitz_quartic_and_stability_region.2.2.2.2.2 (196 / 1000) _ _
          (by norm_num) (hgp_nn _) (benchmark_paper_g2_ge _ hr5_x2_lo hr5_x2_hi)
      · rw [h_even_paper, hx2_odd, h_even_paper]
        exact solution_routh_hurwitz_quartic_and_stability_region.2.2.2.2.2 (196 / 1000) _ _
          (by norm_num) (hgp_nn _) (benchmark_paper_g2_ge _ hr5_x2_lo hr5_x2_hi)
      · exact solution_routh_hurwitz_quartic_and_stability_region.2.2.2.2.2 (196 / 1000) _ _
          (by norm_num) (hgp_nn _) (benchmark_paper_g2_ge _ (by linarith) (by linarith))
      · rw [h_even_paper, hx2_odd, h_even_paper]
        exact solution_routh_hurwitz_quartic_and_stability_region.2.2.2.2.2 (196 / 1000) _ _
          (by norm_num) (hgp_nn _) (benchmark_paper_g2_ge _ (by linarith) (by linarith))

/-! ### Solution 6: Global dissipativity & compact forward-invariant absorbing box for Eq. (4) -/

private lemma scalar_dissipativity_abs_nonneg (u u' : ℝ → ℝ) (k M τ : ℝ)
    (hk : 0 < k) (hτ : 0 ≤ τ)
    (hderiv : ∀ s : ℝ, HasDerivAt u (u' s) s)
    (hbound : ∀ s : ℝ, 0 ≤ s → |u' s + k * u s| ≤ M) :
    |u τ| ≤ |u 0| * Real.exp (-k * τ) + (M / k) * (1 - Real.exp (-k * τ)) := by
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have hupper : ∀ v v' : ℝ → ℝ, (∀ s : ℝ, HasDerivAt v (v' s) s) →
      (∀ s : ℝ, 0 ≤ s → v' s ≤ M - k * v s) →
      v τ ≤ v 0 * Real.exp (-k * τ) + (M / k) * (1 - Real.exp (-k * τ)) := by
    intro v v' hdv hvle
    let g : ℝ → ℝ := fun s => Real.exp (k * s) * (v s - M / k)
    have hg : ∀ s : ℝ, HasDerivAt g (Real.exp (k * s) * (v' s + k * v s - M)) s := by
      intro s
      have he : HasDerivAt (fun x : ℝ => Real.exp (k * x)) (Real.exp (k * s) * k) s := by
        simpa using ((hasDerivAt_id s).const_mul k).exp
      have hsub : HasDerivAt (fun x : ℝ => v x - M / k) (v' s) s := (hdv s).sub_const (M / k)
      have hmul : HasDerivAt (fun x : ℝ => Real.exp (k * x) * (v x - M / k))
          (Real.exp (k * s) * k * (v s - M / k) + Real.exp (k * s) * v' s) s :=
        he.mul hsub
      convert hmul using 1
      field_simp [hk_ne]
      ring
    have hgt : g τ ≤ g 0 := by
      by_cases hτ0 : τ = 0
      · rw [hτ0]
      · have hlt : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
        obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope g hlt
          (fun x _ => (hg x).continuousAt.continuousWithinAt)
          (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
        rw [(hg c).deriv] at hc
        have hdg : Real.exp (k * c) * (v' c + k * v c - M) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
            (by linarith [hvle c (le_of_lt hc_mem.1)])
        have hslope : (g τ - g 0) / (τ - 0) ≤ 0 := by linarith
        have hm := mul_nonpos_of_nonpos_of_nonneg hslope (le_of_lt hlt)
        have hdiv : (g τ - g 0) / (τ - 0) * τ = g τ - g 0 := by
          field_simp [ne_of_gt hlt]; ring
        linarith
    simp only [g, mul_zero, Real.exp_zero, one_mul] at hgt
    have hm := mul_le_mul_of_nonneg_left hgt (le_of_lt (Real.exp_pos (-k * τ)))
    have hcancel : Real.exp (-k * τ) * (Real.exp (k * τ) * (v τ - M / k)) = v τ - M / k := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -k * τ + k * τ = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hcancel] at hm
    linarith
  have hp := hupper u u' hderiv (fun s hs => by linarith [(abs_le.mp (hbound s hs)).2])
  have hn := hupper (fun s => -u s) (fun s => -u' s) (fun s => (hderiv s).neg)
    (fun s hs => by linarith [(abs_le.mp (hbound s hs)).1])
  have he_nn : 0 ≤ Real.exp (-k * τ) := le_of_lt (Real.exp_pos _)
  rw [abs_le]
  exact ⟨by have := mul_le_mul_of_nonneg_right (neg_le_abs (u 0)) he_nn; linarith,
         by have := mul_le_mul_of_nonneg_right (le_abs_self (u 0)) he_nn; linarith⟩

/-- Solution 6 (Global Dissipativity & Forward-Invariant Absorbing Box for Eq. 4):
    For any solution `(x1, x2, y1, y2)` of the full non-autonomous 4D TLTN ODE (Eq. 4) with
    `I1(τ) = Im * sin(2π F1 τ)` and `I2 = 0`, using `Mf = P.sig / sqrt(2 e)`:
    (1) The tabu variables decay exponentially into the forward-invariant slab
        `|y_i(τ)| ≤ |y_i(0)| e^{-c_i τ} + (P.d_i * Mf / P.c_i)(1 - e^{-c_i τ})`;
    (2) Whenever `|y_i(0)| ≤ P.d_i * Mf / P.c_i`, both `|y_i(τ)|` stay in that slab for all `τ ≥ 0`,
        and the neuron states decay exponentially into the explicit compact forward-invariant
        absorbing box `|x1| ≤ Rx1`, `|x2| ≤ Rx2`. -/
theorem solution_nonautonomous_global_dissipativity
    (P : TLTNParams) (Im F1 : ℝ) (x1 x2 y1 y2 : ℝ → ℝ)
    (hsol : ∀ τ : ℝ,
      HasDerivAt x1 (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
        (x1 τ) (x2 τ) (y1 τ) (y2 τ)).1 τ ∧
      HasDerivAt x2 (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
        (x1 τ) (x2 τ) (y1 τ) (y2 τ)).2.1 τ ∧
      HasDerivAt y1 (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
        (x1 τ) (x2 τ) (y1 τ) (y2 τ)).2.2.1 τ ∧
      HasDerivAt y2 (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
        (x1 τ) (x2 τ) (y1 τ) (y2 τ)).2.2.2 τ) :
    let Mf := P.sig / Real.sqrt (2 * Real.exp 1)
    let Ry1 := P.d1 * Mf / P.c1
    let Ry2 := P.d2 * Mf / P.c2
    let Rx1 := ((|P.b11| + |P.b12|) * Mf + Ry1 + |Im|) / P.a1
    let Rx2 := ((|P.b21| + |P.b22|) * Mf + Ry2) / P.a2
    (∀ τ : ℝ, 0 ≤ τ →
      |y1 τ| ≤ |y1 0| * Real.exp (-P.c1 * τ) + Ry1 * (1 - Real.exp (-P.c1 * τ)) ∧
      |y2 τ| ≤ |y2 0| * Real.exp (-P.c2 * τ) + Ry2 * (1 - Real.exp (-P.c2 * τ))) ∧
    (|y1 0| ≤ Ry1 → |y2 0| ≤ Ry2 → ∀ τ : ℝ, 0 ≤ τ →
      |y1 τ| ≤ Ry1 ∧ |y2 τ| ≤ Ry2 ∧
      |x1 τ| ≤ |x1 0| * Real.exp (-P.a1 * τ) + Rx1 * (1 - Real.exp (-P.a1 * τ)) ∧
      |x2 τ| ≤ |x2 0| * Real.exp (-P.a2 * τ) + Rx2 * (1 - Real.exp (-P.a2 * τ))) ∧
    (|x1 0| ≤ Rx1 → |x2 0| ≤ Rx2 → |y1 0| ≤ Ry1 → |y2 0| ≤ Ry2 → ∀ τ : ℝ, 0 ≤ τ →
      |x1 τ| ≤ Rx1 ∧ |x2 τ| ≤ Rx2 ∧ |y1 τ| ≤ Ry1 ∧ |y2 τ| ≤ Ry2) := by
  dsimp only
  set Mf := P.sig / Real.sqrt (2 * Real.exp 1)
  set Ry1 := P.d1 * Mf / P.c1
  set Ry2 := P.d2 * Mf / P.c2
  set Rx1 := ((|P.b11| + |P.b12|) * Mf + Ry1 + |Im|) / P.a1
  set Rx2 := ((|P.b21| + |P.b22|) * Mf + Ry2) / P.a2
  have hf_le : ∀ u : ℝ, |activation P.eta P.sig u| ≤ Mf :=
    (solution_activation_deriv_bounds_and_eq14_erratum P.eta P.sig P.heta P.hsig).2.2.1
  have hy_bounds : ∀ τ : ℝ, 0 ≤ τ →
      |y1 τ| ≤ |y1 0| * Real.exp (-P.c1 * τ) + Ry1 * (1 - Real.exp (-P.c1 * τ)) ∧
      |y2 τ| ≤ |y2 0| * Real.exp (-P.c2 * τ) + Ry2 * (1 - Real.exp (-P.c2 * τ)) := by
    intro τ hτ
    constructor
    · exact scalar_dissipativity_abs_nonneg y1 _ P.c1 (P.d1 * Mf) τ P.hc1 hτ
        (fun s => (hsol s).2.2.1) (fun s _ => by
          simp only [tltnRhs]
          have : -P.c1 * y1 s - P.d1 * activation P.eta P.sig (x1 s) + P.c1 * y1 s =
              -(P.d1 * activation P.eta P.sig (x1 s)) := by ring
          rw [this, abs_neg, abs_mul, abs_of_nonneg P.hd1]
          exact mul_le_mul_of_nonneg_left (hf_le (x1 s)) P.hd1)
    · exact scalar_dissipativity_abs_nonneg y2 _ P.c2 (P.d2 * Mf) τ P.hc2 hτ
        (fun s => (hsol s).2.2.2) (fun s _ => by
          simp only [tltnRhs]
          have : -P.c2 * y2 s - P.d2 * activation P.eta P.sig (x2 s) + P.c2 * y2 s =
              -(P.d2 * activation P.eta P.sig (x2 s)) := by ring
          rw [this, abs_neg, abs_mul, abs_of_nonneg P.hd2]
          exact mul_le_mul_of_nonneg_left (hf_le (x2 s)) P.hd2)
  have hslab : |y1 0| ≤ Ry1 → |y2 0| ≤ Ry2 → ∀ τ : ℝ, 0 ≤ τ →
      |y1 τ| ≤ Ry1 ∧ |y2 τ| ≤ Ry2 ∧
      |x1 τ| ≤ |x1 0| * Real.exp (-P.a1 * τ) + Rx1 * (1 - Real.exp (-P.a1 * τ)) ∧
      |x2 τ| ≤ |x2 0| * Real.exp (-P.a2 * τ) + Rx2 * (1 - Real.exp (-P.a2 * τ)) := by
    intro hy10 hy20 τ hτ
    have hy_inv : ∀ s : ℝ, 0 ≤ s → |y1 s| ≤ Ry1 ∧ |y2 s| ≤ Ry2 := by
      intro s hs
      rcases hy_bounds s hs with ⟨h1, h2⟩
      have he1 : 0 < Real.exp (-P.c1 * s) := Real.exp_pos _
      have he2 : 0 < Real.exp (-P.c2 * s) := Real.exp_pos _
      exact ⟨by nlinarith, by nlinarith⟩
    refine ⟨(hy_inv τ hτ).1, (hy_inv τ hτ).2, ?_, ?_⟩
    · exact scalar_dissipativity_abs_nonneg x1 _ P.a1 ((|P.b11| + |P.b12|) * Mf + Ry1 + |Im|)
        τ P.ha1 hτ (fun s => (hsol s).1) (fun s hs => by
          simp only [tltnRhs]
          have hsimp : -P.a1 * x1 s + P.b11 * activation P.eta P.sig (x1 s) +
              P.b12 * activation P.eta P.sig (x2 s) + y1 s +
              Im * Real.sin (2 * Real.pi * F1 * s) + P.a1 * x1 s =
              P.b11 * activation P.eta P.sig (x1 s) +
              P.b12 * activation P.eta P.sig (x2 s) + y1 s +
              Im * Real.sin (2 * Real.pi * F1 * s) := by ring
          rw [hsimp]
          have h1 := abs_add_le (P.b11 * activation P.eta P.sig (x1 s) +
              P.b12 * activation P.eta P.sig (x2 s) + y1 s) (Im * Real.sin (2 * Real.pi * F1 * s))
          have h2 := abs_add_le (P.b11 * activation P.eta P.sig (x1 s) +
              P.b12 * activation P.eta P.sig (x2 s)) (y1 s)
          have h3 := abs_add_le (P.b11 * activation P.eta P.sig (x1 s))
              (P.b12 * activation P.eta P.sig (x2 s))
          have hb1 : |P.b11 * activation P.eta P.sig (x1 s)| ≤ |P.b11| * Mf := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_le _) (abs_nonneg _)
          have hb2 : |P.b12 * activation P.eta P.sig (x2 s)| ≤ |P.b12| * Mf := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_le _) (abs_nonneg _)
          have hsin : |Im * Real.sin (2 * Real.pi * F1 * s)| ≤ |Im| := by
            rw [abs_mul]
            have := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * Real.pi * F1 * s))
              (abs_nonneg Im)
            linarith
          linarith [(hy_inv s hs).1])
    · exact scalar_dissipativity_abs_nonneg x2 _ P.a2 ((|P.b21| + |P.b22|) * Mf + Ry2)
        τ P.ha2 hτ (fun s => (hsol s).2.1) (fun s hs => by
          simp only [tltnRhs, add_zero]
          have hsimp : -P.a2 * x2 s + P.b21 * activation P.eta P.sig (x1 s) +
              P.b22 * activation P.eta P.sig (x2 s) + y2 s + P.a2 * x2 s =
              P.b21 * activation P.eta P.sig (x1 s) +
              P.b22 * activation P.eta P.sig (x2 s) + y2 s := by ring
          rw [hsimp]
          have h2 := abs_add_le (P.b21 * activation P.eta P.sig (x1 s) +
              P.b22 * activation P.eta P.sig (x2 s)) (y2 s)
          have h3 := abs_add_le (P.b21 * activation P.eta P.sig (x1 s))
              (P.b22 * activation P.eta P.sig (x2 s))
          have hb1 : |P.b21 * activation P.eta P.sig (x1 s)| ≤ |P.b21| * Mf := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_le _) (abs_nonneg _)
          have hb2 : |P.b22 * activation P.eta P.sig (x2 s)| ≤ |P.b22| * Mf := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_le _) (abs_nonneg _)
          linarith [(hy_inv s hs).2])
  refine ⟨hy_bounds, hslab, ?_⟩
  intro hx10 hx20 hy10 hy20 τ hτ
  rcases hslab hy10 hy20 τ hτ with ⟨hy1t, hy2t, hx1t, hx2t⟩
  have he1 : 0 < Real.exp (-P.a1 * τ) := Real.exp_pos _
  have he2 : 0 < Real.exp (-P.a2 * τ) := Real.exp_pos _
  exact ⟨by nlinarith, by nlinarith, hy1t, hy2t⟩

/-! ### Solution 7: Analog circuit equivalence (Eq. 15) & Eq. (16) factor-of-10 errata -/

/-- Solution 7 (Eqs. 15–16 & Published Erratum #4):
    (1) Under the exact time scaling `t = τ * R * C`, `X_i(t) = x_i(τ)`, `Y_i(t) = y_i(τ)` and
        component relations `R1 = R/a1, R2 = R/|b11|, R3 = R/b12, R4 = R/a2, R5 = R/|b21|,
        R6 = R/b22, R7 = R/c1, R8 = R/c2, Rd1 = R/d1, R9 = R/d2, Am = Im, f1 = F1/(R*C)` (with
        Eq. 5 signs `b11 < 0, b12 > 0, b21 < 0, b22 > 0, d1 > 0, d2 > 0`), any solution of the
        dimensionless TLTN ODE (Eq. 4) satisfies the analog electronic circuit ODE (Eq. 15) exactly.
    (2) **Published Erratum #4 (Eq. 16 factor-of-10 arithmetic errors)**:
        For `R = 10000 Ω (10 kΩ)`, `C = 10^{-8} F (10 nF)`, `d2 = 0.3`, `F1 = 0.2`,
        the exact scaling values are `R9 = R / d2 = 100000 / 3 Ω (≈ 33.33 kΩ) ≠ 3330 Ω (3.33 kΩ)`
        and `f1 = F1 / (R * C) = 2000 Hz (2 kHz) ≠ 20000 Hz (20 kHz)` — each published value in
        Eq. (16) is off by a factor of 10, while all eight other resistor values match Eq. (16). -/
theorem solution_analog_circuit_equivalence_and_eq16_errata :
    (∀ (P : TLTNParams) (K : CircuitParams) (Im F1 : ℝ),
        P.b11 < 0 → 0 < P.b12 → P.b21 < 0 → 0 < P.b22 →
        0 < P.d1 → 0 < P.d2 →
        K.R1 = K.R / P.a1 → K.R2 = K.R / (-P.b11) →
        K.R3 = K.R / P.b12 → K.R4 = K.R / P.a2 →
        K.R5 = K.R / (-P.b21) → K.R6 = K.R / P.b22 →
        K.R7 = K.R / P.c1 → K.R8 = K.R / P.c2 →
        K.Rd1 = K.R / P.d1 → K.R9 = K.R / P.d2 →
        K.Am = Im → K.f1 = F1 / (K.R * K.C) →
        ∀ (x1 x2 y1 y2 : ℝ → ℝ),
      (∀ τ : ℝ,
        HasDerivAt x1 (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
          (x1 τ) (x2 τ) (y1 τ) (y2 τ)).1 τ ∧
        HasDerivAt x2 (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
          (x1 τ) (x2 τ) (y1 τ) (y2 τ)).2.1 τ ∧
        HasDerivAt y1 (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
          (x1 τ) (x2 τ) (y1 τ) (y2 τ)).2.2.1 τ ∧
        HasDerivAt y2 (tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
          (x1 τ) (x2 τ) (y1 τ) (y2 τ)).2.2.2 τ) →
      let X1 := fun t => x1 (t / (K.R * K.C))
      let X2 := fun t => x2 (t / (K.R * K.C))
      let Y1 := fun t => y1 (t / (K.R * K.C))
      let Y2 := fun t => y2 (t / (K.R * K.C))
      ∀ t : ℝ,
        HasDerivAt X1 (circuitRhs K P.eta P.sig t (X1 t) (X2 t) (Y1 t) (Y2 t)).1 t ∧
        HasDerivAt X2 (circuitRhs K P.eta P.sig t (X1 t) (X2 t) (Y1 t) (Y2 t)).2.1 t ∧
        HasDerivAt Y1 (circuitRhs K P.eta P.sig t (X1 t) (X2 t) (Y1 t) (Y2 t)).2.2.1 t ∧
        HasDerivAt Y2 (circuitRhs K P.eta P.sig t (X1 t) (X2 t) (Y1 t) (Y2 t)).2.2.2 t) ∧
    (let R : ℝ := 10000
     let C : ℝ := 1 / (10 : ℝ) ^ 8
     R * C = 1 / 10000 ∧
     R / (1 / 10 : ℝ) = 100000 ∧
     R / (14 / 5 : ℝ) = 25000 / 7 ∧
     R / (4 : ℝ) = 2500 ∧
     R / (3 / 10 : ℝ) = 100000 / 3 ∧
     R / (3 / 10 : ℝ) ≠ 3330 ∧
     (2 / 10 : ℝ) / (R * C) = 2000 ∧
     (2 / 10 : ℝ) / (R * C) ≠ 20000) := by
  constructor
  · intro P K Im F1 hb11 hb12 hb21 hb22 hd1 hd2
      hR1 hR2 hR3 hR4 hR5 hR6 hR7 hR8 hRd1 hR9 hAm hf1 x1 x2 y1 y2 hsol X1 X2 Y1 Y2 t
    have hR_ne : K.R ≠ 0 := ne_of_gt K.hR
    have hC_ne : K.C ≠ 0 := ne_of_gt K.hC
    have hdiv : HasDerivAt (fun s : ℝ => s / (K.R * K.C)) (1 / (K.R * K.C)) t := by
      simpa using (hasDerivAt_id t).div_const (K.R * K.C)
    set τ := t / (K.R * K.C)
    rcases hsol τ with ⟨hd_x1, hd_x2, hd_y1, hd_y2⟩
    have ha1_ne : P.a1 ≠ 0 := ne_of_gt P.ha1
    have ha2_ne : P.a2 ≠ 0 := ne_of_gt P.ha2
    have hc1_ne : P.c1 ≠ 0 := ne_of_gt P.hc1
    have hc2_ne : P.c2 ≠ 0 := ne_of_gt P.hc2
    have hb11_ne : -P.b11 ≠ 0 := by linarith
    have hb12_ne : P.b12 ≠ 0 := ne_of_gt hb12
    have hb21_ne : -P.b21 ≠ 0 := by linarith
    have hb22_ne : P.b22 ≠ 0 := ne_of_gt hb22
    have hd1_ne : P.d1 ≠ 0 := ne_of_gt hd1
    have hd2_ne : P.d2 ≠ 0 := ne_of_gt hd2
    have hfreq : 2 * Real.pi * K.f1 * t = 2 * Real.pi * F1 * τ := by
      rw [hf1]; simp only [τ]; field_simp [hR_ne, hC_ne]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc : HasDerivAt X1
          ((tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
            (x1 τ) (x2 τ) (y1 τ) (y2 τ)).1 * (1 / (K.R * K.C))) t := hd_x1.comp t hdiv
      convert hc using 1
      simp only [circuitRhs, tltnRhs, X1, X2, Y1, Y2, τ, hR1, hR2, hR3, hAm, hfreq]
      field_simp [hR_ne, hC_ne, ha1_ne, hb11_ne, hb12_ne]
      ring
    · have hc : HasDerivAt X2
          ((tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
            (x1 τ) (x2 τ) (y1 τ) (y2 τ)).2.1 * (1 / (K.R * K.C))) t := hd_x2.comp t hdiv
      convert hc using 1
      simp only [circuitRhs, tltnRhs, X1, X2, Y1, Y2, τ, hR4, hR5, hR6, add_zero]
      field_simp [hR_ne, hC_ne, ha2_ne, hb21_ne, hb22_ne]
      ring
    · have hc : HasDerivAt Y1
          ((tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
            (x1 τ) (x2 τ) (y1 τ) (y2 τ)).2.2.1 * (1 / (K.R * K.C))) t := hd_y1.comp t hdiv
      convert hc using 1
      simp only [circuitRhs, tltnRhs, X1, X2, Y1, Y2, τ, hR7, hRd1]
      field_simp [hR_ne, hC_ne, hc1_ne, hd1_ne]
    · have hc : HasDerivAt Y2
          ((tltnRhs P (Im * Real.sin (2 * Real.pi * F1 * τ)) 0
            (x1 τ) (x2 τ) (y1 τ) (y2 τ)).2.2.2 * (1 / (K.R * K.C))) t := hd_y2.comp t hdiv
      convert hc using 1
      simp only [circuitRhs, tltnRhs, X1, X2, Y1, Y2, τ, hR8, hR9]
      field_simp [hR_ne, hC_ne, hc2_ne, hd2_ne]
  · dsimp only
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩

end BioProblems.TabuLearningTwoNeuronMultistability
