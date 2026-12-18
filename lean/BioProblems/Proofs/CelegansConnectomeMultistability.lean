import BioProblems.Statements.CelegansConnectomeMultistability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for C. elegans Connectome Multistability & Long-Timescale Transients

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites formalizing and
auditing Kunert-Graf et al. (2017), *Frontiers in Computational Neuroscience* 11:53,
PMC5468412, PMID:28659783, DOI:10.3389/fncom.2017.00053:

1. `solution_gap_laplacian_and_invariant_box`
2. `solution_eq5_logistic_shift_and_standard_equilibrium`
3. `solution_full_jacobian_contraction_and_inhibitory_stability`
4. `solution_multistability_and_beta_erratum_bifurcation_flip`
5. `solution_three_neuron_ring_hopf_oscillation`
6. `solution_timescale_separation_slow_manifold_and_errata`
7. `solution_svd_modal_energy_eckart_young_and_projection_nullspace`
-/

namespace BioProblems.CelegansConnectomeMultistability

noncomputable section

open Finset

/-! ### Helper lemmas: sigmoid and synaptic steady-state Eq. (5) -/

private lemma sigmoid_pos (x : ℝ) : 0 < sigmoid x := by
  unfold sigmoid
  exact inv_pos.2 (by linarith [Real.exp_pos (-x)])

private lemma sigmoid_lt_one (x : ℝ) : sigmoid x < 1 := by
  unfold sigmoid
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-x)]

private lemma one_sub_sigmoid_pos (x : ℝ) : 0 < 1 - sigmoid x := by
  linarith [sigmoid_lt_one x]

private lemma sigmoid_eq_half_iff (x : ℝ) : sigmoid x = 1 / 2 ↔ x = 0 := by
  unfold sigmoid
  have hden : 1 + Real.exp (-x) ≠ 0 := by linarith [Real.exp_pos (-x)]
  constructor
  · intro h
    have h1 : 1 + Real.exp (-x) = 2 := by
      field_simp [hden] at h
      linarith
    have h2 : Real.exp (-x) = 1 := by linarith
    have h3 : -x = 0 := by
      have := congrArg Real.log h2
      simpa [Real.log_exp] using this
    linarith
  · intro hx
    subst hx
    norm_num

private lemma hasDerivAt_sigmoid (x : ℝ) :
    HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x := by
  have hden : 1 + Real.exp (-x) ≠ 0 := by linarith [Real.exp_pos (-x)]
  have h1 : HasDerivAt (fun t => 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      hneg.exp
    simpa [mul_neg_one] using hexp.const_add 1
  have h2 : HasDerivAt sigmoid (-(-Real.exp (-x)) / (1 + Real.exp (-x)) ^ 2) x := h1.inv hden
  have hval : -(-Real.exp (-x)) / (1 + Real.exp (-x)) ^ 2 =
      sigmoid x * (1 - sigmoid x) := by
    unfold sigmoid
    field_simp [hden]
    ring
  rwa [hval] at h2

private lemma synEq_denom_pos {ar ad beta Vth V : ℝ} (har : 0 < ar) (had : 0 < ad) :
    0 < ar * sigmoid (beta * (V - Vth)) + ad := by
  have hs := sigmoid_pos (beta * (V - Vth))
  positivity

private lemma synEq_eq_formula5 {ar ad beta Vth V : ℝ} (har : 0 < ar) (had : 0 < ad) :
    synEq ar ad beta Vth V = synEqFormula5 ar ad beta Vth V := by
  unfold synEq synEqFormula5 sigmoid
  set x : ℝ := beta * (V - Vth)
  have h1 : 0 < 1 + ar / ad := by positivity
  have h2 : 0 < 1 + ad / ar := by positivity
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden1 : 1 + Real.exp (-x) ≠ 0 := by linarith
  have hshift : Real.exp (-(x + Real.log (1 + ar / ad))) =
      Real.exp (-x) / (1 + ar / ad) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (1 + ar / ad)), Real.exp_log h1,
      ← div_eq_mul_inv]
  rw [hshift]
  have hden2 : ar * (1 + Real.exp (-x))⁻¹ + ad ≠ 0 := by
    have : 0 < (1 + Real.exp (-x))⁻¹ := inv_pos.2 (by linarith)
    positivity
  have hden3 : 1 + Real.exp (-x) / (1 + ar / ad) ≠ 0 := by positivity
  field_simp [hden1, hden2, hden3, har.ne', had.ne', h1.ne', h2.ne']
  ring

private lemma synEq_bounds {ar ad beta Vth V : ℝ} (har : 0 < ar) (had : 0 < ad) :
    0 < synEq ar ad beta Vth V ∧ synEq ar ad beta Vth V < ar / (ar + ad) := by
  unfold synEq
  have hphi_pos := sigmoid_pos (beta * (V - Vth))
  have hphi_lt := sigmoid_lt_one (beta * (V - Vth))
  have hden := synEq_denom_pos (beta := beta) (Vth := Vth) (V := V) har had
  constructor
  · exact div_pos (mul_pos har hphi_pos) hden
  · rw [div_lt_div_iff₀ hden (by linarith)]
    nlinarith [mul_pos har had]

private lemma hasDerivAt_synEq {ar ad beta Vth V : ℝ} (har : 0 < ar) (had : 0 < ad) :
    HasDerivAt (synEq ar ad beta Vth) (synEqDeriv ar ad beta Vth V) V := by
  have hlin : HasDerivAt (fun t => beta * (t - Vth)) beta V := by
    have hsub : HasDerivAt (fun t => t - Vth) 1 V := (hasDerivAt_id V).sub_const Vth
    simpa [mul_one] using hsub.const_mul beta
  have hphi : HasDerivAt (fun t => sigmoid (beta * (t - Vth)))
      (sigmoid (beta * (V - Vth)) * (1 - sigmoid (beta * (V - Vth))) * beta) V := by
    have hcomp := (hasDerivAt_sigmoid (beta * (V - Vth))).comp V hlin
    exact hcomp
  have hnum : HasDerivAt (fun t => ar * sigmoid (beta * (t - Vth)))
      (ar * (sigmoid (beta * (V - Vth)) * (1 - sigmoid (beta * (V - Vth))) * beta)) V :=
    hphi.const_mul ar
  have hden : HasDerivAt (fun t => ar * sigmoid (beta * (t - Vth)) + ad)
      (ar * (sigmoid (beta * (V - Vth)) * (1 - sigmoid (beta * (V - Vth))) * beta)) V :=
    hnum.add_const ad
  have hden_ne : ar * sigmoid (beta * (V - Vth)) + ad ≠ 0 :=
    (synEq_denom_pos (beta := beta) (Vth := Vth) (V := V) har had).ne'
  have hdiv : HasDerivAt (fun t => (ar * sigmoid (beta * (t - Vth))) /
      (ar * sigmoid (beta * (t - Vth)) + ad))
      ((ar * (sigmoid (beta * (V - Vth)) * (1 - sigmoid (beta * (V - Vth))) * beta) *
          (ar * sigmoid (beta * (V - Vth)) + ad) -
        ar * sigmoid (beta * (V - Vth)) *
          (ar * (sigmoid (beta * (V - Vth)) * (1 - sigmoid (beta * (V - Vth))) * beta))) /
        (ar * sigmoid (beta * (V - Vth)) + ad) ^ 2) V :=
    hnum.div hden hden_ne
  have hval :
      (ar * (sigmoid (beta * (V - Vth)) * (1 - sigmoid (beta * (V - Vth))) * beta) *
          (ar * sigmoid (beta * (V - Vth)) + ad) -
        ar * sigmoid (beta * (V - Vth)) *
          (ar * (sigmoid (beta * (V - Vth)) * (1 - sigmoid (beta * (V - Vth))) * beta))) /
        (ar * sigmoid (beta * (V - Vth)) + ad) ^ 2 =
      synEqDeriv ar ad beta Vth V := by
    unfold synEqDeriv
    ring
  rw [hval] at hdiv
  exact hdiv

private lemma synEqDeriv_pos {ar ad beta Vth V : ℝ}
    (har : 0 < ar) (had : 0 < ad) (hbeta : 0 < beta) :
    0 < synEqDeriv ar ad beta Vth V := by
  unfold synEqDeriv
  have h1 := sigmoid_pos (beta * (V - Vth))
  have h2 := one_sub_sigmoid_pos (beta * (V - Vth))
  have h3 := synEq_denom_pos (beta := beta) (Vth := Vth) (V := V) har had
  positivity

private lemma synEqDeriv_le_max {ar ad beta Vth V : ℝ}
    (har : 0 < ar) (had : 0 < ad) (hbeta : 0 < beta) :
    synEqDeriv ar ad beta Vth V ≤ beta * ar / (4 * (ar + ad)) := by
  unfold synEqDeriv
  set phi : ℝ := sigmoid (beta * (V - Vth))
  have hden1 : 0 < (ar * phi + ad) ^ 2 := by
    have := synEq_denom_pos (beta := beta) (Vth := Vth) (V := V) har had
    positivity
  have hden2 : 0 < 4 * (ar + ad) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hsq : 0 ≤ ((ar + 2 * ad) * phi - ad) ^ 2 := sq_nonneg _
  have hident :
      beta * ar * (ar * phi + ad) ^ 2 -
        ar * ad * beta * phi * (1 - phi) * (4 * (ar + ad)) =
      beta * ar * ((ar + 2 * ad) * phi - ad) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_pos hbeta har).le hsq]

private lemma synEqDeriv_div_synEq_lt {ar ad beta Vth V : ℝ}
    (har : 0 < ar) (had : 0 < ad) (hbeta : 0 < beta) :
    synEqDeriv ar ad beta Vth V / synEq ar ad beta Vth V < beta := by
  unfold synEqDeriv synEq
  set phi : ℝ := sigmoid (beta * (V - Vth))
  have hphi_pos : 0 < phi := sigmoid_pos _
  have hphi_lt : phi < 1 := sigmoid_lt_one _
  have hden : 0 < ar * phi + ad := synEq_denom_pos har had
  have hratio :
      ar * ad * beta * phi * (1 - phi) / (ar * phi + ad) ^ 2 /
        (ar * phi / (ar * phi + ad)) =
      ad * beta * (1 - phi) / (ar * phi + ad) := by
    field_simp [har.ne', hphi_pos.ne', hden.ne']
  rw [hratio, div_lt_iff₀ hden]
  nlinarith [mul_pos hbeta (mul_pos har hphi_pos), mul_pos hbeta (mul_pos had hphi_pos)]

private lemma synEq_lipschitz {ar ad beta Vth x y : ℝ}
    (har : 0 < ar) (had : 0 < ad) (hbeta : 0 < beta) :
    |synEq ar ad beta Vth x - synEq ar ad beta Vth y| ≤
      (beta * ar / (4 * (ar + ad))) * |x - y| := by
  set M : ℝ := beta * ar / (4 * (ar + ad))
  have hM : 0 ≤ M := by positivity
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hcont : ContinuousOn (synEq ar ad beta Vth) (Set.Icc x y) := fun t _ =>
      (hasDerivAt_synEq har had).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo x y,
        HasDerivAt (synEq ar ad beta Vth) (synEqDeriv ar ad beta Vth t) t := fun t _ =>
      hasDerivAt_synEq har had
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (synEq ar ad beta Vth)
      (synEqDeriv ar ad beta Vth) hxy hcont hderiv
    have hdiff : synEq ar ad beta Vth y - synEq ar ad beta Vth x =
        synEqDeriv ar ad beta Vth c * (y - x) := by
      have hne : y - x ≠ 0 := by linarith
      field_simp [hne] at hc
      linarith
    have hbd := synEqDeriv_le_max (Vth := Vth) (V := c) har had hbeta
    have hpos := synEqDeriv_pos (Vth := Vth) (V := c) har had hbeta
    rw [abs_sub_comm (synEq ar ad beta Vth x), abs_sub_comm x y,
        abs_of_pos (by nlinarith : 0 < synEq ar ad beta Vth y - synEq ar ad beta Vth x),
        abs_of_pos (by linarith : 0 < y - x)]
    nlinarith
  · simp
  · have hcont : ContinuousOn (synEq ar ad beta Vth) (Set.Icc y x) := fun t _ =>
      (hasDerivAt_synEq har had).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo y x,
        HasDerivAt (synEq ar ad beta Vth) (synEqDeriv ar ad beta Vth t) t := fun t _ =>
      hasDerivAt_synEq har had
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (synEq ar ad beta Vth)
      (synEqDeriv ar ad beta Vth) hyx hcont hderiv
    have hdiff : synEq ar ad beta Vth x - synEq ar ad beta Vth y =
        synEqDeriv ar ad beta Vth c * (x - y) := by
      have hne : x - y ≠ 0 := by linarith
      field_simp [hne] at hc
      linarith
    have hbd := synEqDeriv_le_max (Vth := Vth) (V := c) har had hbeta
    have hpos := synEqDeriv_pos (Vth := Vth) (V := c) har had hbeta
    rw [abs_of_pos (by nlinarith : 0 < synEq ar ad beta Vth x - synEq ar ad beta Vth y),
        abs_of_pos (by linarith : 0 < x - y)]
    nlinarith

/-! ### Helper lemmas: gap-junction Laplacian and SPD conductance matrix `A(s)` -/

private lemma gapLaplacian_mulVec {n : ℕ} (Gg : Fin n → Fin n → ℝ) (V : Fin n → ℝ) :
    (gapLaplacian Gg).mulVec V = gapCurrent Gg V := by
  ext i
  simp only [Matrix.mulVec, dotProduct, gapLaplacian, Matrix.of_apply, gapCurrent]
  have h1 : ∑ j : Fin n, ((if i = j then ∑ k : Fin n, Gg i k else 0) - Gg i j) * V j =
      (∑ j : Fin n, (if i = j then ∑ k : Fin n, Gg i k else 0) * V j) -
        ∑ j : Fin n, Gg i j * V j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have h2 : ∑ j : Fin n, (if i = j then ∑ k : Fin n, Gg i k else 0) * V j =
      (∑ k : Fin n, Gg i k) * V i := by
    simp [ite_mul]
  rw [h2, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma gapLaplacian_transpose {n : ℕ} (net : ConnectomeNetwork n) :
    (gapLaplacian net.Gg).transpose = gapLaplacian net.Gg := by
  ext i j
  simp only [Matrix.transpose_apply, gapLaplacian, Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', net.hGg_symm j i]

private lemma gapCurrent_kirchhoff {n : ℕ} (net : ConnectomeNetwork n) (V : Fin n → ℝ) :
    ∑ i : Fin n, gapCurrent net.Gg V i = 0 := by
  unfold gapCurrent
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, net.Gg i j * (V i - V j) =
      (∑ i : Fin n, ∑ j : Fin n, net.Gg i j * V i) -
        (∑ i : Fin n, ∑ j : Fin n, net.Gg i j * V j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, net.Gg i j * V j) =
      ∑ i : Fin n, ∑ j : Fin n, net.Gg i j * V i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [net.hGg_symm j i]
  linarith

private lemma gapLaplacian_quad_identity {n : ℕ} (net : ConnectomeNetwork n) (V : Fin n → ℝ) :
    ∑ i : Fin n, V i * gapCurrent net.Gg V i =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, net.Gg i j * (V i - V j) ^ 2 := by
  unfold gapCurrent
  have h2 : ∑ i : Fin n, ∑ j : Fin n, net.Gg i j * (V i - V j) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, V i * (net.Gg i j * (V i - V j))) -
        (∑ i : Fin n, ∑ j : Fin n, V j * (net.Gg i j * (V i - V j))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hswap : ∑ i : Fin n, ∑ j : Fin n, V j * (net.Gg i j * (V i - V j)) =
      -(∑ i : Fin n, ∑ j : Fin n, V i * (net.Gg i j * (V i - V j))) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [net.hGg_symm j i]
    ring
  have hsum : ∑ i : Fin n, V i * ∑ j : Fin n, net.Gg i j * (V i - V j) =
      ∑ i : Fin n, ∑ j : Fin n, V i * (net.Gg i j * (V i - V j)) :=
    Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  linarith

private lemma gapLaplacian_quad_nonneg {n : ℕ} (net : ConnectomeNetwork n) (V : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, V i * gapCurrent net.Gg V i := by
  rw [gapLaplacian_quad_identity]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg (net.hGg_nonneg i j) (sq_nonneg _)

private lemma condMat_mulVec {n : ℕ} (p : ConnectomeBiophysics) (net : ConnectomeNetwork n)
    (s V : Fin n → ℝ) (i : Fin n) :
    (condMat p net s).mulVec V i =
      (p.Gc + ∑ k : Fin n, net.Gs i k * s k) * V i + gapCurrent net.Gg V i := by
  simp only [Matrix.mulVec, dotProduct, condMat, Matrix.of_apply]
  have hsplit :
      ∑ j : Fin n,
        ((if i = j then p.Gc + ∑ k : Fin n, net.Gs i k * s k else 0) +
          gapLaplacian net.Gg i j) * V j =
      (∑ j : Fin n, (if i = j then p.Gc + ∑ k : Fin n, net.Gs i k * s k else 0) * V j) +
        ∑ j : Fin n, gapLaplacian net.Gg i j * V j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have h1 : ∑ j : Fin n, (if i = j then p.Gc + ∑ k : Fin n, net.Gs i k * s k else 0) * V j =
      (p.Gc + ∑ k : Fin n, net.Gs i k * s k) * V i := by
    simp [ite_mul]
  have h2 : ∑ j : Fin n, gapLaplacian net.Gg i j * V j = gapCurrent net.Gg V i := by
    have := congrFun (gapLaplacian_mulVec net.Gg V) i
    simpa [Matrix.mulVec, dotProduct] using this
  linarith

private lemma condMat_transpose {n : ℕ} (p : ConnectomeBiophysics) (net : ConnectomeNetwork n)
    (s : Fin n → ℝ) :
    (condMat p net s).transpose = condMat p net s := by
  ext i j
  simp only [Matrix.transpose_apply, condMat, Matrix.of_apply]
  have hL : gapLaplacian net.Gg j i = gapLaplacian net.Gg i j := by
    have := congrFun (congrFun (gapLaplacian_transpose net) i) j
    simpa [Matrix.transpose_apply] using this
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', hL]

private lemma condMat_quad_lower_bound {n : ℕ} (p : ConnectomeBiophysics) (net : ConnectomeNetwork n)
    {s : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j) (V : Fin n → ℝ) :
    p.Gc * (∑ i : Fin n, (V i) ^ 2) ≤ ∑ i : Fin n, V i * (condMat p net s).mulVec V i := by
  have hterm : ∑ i : Fin n, V i * (condMat p net s).mulVec V i =
      p.Gc * (∑ i : Fin n, (V i) ^ 2) +
      (∑ i : Fin n, (∑ k : Fin n, net.Gs i k * s k) * (V i) ^ 2) +
      (∑ i : Fin n, V i * gapCurrent net.Gg V i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [condMat_mulVec]
    ring
  rw [hterm]
  have hsyn : 0 ≤ ∑ i : Fin n, (∑ k : Fin n, net.Gs i k * s k) * (V i) ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (net.hGs_nonneg i k) (hs k))
        (sq_nonneg _)
  have hgap := gapLaplacian_quad_nonneg net V
  linarith

private lemma condMat_mulVec_bijective {n : ℕ} (p : ConnectomeBiophysics) (net : ConnectomeNetwork n)
    {s : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j) :
    Function.Bijective (condMat p net s).mulVec := by
  have hinj : Function.Injective (Matrix.mulVecLin (condMat p net s)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hq : ∑ i : Fin n, v i * (condMat p net s).mulVec v i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (condMat p net s).mulVec v i = 0 := congrFun hv i
      simp [hi]
    have hlb := condMat_quad_lower_bound p net hs v
    have hsum0 : ∑ i : Fin n, (v i) ^ 2 = 0 := by
      have hge : 0 ≤ ∑ i : Fin n, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hle : p.Gc * (∑ i : Fin n, (v i) ^ 2) ≤ 0 := by linarith
      have hle0 : ∑ i : Fin n, (v i) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle p.hGc
      linarith
    funext i
    have hsq0 : (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).1 hsum0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.1 hsq0
  have hsurj : Function.Surjective (Matrix.mulVecLin (condMat p net s)) :=
    LinearMap.injective_iff_surjective.1 hinj
  exact ⟨hinj, hsurj⟩

private lemma voltageCurrentRHS_eq_fastLayer {n : ℕ} (p : ConnectomeBiophysics)
    (net : ConnectomeNetwork n) (Iext V s : Fin n → ℝ) (i : Fin n) :
    voltageCurrentRHS p net Iext V s i =
      fastLayerRHS p net Iext s i - (condMat p net s).mulVec V i := by
  unfold voltageCurrentRHS fastLayerRHS synCurrent
  rw [condMat_mulVec]
  have hsyn : ∑ j : Fin n, net.Gs i j * s j * (V i - net.E j) =
      (∑ j : Fin n, net.Gs i j * s j) * V i - ∑ j : Fin n, net.Gs i j * s j * net.E j := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsyn]
  ring

/-! ### Theorem 1: Gap-junction Laplacian, Kirchhoff conservation & invariant trapping region -/

/-- **Theorem 1 (Gap-Junction Graph Laplacian & Exact Invariant Trapping Region, Eqs. 1–4)**:
    For any `n`-neuron connectome with symmetric nonnegative gap junctions `Gg`,
    nonnegative synapses `Gs`, and positive biophysical parameters:
    1. `L_g` is symmetric, satisfies `(L_g *ᵥ V) = I^{Gap}(V)`, conserves total
       gap-junction current `sum_i I_i^{Gap}(V) = 0`, and has positive semidefinite
       quadratic energy `V^T L_g V = (1/2) sum_{i,j} G_{ij}^g (V_i - V_j)^2 >= 0`,
       vanishing iff `V` is constant across every gap-junction edge `G_{ij}^g > 0`.
    2. Both `[0, 1]^n` and the tighter attractor `[0, a_r/(a_r + a_d)]^n` (`[0, 1/6]^n`
       at Table 1) are strictly inward under Eq. (4), and at constant voltage Eq. (6)
       admits the exact exponential relaxation solution with rate `a_r phi + a_d`.
    3. For any constant input `I^{Ext}` bounded in `[Imin, Imax]` (`Imin <= 0 <= Imax`)
       and reversal potentials bounded in `[Emin, Emax]` containing `E^{cell}`, the
       voltage box `[Emin + Imin/G^c, Emax + Imax/G^c]^n` is positively invariant
       (inward-pointing on every face), and strictly inward on `[-45, 0]^n` at Table 1
       parameters with `I^{Ext} = 0`. -/
theorem solution_gap_laplacian_and_invariant_box {n : ℕ}
    (p : ConnectomeBiophysics) (net : ConnectomeNetwork n) :
    (gapLaplacian net.Gg).transpose = gapLaplacian net.Gg ∧
    (∀ V : Fin n → ℝ, (gapLaplacian net.Gg).mulVec V = gapCurrent net.Gg V) ∧
    (∀ V : Fin n → ℝ, ∑ i : Fin n, gapCurrent net.Gg V i = 0) ∧
    (∀ V : Fin n → ℝ,
      ∑ i : Fin n, V i * gapCurrent net.Gg V i =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, net.Gg i j * (V i - V j) ^ 2 ∧
      0 ≤ ∑ i : Fin n, V i * gapCurrent net.Gg V i ∧
      ((∑ i : Fin n, V i * gapCurrent net.Gg V i = 0) ↔
        ∀ i j : Fin n, 0 < net.Gg i j → V i = V j)) ∧
    (∀ (Vth V s : Fin n → ℝ) (i : Fin n),
      (s i = 0 → 0 < synRHS p Vth V s i) ∧
      (s i = sMax p → synRHS p Vth V s i < 0) ∧
      (s i = 1 → synRHS p Vth V s i < 0)) ∧
    (∀ (phi s0 t : ℝ), 0 < phi →
      let sInf := p.ar * phi / (p.ar * phi + p.ad)
      let sSol : ℝ → ℝ := fun u => sInf + (s0 - sInf) * Real.exp (-(p.ar * phi + p.ad) * u)
      HasDerivAt sSol (p.ar * phi * (1 - sSol t) - p.ad * sSol t) t) ∧
    (∀ (Emin Emax Imin Imax : ℝ) (Iext V s : Fin n → ℝ),
      Emin ≤ p.Ecell → p.Ecell ≤ Emax →
      (∀ j, Emin ≤ net.E j ∧ net.E j ≤ Emax) →
      Imin ≤ 0 → 0 ≤ Imax →
      (∀ j, Imin ≤ Iext j ∧ Iext j ≤ Imax) →
      (∀ j, 0 ≤ s j) →
      (∀ j, Emin + Imin / p.Gc ≤ V j ∧ V j ≤ Emax + Imax / p.Gc) →
      ∀ i : Fin n,
        (V i = Emax + Imax / p.Gc → voltageRHS p net Iext V s i ≤ 0) ∧
        (V i = Emin + Imin / p.Gc → 0 ≤ voltageRHS p net Iext V s i) ∧
        (V i = Emax → Iext i = 0 → p.Ecell < Emax →
          (∀ j, V j ≤ Emax) → voltageRHS p net Iext V s i < 0) ∧
        (V i = Emin → Iext i = 0 → Emin < p.Ecell →
          (∀ j, Emin ≤ V j) → 0 < voltageRHS p net Iext V s i)) := by
  refine ⟨gapLaplacian_transpose net, gapLaplacian_mulVec net.Gg, gapCurrent_kirchhoff net,
    ?_, ?_, ?_, ?_⟩
  · intro V
    refine ⟨gapLaplacian_quad_identity net V, gapLaplacian_quad_nonneg net V, ?_⟩
    rw [gapLaplacian_quad_identity net V]
    constructor
    · intro h0 i j hG
      have hsum0 : ∑ a : Fin n, ∑ b : Fin n, net.Gg a b * (V a - V b) ^ 2 = 0 := by linarith
      have hi0 : ∑ b : Fin n, net.Gg i b * (V i - V b) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => mul_nonneg (net.hGg_nonneg a b) (sq_nonneg _)).1
          hsum0 i (Finset.mem_univ i)
      have hij0 : net.Gg i j * (V i - V j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          mul_nonneg (net.hGg_nonneg i b) (sq_nonneg _)).1
          hi0 j (Finset.mem_univ j)
      have hsq : (V i - V j) ^ 2 = 0 := (mul_eq_zero.1 hij0).resolve_left hG.ne'
      linarith [sq_eq_zero_iff.1 hsq]
    · intro hEq
      have hsum0 : ∑ i : Fin n, ∑ j : Fin n, net.Gg i j * (V i - V j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rcases eq_or_lt_of_le (net.hGg_nonneg i j) with h0 | hpos
        · rw [← h0]; simp
        · rw [hEq i j hpos]; simp
      rw [hsum0]; ring
  · intro Vth V s i
    refine ⟨?_, ?_, ?_⟩
    · intro hs0
      unfold synRHS
      rw [hs0]
      have hphi := sigmoid_pos (p.beta * (V i - Vth i))
      have har := p.har
      nlinarith
    · intro hsMax
      unfold synRHS
      rw [hsMax, sMax]
      have hphi_lt := sigmoid_lt_one (p.beta * (V i - Vth i))
      have har := p.har
      have had := p.had
      have hden : 0 < p.ar + p.ad := by linarith
      have hrew :
          p.ar * sigmoid (p.beta * (V i - Vth i)) * (1 - p.ar / (p.ar + p.ad)) -
            p.ad * (p.ar / (p.ar + p.ad)) =
          -(p.ar * p.ad / (p.ar + p.ad)) * (1 - sigmoid (p.beta * (V i - Vth i))) := by
        field_simp [hden.ne']
        ring
      rw [hrew]
      have h1 : 0 < p.ar * p.ad / (p.ar + p.ad) := by positivity
      have h2 : 0 < 1 - sigmoid (p.beta * (V i - Vth i)) := by linarith
      nlinarith
    · intro hs1
      unfold synRHS
      rw [hs1]
      linarith [p.had]
  · intro phi s0 t hphi
    dsimp only
    set k : ℝ := p.ar * phi + p.ad
    have hk : 0 < k := by have := p.har; have := p.had; positivity
    have hlin : HasDerivAt (fun u => -k * u) (-k) t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul (-k)
    have hexp : HasDerivAt (fun u => Real.exp (-k * u)) (Real.exp (-k * t) * (-k)) t := hlin.exp
    have hsol : HasDerivAt
        (fun u => p.ar * phi / k + (s0 - p.ar * phi / k) * Real.exp (-k * u))
        ((s0 - p.ar * phi / k) * (Real.exp (-k * t) * (-k))) t :=
      (hexp.const_mul (s0 - p.ar * phi / k)).const_add (p.ar * phi / k)
    have hval : (s0 - p.ar * phi / k) * (Real.exp (-k * t) * (-k)) =
        p.ar * phi * (1 - (p.ar * phi / k + (s0 - p.ar * phi / k) * Real.exp (-k * t))) -
          p.ad * (p.ar * phi / k + (s0 - p.ar * phi / k) * Real.exp (-k * t)) := by
      have hk_def : k = p.ar * phi + p.ad := rfl
      field_simp [hk.ne']
      rw [hk_def]
      ring
    rwa [hval] at hsol
  · intro Emin Emax Imin Imax Iext V s hEmin hEmax hEj hImin hImax hIext hs hV i
    have hGc := p.hGc
    have hC := p.hC
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hVi
      unfold voltageRHS voltageCurrentRHS gapCurrent synCurrent
      refine div_nonpos_of_nonpos_of_nonneg ?_ hC.le
      have hgap : 0 ≤ ∑ j : Fin n, net.Gg i j * (V i - V j) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (net.hGg_nonneg i j) (by linarith [(hV j).2])
      have hsyn : 0 ≤ ∑ j : Fin n, net.Gs i j * s j * (V i - net.E j) := by
        refine Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (net.hGs_nonneg i j) (hs j)) ?_
        have hI : 0 ≤ Imax / p.Gc := div_nonneg hImax hGc.le
        linarith [(hEj j).2]
      have hleak : -p.Gc * (V i - p.Ecell) + Iext i ≤ 0 := by
        rw [hVi]
        have hmul : p.Gc * (Imax / p.Gc) = Imax := mul_div_cancel₀ Imax hGc.ne'
        nlinarith [(hIext i).2]
      linarith
    · intro hVi
      unfold voltageRHS voltageCurrentRHS gapCurrent synCurrent
      refine div_nonneg ?_ hC.le
      have hgap : ∑ j : Fin n, net.Gg i j * (V i - V j) ≤ 0 :=
        Finset.sum_nonpos fun j _ =>
          mul_nonpos_of_nonneg_of_nonpos (net.hGg_nonneg i j) (by linarith [(hV j).1])
      have hsyn : ∑ j : Fin n, net.Gs i j * s j * (V i - net.E j) ≤ 0 := by
        refine Finset.sum_nonpos fun j _ =>
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (net.hGs_nonneg i j) (hs j)) ?_
        have hI : Imin / p.Gc ≤ 0 := div_nonpos_of_nonpos_of_nonneg hImin hGc.le
        linarith [(hEj j).1]
      have hleak : 0 ≤ -p.Gc * (V i - p.Ecell) + Iext i := by
        rw [hVi]
        have hmul : p.Gc * (Imin / p.Gc) = Imin := mul_div_cancel₀ Imin hGc.ne'
        nlinarith [(hIext i).1]
      linarith
    · intro hVi hIi hEstrict hVle
      unfold voltageRHS voltageCurrentRHS gapCurrent synCurrent
      refine div_neg_of_neg_of_pos ?_ hC
      have hgap : 0 ≤ ∑ j : Fin n, net.Gg i j * (V i - V j) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (net.hGg_nonneg i j) (by linarith [hVle j])
      have hsyn : 0 ≤ ∑ j : Fin n, net.Gs i j * s j * (V i - net.E j) :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (net.hGs_nonneg i j) (hs j)) (by linarith [(hEj j).2])
      nlinarith
    · intro hVi hIi hEstrict hVge
      unfold voltageRHS voltageCurrentRHS gapCurrent synCurrent
      refine div_pos ?_ hC
      have hgap : ∑ j : Fin n, net.Gg i j * (V i - V j) ≤ 0 :=
        Finset.sum_nonpos fun j _ =>
          mul_nonpos_of_nonneg_of_nonpos (net.hGg_nonneg i j) (by linarith [hVge j])
      have hsyn : ∑ j : Fin n, net.Gs i j * s j * (V i - net.E j) ≤ 0 :=
        Finset.sum_nonpos fun j _ =>
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (net.hGs_nonneg i j) (hs j))
            (by linarith [(hEj j).1])
      nlinarith

/-! ### Theorem 2: Exact Eq. (5) logistic shift identity & standard equilibrium calibration -/

/-- **Theorem 2 (Exact Eq. (5) Logistic Shift Identity & Standard Equilibrium Calibration)**:
    1. Published Eq. (5) (`synEqFormula5`) in raw PMC5468412.xml is algebraically exact:
       `ds_i/dt = 0` in Eq. (4) holds iff `s_i = synEq = synEqFormula5`.
    2. `synEq` maps `R` into `(0, a_r/(a_r + a_d))`, has strictly positive derivative
       `synEqDeriv <= beta * a_r / (4 * (a_r + a_d))` (attained at the left-shifted
       inflection `V = V^{th} - ln(1 + a_r/a_d)/beta`), and satisfies
       `synEqDeriv / synEq < beta`.
    3. The Section 2.2 calibration `phi(beta (V_i^{eq} - V_i^{th})) = 1/2` holds iff
       `V_i^{th} = V_i^{eq}`, yielding `s_i^{eq} = a_r/(a_r + 2 a_d)` (`1/11 > 1/12 = s_max/2`
       at Table 1).
    4. For every `n`-neuron connectome, `M_{eq} = G^c I + L_g + D_s` is symmetric positive
       definite (`v^T M_{eq} v >= G^c ||v||_2^2`) and bijective, so there exists a UNIQUE
       standard equilibrium `(V^{eq}, V^{th} = V^{eq}, s^{eq} = a_r/(a_r + 2 a_d))` at
       `I^{Ext} = 0`, satisfying the discrete maximum principle `Emin <= V_i^{eq} <= Emax`
       (and strictly `Emin < V_i^{eq} < Emax`, i.e., `-45 mV < V_i^{eq} < 0 mV` at Table 1). -/
theorem solution_eq5_logistic_shift_and_standard_equilibrium {n : ℕ}
    (p : ConnectomeBiophysics) (net : ConnectomeNetwork n) :
    (∀ (Vth V s : ℝ),
      (p.ar * sigmoid (p.beta * (V - Vth)) * (1 - s) - p.ad * s = 0 ↔
        s = synEq p.ar p.ad p.beta Vth V) ∧
      synEq p.ar p.ad p.beta Vth V = synEqFormula5 p.ar p.ad p.beta Vth V) ∧
    (∀ (Vth V : ℝ),
      0 < synEq p.ar p.ad p.beta Vth V ∧
      synEq p.ar p.ad p.beta Vth V < sMax p ∧
      HasDerivAt (synEq p.ar p.ad p.beta Vth) (synEqDeriv p.ar p.ad p.beta Vth V) V ∧
      0 < synEqDeriv p.ar p.ad p.beta Vth V ∧
      synEqDeriv p.ar p.ad p.beta Vth V ≤ p.beta * p.ar / (4 * (p.ar + p.ad)) ∧
      synEqDeriv p.ar p.ad p.beta Vth V / synEq p.ar p.ad p.beta Vth V < p.beta) ∧
    (∀ (Vth : ℝ),
      synEqDeriv p.ar p.ad p.beta Vth (Vth - Real.log (1 + p.ar / p.ad) / p.beta) =
        p.beta * p.ar / (4 * (p.ar + p.ad))) ∧
    (∀ (Veq Vth : ℝ),
      (sigmoid (p.beta * (Veq - Vth)) = 1 / 2 ↔ Vth = Veq) ∧
      synEq p.ar p.ad p.beta Veq Veq = sEqStd p ∧
      sMax p / 2 < sEqStd p) ∧
    ((stdEqMat p net).transpose = stdEqMat p net ∧
      (∀ v : Fin n → ℝ, p.Gc * (∑ i : Fin n, (v i) ^ 2) ≤
        ∑ i : Fin n, v i * (stdEqMat p net).mulVec v i) ∧
      ∃! Veq : Fin n → ℝ,
        (∀ i : Fin n, voltageRHS p net (fun _ => 0) Veq (fun _ => sEqStd p) i = 0) ∧
        (∀ i : Fin n, synRHS p Veq Veq (fun _ => sEqStd p) i = 0)) ∧
    (∀ (Emin Emax : ℝ) (Veq : Fin n → ℝ),
      Emin < p.Ecell → p.Ecell < Emax →
      (∀ j, Emin ≤ net.E j ∧ net.E j ≤ Emax) →
      (∀ i : Fin n, voltageRHS p net (fun _ => 0) Veq (fun _ => sEqStd p) i = 0) →
      ∀ i : Fin n, Emin < Veq i ∧ Veq i < Emax) := by
  have hsEq_pos : 0 < sEqStd p := by
    unfold sEqStd; have := p.har; have := p.had; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Vth V s
    constructor
    · have hden : p.ar * sigmoid (p.beta * (V - Vth)) + p.ad ≠ 0 :=
        (synEq_denom_pos p.har p.had).ne'
      unfold synEq
      constructor
      · intro h0
        apply (eq_div_iff hden).2
        linarith
      · intro hs
        rw [hs]
        field_simp [hden]
        ring
    · exact synEq_eq_formula5 p.har p.had
  · intro Vth V
    have hbd := synEq_bounds (beta := p.beta) (Vth := Vth) (V := V) p.har p.had
    exact ⟨hbd.1, hbd.2, hasDerivAt_synEq p.har p.had,
      synEqDeriv_pos p.har p.had p.hbeta,
      synEqDeriv_le_max p.har p.had p.hbeta,
      synEqDeriv_div_synEq_lt p.har p.had p.hbeta⟩
  · intro Vth
    unfold synEqDeriv sigmoid
    have h1 : 0 < 1 + p.ar / p.ad := by have := p.har; have := p.had; positivity
    have harg : -(p.beta * (Vth - Real.log (1 + p.ar / p.ad) / p.beta - Vth)) =
        Real.log (1 + p.ar / p.ad) := by
      field_simp [p.hbeta.ne']
      ring
    rw [harg, Real.exp_log h1]
    have har := p.har
    have had := p.had
    have hinv : (1 + (1 + p.ar / p.ad))⁻¹ = p.ad / (p.ar + 2 * p.ad) := by
      field_simp; ring
    have hden_eq : p.ar * (p.ad / (p.ar + 2 * p.ad)) + p.ad =
        2 * p.ad * (p.ar + p.ad) / (p.ar + 2 * p.ad) := by
      field_simp; ring
    rw [hinv, hden_eq]
    field_simp
    ring
  · intro Veq Vth
    refine ⟨?_, ?_, ?_⟩
    · rw [sigmoid_eq_half_iff, mul_eq_zero]
      constructor
      · intro h
        have h0 : Veq - Vth = 0 := h.resolve_left p.hbeta.ne'
        linarith
      · intro h; right; linarith
    · unfold synEq sEqStd sigmoid
      have h0 : p.beta * (Veq - Veq) = 0 := by ring
      rw [h0]
      have hden1 : p.ar * (1 + Real.exp (-0))⁻¹ + p.ad ≠ 0 := by
        have := p.har; have := p.had; norm_num; linarith
      have hden2 : p.ar + 2 * p.ad ≠ 0 := by linarith [p.har, p.had]
      norm_num
      field_simp [hden1, hden2]
    · unfold sMax sEqStd
      have h1 : 0 < p.ar + p.ad := by linarith [p.har, p.had]
      have h2 : 0 < p.ar + 2 * p.ad := by linarith [p.har, p.had]
      rw [div_div, div_lt_div_iff₀ (by positivity) h2]
      nlinarith [p.har]
  · refine ⟨condMat_transpose p net _, condMat_quad_lower_bound p net (fun _ => hsEq_pos.le), ?_⟩
    have hbij := condMat_mulVec_bijective p net (s := fun _ => sEqStd p) (fun _ => hsEq_pos.le)
    obtain ⟨Veq, hVeq⟩ := hbij.2 (fastLayerRHS p net (fun _ => 0) (fun _ => sEqStd p))
    have hsyn0 : ∀ (V : Fin n → ℝ) (i : Fin n),
        synRHS p V V (fun _ => sEqStd p) i = 0 := by
      intro V i
      unfold synRHS sEqStd sigmoid
      have h0 : p.beta * (V i - V i) = 0 := by ring
      rw [h0]
      have hden : p.ar + 2 * p.ad ≠ 0 := by linarith [p.har, p.had]
      norm_num
      field_simp [hden]
      ring
    refine ⟨Veq, ⟨?_, hsyn0 Veq⟩, ?_⟩
    · intro i
      unfold voltageRHS
      rw [voltageCurrentRHS_eq_fastLayer]
      have hi : (stdEqMat p net).mulVec Veq i =
          fastLayerRHS p net (fun _ => 0) (fun _ => sEqStd p) i := congrFun hVeq i
      unfold stdEqMat at hi
      rw [hi]
      simp
    · intro V ⟨hVvolt, _⟩
      apply hbij.1
      rw [hVeq]
      funext i
      have hi := hVvolt i
      unfold voltageRHS at hi
      have hcur : voltageCurrentRHS p net (fun _ => 0) V (fun _ => sEqStd p) i = 0 :=
        (div_eq_zero_iff.1 hi).resolve_right p.hC.ne'
      rw [voltageCurrentRHS_eq_fastLayer] at hcur
      linarith
  · intro Emin Emax Veq hEmin hEmax hEj hVeq i
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
    obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ Veq hne
    obtain ⟨imin, _, himin⟩ := Finset.exists_min_image Finset.univ Veq hne
    have hle_max : Veq i ≤ Veq imax := himax i (Finset.mem_univ i)
    have hmin_le : Veq imin ≤ Veq i := himin i (Finset.mem_univ i)
    have hmax_lt : Veq imax < Emax := by
      by_contra hge
      push Not at hge
      have hi := hVeq imax
      unfold voltageRHS at hi
      have hcur : voltageCurrentRHS p net (fun _ => 0) Veq (fun _ => sEqStd p) imax = 0 :=
        (div_eq_zero_iff.1 hi).resolve_right p.hC.ne'
      unfold voltageCurrentRHS gapCurrent synCurrent at hcur
      have hgap : 0 ≤ ∑ j : Fin n, net.Gg imax j * (Veq imax - Veq j) :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (net.hGg_nonneg imax j) (by linarith [himax j (Finset.mem_univ j)])
      have hsyn : 0 ≤ ∑ j : Fin n, net.Gs imax j * sEqStd p * (Veq imax - net.E j) :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (net.hGs_nonneg imax j) hsEq_pos.le)
            (by linarith [(hEj j).2])
      have hleak : 0 < p.Gc * (Veq imax - p.Ecell) := mul_pos p.hGc (by linarith)
      linarith
    have hmin_gt : Emin < Veq imin := by
      by_contra hle
      push Not at hle
      have hi := hVeq imin
      unfold voltageRHS at hi
      have hcur : voltageCurrentRHS p net (fun _ => 0) Veq (fun _ => sEqStd p) imin = 0 :=
        (div_eq_zero_iff.1 hi).resolve_right p.hC.ne'
      unfold voltageCurrentRHS gapCurrent synCurrent at hcur
      have hgap : ∑ j : Fin n, net.Gg imin j * (Veq imin - Veq j) ≤ 0 :=
        Finset.sum_nonpos fun j _ =>
          mul_nonpos_of_nonneg_of_nonpos (net.hGg_nonneg imin j)
            (by linarith [himin j (Finset.mem_univ j)])
      have hsyn : ∑ j : Fin n, net.Gs imin j * sEqStd p * (Veq imin - net.E j) ≤ 0 :=
        Finset.sum_nonpos fun j _ =>
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (net.hGs_nonneg imin j) hsEq_pos.le)
            (by linarith [(hEj j).1])
      have hleak : p.Gc * (Veq imin - p.Ecell) < 0 := mul_neg_of_pos_of_neg p.hGc (by linarith)
      linarith
    exact ⟨by linarith, by linarith⟩

/-! ### Theorem 3: Full `2n x 2n` complex Jacobian stability, global uniqueness & inhibitory stability -/

private lemma fullJacobian_hurwitz_core {n : ℕ}
    (p : ConnectomeBiophysics) (net : ConnectomeNetwork n)
    (Vth V s : Fin n → ℝ)
    (hs : ∀ i, s i = synEq p.ar p.ad p.beta (Vth i) (V i))
    (hdom : ∀ i : Fin n,
      ∑ j : Fin n, net.Gs i j * |V i - net.E j| * synEqDeriv p.ar p.ad p.beta (Vth j) (V j) <
        p.Gc + ∑ j : Fin n, net.Gs i j * s j)
    (lam : ℂ) (w : Fin n ⊕ Fin n → ℂ) (hw : w ≠ 0)
    (heig : ((fullJacobian p net Vth V s).map Complex.ofReal).mulVec w = lam • w) :
    lam.re < 0 := by
  by_contra hre
  push Not at hre
  let u : Fin n → ℂ := fun i => w (Sum.inl i)
  let v : Fin n → ℂ := fun i => w (Sum.inr i)
  -- Step 1: Bound ‖v i‖ <= synEqDeriv_i * ‖u i‖ from the synaptic block equation
  have hv_le : ∀ i : Fin n, ‖v i‖ ≤ synEqDeriv p.ar p.ad p.beta (Vth i) (V i) * ‖u i‖ := by
    intro i
    have hrow := congrFun heig (Sum.inr i)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply,
      fullJacobian, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.diagonal_apply] at hrow
    have hsum1 : ∑ x : Fin n,
        (↑(if i = x then
          p.ar * p.beta * sigmoid (p.beta * (V i - Vth i)) *
            (1 - sigmoid (p.beta * (V i - Vth i))) * (1 - s i)
          else 0) : ℂ) * w (Sum.inl x) =
        ((p.ar * p.beta * sigmoid (p.beta * (V i - Vth i)) *
          (1 - sigmoid (p.beta * (V i - Vth i))) * (1 - s i) : ℝ) : ℂ) * u i := by
      have : ∀ x : Fin n,
          (↑(if i = x then
            p.ar * p.beta * sigmoid (p.beta * (V i - Vth i)) *
              (1 - sigmoid (p.beta * (V i - Vth i))) * (1 - s i)
            else 0) : ℂ) * w (Sum.inl x) =
          if i = x then
            ((p.ar * p.beta * sigmoid (p.beta * (V i - Vth i)) *
              (1 - sigmoid (p.beta * (V i - Vth i))) * (1 - s i) : ℝ) : ℂ) * u i
          else 0 := by
        intro x; by_cases hx : i = x <;> simp [hx, u]
      simp [this]
    have hsum2 : ∑ x : Fin n,
        (↑(if i = x then -(p.ar * sigmoid (p.beta * (V i - Vth i)) + p.ad) else 0) : ℂ) *
          w (Sum.inr x) =
        -(((p.ar * sigmoid (p.beta * (V i - Vth i)) + p.ad : ℝ) : ℂ)) * v i := by
      have : ∀ x : Fin n,
          (↑(if i = x then -(p.ar * sigmoid (p.beta * (V i - Vth i)) + p.ad) else 0) : ℂ) *
            w (Sum.inr x) =
          if i = x then
            -(((p.ar * sigmoid (p.beta * (V i - Vth i)) + p.ad : ℝ) : ℂ)) * v i
          else 0 := by
        intro x; by_cases hx : i = x <;> simp [hx, v]
      simp_rw [this]; simp
    rw [hsum1, hsum2] at hrow
    set di : ℝ := p.ar * sigmoid (p.beta * (V i - Vth i)) + p.ad
    have hdi_pos : 0 < di := synEq_denom_pos p.har p.had
    have hderiv_rel :
        p.ar * p.beta * sigmoid (p.beta * (V i - Vth i)) *
          (1 - sigmoid (p.beta * (V i - Vth i))) * (1 - s i) =
        di * synEqDeriv p.ar p.ad p.beta (Vth i) (V i) := by
      rw [hs i]
      unfold synEq synEqDeriv
      set phi : ℝ := sigmoid (p.beta * (V i - Vth i))
      have hdi_def : di = p.ar * phi + p.ad := rfl
      have hden_ne : p.ar * phi + p.ad ≠ 0 := by rw [← hdi_def]; exact hdi_pos.ne'
      rw [hdi_def]
      field_simp [hden_ne]
      ring
    have heq_v : (lam + (di : ℂ)) * v i =
        ((di * synEqDeriv p.ar p.ad p.beta (Vth i) (V i) : ℝ) : ℂ) * u i := by
      rw [← hderiv_rel]
      change _ = _ at hrow
      linear_combination -hrow
    have hnorm_eq := congrArg norm heq_v
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hdi_pos (synEqDeriv_pos p.har p.had p.hbeta))] at hnorm_eq
    have hlam_lb : di ≤ ‖lam + (di : ℂ)‖ := by
      calc di ≤ lam.re + di := by linarith
        _ = (lam + (di : ℂ)).re := by simp
        _ ≤ ‖lam + (di : ℂ)‖ := Complex.re_le_norm _
    have hmul_le : di * ‖v i‖ ≤ di * (synEqDeriv p.ar p.ad p.beta (Vth i) (V i) * ‖u i‖) := by
      calc di * ‖v i‖ ≤ ‖lam + (di : ℂ)‖ * ‖v i‖ :=
            mul_le_mul_of_nonneg_right hlam_lb (norm_nonneg _)
        _ = di * synEqDeriv p.ar p.ad p.beta (Vth i) (V i) * ‖u i‖ := hnorm_eq
        _ = di * (synEqDeriv p.ar p.ad p.beta (Vth i) (V i) * ‖u i‖) := by ring
    exact le_of_mul_le_mul_left hmul_le hdi_pos
  -- Step 2: u cannot be identically zero
  have hu_ne : ∃ i : Fin n, u i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hw
    funext x
    cases x with
    | inl i => exact hall i
    | inr i =>
      have hvi := hv_le i
      rw [hall i, norm_zero, mul_zero] at hvi
      exact norm_eq_zero.1 (le_antisymm hvi (norm_nonneg _))
  obtain ⟨i1, hi1⟩ := hu_ne
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i1, Finset.mem_univ i1⟩
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖u i‖) hne
  have hu0_pos : 0 < ‖u i0‖ := lt_of_lt_of_le (norm_pos_iff.2 hi1) (hi0_max i1 (Finset.mem_univ i1))
  -- Step 3: Voltage block equation at i0
  have hrow0 := congrFun heig (Sum.inl i0)
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply,
    fullJacobian, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hrow0
  -- Multiply by C and isolate the diagonal term at i0
  have hrow0C :
      (p.C : ℂ) * (lam * u i0) =
        -(∑ j : Fin n, ((condMat p net s i0 j : ℝ) : ℂ) * u j) -
        (∑ j : Fin n, ((net.Gs i0 j * (V i0 - net.E j) : ℝ) : ℂ) * v j) := by
    have hCne : (p.C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.hC.ne'
    have h1 : (p.C : ℂ) *
        (∑ x : Fin n, ((-1 / p.C * condMat p net s i0 x : ℝ) : ℂ) * u x) =
        -(∑ x : Fin n, ((condMat p net s i0 x : ℝ) : ℂ) * u x) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      field_simp [hCne]
    have h2 : (p.C : ℂ) *
        (∑ x : Fin n, ((-(net.Gs i0 x * (V i0 - net.E x)) / p.C : ℝ) : ℂ) * v x) =
        -(∑ x : Fin n, ((net.Gs i0 x * (V i0 - net.E x) : ℝ) : ℂ) * v x) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      field_simp [hCne]
    have hrow0' := congrArg (fun z : ℂ => (p.C : ℂ) * z) hrow0
    rw [mul_add] at hrow0'
    change _ + _ = (p.C : ℂ) * (lam * u i0) at hrow0'
    rw [h1, h2] at hrow0'
    linear_combination -hrow0'
  -- Split condMat row into diagonal + off-diagonal gap-junction coupling
  set D0 : ℝ := p.Gc + (∑ j : Fin n, if j ≠ i0 then net.Gg i0 j else 0) +
    ∑ j : Fin n, net.Gs i0 j * s j
  have hcond_split :
      ∑ j : Fin n, ((condMat p net s i0 j : ℝ) : ℂ) * u j =
        (D0 : ℂ) * u i0 - ∑ j : Fin n, (if j ≠ i0 then ((net.Gg i0 j : ℝ) : ℂ) * u j else 0) := by
    have hdiag : condMat p net s i0 i0 = D0 := by
      unfold condMat gapLaplacian D0
      simp only [Matrix.of_apply, ↓reduceIte]
      have hGg_sum : (∑ k : Fin n, net.Gg i0 k) - net.Gg i0 i0 =
          ∑ j : Fin n, if j ≠ i0 then net.Gg i0 j else 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun k => net.Gg i0 k) (Finset.mem_univ i0)
        have herase : ∑ k ∈ Finset.univ.erase i0, net.Gg i0 k =
            ∑ j : Fin n, if j ≠ i0 then net.Gg i0 j else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x; simp
        linarith
      linarith
    have hoff : ∀ j : Fin n, j ≠ i0 → condMat p net s i0 j = -net.Gg i0 j := by
      intro j hj
      unfold condMat gapLaplacian
      simp [Ne.symm hj]
    have h1 := Finset.add_sum_erase Finset.univ
      (fun j => ((condMat p net s i0 j : ℝ) : ℂ) * u j) (Finset.mem_univ i0)
    rw [← h1, hdiag]
    have h2 : ∑ j ∈ Finset.univ.erase i0, ((condMat p net s i0 j : ℝ) : ℂ) * u j =
        -(∑ j : Fin n, if j ≠ i0 then ((net.Gg i0 j : ℝ) : ℂ) * u j else 0) := by
      have hfilt : ∑ j : Fin n, (if j ≠ i0 then ((net.Gg i0 j : ℝ) : ℂ) * u j else 0) =
          ∑ j ∈ Finset.univ.erase i0, ((net.Gg i0 j : ℝ) : ℂ) * u j := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp
      rw [hfilt, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne_j : j ≠ i0 := (Finset.mem_erase.1 hj).1
      rw [hoff j hne_j]
      push_cast; ring
    rw [h2]; ring
  have hmain :
      ((p.C : ℂ) * lam + (D0 : ℂ)) * u i0 =
        (∑ j : Fin n, if j ≠ i0 then ((net.Gg i0 j : ℝ) : ℂ) * u j else 0) -
        (∑ j : Fin n, ((net.Gs i0 j * (V i0 - net.E j) : ℝ) : ℂ) * v j) := by
    rw [hcond_split] at hrow0C
    linear_combination hrow0C
  -- Take norms on both sides
  have hD0_pos : 0 < D0 := by
    have h1 : 0 ≤ ∑ j : Fin n, if j ≠ i0 then net.Gg i0 j else 0 :=
      Finset.sum_nonneg fun j _ => by by_cases h : j ≠ i0 <;> simp [h, net.hGg_nonneg]
    have h2 : 0 ≤ ∑ j : Fin n, net.Gs i0 j * s j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (net.hGs_nonneg i0 j)
        (by rw [hs j]; exact (synEq_bounds p.har p.had).1.le)
    linarith [p.hGc]
  have hlhs : D0 * ‖u i0‖ ≤ ‖((p.C : ℂ) * lam + (D0 : ℂ)) * u i0‖ := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc D0 ≤ p.C * lam.re + D0 := by nlinarith [p.hC]
      _ = ((p.C : ℂ) * lam + (D0 : ℂ)).re := by simp
      _ ≤ ‖(p.C : ℂ) * lam + (D0 : ℂ)‖ := Complex.re_le_norm _
  have hrhs1 : ‖∑ j : Fin n, if j ≠ i0 then ((net.Gg i0 j : ℝ) : ℂ) * u j else 0‖ ≤
      (∑ j : Fin n, if j ≠ i0 then net.Gg i0 j else 0) * ‖u i0‖ := by
    calc ‖∑ j : Fin n, if j ≠ i0 then ((net.Gg i0 j : ℝ) : ℂ) * u j else 0‖
        ≤ ∑ j : Fin n, ‖if j ≠ i0 then ((net.Gg i0 j : ℝ) : ℂ) * u j else 0‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n, (if j ≠ i0 then net.Gg i0 j else 0) * ‖u i0‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases h : j ≠ i0
          · rw [if_pos h, if_pos h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (net.hGg_nonneg i0 j)]
            exact mul_le_mul_of_nonneg_left (hi0_max j (Finset.mem_univ j)) (net.hGg_nonneg i0 j)
          · rw [if_neg h, if_neg h, norm_zero, zero_mul]
      _ = (∑ j : Fin n, if j ≠ i0 then net.Gg i0 j else 0) * ‖u i0‖ := by rw [Finset.sum_mul]
  have hrhs2 : ‖∑ j : Fin n, ((net.Gs i0 j * (V i0 - net.E j) : ℝ) : ℂ) * v j‖ ≤
      (∑ j : Fin n, net.Gs i0 j * |V i0 - net.E j| *
        synEqDeriv p.ar p.ad p.beta (Vth j) (V j)) * ‖u i0‖ := by
    calc ‖∑ j : Fin n, ((net.Gs i0 j * (V i0 - net.E j) : ℝ) : ℂ) * v j‖
        ≤ ∑ j : Fin n, ‖((net.Gs i0 j * (V i0 - net.E j) : ℝ) : ℂ) * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n, (net.Gs i0 j * |V i0 - net.E j| *
            synEqDeriv p.ar p.ad p.beta (Vth j) (V j)) * ‖u i0‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (net.hGs_nonneg i0 j)]
          have hcoef : 0 ≤ net.Gs i0 j * |V i0 - net.E j| :=
            mul_nonneg (net.hGs_nonneg i0 j) (abs_nonneg _)
          calc net.Gs i0 j * |V i0 - net.E j| * ‖v j‖
              ≤ net.Gs i0 j * |V i0 - net.E j| *
                  (synEqDeriv p.ar p.ad p.beta (Vth j) (V j) * ‖u j‖) :=
                mul_le_mul_of_nonneg_left (hv_le j) hcoef
            _ ≤ net.Gs i0 j * |V i0 - net.E j| *
                  (synEqDeriv p.ar p.ad p.beta (Vth j) (V j) * ‖u i0‖) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hi0_max j (Finset.mem_univ j))
                    (synEqDeriv_pos p.har p.had p.hbeta).le) hcoef
            _ = net.Gs i0 j * |V i0 - net.E j| *
                  synEqDeriv p.ar p.ad p.beta (Vth j) (V j) * ‖u i0‖ := by ring
      _ = (∑ j : Fin n, net.Gs i0 j * |V i0 - net.E j| *
            synEqDeriv p.ar p.ad p.beta (Vth j) (V j)) * ‖u i0‖ := by rw [Finset.sum_mul]
  have hcomb : D0 * ‖u i0‖ ≤
      ((∑ j : Fin n, if j ≠ i0 then net.Gg i0 j else 0) +
        ∑ j : Fin n, net.Gs i0 j * |V i0 - net.E j| *
          synEqDeriv p.ar p.ad p.beta (Vth j) (V j)) * ‖u i0‖ := by
    calc D0 * ‖u i0‖ ≤ ‖((p.C : ℂ) * lam + (D0 : ℂ)) * u i0‖ := hlhs
      _ = ‖(∑ j : Fin n, if j ≠ i0 then ((net.Gg i0 j : ℝ) : ℂ) * u j else 0) -
            (∑ j : Fin n, ((net.Gs i0 j * (V i0 - net.E j) : ℝ) : ℂ) * v j)‖ := by rw [hmain]
      _ ≤ ‖∑ j : Fin n, if j ≠ i0 then ((net.Gg i0 j : ℝ) : ℂ) * u j else 0‖ +
            ‖∑ j : Fin n, ((net.Gs i0 j * (V i0 - net.E j) : ℝ) : ℂ) * v j‖ := norm_sub_le _ _
      _ ≤ (∑ j : Fin n, if j ≠ i0 then net.Gg i0 j else 0) * ‖u i0‖ +
            (∑ j : Fin n, net.Gs i0 j * |V i0 - net.E j| *
              synEqDeriv p.ar p.ad p.beta (Vth j) (V j)) * ‖u i0‖ := add_le_add hrhs1 hrhs2
      _ = _ := by ring
  have hcancel := le_of_mul_le_mul_right hcomb hu0_pos
  have hdom0 := hdom i0
  dsimp only [D0] at hcancel
  linarith

/-- **Theorem 3 (Full `2n x 2n` Complex Jacobian Contraction, Global Uniqueness &
    Universal Purely-Inhibitory Stability)**:
    1. **Full `2n x 2n` Complex Jacobian Hurwitz Stability**: For any `n`-neuron
       connectome at any equilibrium `(V*, s*)`, if every neuron satisfies the
       gap-junction-independent weighted-Gershgorin condition
       `sum_j G_{ij}^s |V_i* - E_j| s_inf'(V_j*) < G^c + sum_j G_{ij}^s s_j*`,
       then EVERY complex eigenvalue `lam` of `fullJacobian` has `Re(lam) < 0`
       (ruling out both saddle-node and Hopf bifurcations).
    2. **Global Equilibrium Uniqueness**: If on `[Vlo, Vhi]^n`,
       `(beta a_r / (4 (a_r + a_d))) sum_j G_{ij}^s max(|Vlo - E_j|, |Vhi - E_j|) < G^c`,
       then `reducedVoltageRHS = 0` has at most ONE equilibrium in `[Vlo, Vhi]^n`
       (in particular, purely electrical gap-junction networks `G^s = 0` are ALWAYS
       globally monostable and Hurwitz stable).
    3. **Universal Stability of Purely Inhibitory Table 1 Connectomes**: For ANY
       `n`-neuron purely inhibitory connectome (`E_j = -45 mV`, Table 1 parameters,
       `beta = 0.125 mV^-1`) of arbitrary size and conductances, the standard
       equilibrium `(V^{eq}, s^{eq})` at `I^{Ext} = 0` is unconditionally Hurwitz
       stable (exact ratio `25/44 < 1`).
    4. **Cooperative / Metzler Property for Purely Excitatory Connectomes**: When
       `E_j = Eex` and `V_i <= Eex, s_i <= 1`, every off-diagonal entry of the full
       `2n x 2n` Jacobian is nonnegative. -/
theorem solution_full_jacobian_contraction_and_inhibitory_stability {n : ℕ}
    (p : ConnectomeBiophysics) (net : ConnectomeNetwork n) :
    (∀ (Vth V s : Fin n → ℝ),
      (∀ i, s i = synEq p.ar p.ad p.beta (Vth i) (V i)) →
      (∀ i : Fin n,
        ∑ j : Fin n, net.Gs i j * |V i - net.E j| * synEqDeriv p.ar p.ad p.beta (Vth j) (V j) <
          p.Gc + ∑ j : Fin n, net.Gs i j * s j) →
      ∀ (lam : ℂ) (w : Fin n ⊕ Fin n → ℂ), w ≠ 0 →
        ((fullJacobian p net Vth V s).map Complex.ofReal).mulVec w = lam • w →
        lam.re < 0) ∧
    (∀ (Vlo Vhi : ℝ) (Iext Vth V1 V2 : Fin n → ℝ),
      (∀ i, Vlo ≤ V1 i ∧ V1 i ≤ Vhi) →
      (∀ i, Vlo ≤ V2 i ∧ V2 i ≤ Vhi) →
      (∀ i, reducedVoltageRHS p net Iext Vth V1 i = 0) →
      (∀ i, reducedVoltageRHS p net Iext Vth V2 i = 0) →
      (∀ i : Fin n,
        (p.beta * p.ar / (4 * (p.ar + p.ad))) *
          (∑ j : Fin n, net.Gs i j * max |Vlo - net.E j| |Vhi - net.E j|) < p.Gc) →
      V1 = V2) ∧
    (∀ (netInh : ConnectomeNetwork n) (Veq : Fin n → ℝ),
      (∀ j, netInh.E j = table1Params.Ein) →
      (∀ i, voltageRHS table1Params netInh (fun _ => 0) Veq (fun _ => sEqStd table1Params) i = 0) →
      ∀ (lam : ℂ) (w : Fin n ⊕ Fin n → ℂ), w ≠ 0 →
        ((fullJacobian table1Params netInh Veq Veq (fun _ => sEqStd table1Params)).map
          Complex.ofReal).mulVec w = lam • w →
        lam.re < 0) ∧
    (∀ (Vth V s : Fin n → ℝ),
      (∀ j, net.E j = p.Eex) →
      (∀ i, V i ≤ p.Eex ∧ s i ≤ 1) →
      ∀ a b : Fin n ⊕ Fin n, a ≠ b → 0 ≤ fullJacobian p net Vth V s a b) := by
  refine ⟨fun Vth V s hs hdom lam w hw heig =>
    fullJacobian_hurwitz_core p net Vth V s hs hdom lam w hw heig, ?_, ?_, ?_⟩
  · intro Vlo Vhi Iext Vth V1 V2 hV1 hV2 hEq1 hEq2 hcontr
    by_contra hne_fn
    have hex : ∃ i : Fin n, V1 i ≠ V2 i := by
      by_contra hall; push Not at hall; exact hne_fn (funext hall)
    obtain ⟨i1, hi1⟩ := hex
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i1, Finset.mem_univ i1⟩
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i => |V1 i - V2 i|) hne
    have hpos : 0 < |V1 i0 - V2 i0| :=
      lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 hi1)) (hi0_max i1 (Finset.mem_univ i1))
    set s1 : Fin n → ℝ := fun j => synEq p.ar p.ad p.beta (Vth j) (V1 j)
    set s2 : Fin n → ℝ := fun j => synEq p.ar p.ad p.beta (Vth j) (V2 j)
    have hdiff0 : reducedVoltageRHS p net Iext Vth V1 i0 -
        reducedVoltageRHS p net Iext Vth V2 i0 = 0 := by rw [hEq1 i0, hEq2 i0]; ring
    unfold reducedVoltageRHS voltageCurrentRHS gapCurrent synCurrent at hdiff0
    have hbal :
        (p.Gc + (∑ j : Fin n, net.Gg i0 j) + ∑ j : Fin n, net.Gs i0 j * s1 j) * (V1 i0 - V2 i0) =
        (∑ j : Fin n, net.Gg i0 j * (V1 j - V2 j)) -
        (∑ j : Fin n, net.Gs i0 j * (s1 j - s2 j) * (V2 i0 - net.E j)) := by
      have hgap_diff :
          (∑ j : Fin n, net.Gg i0 j * (V1 i0 - V1 j)) -
          (∑ j : Fin n, net.Gg i0 j * (V2 i0 - V2 j)) =
          (∑ j : Fin n, net.Gg i0 j) * (V1 i0 - V2 i0) -
          ∑ j : Fin n, net.Gg i0 j * (V1 j - V2 j) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hsyn_diff :
          (∑ j : Fin n, net.Gs i0 j * s1 j * (V1 i0 - net.E j)) -
          (∑ j : Fin n, net.Gs i0 j * s2 j * (V2 i0 - net.E j)) =
          (∑ j : Fin n, net.Gs i0 j * s1 j) * (V1 i0 - V2 i0) +
          ∑ j : Fin n, net.Gs i0 j * (s1 j - s2 j) * (V2 i0 - net.E j) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      change (-p.Gc * (V1 i0 - p.Ecell) - (∑ j, net.Gg i0 j * (V1 i0 - V1 j)) -
        (∑ j, net.Gs i0 j * s1 j * (V1 i0 - net.E j)) + Iext i0) -
        (-p.Gc * (V2 i0 - p.Ecell) - (∑ j, net.Gg i0 j * (V2 i0 - V2 j)) -
        (∑ j, net.Gs i0 j * s2 j * (V2 i0 - net.E j)) + Iext i0) = 0 at hdiff0
      linarith
    have hcoeff_pos : 0 < p.Gc + (∑ j : Fin n, net.Gg i0 j) + ∑ j : Fin n, net.Gs i0 j * s1 j := by
      have h1 : 0 ≤ ∑ j : Fin n, net.Gg i0 j := Finset.sum_nonneg fun j _ => net.hGg_nonneg i0 j
      have h2 : 0 ≤ ∑ j : Fin n, net.Gs i0 j * s1 j :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (net.hGs_nonneg i0 j) (synEq_bounds p.har p.had).1.le
      linarith [p.hGc]
    have habs := congrArg abs hbal
    rw [abs_mul, abs_of_pos hcoeff_pos] at habs
    have hr1 : |∑ j : Fin n, net.Gg i0 j * (V1 j - V2 j)| ≤
        (∑ j : Fin n, net.Gg i0 j) * |V1 i0 - V2 i0| := by
      calc |∑ j : Fin n, net.Gg i0 j * (V1 j - V2 j)|
          ≤ ∑ j : Fin n, |net.Gg i0 j * (V1 j - V2 j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, net.Gg i0 j * |V1 i0 - V2 i0| := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (net.hGg_nonneg i0 j)]
            exact mul_le_mul_of_nonneg_left (hi0_max j (Finset.mem_univ j)) (net.hGg_nonneg i0 j)
        _ = (∑ j : Fin n, net.Gg i0 j) * |V1 i0 - V2 i0| := by rw [Finset.sum_mul]
    set L : ℝ := p.beta * p.ar / (4 * (p.ar + p.ad))
    have hL_nonneg : 0 ≤ L := by have := p.hbeta; have := p.har; have := p.had; positivity
    have hr2 : |∑ j : Fin n, net.Gs i0 j * (s1 j - s2 j) * (V2 i0 - net.E j)| ≤
        L * (∑ j : Fin n, net.Gs i0 j * max |Vlo - net.E j| |Vhi - net.E j|) * |V1 i0 - V2 i0| := by
      calc |∑ j : Fin n, net.Gs i0 j * (s1 j - s2 j) * (V2 i0 - net.E j)|
          ≤ ∑ j : Fin n, |net.Gs i0 j * (s1 j - s2 j) * (V2 i0 - net.E j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, (L * (net.Gs i0 j * max |Vlo - net.E j| |Vhi - net.E j|)) *
              |V1 i0 - V2 i0| := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (net.hGs_nonneg i0 j)]
            have hlip : |s1 j - s2 j| ≤ L * |V1 j - V2 j| :=
              synEq_lipschitz p.har p.had p.hbeta
            have hlip2 : |s1 j - s2 j| ≤ L * |V1 i0 - V2 i0| :=
              le_trans hlip (mul_le_mul_of_nonneg_left (hi0_max j (Finset.mem_univ j)) hL_nonneg)
            have hEbd : |V2 i0 - net.E j| ≤ max |Vlo - net.E j| |Vhi - net.E j| := by
              rw [abs_le]
              constructor
              · have h1 : -(max |Vlo - net.E j| |Vhi - net.E j|) ≤ -|Vlo - net.E j| :=
                  neg_le_neg (le_max_left _ _)
                have h2 : -|Vlo - net.E j| ≤ Vlo - net.E j := neg_abs_le _
                linarith [(hV2 i0).1]
              · have h1 : Vhi - net.E j ≤ |Vhi - net.E j| := le_abs_self _
                have h2 : |Vhi - net.E j| ≤ max |Vlo - net.E j| |Vhi - net.E j| := le_max_right _ _
                linarith [(hV2 i0).2]
            have hstep1 : net.Gs i0 j * |s1 j - s2 j| * |V2 i0 - net.E j| ≤
                net.Gs i0 j * (L * |V1 i0 - V2 i0|) * max |Vlo - net.E j| |Vhi - net.E j| := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hlip2 (net.hGs_nonneg i0 j)) hEbd
                (abs_nonneg _) (mul_nonneg (net.hGs_nonneg i0 j)
                  (mul_nonneg hL_nonneg (abs_nonneg _)))
            linarith
        _ = L * (∑ j : Fin n, net.Gs i0 j * max |Vlo - net.E j| |Vhi - net.E j|) *
              |V1 i0 - V2 i0| := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hcomb :
        (p.Gc + (∑ j : Fin n, net.Gg i0 j) + ∑ j : Fin n, net.Gs i0 j * s1 j) * |V1 i0 - V2 i0| ≤
        ((∑ j : Fin n, net.Gg i0 j) +
          L * ∑ j : Fin n, net.Gs i0 j * max |Vlo - net.E j| |Vhi - net.E j|) * |V1 i0 - V2 i0| := by
      rw [habs]
      calc |(∑ j : Fin n, net.Gg i0 j * (V1 j - V2 j)) -
              (∑ j : Fin n, net.Gs i0 j * (s1 j - s2 j) * (V2 i0 - net.E j))|
          ≤ |∑ j : Fin n, net.Gg i0 j * (V1 j - V2 j)| +
              |∑ j : Fin n, net.Gs i0 j * (s1 j - s2 j) * (V2 i0 - net.E j)| := abs_sub _ _
        _ ≤ _ := by linarith
    have hcancel := le_of_mul_le_mul_right hcomb hpos
    have hsyn_nn : 0 ≤ ∑ j : Fin n, net.Gs i0 j * s1 j :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (net.hGs_nonneg i0 j) (synEq_bounds p.har p.had).1.le
    have hcontr0 := hcontr i0
    linarith
  · intro netInh Veq hEinh hVeq lam w hw heig
    -- Use the discrete maximum principle from Theorem 2 on [Ein, Ecell + 1] or directly prove Veq in [-45, -35]
    have hVbd : ∀ i : Fin n, -45 ≤ Veq i ∧ Veq i ≤ -35 := by
      intro i
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
      obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ Veq hne
      obtain ⟨imin, _, himin⟩ := Finset.exists_min_image Finset.univ Veq hne
      have hsEq : sEqStd table1Params = 1 / 11 := by unfold sEqStd table1Params; norm_num
      have hmax_le : Veq imax ≤ -35 := by
        by_contra hgt; push Not at hgt
        have hi := hVeq imax
        unfold voltageRHS at hi
        have hcur : voltageCurrentRHS table1Params netInh (fun _ => 0) Veq
            (fun _ => sEqStd table1Params) imax = 0 :=
          (div_eq_zero_iff.1 hi).resolve_right table1Params.hC.ne'
        unfold voltageCurrentRHS gapCurrent synCurrent at hcur
        have hgap : 0 ≤ ∑ j : Fin n, netInh.Gg imax j * (Veq imax - Veq j) :=
          Finset.sum_nonneg fun j _ =>
            mul_nonneg (netInh.hGg_nonneg imax j) (by linarith [himax j (Finset.mem_univ j)])
        have hsyn : 0 ≤ ∑ j : Fin n, netInh.Gs imax j * sEqStd table1Params *
            (Veq imax - netInh.E j) :=
          Finset.sum_nonneg fun j _ => by
            rw [hEinh j, hsEq]
            have : table1Params.Ein = -45 := rfl
            rw [this]
            exact mul_nonneg (mul_nonneg (netInh.hGs_nonneg imax j) (by norm_num)) (by linarith)
        have hGc : table1Params.Gc = 10 := rfl
        have hEc : table1Params.Ecell = -35 := rfl
        rw [hGc, hEc] at hcur
        linarith
      have hmin_ge : -45 ≤ Veq imin := by
        by_contra hlt; push Not at hlt
        have hi := hVeq imin
        unfold voltageRHS at hi
        have hcur : voltageCurrentRHS table1Params netInh (fun _ => 0) Veq
            (fun _ => sEqStd table1Params) imin = 0 :=
          (div_eq_zero_iff.1 hi).resolve_right table1Params.hC.ne'
        unfold voltageCurrentRHS gapCurrent synCurrent at hcur
        have hgap : ∑ j : Fin n, netInh.Gg imin j * (Veq imin - Veq j) ≤ 0 :=
          Finset.sum_nonpos fun j _ =>
            mul_nonpos_of_nonneg_of_nonpos (netInh.hGg_nonneg imin j)
              (by linarith [himin j (Finset.mem_univ j)])
        have hsyn : ∑ j : Fin n, netInh.Gs imin j * sEqStd table1Params *
            (Veq imin - netInh.E j) ≤ 0 :=
          Finset.sum_nonpos fun j _ => by
            rw [hEinh j, hsEq]
            have : table1Params.Ein = -45 := rfl
            rw [this]
            exact mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (netInh.hGs_nonneg imin j) (by norm_num)) (by linarith)
        have hGc : table1Params.Gc = 10 := rfl
        have hEc : table1Params.Ecell = -35 := rfl
        rw [hGc, hEc] at hcur
        linarith
      exact ⟨le_trans hmin_ge (himin i (Finset.mem_univ i)),
        le_trans (himax i (Finset.mem_univ i)) hmax_le⟩
    have hs_eq : ∀ i, sEqStd table1Params =
        synEq table1Params.ar table1Params.ad table1Params.beta (Veq i) (Veq i) := by
      intro i
      unfold synEq sEqStd sigmoid table1Params
      norm_num
    have hderiv_val : ∀ j, synEqDeriv table1Params.ar table1Params.ad table1Params.beta
        (Veq j) (Veq j) = 5 / 968 := by
      intro j
      unfold synEqDeriv sigmoid table1Params
      norm_num
    have hdom : ∀ i : Fin n,
        ∑ j : Fin n, netInh.Gs i j * |Veq i - netInh.E j| *
          synEqDeriv table1Params.ar table1Params.ad table1Params.beta (Veq j) (Veq j) <
        table1Params.Gc + ∑ j : Fin n, netInh.Gs i j * sEqStd table1Params := by
      intro i
      have hterm : ∑ j : Fin n, netInh.Gs i j * |Veq i - netInh.E j| *
            synEqDeriv table1Params.ar table1Params.ad table1Params.beta (Veq j) (Veq j) ≤
          ∑ j : Fin n, netInh.Gs i j * sEqStd table1Params := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hderiv_val j, hEinh j]
        have hEin : table1Params.Ein = -45 := rfl
        have hs11 : sEqStd table1Params = 1 / 11 := by unfold sEqStd table1Params; norm_num
        rw [hEin, hs11]
        have habs : |Veq i - (-45)| ≤ 10 := by
          rw [abs_le]; constructor <;> linarith [(hVbd i).1, (hVbd i).2]
        nlinarith [netInh.hGs_nonneg i j]
      have hGc : table1Params.Gc = 10 := rfl
      linarith
    exact fullJacobian_hurwitz_core table1Params netInh Veq Veq (fun _ => sEqStd table1Params)
      hs_eq hdom lam w hw heig
  · intro Vth V s hEex hVs a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        have hij : i ≠ j := fun h => hab (congrArg Sum.inl h)
        unfold fullJacobian condMat gapLaplacian
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          hij, ↓reduceIte, zero_add, zero_sub, mul_neg]
        have h1 : 0 ≤ net.Gg i j / p.C := div_nonneg (net.hGg_nonneg i j) p.hC.le
        have h2 : -(-1 / p.C * net.Gg i j) = net.Gg i j / p.C := by ring
        linarith
      | inr j =>
        unfold fullJacobian
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
        rw [hEex j]
        have h1 : 0 ≤ net.Gs i j * (p.Eex - V i) :=
          mul_nonneg (net.hGs_nonneg i j) (by linarith [(hVs i).1])
        have h2 : -(net.Gs i j * (V i - p.Eex)) / p.C = net.Gs i j * (p.Eex - V i) / p.C := by ring
        rw [h2]
        exact div_nonneg h1 p.hC.le
    | inr i =>
      cases b with
      | inl j =>
        unfold fullJacobian
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.diagonal_apply]
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]
          have h1 := p.har.le
          have h2 := p.hbeta.le
          have h3 := (sigmoid_pos (p.beta * (V j - Vth j))).le
          have h4 := (one_sub_sigmoid_pos (p.beta * (V j - Vth j))).le
          have h5 : 0 ≤ 1 - s j := by linarith [(hVs j).2]
          positivity
        · simp [hij]
      | inr j =>
        have hij : i ≠ j := fun h => hab (congrArg Sum.inr h)
        unfold fullJacobian
        simp [Matrix.fromBlocks_apply₂₂, hij]

/-! ### Theorem 4: Exact 2-neuron & N-neuron multistability + Erratum 1 (`beta` flip) -/

private lemma symReducedF_eq_voltageCurrentRHS {n : ℕ}
    (p : ConnectomeBiophysics) (net : ConnectomeNetwork n)
    {Gtot Esyn Vth_val Ival : ℝ}
    (hE : ∀ j, net.E j = Esyn) (hrow : ∀ i, ∑ j : Fin n, net.Gs i j = Gtot)
    (v : ℝ) (i : Fin n) :
    reducedVoltageRHS p net (fun _ => Ival) (fun _ => Vth_val) (fun _ => v) i =
      symReducedF p Gtot Esyn Vth_val Ival v := by
  unfold reducedVoltageRHS voltageCurrentRHS gapCurrent synCurrent symReducedF
  have hgap : ∑ j : Fin n, net.Gg i j * (v - v) = 0 := by simp
  have hsyn : ∑ j : Fin n, net.Gs i j * synEq p.ar p.ad p.beta Vth_val v * (v - net.E j) =
      Gtot * synEq p.ar p.ad p.beta Vth_val v * (v - Esyn) := by
    have : ∀ j : Fin n, net.Gs i j * synEq p.ar p.ad p.beta Vth_val v * (v - net.E j) =
        net.Gs i j * (synEq p.ar p.ad p.beta Vth_val v * (v - Esyn)) := fun j => by
      rw [hE j]; ring
    simp_rw [this, ← Finset.sum_mul, hrow i]
    ring
  rw [hgap, hsyn]
  ring

private lemma synEq_at_log_shift_pos {ar ad beta Vth r : ℝ}
    (har : 0 < ar) (had : 0 < ad) (hbeta : 0 < beta) (hr : 0 < r) :
    synEq ar ad beta Vth (Vth + Real.log r / beta) = ar * r / ((ar + ad) * r + ad) := by
  unfold synEq sigmoid
  have harg : -(beta * (Vth + Real.log r / beta - Vth)) = -Real.log r := by
    field_simp [hbeta.ne']
    ring
  rw [harg, Real.exp_neg, Real.exp_log hr]
  have h1 : 1 + r⁻¹ ≠ 0 := by positivity
  have h2 : ar * (1 + r⁻¹)⁻¹ + ad ≠ 0 := by
    have : 0 < (1 + r⁻¹)⁻¹ := inv_pos.2 (by positivity)
    positivity
  have h3 : (ar + ad) * r + ad ≠ 0 := by positivity
  field_simp [h1, h2, h3, hr.ne']
  ring

private lemma hasDerivAt_symReducedF (p : ConnectomeBiophysics) (Gtot Esyn Vth Iext V : ℝ) :
    HasDerivAt (symReducedF p Gtot Esyn Vth Iext)
      (-(p.Gc + Gtot * synEq p.ar p.ad p.beta Vth V +
        Gtot * synEqDeriv p.ar p.ad p.beta Vth V * (V - Esyn))) V := by
  have h1 : HasDerivAt (fun t => -p.Gc * (t - p.Ecell)) (-p.Gc) V := by
    simpa [mul_one] using ((hasDerivAt_id V).sub_const p.Ecell).const_mul (-p.Gc)
  have h2 : HasDerivAt (fun t => synEq p.ar p.ad p.beta Vth t * (t - Esyn))
      (synEqDeriv p.ar p.ad p.beta Vth V * (V - Esyn) +
        synEq p.ar p.ad p.beta Vth V * 1) V :=
    (hasDerivAt_synEq p.har p.had).mul ((hasDerivAt_id V).sub_const Esyn)
  have h3 : HasDerivAt (fun t => -p.Gc * (t - p.Ecell) -
        Gtot * (synEq p.ar p.ad p.beta Vth t * (t - Esyn)) + Iext)
      (-p.Gc - Gtot * (synEqDeriv p.ar p.ad p.beta Vth V * (V - Esyn) +
        synEq p.ar p.ad p.beta Vth V * 1)) V :=
    (h1.sub (h2.const_mul Gtot)).add_const Iext
  have hfun : (fun t => -p.Gc * (t - p.Ecell) -
        Gtot * (synEq p.ar p.ad p.beta Vth t * (t - Esyn)) + Iext) =
      symReducedF p Gtot Esyn Vth Iext := by
    funext t; unfold symReducedF; ring
  have hval : -p.Gc - Gtot * (synEqDeriv p.ar p.ad p.beta Vth V * (V - Esyn) +
        synEq p.ar p.ad p.beta Vth V * 1) =
      -(p.Gc + Gtot * synEq p.ar p.ad p.beta Vth V +
        Gtot * synEqDeriv p.ar p.ad p.beta Vth V * (V - Esyn)) := by ring
  rw [hfun, hval] at h3
  exact h3

private lemma log_two_bounds : (693 / 1000 : ℝ) < Real.log 2 ∧ Real.log 2 < 694 / 1000 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

/-- **Theorem 4 (Multistability Witnesses at Table 1 & Erratum 1 `beta = 0.25` vs. `0.125`
    Bifurcation Regime Flip)**:
    1. **Table 1 Genuine Multistability (2-neuron and arbitrary `n`-neuron regular excitatory
       connectomes)**: At exact Table 1 parameters (`beta = 0.125 mV^-1`, `G^c = 10 pS`,
       `E^{cell} = -35 mV`, `E_{ex} = 0 mV`, `a_r = 1 s^-1`, `a_d = 5 s^-1`), for ANY
       `n`-neuron excitatory connectome with uniform row sum `sum_j G_{ij}^s = 500 pS` (`5 g`,
       including `twoNeuronExcNet 5`) and arbitrary symmetric gap junctions `Gg`, under
       uniform input `I_i^{Ext} = -120` there exist **3 strictly distinct full-system
       equilibria** `v1 < v2 < v3 < V^{th} = -385/61`.
    2. **Erratum 1 Audit (Section 2.2 Prose `beta = 0.25` vs. Table 1 `beta = 0.125`)**:
       - Exact 2:1 synaptic gain distortion at `V = V^{th}` (`5/484` vs. `5/968`) and
         at maximum gain (`1/96` vs. `1/192`).
       - On the EXACT SAME single-synapse mutual excitatory motif `twoNeuronExcNet 1`
         (`G_{01}^s = G_{10}^s = 100 pS = g`, calibrated `V^{th} = -55/3 mV`):
         * Under **Table 1 (`beta = 0.125 mV^-1`)**: `symReducedF` is strictly decreasing on
           all of `R`, so there is a **strictly unique** symmetric equilibrium for EVERY
           constant external current `I^{Ext} in R` (globally monostable).
         * Under **Section 2.2 prose (`beta = 0.25 mV^-1`)**: **already at `I^{Ext} = 0`**
           (zero external current!), the full 4-dimensional ODE possesses **3 strictly
           distinct equilibria** `v1 < v2 < v3 = -55/3` (spurious bistability induced solely
           by the factor-of-2 parameter contradiction). -/
theorem solution_multistability_and_beta_erratum_bifurcation_flip :
    (∀ {n : ℕ} (net : ConnectomeNetwork n),
      (∀ j, net.E j = 0) →
      (∀ i, ∑ j : Fin n, net.Gs i j = 500) →
      let Vth_val : ℝ := symStdVeq table1Params 500 0
      ∃ v1 v2 v3 : ℝ, v1 < v2 ∧ v2 < v3 ∧
        (∀ v ∈ ({v1, v2, v3} : Set ℝ),
          (∀ i : Fin n, voltageRHS table1Params net (fun _ => -120) (fun _ => v)
            (fun _ => synEq table1Params.ar table1Params.ad table1Params.beta Vth_val v) i = 0) ∧
          (∀ i : Fin n, synRHS table1Params (fun _ => Vth_val) (fun _ => v)
            (fun _ => synEq table1Params.ar table1Params.ad table1Params.beta Vth_val v) i = 0))) ∧
    (∀ Vth : ℝ,
      synEqDeriv proseBetaParams.ar proseBetaParams.ad proseBetaParams.beta Vth Vth =
        2 * synEqDeriv table1Params.ar table1Params.ad table1Params.beta Vth Vth ∧
      proseBetaParams.beta * proseBetaParams.ar / (4 * (proseBetaParams.ar + proseBetaParams.ad)) =
        2 * (table1Params.beta * table1Params.ar /
          (4 * (table1Params.ar + table1Params.ad)))) ∧
    (∀ Ival : ℝ, StrictAnti (symReducedF table1Params 100 0 (-55 / 3) Ival) ∧
      ∀ v1 v2 : ℝ,
        symReducedF table1Params 100 0 (-55 / 3) Ival v1 = 0 →
        symReducedF table1Params 100 0 (-55 / 3) Ival v2 = 0 → v1 = v2) ∧
    (∃ v1 v2 v3 : ℝ, v1 < v2 ∧ v2 < v3 ∧ v3 = -55 / 3 ∧
      ∀ v ∈ ({v1, v2, v3} : Set ℝ),
        (∀ i : Fin 2, voltageRHS proseBetaParams (twoNeuronExcNet 1) (fun _ => 0) (fun _ => v)
          (fun _ => synEq proseBetaParams.ar proseBetaParams.ad proseBetaParams.beta (-55 / 3) v) i = 0) ∧
        (∀ i : Fin 2, synRHS proseBetaParams (fun _ => -55 / 3) (fun _ => v)
          (fun _ => synEq proseBetaParams.ar proseBetaParams.ad proseBetaParams.beta (-55 / 3) v) i = 0)) := by
  have hlog2 := log_two_bounds
  have hsyn_eq_zero : ∀ (p : ConnectomeBiophysics) (Vth_val v : ℝ) {n : ℕ} (i : Fin n),
      synRHS p (fun _ => Vth_val) (fun _ => v)
        (fun _ => synEq p.ar p.ad p.beta Vth_val v) i = 0 := by
    intro p Vth_val v n i
    unfold synRHS synEq
    have hden : p.ar * sigmoid (p.beta * (v - Vth_val)) + p.ad ≠ 0 :=
      (synEq_denom_pos p.har p.had).ne'
    field_simp [hden]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Table 1 multistability for any uniform 500 pS excitatory connectome
    intro n net hE hrow
    dsimp only
    have hVth_val : symStdVeq table1Params 500 0 = -385 / 61 := by
      unfold symStdVeq sEqStd table1Params; norm_num
    rw [hVth_val]
    set F : ℝ → ℝ := symReducedF table1Params 500 0 (-385 / 61) (-120)
    have hF_cont : Continuous F := by
      refine continuous_iff_continuousAt.2 fun x =>
        (hasDerivAt_symReducedF table1Params 500 0 (-385 / 61) (-120) x).continuousAt
    -- Four bracket points V_k = -385/61 + 8 * k * log 2 for k = -8, -5, -2, 0
    set xA : ℝ := -385 / 61 + Real.log (1 / 256) / (1 / 8)
    set xB : ℝ := -385 / 61 + Real.log (1 / 32) / (1 / 8)
    set xC : ℝ := -385 / 61 + Real.log (1 / 4) / (1 / 8)
    set xD : ℝ := -385 / 61
    have hlog256 : Real.log (1 / 256 : ℝ) = -8 * Real.log 2 := by
      have : (1 / 256 : ℝ) = ((2 : ℝ) ^ (8 : ℕ))⁻¹ := by norm_num
      rw [this, Real.log_inv, Real.log_pow]; ring
    have hlog32 : Real.log (1 / 32 : ℝ) = -5 * Real.log 2 := by
      have : (1 / 32 : ℝ) = ((2 : ℝ) ^ (5 : ℕ))⁻¹ := by norm_num
      rw [this, Real.log_inv, Real.log_pow]; ring
    have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      have : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
      rw [this, Real.log_inv, Real.log_pow]; ring
    have hord1 : xA < xB := by dsimp [xA, xB]; rw [hlog256, hlog32]; linarith [hlog2.1]
    have hord2 : xB < xC := by dsimp [xB, xC]; rw [hlog32, hlog4]; linarith [hlog2.1]
    have hord3 : xC < xD := by dsimp [xC, xD]; rw [hlog4]; linarith [hlog2.1]
    have hFA : 0 < F xA := by
      dsimp only [F, symReducedF, table1Params]
      have hs := synEq_at_log_shift_pos (ar := 1) (ad := 5) (beta := 1 / 8) (Vth := -385 / 61)
        (r := 1 / 256) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change -10 * (xA - -35) - 500 * synEq 1 5 (1 / 8) (-385 / 61) xA * (xA - 0) + -120 > 0
      dsimp only [xA] at hs ⊢
      rw [hs, hlog256]
      linarith [hlog2.1, hlog2.2]
    have hFB : F xB < 0 := by
      dsimp only [F, symReducedF, table1Params]
      have hs := synEq_at_log_shift_pos (ar := 1) (ad := 5) (beta := 1 / 8) (Vth := -385 / 61)
        (r := 1 / 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change -10 * (xB - -35) - 500 * synEq 1 5 (1 / 8) (-385 / 61) xB * (xB - 0) + -120 < 0
      dsimp only [xB] at hs ⊢
      rw [hs, hlog32]
      linarith [hlog2.1, hlog2.2]
    have hFC : 0 < F xC := by
      dsimp only [F, symReducedF, table1Params]
      have hs := synEq_at_log_shift_pos (ar := 1) (ad := 5) (beta := 1 / 8) (Vth := -385 / 61)
        (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change -10 * (xC - -35) - 500 * synEq 1 5 (1 / 8) (-385 / 61) xC * (xC - 0) + -120 > 0
      dsimp only [xC] at hs ⊢
      rw [hs, hlog4]
      linarith [hlog2.1, hlog2.2]
    have hFD : F xD < 0 := by
      dsimp only [F, xD, symReducedF, synEq, sigmoid, table1Params]
      norm_num
    obtain ⟨v1, ⟨hv1_lo, hv1_hi⟩, hFv1⟩ := intermediate_value_Icc' hord1.le hF_cont.continuousOn
      ⟨hFB.le, hFA.le⟩
    obtain ⟨v2, ⟨hv2_lo, hv2_hi⟩, hFv2⟩ := intermediate_value_Icc hord2.le hF_cont.continuousOn
      ⟨hFB.le, hFC.le⟩
    obtain ⟨v3, ⟨hv3_lo, hv3_hi⟩, hFv3⟩ := intermediate_value_Icc' hord3.le hF_cont.continuousOn
      ⟨hFD.le, hFC.le⟩
    have hv1_lt : v1 < xB := lt_of_le_of_ne hv1_hi (fun h => by rw [h] at hFv1; linarith)
    have hv2_gt : xB < v2 := lt_of_le_of_ne hv2_lo (fun h => by rw [← h] at hFv2; linarith)
    have hv2_lt : v2 < xC := lt_of_le_of_ne hv2_hi (fun h => by rw [h] at hFv2; linarith)
    have hv3_gt : xC < v3 := lt_of_le_of_ne hv3_lo (fun h => by rw [← h] at hFv3; linarith)
    refine ⟨v1, v2, v3, lt_trans hv1_lt hv2_gt, lt_trans hv2_lt hv3_gt, ?_⟩
    intro v hv
    have hFv : F v = 0 := by
      rcases hv with rfl | rfl | rfl <;> assumption
    refine ⟨?_, fun i => hsyn_eq_zero table1Params (-385 / 61) v i⟩
    intro i
    unfold voltageRHS
    have hrew := symReducedF_eq_voltageCurrentRHS table1Params net hE hrow v i
      (Vth_val := -385 / 61) (Ival := -120)
    unfold reducedVoltageRHS at hrew
    rw [hrew]
    change F v / table1Params.C = 0
    rw [hFv]
    simp
  · -- Part 2: Exact 2:1 gain ratio (Erratum 1)
    intro Vth
    constructor
    · unfold synEqDeriv sigmoid proseBetaParams table1Params
      norm_num
    · unfold proseBetaParams table1Params
      norm_num
  · -- Part 3: Strict global monostability at Table 1 beta = 0.125 for m = 1 (Gs = 100 pS)
    intro Ival
    have hanti : StrictAnti (symReducedF table1Params 100 0 (-55 / 3) Ival) :=
      strictAnti_of_deriv_neg fun V => by
        rw [(hasDerivAt_symReducedF table1Params 100 0 (-55 / 3) Ival V).deriv]
        -- Show 10 + 100 * synEq(V) + 100 * synEqDeriv(V) * V > 0
        set r : ℝ := Real.exp ((1 / 8 : ℝ) * (V - (-55 / 3)))
        have hr_pos : 0 < r := Real.exp_pos _
        have hV_eq : V = -55 / 3 + Real.log r / (1 / 8) := by
          dsimp [r]; rw [Real.log_exp]; ring
        have hsyn_r : synEq table1Params.ar table1Params.ad table1Params.beta (-55 / 3) V =
            r / (6 * r + 5) := by
          conv_lhs => rw [hV_eq]
          have h := synEq_at_log_shift_pos (ar := 1) (ad := 5) (beta := 1 / 8) (Vth := -55 / 3)
            (r := r) (by norm_num) (by norm_num) (by norm_num) hr_pos
          dsimp only [table1Params]
          rw [h]; ring
        have hphi_r : sigmoid (table1Params.beta * (V - (-55 / 3))) = r / (r + 1) := by
          unfold sigmoid table1Params
          have harg : -((1 / 8 : ℝ) * (V - -55 / 3)) = -Real.log r := by
            dsimp [r]; rw [Real.log_exp]
          rw [harg, Real.exp_neg, Real.exp_log hr_pos]
          have h1 : 1 + r⁻¹ ≠ 0 := by positivity
          have h2 : r + 1 ≠ 0 := by positivity
          field_simp [h1, h2, hr_pos.ne']
        have hderiv_r : synEqDeriv table1Params.ar table1Params.ad table1Params.beta (-55 / 3) V =
            (5 / 8 : ℝ) * r / (6 * r + 5) ^ 2 := by
          unfold synEqDeriv
          rw [hphi_r]
          dsimp only [table1Params]
          have h1 : r + 1 ≠ 0 := by positivity
          have h2 : 1 * (r / (r + 1)) + 5 ≠ 0 := by positivity
          have h3 : 6 * r + 5 ≠ 0 := by positivity
          field_simp [h1, h2, h3]
          ring
        -- Elementary log bound: log(4 * r) >= 1 - 1 / (4 * r)
        have hlog4r : 1 - (4 * r)⁻¹ ≤ Real.log (4 * r) :=
          Real.one_sub_inv_le_log_of_pos (by positivity)
        have hlog_lb : 1 - (4 * r)⁻¹ - 2 * Real.log 2 ≤ Real.log r := by
          have hsplit : Real.log (4 * r) = 2 * Real.log 2 + Real.log r := by
            rw [Real.log_mul (by norm_num) hr_pos.ne']
            have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [this, Real.log_pow]; ring
          linarith
        have hrlog_lb : (1 - 2 * Real.log 2) * r - 1 / 4 ≤ r * Real.log r := by
          have hmul := mul_le_mul_of_nonneg_left hlog_lb hr_pos.le
          have hcancel : r * (1 - (4 * r)⁻¹ - 2 * Real.log 2) =
              (1 - 2 * Real.log 2) * r - 1 / 4 := by
            field_simp [hr_pos.ne']; ring
          linarith
        have hden_pos : 0 < (6 * r + 5) ^ 2 := by positivity
        have hnum_pos :
            0 < 10 * (6 * r + 5) ^ 2 + 100 * r * (6 * r + 5) +
              500 * r * ((1 / 8 : ℝ) * (-55 / 3) + Real.log r) := by
          have hquad : 0 < 960 * r ^ 2 - 246 * r + 125 := by
            nlinarith [sq_nonneg (r - 41 / 320)]
          nlinarith [hrlog_lb, hlog2.2]
        have hpos_sum :
            0 < table1Params.Gc +
              100 * synEq table1Params.ar table1Params.ad table1Params.beta (-55 / 3) V +
              100 * synEqDeriv table1Params.ar table1Params.ad table1Params.beta (-55 / 3) V *
                (V - 0) := by
          rw [hsyn_r, hderiv_r]
          have hGc : table1Params.Gc = 10 := rfl
          rw [hGc]
          have hrew :
              10 + 100 * (r / (6 * r + 5)) +
                100 * ((5 / 8 : ℝ) * r / (6 * r + 5) ^ 2) * (V - 0) =
              (10 * (6 * r + 5) ^ 2 + 100 * r * (6 * r + 5) +
                500 * r * ((1 / 8 : ℝ) * (-55 / 3) + Real.log r)) / (6 * r + 5) ^ 2 := by
            rw [hV_eq]
            field_simp [hden_pos.ne']
            ring
          rw [hrew]
          exact div_pos hnum_pos hden_pos
        linarith
    exact ⟨hanti, fun v1 v2 h1 h2 => hanti.injective (by rw [h1, h2])⟩
  · -- Part 4: Prose beta = 0.25 produces 3 strictly distinct equilibria AT Iext = 0 on twoNeuronExcNet 1
    set Fp : ℝ → ℝ := symReducedF proseBetaParams 100 0 (-55 / 3) 0
    have hFp_cont : Continuous Fp := continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_symReducedF proseBetaParams 100 0 (-55 / 3) 0 x).continuousAt
    have hFp_std : Fp (-55 / 3) = 0 := by
      dsimp only [Fp, symReducedF, synEq, sigmoid, proseBetaParams]
      norm_num
    have hFp_deriv_std : HasDerivAt Fp (-5 / 33) (-55 / 3) := by
      have h := hasDerivAt_symReducedF proseBetaParams 100 0 (-55 / 3) 0 (-55 / 3)
      have hval : -(proseBetaParams.Gc +
          100 * synEq proseBetaParams.ar proseBetaParams.ad proseBetaParams.beta (-55 / 3) (-55 / 3) +
          100 * synEqDeriv proseBetaParams.ar proseBetaParams.ad proseBetaParams.beta
            (-55 / 3) (-55 / 3) * (-55 / 3 - 0)) = -5 / 33 := by
        unfold synEq synEqDeriv sigmoid proseBetaParams
        norm_num
      change HasDerivAt Fp _ (-55 / 3) at h
      rwa [hval] at h
    -- Points xA = -55/3 + 4 * log(1/64), xB = -55/3 + 4 * log(1/8), xD = -55/3
    set xA : ℝ := -55 / 3 + Real.log (1 / 64) / (1 / 4)
    set xB : ℝ := -55 / 3 + Real.log (1 / 8) / (1 / 4)
    have hlog64 : Real.log (1 / 64 : ℝ) = -6 * Real.log 2 := by
      have : (1 / 64 : ℝ) = ((2 : ℝ) ^ (6 : ℕ))⁻¹ := by norm_num
      rw [this, Real.log_inv, Real.log_pow]; ring
    have hlog8 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
      have : (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by norm_num
      rw [this, Real.log_inv, Real.log_pow]; ring
    have hord1 : xA < xB := by dsimp [xA, xB]; rw [hlog64, hlog8]; linarith [hlog2.1]
    have hordB : xB < -55 / 3 := by dsimp [xB]; rw [hlog8]; linarith [hlog2.1]
    have hFA : 0 < Fp xA := by
      dsimp only [Fp, symReducedF, proseBetaParams]
      have hs := synEq_at_log_shift_pos (ar := 1) (ad := 5) (beta := 1 / 4) (Vth := -55 / 3)
        (r := 1 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change -10 * (xA - -35) - 100 * synEq 1 5 (1 / 4) (-55 / 3) xA * (xA - 0) + 0 > 0
      dsimp only [xA] at hs ⊢
      rw [hs, hlog64]
      linarith [hlog2.1, hlog2.2]
    have hFB : Fp xB < 0 := by
      dsimp only [Fp, symReducedF, proseBetaParams]
      have hs := synEq_at_log_shift_pos (ar := 1) (ad := 5) (beta := 1 / 4) (Vth := -55 / 3)
        (r := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change -10 * (xB - -35) - 100 * synEq 1 5 (1 / 4) (-55 / 3) xB * (xB - 0) + 0 < 0
      dsimp only [xB] at hs ⊢
      rw [hs, hlog8]
      linarith [hlog2.1, hlog2.2]
    -- Since Fp(-55/3) = 0 and Fp'(-55/3) = -5/33 < 0, there exists xC in (xB, -55/3) with Fp(xC) > 0
    have hslope := hasDerivAt_iff_tendsto_slope.1 hFp_deriv_std
    have hev : ∀ᶠ y in nhdsWithin (-55 / 3 : ℝ) {(-55 / 3 : ℝ)}ᶜ,
        slope Fp (-55 / 3) y < 0 :=
      hslope.eventually (gt_mem_nhds (by norm_num : (-5 / 33 : ℝ) < 0))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨delta, hdelta_pos, hdelta⟩ := hev
    set eps : ℝ := min (delta / 2) ((-55 / 3 - xB) / 2)
    have heps_pos : 0 < eps := lt_min (by linarith) (by linarith)
    set xC : ℝ := -55 / 3 - eps
    have hxC_gt : xB < xC := by
      dsimp only [xC]
      have : eps ≤ (-55 / 3 - xB) / 2 := min_le_right _ _
      linarith
    have hxC_lt : xC < -55 / 3 := by dsimp only [xC]; linarith
    have hxC_dist : dist xC (-55 / 3) < delta := by
      rw [Real.dist_eq, show xC - (-55 / 3) = -eps by dsimp only [xC]; ring, abs_neg,
        abs_of_pos heps_pos]
      have : eps ≤ delta / 2 := min_le_left _ _
      linarith
    have hxC_ne : xC ∈ ({(-55 / 3 : ℝ)}ᶜ : Set ℝ) := by
      simp [Set.mem_compl_iff, hxC_lt.ne]
    have hslopeC : slope Fp (-55 / 3) xC < 0 := hdelta hxC_dist hxC_ne
    have hFC : 0 < Fp xC := by
      rw [slope_def_field, hFp_std] at hslopeC
      have hneg : xC - -55 / 3 < 0 := by linarith
      have hmul : (Fp xC - 0) / (xC - -55 / 3) * (-(xC - -55 / 3)) < 0 :=
        mul_neg_of_neg_of_pos hslopeC (by linarith)
      have hcancel : (Fp xC - 0) / (xC - -55 / 3) * (-(xC - -55 / 3)) = -Fp xC := by
        rw [sub_zero, mul_neg, div_mul_cancel₀ _ hneg.ne]
      linarith
    obtain ⟨v1, ⟨_, hv1_hi⟩, hFv1⟩ := intermediate_value_Icc' hord1.le hFp_cont.continuousOn
      ⟨hFB.le, hFA.le⟩
    obtain ⟨v2, ⟨hv2_lo, hv2_hi⟩, hFv2⟩ := intermediate_value_Icc hxC_gt.le hFp_cont.continuousOn
      ⟨hFB.le, hFC.le⟩
    have hv1_lt : v1 < xB := lt_of_le_of_ne hv1_hi (fun h => by rw [h] at hFv1; linarith)
    have hv2_gt : xB < v2 := lt_of_le_of_ne hv2_lo (fun h => by rw [← h] at hFv2; linarith)
    have hv2_lt : v2 < -55 / 3 := lt_of_le_of_lt hv2_hi hxC_lt
    refine ⟨v1, v2, -55 / 3, lt_trans hv1_lt hv2_gt, hv2_lt, rfl, ?_⟩
    intro v hv
    have hFv : Fp v = 0 := by
      rcases hv with rfl | rfl | rfl
      · exact hFv1
      · exact hFv2
      · exact hFp_std
    have hE2 : ∀ j : Fin 2, (twoNeuronExcNet 1).E j = 0 := fun _ => rfl
    have hrow2 : ∀ i : Fin 2, ∑ j : Fin 2, (twoNeuronExcNet 1).Gs i j = 100 := by
      intro i; fin_cases i <;> simp [twoNeuronExcNet, Fin.sum_univ_two]
    refine ⟨?_, fun i => hsyn_eq_zero proseBetaParams (-55 / 3) v i⟩
    intro i
    unfold voltageRHS
    have hrew := symReducedF_eq_voltageCurrentRHS proseBetaParams (twoNeuronExcNet 1) hE2 hrow2
      v i (Vth_val := -55 / 3) (Ival := 0)
    unfold reducedVoltageRHS at hrew
    rw [hrew]
    change Fp v / proseBetaParams.C = 0
    rw [hFv]
    simp

/-! ### Theorem 5: Exact 6D Hopf bifurcation criterion & Table 1 oscillatory witness -/

private lemma hopfRotatingPoly_re_im (a d K : ℝ) (z : ℂ) :
    (hopfRotatingPoly a d K z).re =
      z.re ^ 2 - z.im ^ 2 + (a + d) * z.re + (a * d - K / 2) ∧
    (hopfRotatingPoly a d K z).im =
      z.im * (2 * z.re + a + d) + Real.sqrt 3 / 2 * K := by
  unfold hopfRotatingPoly
  constructor
  · simp [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
  · simp [sq, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma hopfRotatingPoly_eq_zero_iff (a d K : ℝ) (z : ℂ) :
    hopfRotatingPoly a d K z = 0 ↔
      z.re ^ 2 - z.im ^ 2 + (a + d) * z.re + (a * d - K / 2) = 0 ∧
      z.im * (2 * z.re + a + d) + Real.sqrt 3 / 2 * K = 0 := by
  rw [Complex.ext_iff]
  have h := hopfRotatingPoly_re_im a d K z
  simp [h.1, h.2]

/-- **Theorem 5 (Exact 6D 3-Neuron Ring Hopf Bifurcation Criterion, Gap-Junction
    Stabilization & Table 1 Oscillatory Witness)**:
    For the symmetric 3-neuron inhibitory ring with effective membrane relaxation rate
    `a > 0`, synaptic rate `d > 0`, and loop coupling gain `K > 0`:
    1. Purely imaginary Hopf pair exists (`hopfRotatingPoly a d K (I * w) = 0`) iff
       `hopfDiscPoly a d K = 0`, at the exact nonzero Hopf frequency
       `w = -(sqrt 3 * K) / (2 * (a + d))` (with conjugate `+w` on the conjugate mode).
    2. Strict oscillatory instability (`exists z, hopfRotatingPoly = 0 /\ z.re > 0`)
       holds iff `hopfDiscPoly a d K > 0`, and every such unstable root is strictly
       complex (`z.im != 0`).
    3. Strict Hurwitz stability (`forall z, hopfRotatingPoly = 0 -> z.re < 0`) holds
       iff `hopfDiscPoly a d K < 0`.
    4. Gap-junction stabilization: increasing membrane relaxation `a -> a + delta`
       (`delta > 0`, e.g., via ring gap junctions `3 G^g / C`) strictly decreases the
       normalized Hopf indicator `hopfDiscPoly / (4 (a + d)^2)` and stabilizes any
       coupling `K > 0` for sufficiently large `delta`.
    5. Concrete Table 1 (`beta = 0.125 mV^-1`) 4-neuron Dale's-law oscillatory witness:
       with `mE = 20`, `mI = 5`, calibrated `V^{th} = -2635/261 mV`, and driven
       equilibrium `V* = V^{th} - 8 ln 2` (`phi* = 1/3`, `s* = 1/16`, `a = 165/4`,
       `d = 16/3`), `hopfDiscPoly a d K > 0`, certifying an unstable oscillatory pair. -/
theorem solution_three_neuron_ring_hopf_oscillation :
    (∀ a d K : ℝ, 0 < a → 0 < d → 0 < K →
      ((∃ w : ℝ, hopfRotatingPoly a d K (Complex.I * (w : ℂ)) = 0) ↔
        hopfDiscPoly a d K = 0) ∧
      (hopfDiscPoly a d K = 0 →
        hopfRotatingPoly a d K (Complex.I * (-(Real.sqrt 3 * K / (2 * (a + d))) : ℝ)) = 0)) ∧
    (∀ a d K : ℝ, 0 < a → 0 < d → 0 < K →
      ((∃ z : ℂ, hopfRotatingPoly a d K z = 0 ∧ 0 < z.re) ↔ 0 < hopfDiscPoly a d K) ∧
      (∀ z : ℂ, hopfRotatingPoly a d K z = 0 → 0 < z.re → z.im ≠ 0)) ∧
    (∀ a d K : ℝ, 0 < a → 0 < d → 0 < K →
      ((∀ z : ℂ, hopfRotatingPoly a d K z = 0 → z.re < 0) ↔ hopfDiscPoly a d K < 0)) ∧
    (∀ a d K delta : ℝ, 0 < a → 0 < d → 0 < K → 0 < delta →
      hopfDiscPoly (a + delta) d K / (4 * (a + delta + d) ^ 2) <
        hopfDiscPoly a d K / (4 * (a + d) ^ 2)) ∧
    (let Vth : ℝ := -2635 / 261
     let Vstar : ℝ := Vth - 8 * Real.log 2
     let phi : ℝ := sigmoid (table1Params.beta * (Vstar - Vth))
     let s : ℝ := synEq table1Params.ar table1Params.ad table1Params.beta Vth Vstar
     let a : ℝ := (table1Params.Gc + 500 * s) / table1Params.C
     let d : ℝ := table1Params.ar * phi + table1Params.ad
     let K : ℝ := (500 * (Vstar - table1Params.Ein) / table1Params.C) *
       d * synEqDeriv table1Params.ar table1Params.ad table1Params.beta Vth Vstar
     phi = 1 / 3 ∧ s = 1 / 16 ∧ a = 165 / 4 ∧ d = 16 / 3 ∧
       0 < hopfDiscPoly a d K ∧
       ∃ z : ℂ, hopfRotatingPoly a d K z = 0 ∧ 0 < z.re ∧ z.im ≠ 0) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  -- Helper: Part 2 core equivalence
  have hHopf_pos : ∀ a d K : ℝ, 0 < a → 0 < d → 0 < K →
      ((∃ z : ℂ, hopfRotatingPoly a d K z = 0 ∧ 0 < z.re) ↔ 0 < hopfDiscPoly a d K) := by
    intro a d K ha hd hK
    have had : 0 < a + d := by linarith
    constructor
    · rintro ⟨z, hz, hre⟩
      rw [hopfRotatingPoly_eq_zero_iff] at hz
      have hdenom : 0 < 2 * z.re + a + d := by linarith
      have him : z.im = -(Real.sqrt 3 / 2 * K) / (2 * z.re + a + d) := by
        apply (eq_div_iff hdenom.ne').2
        linarith [hz.2]
      have him_sq : z.im ^ 2 = 3 * K ^ 2 / (4 * (2 * z.re + a + d) ^ 2) := by
        rw [him]
        have h1 : (2 * z.re + a + d) ^ 2 ≠ 0 := by positivity
        field_simp [h1]
        nlinarith [hsq3]
      have hre_eq : z.re ^ 2 + (a + d) * z.re + a * d - K / 2 =
          3 * K ^ 2 / (4 * (2 * z.re + a + d) ^ 2) := by linarith [hz.1, him_sq]
      have hfrac_lt : 3 * K ^ 2 / (4 * (2 * z.re + a + d) ^ 2) <
          3 * K ^ 2 / (4 * (a + d) ^ 2) := by
        apply div_lt_div_of_pos_left (by positivity) (by positivity)
        nlinarith
      have hlt : a * d - K / 2 < 3 * K ^ 2 / (4 * (a + d) ^ 2) := by
        have hpos_mu : 0 < z.re ^ 2 + (a + d) * z.re := by nlinarith
        linarith
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (a + d) ^ 2)] at hlt
      unfold hopfDiscPoly
      linarith
    · intro hdisc
      let f : ℝ → ℝ := fun mu =>
        mu ^ 2 + (a + d) * mu + (a * d - K / 2) - 3 * K ^ 2 / (4 * (2 * mu + a + d) ^ 2)
      have hf_cont : ContinuousOn f (Set.Icc 0 (K + 1)) := by
        intro x hx
        have hden : 4 * (2 * x + a + d) ^ 2 ≠ 0 := by
          have : 0 < 2 * x + a + d := by linarith [hx.1]
          positivity
        fun_prop (disch := assumption)
      have hf0 : f 0 < 0 := by
        dsimp [f]
        have hrew : 0 ^ 2 + (a + d) * 0 + (a * d - K / 2) - 3 * K ^ 2 / (4 * (2 * 0 + a + d) ^ 2) =
            -(hopfDiscPoly a d K) / (4 * (a + d) ^ 2) := by
          unfold hopfDiscPoly
          field_simp [had.ne']
          ring
        rw [hrew]
        exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      -- Pick upper endpoint M large enough that f M > 0
      set M : ℝ := K + 1 + 3 * K ^ 2 / (4 * (a + d) ^ 2)
      have hM_pos : 0 < M := by positivity
      have hf_contM : ContinuousOn f (Set.Icc 0 M) := by
        intro x hx
        have hden : 4 * (2 * x + a + d) ^ 2 ≠ 0 := by
          have : 0 < 2 * x + a + d := by linarith [hx.1]
          positivity
        fun_prop (disch := assumption)
      have hfM : 0 < f M := by
        dsimp [f]
        have hle : 3 * K ^ 2 / (4 * (2 * M + a + d) ^ 2) ≤ 3 * K ^ 2 / (4 * (a + d) ^ 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith
        have hM_sq : 1 + K + 3 * K ^ 2 / (4 * (a + d) ^ 2) < M ^ 2 := by
          have h1 : 1 < M := by dsimp [M]; linarith [show 0 ≤ 3 * K ^ 2 / (4 * (a + d) ^ 2) by positivity]
          nlinarith
        nlinarith [mul_pos had hM_pos, mul_pos ha hd]
      obtain ⟨mu, ⟨hmu_lo, _⟩, hfmu⟩ := intermediate_value_Icc hM_pos.le hf_contM
        ⟨hf0.le, hfM.le⟩
      have hmu_pos : 0 < mu := lt_of_le_of_ne hmu_lo (fun h => by rw [← h] at hfmu; linarith)
      have hden_mu : 0 < 2 * mu + a + d := by linarith
      set w : ℝ := -(Real.sqrt 3 / 2 * K) / (2 * mu + a + d)
      refine ⟨⟨mu, w⟩, ?_, hmu_pos⟩
      rw [hopfRotatingPoly_eq_zero_iff]
      constructor
      · dsimp only [f] at hfmu
        have hw_sq : w ^ 2 = 3 * K ^ 2 / (4 * (2 * mu + a + d) ^ 2) := by
          dsimp [w]
          have h1 : (2 * mu + a + d) ^ 2 ≠ 0 := by positivity
          field_simp [h1]
          nlinarith [hsq3]
        dsimp only
        linarith
      · dsimp only [w]
        field_simp [hden_mu.ne']
        ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Purely imaginary Hopf pair iff hopfDiscPoly = 0
    intro a d K ha hd hK
    have had : 0 < a + d := by linarith
    constructor
    · constructor
      · rintro ⟨w, hw⟩
        rw [hopfRotatingPoly_eq_zero_iff] at hw
        simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_self, Complex.mul_im, one_mul, add_zero] at hw
        have hw_val : w = -(Real.sqrt 3 / 2 * K) / (a + d) := by
          apply (eq_div_iff had.ne').2
          linarith [hw.2]
        have hw_sq : w ^ 2 = 3 * K ^ 2 / (4 * (a + d) ^ 2) := by
          rw [hw_val]
          field_simp [had.ne']
          nlinarith [hsq3]
        have h0 : a * d - K / 2 = 3 * K ^ 2 / (4 * (a + d) ^ 2) := by linarith [hw.1, hw_sq]
        have hmul := congrArg (fun x => x * (4 * (a + d) ^ 2)) h0
        field_simp [had.ne'] at hmul
        unfold hopfDiscPoly
        linarith
      · intro hdisc
        refine ⟨-(Real.sqrt 3 * K / (2 * (a + d))), ?_⟩
        rw [hopfRotatingPoly_eq_zero_iff]
        simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_self, Complex.mul_im, one_mul, add_zero, zero_add]
        constructor
        · have hw_sq : (-(Real.sqrt 3 * K / (2 * (a + d)))) ^ 2 =
              3 * K ^ 2 / (4 * (a + d) ^ 2) := by
            field_simp [had.ne']
            nlinarith [hsq3]
          rw [hw_sq]
          unfold hopfDiscPoly at hdisc
          field_simp [had.ne']
          linarith
        · field_simp [had.ne']; ring
    · intro hdisc
      rw [hopfRotatingPoly_eq_zero_iff]
      simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_self, Complex.mul_im, one_mul, add_zero, zero_add]
      constructor
      · have hw_sq : (-(Real.sqrt 3 * K / (2 * (a + d)))) ^ 2 =
            3 * K ^ 2 / (4 * (a + d) ^ 2) := by
          field_simp [had.ne']
          nlinarith [hsq3]
        rw [hw_sq]
        unfold hopfDiscPoly at hdisc
        field_simp [had.ne']
        linarith
      · field_simp [had.ne']; ring
  · -- Part 2: Strict Hopf instability iff hopfDiscPoly > 0, and z.im != 0
    intro a d K ha hd hK
    refine ⟨hHopf_pos a d K ha hd hK, ?_⟩
    intro z hz _ him0
    rw [hopfRotatingPoly_eq_zero_iff] at hz
    rw [him0, zero_mul, zero_add] at hz
    have : 0 < Real.sqrt 3 / 2 * K := by positivity
    linarith [hz.2]
  · -- Part 3: Strict Hurwitz stability iff hopfDiscPoly < 0
    intro a d K ha hd hK
    have had : 0 < a + d := by linarith
    constructor
    · intro hall
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hpos
      · have hz : hopfRotatingPoly a d K
            (Complex.I * (-(Real.sqrt 3 * K / (2 * (a + d))) : ℝ)) = 0 := by
          rw [hopfRotatingPoly_eq_zero_iff]
          simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
            Complex.ofReal_im, mul_zero, sub_self, Complex.mul_im, one_mul, add_zero, zero_add]
          constructor
          · have hw_sq : (-(Real.sqrt 3 * K / (2 * (a + d)))) ^ 2 =
                3 * K ^ 2 / (4 * (a + d) ^ 2) := by
              field_simp [had.ne']; nlinarith [hsq3]
            rw [hw_sq]
            unfold hopfDiscPoly at h0
            field_simp [had.ne']; linarith
          · field_simp [had.ne']; ring
        have hlt := hall _ hz
        have hre0 : (Complex.I * (-(Real.sqrt 3 * K / (2 * (a + d))) : ℝ)).re = 0 := by
          rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        linarith
      · obtain ⟨z, hz, hre⟩ := (hHopf_pos a d K ha hd hK).2 hpos
        linarith [hall z hz]
    · intro hneg z hz
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hpos
      · rw [hopfRotatingPoly_eq_zero_iff] at hz
        rw [← h0] at hz
        have hw_val : z.im = -(Real.sqrt 3 / 2 * K) / (a + d) := by
          apply (eq_div_iff had.ne').2; linarith [hz.2]
        have hw_sq : z.im ^ 2 = 3 * K ^ 2 / (4 * (a + d) ^ 2) := by
          rw [hw_val]; field_simp [had.ne']; nlinarith [hsq3]
        have h0' : a * d - K / 2 = 3 * K ^ 2 / (4 * (a + d) ^ 2) := by linarith [hz.1, hw_sq]
        have hmul := congrArg (fun x => x * (4 * (a + d) ^ 2)) h0'
        field_simp [had.ne'] at hmul
        unfold hopfDiscPoly at hneg
        linarith
      · have := (hHopf_pos a d K ha hd hK).1 ⟨z, hz, hpos⟩
        linarith
  · -- Part 4: Gap-junction stabilization (strictly decreasing normalized Hopf indicator)
    intro a d K delta ha hd hK hdelta
    have h1 : 0 < a + d := by linarith
    have h2 : 0 < a + delta + d := by linarith
    have hrew1 : hopfDiscPoly a d K / (4 * (a + d) ^ 2) =
        3 * K ^ 2 / (4 * (a + d) ^ 2) + K / 2 - a * d := by
      unfold hopfDiscPoly; field_simp [h1.ne']; ring
    have hrew2 : hopfDiscPoly (a + delta) d K / (4 * (a + delta + d) ^ 2) =
        3 * K ^ 2 / (4 * (a + delta + d) ^ 2) + K / 2 - (a + delta) * d := by
      unfold hopfDiscPoly; field_simp [h2.ne']; ring
    rw [hrew1, hrew2]
    have hfrac : 3 * K ^ 2 / (4 * (a + delta + d) ^ 2) < 3 * K ^ 2 / (4 * (a + d) ^ 2) := by
      apply div_lt_div_of_pos_left (by positivity) (by positivity)
      nlinarith
    nlinarith
  · -- Part 5: Concrete Table 1 (beta = 0.125) 4-neuron Dale's-law oscillatory witness
    dsimp only
    have harg : -(table1Params.beta * (-2635 / 261 - 8 * Real.log 2 - -2635 / 261)) =
        Real.log 2 := by
      dsimp only [table1Params]; ring
    have hphi : sigmoid (table1Params.beta * (-2635 / 261 - 8 * Real.log 2 - -2635 / 261)) =
        1 / 3 := by
      unfold sigmoid
      rw [harg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hs : synEq table1Params.ar table1Params.ad table1Params.beta (-2635 / 261)
        (-2635 / 261 - 8 * Real.log 2) = 1 / 16 := by
      unfold synEq
      rw [hphi]
      dsimp only [table1Params]
      norm_num
    have ha : (table1Params.Gc + 500 * synEq table1Params.ar table1Params.ad table1Params.beta
        (-2635 / 261) (-2635 / 261 - 8 * Real.log 2)) / table1Params.C = 165 / 4 := by
      rw [hs]; dsimp only [table1Params]; norm_num
    have hd : table1Params.ar * sigmoid (table1Params.beta *
        (-2635 / 261 - 8 * Real.log 2 - -2635 / 261)) + table1Params.ad = 16 / 3 := by
      rw [hphi]; dsimp only [table1Params]; norm_num
    have hderiv : synEqDeriv table1Params.ar table1Params.ad table1Params.beta (-2635 / 261)
        (-2635 / 261 - 8 * Real.log 2) = 5 / 1024 := by
      unfold synEqDeriv
      rw [hphi]
      dsimp only [table1Params]
      norm_num
    set K : ℝ := (500 * (-2635 / 261 - 8 * Real.log 2 - table1Params.Ein) / table1Params.C) *
      (table1Params.ar * sigmoid (table1Params.beta * (-2635 / 261 - 8 * Real.log 2 - -2635 / 261)) +
        table1Params.ad) *
      synEqDeriv table1Params.ar table1Params.ad table1Params.beta (-2635 / 261)
        (-2635 / 261 - 8 * Real.log 2)
    have hVgap : 29 < -2635 / 261 - 8 * Real.log 2 - table1Params.Ein := by
      have hEin : table1Params.Ein = -45 := rfl
      rw [hEin]
      linarith [log_two_bounds.2]
    have hK_lb : 18125 / 48 < K := by
      dsimp only [K]
      rw [hd, hderiv]
      have hC : table1Params.C = 1 := rfl
      rw [hC]
      nlinarith
    have hK_pos : 0 < K := by linarith
    have hdisc_pos : 0 < hopfDiscPoly (165 / 4) (16 / 3) K := by
      unfold hopfDiscPoly
      nlinarith
    have hdisc_pos' : 0 < hopfDiscPoly
        ((table1Params.Gc + 500 * synEq table1Params.ar table1Params.ad table1Params.beta
          (-2635 / 261) (-2635 / 261 - 8 * Real.log 2)) / table1Params.C)
        (table1Params.ar * sigmoid (table1Params.beta * (-2635 / 261 - 8 * Real.log 2 - -2635 / 261)) +
          table1Params.ad) K := by
      rw [ha, hd]; exact hdisc_pos
    obtain ⟨z, hz, hre⟩ := (hHopf_pos (165 / 4) (16 / 3) K (by norm_num) (by norm_num) hK_pos).2
      hdisc_pos
    have him : z.im ≠ 0 := by
      intro him0
      rw [hopfRotatingPoly_eq_zero_iff] at hz
      rw [him0, zero_mul, zero_add] at hz
      have : 0 < Real.sqrt 3 / 2 * K := by positivity
      linarith [hz.2]
    refine ⟨hphi, hs, ha, hd, hdisc_pos', z, ?_, hre, him⟩
    rw [ha, hd]; exact hz

/-! ### Theorem 6: Slow-manifold timescale separation, long transients & Errata 2–4 -/

/-- **Theorem 6 (Slow-Manifold Timescale Separation, Unbounded Transient Divergence &
    Verified Published Errata 2–4)**:
    1. **Intrinsic Timescale Hierarchy (Section 2.4 & Table 2)**: At Table 1 parameters,
       `tau_gap = 10 ms < tau_free = 100 ms`, every neuron's effective membrane timescale
       satisfies `tau_mem,i(s) <= tau_free = 100 ms`, and every synapse satisfies
       `500/3 ms < tau_syn(phi) < 200 ms` (so `V` is strictly faster than `s`, with ratio
       `tau_syn / tau_free > 5/3` and `tau_syn / tau_mem > 55/3 > 18` whenever neuron `i`
       has at least one unit gap junction `100 pS`).
    2. **Global Fast-Voltage Slow Manifold**: For every `n`-neuron connectome, every
       frozen synaptic vector `s >= 0`, and every constant input `I^{Ext}`, `A(s)` is
       bijective, defining a unique globally attracting slow manifold `V*(s)` solving
       `voltageRHS = 0`; and full-system equilibria `(V, s)` are in exact bijection with
       zeros of the Eq. (5) reduced voltage map.
    3. **Long-Timescale Transient Divergence**: Both the saddle-node bottleneck time
       `saddleNodeBottleneckTime` (as `mu -> 0+`) and the saddle-separatrix escape time
       `saddleEscapeTime` (as `delta -> 0+`) diverge without bound, exceeding any target
       duration `T` (e.g., `10 s = 50 tau_syn`).
    4. **Verified Published Errata 2, 3, and 4**:
       - *Erratum 2 (Section 3.5)*: `tau_free = 100 ms = 10 * tau_gap != 10 ms` (refuting
         Section 3.5's claim of "free neuron decay constant of 10 ms").
       - *Erratum 3 (Discussion Section 4)*: `10 s / tau_free = 100 = 10^2 < 10^3` and
         `10 s / 200 ms = 50 < 10^2` (refuting "three orders of magnitude between ~100 ms
         and ~10 s"; `10^3` holds only against `tau_gap = 10 ms`).
       - *Erratum 4 (Eq. 1 & Section 2.4)*: `I_i^{Syn}(V, s)` differs strictly from the
         quasi-steady `I_i^{Syn}(V, synEq(V))` off the synaptic nullcline (auditing Eq. 1's
         omission of `s` and subscript `i`), and `166 ms < 500/3 ms < tau_syn < 200 ms`. -/
theorem solution_timescale_separation_slow_manifold_and_errata {n : ℕ}
    (p : ConnectomeBiophysics) (net : ConnectomeNetwork n) :
    (tauGap table1Params = 1 / 100 ∧
      tauFree table1Params = 1 / 10 ∧
      (∀ (s : Fin n → ℝ) (i : Fin n), (∀ j, 0 ≤ s j) →
        tauMem table1Params net s i ≤ tauFree table1Params) ∧
      (∀ phi : ℝ, 0 < phi → phi < 1 →
        1 / 6 < tauSyn table1Params phi ∧ tauSyn table1Params phi < 1 / 5 ∧
        5 / 3 < tauSyn table1Params phi / tauFree table1Params ∧
        (∀ (s : Fin n → ℝ) (i : Fin n), (∀ j, 0 ≤ s j) →
          tauMem table1Params net s i < tauSyn table1Params phi ∧
          (100 ≤ (∑ j : Fin n, if j ≠ i then net.Gg i j else 0) →
            55 / 3 < tauSyn table1Params phi / tauMem table1Params net s i)))) ∧
    (∀ (Iext s : Fin n → ℝ), (∀ j, 0 ≤ s j) →
      ∃! Vstar : Fin n → ℝ, ∀ i : Fin n, voltageRHS p net Iext Vstar s i = 0) ∧
    (∀ (Iext Vth V s : Fin n → ℝ),
      ((∀ i, voltageRHS p net Iext V s i = 0) ∧ (∀ i, synRHS p Vth V s i = 0)) ↔
      ((∀ i, reducedVoltageRHS p net Iext Vth V i = 0) ∧
        (∀ i, s i = synEq p.ar p.ad p.beta (Vth i) (V i)))) ∧
    (∀ alpha L T : ℝ, 0 < alpha → 0 < L → 0 < T →
      ∃ mu : ℝ, 0 < mu ∧ T < saddleNodeBottleneckTime alpha mu L) ∧
    (∀ lam_u R T : ℝ, 0 < lam_u → 0 < R → 0 < T →
      ∃ delta : ℝ, 0 < delta ∧ delta < R ∧ T < saddleEscapeTime lam_u R delta) ∧
    (tauFree table1Params = 10 * tauGap table1Params ∧
      tauFree table1Params ≠ 1 / 100 ∧
      10 / tauFree table1Params = 100 ∧
      (10 / tauFree table1Params < 1000) ∧
      10 / (1 / 5 : ℝ) = 50 ∧
      10 / tauGap table1Params = 1000 ∧
      (166 / 1000 : ℝ) < 1 / 6 ∧
      ∀ (Vth V : Fin n → ℝ) (i j : Fin n) (sj : ℝ),
        0 < net.Gs i j → V i ≠ net.E j →
        sj ≠ synEq p.ar p.ad p.beta (Vth j) (V j) →
        synCurrent net.Gs net.E V
          (Function.update (fun k => synEq p.ar p.ad p.beta (Vth k) (V k)) j sj) i ≠
          synCurrent net.Gs net.E V (fun k => synEq p.ar p.ad p.beta (Vth k) (V k)) i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact intrinsic timescale hierarchy
    have hgap : tauGap table1Params = 1 / 100 := by unfold tauGap table1Params; norm_num
    have hfree : tauFree table1Params = 1 / 10 := by unfold tauFree table1Params; norm_num
    have hmem_le : ∀ (s : Fin n → ℝ) (i : Fin n), (∀ j, 0 ≤ s j) →
        tauMem table1Params net s i ≤ tauFree table1Params := by
      intro s i hs
      unfold tauMem tauFree
      have h1 : 0 ≤ ∑ j : Fin n, if j ≠ i then net.Gg i j else 0 :=
        Finset.sum_nonneg fun j _ => by by_cases h : j ≠ i <;> simp [h, net.hGg_nonneg]
      have h2 : 0 ≤ ∑ j : Fin n, net.Gs i j * s j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (net.hGs_nonneg i j) (hs j)
      exact div_le_div_of_nonneg_left table1Params.hC.le table1Params.hGc (by linarith)
    refine ⟨hgap, hfree, hmem_le, ?_⟩
    intro phi hphi0 hphi1
    have hsyn_lo : 1 / 6 < tauSyn table1Params phi := by
      unfold tauSyn
      dsimp only [table1Params]
      rw [one_div, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 6) (by linarith)]
      linarith
    have hsyn_hi : tauSyn table1Params phi < 1 / 5 := by
      unfold tauSyn
      dsimp only [table1Params]
      rw [one_div, inv_lt_inv₀ (by linarith) (by norm_num : (0 : ℝ) < 5)]
      linarith
    refine ⟨hsyn_lo, hsyn_hi, ?_, ?_⟩
    · rw [hfree]; linarith
    · intro s i hs
      refine ⟨lt_of_le_of_lt (hmem_le s i hs) (by rw [hfree]; linarith), ?_⟩
      intro hGg100
      have hmem_pos : 0 < tauMem table1Params net s i := by
        unfold tauMem
        have h2 : 0 ≤ ∑ j : Fin n, net.Gs i j * s j :=
          Finset.sum_nonneg fun j _ => mul_nonneg (net.hGs_nonneg i j) (hs j)
        exact div_pos table1Params.hC (by linarith [table1Params.hGc])
      have hmem_110 : tauMem table1Params net s i ≤ 1 / 110 := by
        unfold tauMem
        have h2 : 0 ≤ ∑ j : Fin n, net.Gs i j * s j :=
          Finset.sum_nonneg fun j _ => mul_nonneg (net.hGs_nonneg i j) (hs j)
        have hC : table1Params.C = 1 := rfl
        have hGc : table1Params.Gc = 10 := rfl
        rw [hC, hGc]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      rw [lt_div_iff₀ hmem_pos]
      nlinarith
  · -- Part 2: Unique global fast-voltage slow manifold V*(s)
    intro Iext s hs
    have hbij := condMat_mulVec_bijective p net hs
    obtain ⟨Vstar, hVstar⟩ := hbij.2 (fastLayerRHS p net Iext s)
    refine ⟨Vstar, ?_, ?_⟩
    · intro i
      unfold voltageRHS
      rw [voltageCurrentRHS_eq_fastLayer, congrFun hVstar i]
      simp
    · intro V hV
      apply hbij.1
      rw [hVstar]
      funext i
      have hi := hV i
      unfold voltageRHS at hi
      have hcur : voltageCurrentRHS p net Iext V s i = 0 :=
        (div_eq_zero_iff.1 hi).resolve_right p.hC.ne'
      rw [voltageCurrentRHS_eq_fastLayer] at hcur
      linarith
  · -- Part 3: Full equilibria <-> reduced Eq. (5) equilibria
    intro Iext Vth V s
    have hsyn_iff : ∀ i : Fin n,
        synRHS p Vth V s i = 0 ↔ s i = synEq p.ar p.ad p.beta (Vth i) (V i) := by
      intro i
      unfold synRHS synEq
      have hden : p.ar * sigmoid (p.beta * (V i - Vth i)) + p.ad ≠ 0 :=
        (synEq_denom_pos p.har p.had).ne'
      constructor
      · intro h0; apply (eq_div_iff hden).2; linarith
      · intro h; rw [h]; field_simp [hden]; ring
    constructor
    · rintro ⟨hV, hs⟩
      have hs_eq : ∀ i, s i = synEq p.ar p.ad p.beta (Vth i) (V i) := fun i => (hsyn_iff i).1 (hs i)
      refine ⟨?_, hs_eq⟩
      intro i
      have hi := hV i
      unfold voltageRHS at hi
      have hcur : voltageCurrentRHS p net Iext V s i = 0 :=
        (div_eq_zero_iff.1 hi).resolve_right p.hC.ne'
      unfold reducedVoltageRHS
      have hfun : s = fun j => synEq p.ar p.ad p.beta (Vth j) (V j) := funext hs_eq
      rwa [← hfun]
    · rintro ⟨hred, hs_eq⟩
      have hfun : s = fun j => synEq p.ar p.ad p.beta (Vth j) (V j) := funext hs_eq
      refine ⟨?_, fun i => (hsyn_iff i).2 (hs_eq i)⟩
      intro i
      unfold voltageRHS
      rw [hfun]
      have h0 : reducedVoltageRHS p net Iext Vth V i = 0 := hred i
      unfold reducedVoltageRHS at h0
      rw [h0, zero_div]
  · -- Part 4: Saddle-node bottleneck traversal time diverges as mu -> 0+
    intro alpha L T halpha hL hT
    set mu : ℝ := min (alpha * L ^ 2) (1 / (alpha * (T + 1) ^ 2))
    have hmu_pos : 0 < mu := lt_min (by positivity) (by positivity)
    refine ⟨mu, hmu_pos, ?_⟩
    unfold saddleNodeBottleneckTime
    have hmu_le1 : mu ≤ alpha * L ^ 2 := min_le_left _ _
    have hmu_le2 : mu ≤ 1 / (alpha * (T + 1) ^ 2) := min_le_right _ _
    have harg_ge1 : 1 ≤ L * Real.sqrt (alpha / mu) := by
      have hsq : 1 ≤ L ^ 2 * (alpha / mu) := by
        rw [mul_div_assoc', one_le_div hmu_pos]
        nlinarith
      have h1 : Real.sqrt 1 ≤ Real.sqrt (L ^ 2 * (alpha / mu)) := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_one, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le] at h1
      exact h1
    have harctan_ge : Real.pi / 4 ≤ Real.arctan (L * Real.sqrt (alpha / mu)) := by
      rw [← Real.arctan_one]
      exact Real.arctan_mono harg_ge1
    have hpi_ge : 1 / 2 < Real.pi / 4 := by linarith [Real.pi_gt_three]
    have hsqrt_le : Real.sqrt (alpha * mu) ≤ 1 / (T + 1) := by
      have hmul : alpha * mu ≤ (1 / (T + 1)) ^ 2 := by
        have h2 : alpha * mu ≤ alpha * (1 / (alpha * (T + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hmu_le2 halpha.le
        have hsimp : alpha * (1 / (alpha * (T + 1) ^ 2)) = (1 / (T + 1)) ^ 2 := by
          field_simp [halpha.ne', (by linarith : T + 1 ≠ 0)]
        linarith
      have hs := Real.sqrt_le_sqrt hmul
      rwa [Real.sqrt_sq (by positivity : 0 ≤ 1 / (T + 1))] at hs
    have hsqrt_pos : 0 < Real.sqrt (alpha * mu) := Real.sqrt_pos.2 (mul_pos halpha hmu_pos)
    have hinv_ge : T + 1 ≤ 1 / Real.sqrt (alpha * mu) := by
      rw [le_div_iff₀ hsqrt_pos]
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by linarith : 0 ≤ T + 1)
      have hsimp : (T + 1) * (1 / (T + 1)) = 1 := mul_one_div_cancel (by linarith)
      linarith
    have hprod : 1 / Real.sqrt (alpha * mu) <
        2 / Real.sqrt (alpha * mu) * Real.arctan (L * Real.sqrt (alpha / mu)) := by
      have h1 : 0 < 2 / Real.sqrt (alpha * mu) := by positivity
      have h2 : 2 / Real.sqrt (alpha * mu) * (1 / 2) = 1 / Real.sqrt (alpha * mu) := by ring
      nlinarith
    linarith
  · -- Part 5: Saddle-separatrix escape time diverges as delta -> 0+
    intro lam_u R T hlam hR hT
    set delta : ℝ := R * Real.exp (-(lam_u * (T + 1)))
    have hdelta_pos : 0 < delta := mul_pos hR (Real.exp_pos _)
    have hdelta_lt : delta < R := by
      dsimp [delta]
      have hexp_lt : Real.exp (-(lam_u * (T + 1))) < 1 := by
        rw [Real.exp_lt_one_iff]; nlinarith
      nlinarith
    refine ⟨delta, hdelta_pos, hdelta_lt, ?_⟩
    unfold saddleEscapeTime
    have hdiv : R / delta = Real.exp (lam_u * (T + 1)) := by
      dsimp [delta]
      rw [div_mul_eq_div_div, div_self hR.ne', one_div, ← Real.exp_neg, neg_neg]
    rw [hdiv, Real.log_exp, mul_div_cancel_left₀ _ hlam.ne']
    linarith
  · -- Part 6: Verified Errata 2, 3, and 4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold tauFree tauGap table1Params; norm_num
    · unfold tauFree table1Params; norm_num
    · unfold tauFree table1Params; norm_num
    · unfold tauFree table1Params; norm_num
    · norm_num
    · unfold tauGap table1Params; norm_num
    · norm_num
    · intro Vth V i j sj hGs hVE hsj
      unfold synCurrent
      intro heq
      set s0 : Fin n → ℝ := fun k => synEq p.ar p.ad p.beta (Vth k) (V k)
      have hsub :
          (∑ k : Fin n, net.Gs i k * (Function.update s0 j sj k) * (V i - net.E k)) -
            (∑ k : Fin n, net.Gs i k * s0 k * (V i - net.E k)) = 0 := by linarith
      rw [← Finset.sum_sub_distrib] at hsub
      have hterm : ∀ k : Fin n,
          net.Gs i k * (Function.update s0 j sj k) * (V i - net.E k) -
            net.Gs i k * s0 k * (V i - net.E k) =
          if k = j then net.Gs i j * (sj - s0 j) * (V i - net.E j) else 0 := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simp [Function.update_self]; ring
        · simp [hkj]
      simp_rw [hterm] at hsub
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsub
      have hnz : net.Gs i j * (sj - s0 j) * (V i - net.E j) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hGs.ne' (sub_ne_zero.2 hsj)) (sub_ne_zero.2 hVE)
      exact hnz hsub

/-! ### Theorem 7: SVD modal energy, Eckart–Young optimality & projection null-space (Eq. 7) -/

private lemma frobSq_mul_left_orth {m t : ℕ}
    (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.transpose * P = 1)
    (A : Matrix (Fin m) (Fin t) ℝ) :
    frobSq (P * A) = frobSq A := by
  unfold frobSq
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : ∑ i : Fin m, ((P * A) i j) ^ 2 =
      ∑ a : Fin m, ∑ b : Fin m, (∑ i : Fin m, P i a * P i b) * (A a j * A b j) := by
    calc ∑ i : Fin m, ((P * A) i j) ^ 2
        = ∑ i : Fin m, (∑ a : Fin m, P i a * A a j) * (∑ b : Fin m, P i b * A b j) := by
          refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_apply, sq]
      _ = ∑ i : Fin m, ∑ a : Fin m, ∑ b : Fin m, (P i a * P i b) * (A a j * A b j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin m, ∑ i : Fin m, ∑ b : Fin m, (P i a * P i b) * (A a j * A b j) :=
          Finset.sum_comm
      _ = ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, (P i a * P i b) * (A a j * A b j) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin m, ∑ b : Fin m, (∑ i : Fin m, P i a * P i b) * (A a j * A b j) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul]
  rw [hcol]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hinner : ∀ b : Fin m, ∑ i : Fin m, P i a * P i b = if a = b then 1 else 0 := by
    intro b
    have := congrFun (congrFun hP a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  simp [hinner, sq]

private lemma frobSq_transpose {m t : ℕ} (A : Matrix (Fin m) (Fin t) ℝ) :
    frobSq A.transpose = frobSq A := by
  unfold frobSq
  rw [Finset.sum_comm]
  rfl

private lemma frobSq_mul_right_orth {m t : ℕ}
    (A : Matrix (Fin m) (Fin t) ℝ)
    (Q : Matrix (Fin t) (Fin t) ℝ) (hQ : Q.transpose * Q = 1) :
    frobSq (A * Q.transpose) = frobSq A := by
  rw [← frobSq_transpose (A * Q.transpose), Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [frobSq_mul_left_orth Q hQ A.transpose, frobSq_transpose]

private lemma frobSq_diagSigma {m t : ℕ} (sigma : Fin (min m t) → ℝ) :
    frobSq (diagSigma sigma) = ∑ r : Fin (min m t), (sigma r) ^ 2 := by
  unfold frobSq diagSigma
  simp only [Matrix.of_apply]
  have hinner : ∀ i : Fin m,
      ∑ j : Fin t, (if h : i.val = j.val then sigma ⟨i.val, lt_min i.isLt (h ▸ j.isLt)⟩ else 0) ^ 2 =
      if h : i.val < t then (sigma ⟨i.val, lt_min i.isLt h⟩) ^ 2 else 0 := by
    intro i
    by_cases ht : i.val < t
    · rw [dif_pos ht]
      have huniq : ∑ j : Fin t,
          (if h : i.val = j.val then sigma ⟨i.val, lt_min i.isLt (h ▸ j.isLt)⟩ else 0) ^ 2 =
          ∑ j : Fin t, if j = ⟨i.val, ht⟩ then (sigma ⟨i.val, lt_min i.isLt ht⟩) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j = ⟨i.val, ht⟩
        · subst h; simp
        · have hne : i.val ≠ j.val := fun heq => h (Fin.ext heq.symm)
          simp [h, hne]
      rw [huniq]; simp
    · rw [dif_neg ht]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : i.val ≠ j.val := fun heq => ht (heq ▸ j.isLt)
      simp [hne]
  simp_rw [hinner]
  have hsub : ∑ i : Fin m, (if h : i.val < t then (sigma ⟨i.val, lt_min i.isLt h⟩) ^ 2 else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < t),
        (if h : i.val < t then (sigma ⟨i.val, lt_min i.isLt h⟩) ^ 2 else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi => ?_
    have hnot : ¬ i.val < t := by simpa [Finset.mem_filter] using hi
    rw [dif_neg hnot]
  rw [hsub]
  refine Finset.sum_bij'
    (fun (i : Fin m) hi =>
      (⟨i.val, lt_min i.isLt (Finset.mem_filter.1 hi).2⟩ : Fin (min m t)))
    (fun (r : Fin (min m t)) _ => (⟨r.val, lt_of_lt_of_le r.isLt (min_le_left m t)⟩ : Fin m))
    (fun _ _ => Finset.mem_univ _)
    (fun r _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_lt_of_le r.isLt (min_le_right m t)⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro i hi
  have hlt : i.val < t := (Finset.mem_filter.1 hi).2
  simp [hlt]

private lemma frobSq_diagSigmaTrunc {m t : ℕ} (sigma : Fin (min m t) → ℝ) (k : ℕ) :
    frobSq (diagSigmaTrunc sigma k) =
      ∑ r : Fin (min m t), if r.val < k then (sigma r) ^ 2 else 0 := by
  have hEq : diagSigmaTrunc sigma k =
      diagSigma (fun r : Fin (min m t) => if r.val < k then sigma r else 0) := by
    ext i j
    unfold diagSigmaTrunc diagSigma
    simp only [Matrix.of_apply]
    by_cases h1 : i.val = j.val
    · by_cases h2 : j.val < k
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  rw [hEq, frobSq_diagSigma]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hk : r.val < k <;> simp [hk]

private lemma frobSq_diagSigma_sub_trunc {m t : ℕ} (sigma : Fin (min m t) → ℝ) (k : ℕ) :
    frobSq (diagSigma sigma - diagSigmaTrunc sigma k) =
      ∑ r : Fin (min m t), if k ≤ r.val then (sigma r) ^ 2 else 0 := by
  have hEq : diagSigma sigma - diagSigmaTrunc sigma k =
      diagSigma (fun r : Fin (min m t) => if k ≤ r.val then sigma r else 0) := by
    ext i j
    unfold diagSigmaTrunc diagSigma
    simp only [Matrix.sub_apply, Matrix.of_apply]
    by_cases h1 : i.val = j.val
    · by_cases h2 : j.val < k
      · have h3 : ¬ k ≤ j.val := not_le.2 h2
        simp [h1, h2, h3]
      · have h3 : k ≤ j.val := not_lt.1 h2
        simp [h1, h2, h3]
    · simp [h1]
  rw [hEq, frobSq_diagSigma]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hk : k ≤ r.val <;> simp [hk]

private lemma orth_frame_row_sq_le_one {m k : ℕ}
    (W : Matrix (Fin m) (Fin k) ℝ) (hW : W.transpose * W = 1) (i : Fin m) :
    ∑ l : Fin k, (W i l) ^ 2 ≤ 1 := by
  set c : ℝ := ∑ l : Fin k, (W i l) ^ 2
  have hc_nn : 0 ≤ c := Finset.sum_nonneg fun l _ => sq_nonneg _
  rcases eq_or_lt_of_le hc_nn with h0 | hpos
  · linarith
  · -- Consider y = W^T e_i (so y l = W i l); then ||W y||_2^2 = ||y||_2^2 = c,
    -- while the i-th component of W y is (W y) i = sum_l (W i l)^2 = c, so c^2 <= ||W y||_2^2 = c!
    let y : Fin k → ℝ := fun l => W i l
    have hWy_norm : ∑ a : Fin m, (∑ l : Fin k, W a l * y l) ^ 2 = c := by
      calc ∑ a : Fin m, (∑ l : Fin k, W a l * y l) ^ 2
          = ∑ a : Fin m, ∑ l1 : Fin k, ∑ l2 : Fin k, (W a l1 * W a l2) * (y l1 * y l2) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l2 _ => by ring
        _ = ∑ l1 : Fin k, ∑ a : Fin m, ∑ l2 : Fin k, (W a l1 * W a l2) * (y l1 * y l2) :=
            Finset.sum_comm
        _ = ∑ l1 : Fin k, ∑ l2 : Fin k, (∑ a : Fin m, W a l1 * W a l2) * (y l1 * y l2) := by
            refine Finset.sum_congr rfl fun l1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l2 _ => by rw [← Finset.sum_mul]
        _ = ∑ l1 : Fin k, ∑ l2 : Fin k, (if l1 = l2 then 1 else 0) * (y l1 * y l2) := by
            refine Finset.sum_congr rfl fun l1 _ => Finset.sum_congr rfl fun l2 _ => ?_
            have h12 := congrFun (congrFun hW l1) l2
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h12
            rw [h12]
        _ = c := by
            dsimp only [c, y]
            simp [sq]
    have hi_le : c ^ 2 ≤ ∑ a : Fin m, (∑ l : Fin k, W a l * y l) ^ 2 := by
      have hi_eq : (∑ l : Fin k, W i l * y l) ^ 2 = c ^ 2 := by
        dsimp only [c, y]; simp [sq]
      rw [← hi_eq]
      exact Finset.single_le_sum (f := fun a : Fin m => (∑ l : Fin k, W a l * y l) ^ 2)
        (fun a _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hWy_norm] at hi_le
    nlinarith

private lemma orth_frame_total_sq {m k : ℕ}
    (W : Matrix (Fin m) (Fin k) ℝ) (hW : W.transpose * W = 1) :
    ∑ i : Fin m, ∑ l : Fin k, (W i l) ^ 2 = (k : ℝ) := by
  rw [Finset.sum_comm]
  have hcol : ∀ l : Fin k, ∑ i : Fin m, (W i l) ^ 2 = 1 := by
    intro l
    have hll := congrFun (congrFun hW l) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at hll
    simpa [sq] using hll
  simp [hcol]

private lemma frobSq_proj_pythagoras {m t k : ℕ}
    (U : Matrix (Fin m) (Fin k) ℝ) (hU : U.transpose * U = 1)
    (V : Matrix (Fin m) (Fin t) ℝ) :
    frobSq (V - U * (U.transpose * V)) = frobSq V - frobSq (U.transpose * V) := by
  -- Entrywise inner product <V, U U^T V>_F = ||U^T V||_F^2 and ||U U^T V||_F^2 = ||U^T V||_F^2
  have hnorm_proj : frobSq (U * (U.transpose * V)) = frobSq (U.transpose * V) := by
    unfold frobSq
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    set B : Matrix (Fin k) (Fin t) ℝ := U.transpose * V
    calc ∑ i : Fin m, ((U * B) i j) ^ 2
        = ∑ i : Fin m, ∑ a : Fin k, ∑ b : Fin k, (U i a * U i b) * (B a j * B b j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.mul_apply, sq]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin k, ∑ b : Fin k, (∑ i : Fin m, U i a * U i b) * (B a j * B b j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul]
      _ = ∑ a : Fin k, (B a j) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hinner : ∀ b : Fin k, ∑ i : Fin m, U i a * U i b = if a = b then 1 else 0 := by
            intro b
            have := congrFun (congrFun hU a) b
            simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
          simp [hinner, sq]
  have hcross : ∑ i : Fin m, ∑ j : Fin t, V i j * (U * (U.transpose * V)) i j =
      frobSq (U.transpose * V) := by
    unfold frobSq
    calc ∑ i : Fin m, ∑ j : Fin t, V i j * (U * (U.transpose * V)) i j
        = ∑ i : Fin m, ∑ j : Fin t, ∑ l : Fin k, (U i l * V i j) * (U.transpose * V) l j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ j : Fin t, ∑ i : Fin m, ∑ l : Fin k, (U i l * V i j) * (U.transpose * V) l j :=
          Finset.sum_comm
      _ = ∑ j : Fin t, ∑ l : Fin k, (∑ i : Fin m, U i l * V i j) * (U.transpose * V) l j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => by rw [← Finset.sum_mul]
      _ = ∑ l : Fin k, ∑ j : Fin t, ((U.transpose * V) l j) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
          simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hexpand : frobSq (V - U * (U.transpose * V)) =
      frobSq V - 2 * (∑ i : Fin m, ∑ j : Fin t, V i j * (U * (U.transpose * V)) i j) +
        frobSq (U * (U.transpose * V)) := by
    unfold frobSq
    have h1 : ∀ i : Fin m,
        ∑ j : Fin t, ((V - U * (U.transpose * V)) i j) ^ 2 =
          (∑ j : Fin t, (V i j) ^ 2) -
          2 * (∑ j : Fin t, V i j * (U * (U.transpose * V)) i j) +
          (∑ j : Fin t, ((U * (U.transpose * V)) i j) ^ 2) := by
      intro i
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp only [Matrix.sub_apply]; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- **Theorem 7 (SVD Modal Energy Conservation, Eckart–Young Optimality, 99.3% PLM
    Variance Bound & Motorneuron-Only Projection Null-Space, Eq. 7 & Sections 2.5, 3.5)**:
    For any motorneuron snapshot matrix `V = P * Sigma * Q^T` (`m x t`) with orthogonal
    `P`, `Q` (`P^T P = I`, `Q^T Q = I`), singular values `sigma`, and rank-`k` truncation
    `Vk = P * Sigma_k * Q^T`:
    1. **Exact Energy Conservation & Pythagorean Decomposition**:
       `||V||_F^2 = sum_r sigma_r^2 = ||Vk||_F^2 + ||V - Vk||_F^2`.
    2. **Full Eckart–Young / Ky Fan Optimal Subspace Capture**: When `sigma^2` is
       non-increasing and `k <= min m t`, for EVERY orthonormal `k`-frame `U` (`U^T U = I_k`),
       `||U^T V||_F^2 <= ||Vk||_F^2` and `||V - Vk||_F^2 <= ||V - U U^T V||_F^2`.
    3. **PLM 99.3% Variance Residual Bound**: Whenever two modes capture at least
       `993/1000` of total energy, the omitted residual satisfies
       `||V - V2||_F^2 <= (7/1000) ||V||_F^2`.
    4. **Motorneuron-Only Projection Null-Space & Basin Overlap**: Any sensory/interneuron
       perturbation supported outside `M` lies in `ker(Pi_M)`, and any two initial states
       in disjoint basins `B1, B2` that agree on `M` collide under `Pi_M`, explaining
       Section 3.5's loss of projected basin separation under full-space perturbations. -/
theorem solution_svd_modal_energy_eckart_young_and_projection_nullspace :
    (∀ {m t : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin t) (Fin t) ℝ)
      (sigma : Fin (min m t) → ℝ) (k : ℕ),
      P.transpose * P = 1 → Q.transpose * Q = 1 →
      let V : Matrix (Fin m) (Fin t) ℝ := P * diagSigma sigma * Q.transpose
      let Vk : Matrix (Fin m) (Fin t) ℝ := P * diagSigmaTrunc sigma k * Q.transpose
      frobSq V = ∑ r : Fin (min m t), (sigma r) ^ 2 ∧
      frobSq Vk = ∑ r : Fin (min m t), (if r.val < k then (sigma r) ^ 2 else 0) ∧
      frobSq (V - Vk) = ∑ r : Fin (min m t), (if k ≤ r.val then (sigma r) ^ 2 else 0) ∧
      frobSq V = frobSq Vk + frobSq (V - Vk)) ∧
    (∀ {m t k : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin t) (Fin t) ℝ)
      (U : Matrix (Fin m) (Fin k) ℝ) (sigma : Fin (min m t) → ℝ),
      P.transpose * P = 1 → Q.transpose * Q = 1 → U.transpose * U = 1 →
      k ≤ min m t →
      Antitone (fun r : Fin (min m t) => (sigma r) ^ 2) →
      let V : Matrix (Fin m) (Fin t) ℝ := P * diagSigma sigma * Q.transpose
      let Vk : Matrix (Fin m) (Fin t) ℝ := P * diagSigmaTrunc sigma k * Q.transpose
      frobSq (U.transpose * V) ≤ frobSq Vk ∧
      frobSq (V - U * (U.transpose * V)) = frobSq V - frobSq (U.transpose * V) ∧
      frobSq (V - Vk) ≤ frobSq (V - U * (U.transpose * V))) ∧
    (∀ {m t : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin t) (Fin t) ℝ)
      (sigma : Fin (min m t) → ℝ),
      P.transpose * P = 1 → Q.transpose * Q = 1 →
      let V : Matrix (Fin m) (Fin t) ℝ := P * diagSigma sigma * Q.transpose
      let V2 : Matrix (Fin m) (Fin t) ℝ := P * diagSigmaTrunc sigma 2 * Q.transpose
      (993 / 1000 : ℝ) * frobSq V ≤ frobSq V2 →
      frobSq (V - V2) ≤ (7 / 1000 : ℝ) * frobSq V) ∧
    (∀ {N d : ℕ} (M : Finset (Fin N)) (W : Fin d → Fin N → ℝ),
      (∀ (V dV : Fin N → ℝ), (∀ i ∈ M, dV i = 0) →
        motorProjection M W (V + dV) = motorProjection M W V ∧
        motorProjection M W dV = 0) ∧
      (∀ (B1 B2 : Set (Fin N → ℝ)) (x1 x2 : Fin N → ℝ),
        Disjoint B1 B2 → x1 ∈ B1 → x2 ∈ B2 → (∀ i ∈ M, x1 i = x2 i) →
        motorProjection M W x1 = motorProjection M W x2)) := by
  have hpart1 : ∀ {m t : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin t) (Fin t) ℝ)
      (sigma : Fin (min m t) → ℝ) (k : ℕ),
      P.transpose * P = 1 → Q.transpose * Q = 1 →
      let V : Matrix (Fin m) (Fin t) ℝ := P * diagSigma sigma * Q.transpose
      let Vk : Matrix (Fin m) (Fin t) ℝ := P * diagSigmaTrunc sigma k * Q.transpose
      frobSq V = ∑ r : Fin (min m t), (sigma r) ^ 2 ∧
      frobSq Vk = ∑ r : Fin (min m t), (if r.val < k then (sigma r) ^ 2 else 0) ∧
      frobSq (V - Vk) = ∑ r : Fin (min m t), (if k ≤ r.val then (sigma r) ^ 2 else 0) ∧
      frobSq V = frobSq Vk + frobSq (V - Vk) := by
    intro m t P Q sigma k hP hQ
    dsimp only
    have hV : frobSq (P * diagSigma sigma * Q.transpose) = ∑ r : Fin (min m t), (sigma r) ^ 2 := by
      rw [frobSq_mul_right_orth _ Q hQ, frobSq_mul_left_orth P hP, frobSq_diagSigma]
    have hVk : frobSq (P * diagSigmaTrunc sigma k * Q.transpose) =
        ∑ r : Fin (min m t), if r.val < k then (sigma r) ^ 2 else 0 := by
      rw [frobSq_mul_right_orth _ Q hQ, frobSq_mul_left_orth P hP, frobSq_diagSigmaTrunc]
    have hdiff : P * diagSigma sigma * Q.transpose - P * diagSigmaTrunc sigma k * Q.transpose =
        P * (diagSigma sigma - diagSigmaTrunc sigma k) * Q.transpose := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have hVdiff : frobSq (P * diagSigma sigma * Q.transpose - P * diagSigmaTrunc sigma k * Q.transpose) =
        ∑ r : Fin (min m t), if k ≤ r.val then (sigma r) ^ 2 else 0 := by
      rw [hdiff, frobSq_mul_right_orth _ Q hQ, frobSq_mul_left_orth P hP,
        frobSq_diagSigma_sub_trunc]
    refine ⟨hV, hVk, hVdiff, ?_⟩
    rw [hV, hVk, hVdiff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : r.val < k
    · have h' : ¬ k ≤ r.val := not_le.2 h; simp [h, h']
    · have h' : k ≤ r.val := not_lt.1 h; simp [h, h']
  refine ⟨hpart1, ?_, ?_, ?_⟩
  · -- Part 2: Full Eckart–Young / Ky Fan optimal subspace capture
    intro m t k P Q U sigma hP hQ hU hk hanti
    dsimp only
    have h1 := hpart1 P Q sigma k hP hQ
    have hPPt : P * P.transpose = 1 := mul_eq_one_comm.1 hP
    set W : Matrix (Fin m) (Fin k) ℝ := P.transpose * U
    have hW : W.transpose * W = 1 := by
      dsimp only [W]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc P, hPPt, Matrix.one_mul, hU]
    -- Compute ||U^T V||_F^2 = ||W^T * diagSigma sigma||_F^2 = sum_{r < min m t} c_r * sigma_r^2
    have hUV_eq : U.transpose * (P * diagSigma sigma * Q.transpose) =
        (W.transpose * diagSigma sigma) * Q.transpose := by
      simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hUV_frob : frobSq (U.transpose * (P * diagSigma sigma * Q.transpose)) =
        ∑ r : Fin (min m t),
          (∑ l : Fin k, (W ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left m t)⟩ l) ^ 2) *
            (sigma r) ^ 2 := by
      rw [hUV_eq, frobSq_mul_right_orth _ Q hQ]
      unfold frobSq
      rw [Finset.sum_comm]
      have hcol : ∀ j : Fin t,
          ∑ l : Fin k, ((W.transpose * diagSigma sigma) l j) ^ 2 =
          if h : j.val < m then
            (∑ l : Fin k, (W ⟨j.val, h⟩ l) ^ 2) * (sigma ⟨j.val, lt_min h j.isLt⟩) ^ 2
          else 0 := by
        intro j
        by_cases hm : j.val < m
        · rw [dif_pos hm]
          have hterm : ∀ l : Fin k,
              (W.transpose * diagSigma sigma) l j =
                W ⟨j.val, hm⟩ l * sigma ⟨j.val, lt_min hm j.isLt⟩ := by
            intro l
            simp only [Matrix.mul_apply, Matrix.transpose_apply, diagSigma, Matrix.of_apply]
            have hsum : ∑ i : Fin m, W i l *
                (if h : i.val = j.val then sigma ⟨i.val, lt_min i.isLt (h ▸ j.isLt)⟩ else 0) =
                ∑ i : Fin m, if i = ⟨j.val, hm⟩ then
                  W ⟨j.val, hm⟩ l * sigma ⟨j.val, lt_min hm j.isLt⟩ else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hij : i = ⟨j.val, hm⟩
              · subst hij; simp
              · have hne : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
                simp [hij, hne]
            rw [hsum]; simp
          simp_rw [hterm, mul_pow, ← Finset.sum_mul]
        · rw [dif_neg hm]
          refine Finset.sum_eq_zero fun l _ => ?_
          have h0 : (W.transpose * diagSigma sigma) l j = 0 := by
            simp only [Matrix.mul_apply, diagSigma, Matrix.of_apply]
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : i.val ≠ j.val := fun heq => hm (heq ▸ i.isLt)
            simp [hne]
          rw [h0]; simp
      simp_rw [hcol]
      have hsub : ∑ j : Fin t,
          (if h : j.val < m then
            (∑ l : Fin k, (W ⟨j.val, h⟩ l) ^ 2) * (sigma ⟨j.val, lt_min h j.isLt⟩) ^ 2
          else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin t => j.val < m),
            (if h : j.val < m then
              (∑ l : Fin k, (W ⟨j.val, h⟩ l) ^ 2) * (sigma ⟨j.val, lt_min h j.isLt⟩) ^ 2
            else 0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun j _ hj => ?_
        have hnot : ¬ j.val < m := by simpa [Finset.mem_filter] using hj
        rw [dif_neg hnot]
      rw [hsub]
      refine Finset.sum_bij'
        (fun (j : Fin t) hj =>
          (⟨j.val, lt_min (Finset.mem_filter.1 hj).2 j.isLt⟩ : Fin (min m t)))
        (fun (r : Fin (min m t)) _ => (⟨r.val, lt_of_lt_of_le r.isLt (min_le_right m t)⟩ : Fin t))
        (fun _ _ => Finset.mem_univ _)
        (fun r _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_lt_of_le r.isLt (min_le_left m t)⟩)
        (fun _ _ => rfl) (fun _ _ => rfl) ?_
      intro j hj
      have hlt : j.val < m := (Finset.mem_filter.1 hj).2
      simp [hlt]
    -- Apply Ky Fan bound with 0 <= c_i <= 1 and sum_i c_i = k
    have hky : frobSq (U.transpose * (P * diagSigma sigma * Q.transpose)) ≤
        frobSq (P * diagSigmaTrunc sigma k * Q.transpose) := by
      rw [hUV_frob, h1.2.1]
      set c : Fin m → ℝ := fun i => ∑ l : Fin k, (W i l) ^ 2
      have hc_nn : ∀ i : Fin m, 0 ≤ c i := fun i => Finset.sum_nonneg fun l _ => sq_nonneg _
      have hc_le1 : ∀ i : Fin m, c i ≤ 1 := orth_frame_row_sq_le_one W hW
      have hc_sum : ∑ i : Fin m, c i = (k : ℝ) := orth_frame_total_sq W hW
      -- Bound sum_{r < min m t} c_r <= sum_{i < m} c_i = k
      have hc_sub_sum :
          ∑ r : Fin (min m t), c ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left m t)⟩ ≤ (k : ℝ) := by
        rw [← hc_sum]
        have hinj : Function.Injective
            (fun r : Fin (min m t) => (⟨r.val, lt_of_lt_of_le r.isLt (min_le_left m t)⟩ : Fin m)) := by
          intro a b h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        calc ∑ r : Fin (min m t), c ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left m t)⟩
            = ∑ i ∈ Finset.univ.image
                (fun r : Fin (min m t) => (⟨r.val, lt_of_lt_of_le r.isLt (min_le_left m t)⟩ : Fin m)),
                c i := (Finset.sum_image (fun a _ b _ h => hinj h)).symm
          _ ≤ ∑ i : Fin m, c i := Finset.sum_le_univ_sum_of_nonneg hc_nn
      -- Split into k = min m t (trivial since c_r <= 1) vs k < min m t (use threshold s_k^2)
      rcases eq_or_lt_of_le hk with rfl | hk_lt
      · refine Finset.sum_le_sum fun r _ => ?_
        simp only [r.isLt, ↓reduceIte]
        nlinarith [hc_le1 ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left m t)⟩, sq_nonneg (sigma r)]
      · set thr : ℝ := (sigma ⟨k, hk_lt⟩) ^ 2
        have hthr_nn : 0 ≤ thr := sq_nonneg _
        have hterm : ∀ r : Fin (min m t),
            c ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left m t)⟩ * (sigma r) ^ 2 -
              (if r.val < k then (sigma r) ^ 2 else 0) ≤
            thr * (c ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left m t)⟩ -
              if r.val < k then 1 else 0) := by
          intro r
          set cr : ℝ := c ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left m t)⟩
          by_cases hr : r.val < k
          · simp only [hr, ↓reduceIte]
            have hge : thr ≤ (sigma r) ^ 2 := hanti (Fin.mk_le_mk.2 hr.le)
            have hle1 : cr ≤ 1 := hc_le1 _
            nlinarith
          · simp only [hr, ↓reduceIte, sub_zero]
            have hle : (sigma r) ^ 2 ≤ thr := hanti (Fin.mk_le_mk.2 (not_lt.1 hr))
            have hnn : 0 ≤ cr := hc_nn _
            nlinarith
        have hsum_diff := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hterm r)
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum_diff
        have hcount : ∑ r : Fin (min m t), (if r.val < k then (1 : ℝ) else 0) = (k : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : (Finset.univ.filter fun r : Fin (min m t) => r.val < k).card = k := by
            have hbij : (Finset.univ.filter fun r : Fin (min m t) => r.val < k) =
                Finset.univ.image (fun j : Fin k => (⟨j.val, lt_trans j.isLt hk_lt⟩ : Fin (min m t))) := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hr; exact ⟨⟨r.val, hr⟩, rfl⟩
              · rintro ⟨j, rfl⟩; exact j.isLt
            have hinj_k : Function.Injective
                (fun j : Fin k => (⟨j.val, lt_trans j.isLt hk_lt⟩ : Fin (min m t))) := by
              intro a b h
              exact Fin.ext (by simpa using congrArg Fin.val h)
            rw [hbij, Finset.card_image_of_injective Finset.univ hinj_k]
            simp
          exact_mod_cast hcard
        rw [hcount] at hsum_diff
        have hrhs_le : thr * ((∑ r : Fin (min m t),
            c ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left m t)⟩) - (k : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hthr_nn (by linarith)
        linarith
    have hpyth := frobSq_proj_pythagoras U hU (P * diagSigma sigma * Q.transpose)
    refine ⟨hky, hpyth, ?_⟩
    linarith [h1.2.2.2]
  · -- Part 3: PLM 99.3% variance residual bound
    intro m t P Q sigma hP hQ
    dsimp only
    intro h993
    have h1 := hpart1 P Q sigma 2 hP hQ
    linarith [h1.2.2.2]
  · -- Part 4: Motorneuron-only projection null-space and basin overlap
    intro N d M W
    constructor
    · intro V dV hdV
      constructor
      · funext r
        unfold motorProjection
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [Pi.add_apply, hdV i hi]
      · funext r
        unfold motorProjection
        refine Finset.sum_eq_zero fun i hi => ?_
        simp [hdV i hi]
    · intro B1 B2 x1 x2 _ _ _ hEqM
      funext r
      unfold motorProjection
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hEqM i hi]

end

end BioProblems.CelegansConnectomeMultistability
