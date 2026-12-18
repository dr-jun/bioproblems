import BioProblems.Statements.AlzheimerBiomarkerShapeSpline
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.Basic

/-!
# Formal Proofs for Bayesian Shape-Constrained Regression of Alzheimer's Biomarkers

Complete machine-verified Lean 4.33.1 + Mathlib proofs for
Mingyuan Li, Zheyu Wang & Akihiko Nishimura (2025),
*Bayesian shape-constrained regression for quantifying Alzheimer's disease biomarker progression*,
arXiv:2505.05700.
-/

namespace BioProblems.AlzheimerBiomarkerShapeSpline

noncomputable section

open Finset Filter Topology

/-! ### Private helper lemmas -/

private lemma hasDerivAt_const_sub (c t : ℝ) :
    HasDerivAt (fun x : ℝ => c - x) (-1) t := by
  have h := (hasDerivAt_const t c).sub (hasDerivAt_id' t)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_sub_const (c t : ℝ) :
    HasDerivAt (fun x : ℝ => x - c) 1 t := by
  have h := (hasDerivAt_id' t).sub (hasDerivAt_const t c)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_add_const (c t : ℝ) :
    HasDerivAt (fun x : ℝ => x + c) 1 t := by
  have h := (hasDerivAt_id' t).add (hasDerivAt_const t c)
  exact h.congr_deriv (by ring)

private lemma quadB0_hasDerivAt (tkm1 zk zk1 t : ℝ) :
    HasDerivAt (quadB0 tkm1 zk zk1)
      (-2 * (zk1 - t) / ((zk1 - zk) * (zk1 - tkm1))) t := by
  unfold quadB0
  have h1 := ((hasDerivAt_const_sub zk1 t).pow 2).div_const ((zk1 - zk) * (zk1 - tkm1))
  exact h1.congr_deriv (by ring)

private lemma quadB2_hasDerivAt (zk zk1 tk4 t : ℝ) :
    HasDerivAt (quadB2 zk zk1 tk4)
      (2 * (t - zk) / ((zk1 - zk) * (tk4 - zk))) t := by
  unfold quadB2
  have h1 := ((hasDerivAt_sub_const zk t).pow 2).div_const ((zk1 - zk) * (tk4 - zk))
  exact h1.congr_deriv (by ring)

private lemma quadB_partition_of_unity {tkm1 zk zk1 tk4 : ℝ}
    (hL : tkm1 ≤ zk) (hmid : zk < zk1) (hR : zk1 ≤ tk4) (t : ℝ) :
    quadB0 tkm1 zk zk1 t + quadB1 tkm1 zk zk1 tk4 t + quadB2 zk zk1 tk4 t = 1 := by
  unfold quadB0 quadB1 quadB2
  have h1 : zk1 - zk ≠ 0 := ne_of_gt (by linarith)
  have h2 : zk1 - tkm1 ≠ 0 := ne_of_gt (by linarith)
  have h3 : tk4 - zk ≠ 0 := ne_of_gt (by linarith)
  field_simp [h1, h2, h3]
  ring

private lemma quadB1_hasDerivAt {tkm1 zk zk1 tk4 : ℝ}
    (hL : tkm1 ≤ zk) (hmid : zk < zk1) (hR : zk1 ≤ tk4) (t : ℝ) :
    HasDerivAt (quadB1 tkm1 zk zk1 tk4)
      (2 * (zk1 - t) / ((zk1 - zk) * (zk1 - tkm1)) -
        2 * (t - zk) / ((zk1 - zk) * (tk4 - zk))) t := by
  have heq : quadB1 tkm1 zk zk1 tk4 =
      fun x => 1 - quadB0 tkm1 zk zk1 x - quadB2 zk zk1 tk4 x := by
    ext x
    have hpu := quadB_partition_of_unity hL hmid hR x
    linarith
  rw [heq]
  have hd := ((hasDerivAt_const t (1 : ℝ)).sub (quadB0_hasDerivAt tkm1 zk zk1 t)).sub
    (quadB2_hasDerivAt zk zk1 tk4 t)
  exact hd.congr_deriv (by ring)

private lemma quadSplineDeriv_hasDerivAt {tkm1 zk zk1 tk4 : ℝ}
    (hL : tkm1 ≤ zk) (hmid : zk < zk1) (hR : zk1 ≤ tk4)
    (gk gk1 gk2 t : ℝ) :
    HasDerivAt (quadSplineDeriv tkm1 zk zk1 tk4 gk gk1 gk2)
      (quadSplineSecondDeriv tkm1 zk zk1 tk4 gk gk1 gk2 t) t := by
  unfold quadSplineDeriv
  have h0 := (quadB0_hasDerivAt tkm1 zk zk1 t).const_mul gk
  have h1 := (quadB1_hasDerivAt hL hmid hR t).const_mul gk1
  have h2 := (quadB2_hasDerivAt zk zk1 tk4 t).const_mul gk2
  have hsum := (h0.add h1).add h2
  refine hsum.congr_deriv ?_
  unfold quadSplineSecondDeriv deBoorDiffLeft deBoorDiffRight
  have ha : zk1 - zk ≠ 0 := ne_of_gt (by linarith)
  have hb : zk1 - tkm1 ≠ 0 := ne_of_gt (by linarith)
  have hc : tk4 - zk ≠ 0 := ne_of_gt (by linarith)
  field_simp [ha, hb, hc]
  ring

private lemma exp_eight_ninths_gt_two : (2 : ℝ) < Real.exp (8 / 9) := by
  have h1 : (1 : ℝ) + 4 / 9 ≤ Real.exp (4 / 9) := by
    have := Real.add_one_le_exp (4 / 9 : ℝ)
    linarith
  have hsq : ((1 : ℝ) + 4 / 9) ^ 2 ≤ (Real.exp (4 / 9)) ^ 2 := by
    nlinarith
  have hexp : (Real.exp (4 / 9)) ^ 2 = Real.exp (8 / 9) := by
    rw [sq, ← Real.exp_add]
    norm_num
  rw [hexp] at hsq
  linarith

private lemma dirichletSmoothnessQuad_nonneg {n : ℕ} (hn : 0 < n) (γ : Fin n → ℝ) :
    0 ≤ dirichletSmoothnessQuad hn γ := by
  unfold dirichletSmoothnessQuad
  have h1 : 0 ≤ (γ ⟨0, hn⟩) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin (n - 1), (γ ⟨i.val + 1, by omega⟩ - γ ⟨i.val, by omega⟩) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h3 : 0 ≤ (γ ⟨n - 1, by omega⟩) ^ 2 := sq_nonneg _
  linarith

private lemma dirichletSmoothnessQuad_eq_zero_iff {n : ℕ} (hn : 0 < n) (γ : Fin n → ℝ) :
    dirichletSmoothnessQuad hn γ = 0 ↔ ∀ i : Fin n, γ i = 0 := by
  constructor
  · intro h0
    unfold dirichletSmoothnessQuad at h0
    have ha : 0 ≤ (γ ⟨0, hn⟩) ^ 2 := sq_nonneg _
    have hb : 0 ≤ ∑ i : Fin (n - 1), (γ ⟨i.val + 1, by omega⟩ - γ ⟨i.val, by omega⟩) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hc : 0 ≤ (γ ⟨n - 1, by omega⟩) ^ 2 := sq_nonneg _
    have hfirst : (γ ⟨0, hn⟩) ^ 2 = 0 := by linarith
    have hsum0 : ∑ i : Fin (n - 1), (γ ⟨i.val + 1, by omega⟩ - γ ⟨i.val, by omega⟩) ^ 2 = 0 := by
      linarith
    have hg0 : γ ⟨0, hn⟩ = 0 := sq_eq_zero_iff.mp hfirst
    have hstep : ∀ k : ℕ, (hk : k < n - 1) →
        γ ⟨k + 1, by omega⟩ = γ ⟨k, by omega⟩ := by
      intro k hk
      have hmem : (⟨k, hk⟩ : Fin (n - 1)) ∈ (Finset.univ : Finset (Fin (n - 1))) :=
        Finset.mem_univ _
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum0
        ⟨k, hk⟩ hmem
      have hdiff : γ ⟨k + 1, by omega⟩ - γ ⟨k, by omega⟩ = 0 := sq_eq_zero_iff.mp hterm
      linarith
    intro ⟨m, hm⟩
    induction m with
    | zero => exact hg0
    | succ k ih =>
      have hk : k < n - 1 := by omega
      rw [hstep k hk, ih (by omega)]
  · intro hall
    unfold dirichletSmoothnessQuad
    simp [hall]

private lemma betaKdeVar_formula (ν s : ℝ) :
    betaKdeVar ν s =
      ((s * (1 - s)) * ν ^ 2 + ν + 1) / ((ν + 2) ^ 2 * (ν + 3)) := by
  unfold betaKdeVar betaKdeAlpha betaKdeBeta
  dsimp only
  have h1 : ν * s + 1 + (ν * (1 - s) + 1) = ν + 2 := by ring
  have h2 : ν + 2 + 1 = ν + 3 := by ring
  have h3 : (ν * s + 1) * (ν * (1 - s) + 1) = (s * (1 - s)) * ν ^ 2 + ν + 1 := by ring
  rw [h1, h2, h3]

private lemma betaKdeVar_hasDerivAt {ν s : ℝ} (hν : 0 < ν) :
    HasDerivAt (fun x => betaKdeVar x s)
      (-((s * (1 - s)) * ν ^ 3 + 2 * (1 - s * (1 - s)) * ν ^ 2 +
          6 * (1 - 2 * (s * (1 - s))) * ν + 2) / ((ν + 2) ^ 3 * (ν + 3) ^ 2)) ν := by
  have heq : (fun x => betaKdeVar x s) =
      fun x => ((s * (1 - s)) * x ^ 2 + x + 1) / ((x + 2) ^ 2 * (x + 3)) := by
    ext x; exact betaKdeVar_formula x s
  rw [heq]
  set a := s * (1 - s)
  have hnum : HasDerivAt (fun x : ℝ => a * x ^ 2 + x + 1) (2 * a * ν + 1) ν := by
    have h1 := (((hasDerivAt_id' ν).pow 2).const_mul a).add (hasDerivAt_id' ν)
    have h2 := h1.add (hasDerivAt_const ν (1 : ℝ))
    exact h2.congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => (x + 2) ^ 2 * (x + 3))
      (2 * (ν + 2) * (ν + 3) + (ν + 2) ^ 2) ν := by
    have h1 := (hasDerivAt_add_const 2 ν).pow 2
    have h2 := hasDerivAt_add_const 3 ν
    exact (h1.mul h2).congr_deriv (by simp only [Pi.pow_apply]; ring)
  have hden_ne : (ν + 2) ^ 2 * (ν + 3) ≠ 0 := by positivity
  have hq := hnum.div hden hden_ne
  refine hq.congr_deriv ?_
  have h2ne : ν + 2 ≠ 0 := by linarith
  have h3ne : ν + 3 ≠ 0 := by linarith
  field_simp [h2ne, h3ne]
  ring

private lemma fLogit_hasDerivAt {c s h : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (fLogit c s h)
      ((h / s) * Real.exp (-(t - c) / s) / (1 + Real.exp (-(t - c) / s)) ^ 2) t := by
  unfold fLogit
  have hlin : HasDerivAt (fun x : ℝ => -(x - c) / s) (-1 / s) t := by
    have h1 := ((hasDerivAt_sub_const c t).neg).div_const s
    exact h1.congr_deriv (by ring)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(x - c) / s))
      (Real.exp (-(t - c) / s) * (-1 / s)) t := hlin.exp
  have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp (-(x - c) / s))
      (0 + Real.exp (-(t - c) / s) * (-1 / s)) t := (hasDerivAt_const t (1 : ℝ)).add hexp
  have hpos : 0 < 1 + Real.exp (-(t - c) / s) := by
    have := Real.exp_pos (-(t - c) / s); linarith
  have hq := (hasDerivAt_const t h).div hden (ne_of_gt hpos)
  refine hq.congr_deriv ?_
  have hsne : s ≠ 0 := ne_of_gt hs
  have hdne : 1 + Real.exp (-(t - c) / s) ≠ 0 := ne_of_gt hpos
  field_simp [hsne, hdne]
  ring

private lemma fLogit_deriv_hasDerivAt {c s h : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (fun x => (h / s) * Real.exp (-(x - c) / s) / (1 + Real.exp (-(x - c) / s)) ^ 2)
      ((h / s ^ 2) * Real.exp (-(t - c) / s) * (Real.exp (-(t - c) / s) - 1) /
        (1 + Real.exp (-(t - c) / s)) ^ 3) t := by
  have hlin : HasDerivAt (fun x : ℝ => -(x - c) / s) (-1 / s) t := by
    have h1 := ((hasDerivAt_sub_const c t).neg).div_const s
    exact h1.congr_deriv (by ring)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(x - c) / s))
      (Real.exp (-(t - c) / s) * (-1 / s)) t := hlin.exp
  have hnum := hexp.const_mul (h / s)
  have h1e : HasDerivAt (fun x : ℝ => 1 + Real.exp (-(x - c) / s))
      (0 + Real.exp (-(t - c) / s) * (-1 / s)) t := (hasDerivAt_const t (1 : ℝ)).add hexp
  have hden := h1e.pow 2
  have hpos : 0 < 1 + Real.exp (-(t - c) / s) := by
    have := Real.exp_pos (-(t - c) / s); linarith
  have hden_ne : (1 + Real.exp (-(t - c) / s)) ^ 2 ≠ 0 := by positivity
  have hq := hnum.div hden hden_ne
  refine hq.congr_deriv ?_
  simp only [Pi.pow_apply]
  have hsne : s ≠ 0 := ne_of_gt hs
  have hdne : 1 + Real.exp (-(t - c) / s) ≠ 0 := ne_of_gt hpos
  field_simp [hsne, hdne]
  ring

/-! ### Solution Theorems -/

/-- **Theorem 1 (Clamped Quadratic B-Spline / Cubic I-Spline Shape, Inflection Localization &
    Section 2.3 Off-by-One Erratum Audit)**:
    On any valid knot subinterval `tkm1 ≤ zk < zk1 ≤ tk4`:
    1. The three active quadratic B-splines form a nonnegative partition of unity, so
       nonnegative coefficients `γ ≥ 0` yield nonnegative slope `f'(t; γ) ≥ 0` (monotonicity).
    2. `f'(t; γ)` is differentiable everywhere on `[zk, zk1]` with exact Cox–de Boor second
       derivative `quadSplineSecondDeriv`.
    3. Setting boundary coefficients `gk = gk1 = 0` (left) or `gk1 = gk2 = 0` (right) forces
       BOTH `f' = 0` and `f'' = 0` at the corresponding boundary knot (order-2 flatness).
    4. Under strict unimodality at the interval peak (`gk < gk1 ∧ gk2 < gk1`),
       `t* = inflectionPointFormula` lies strictly in `(zk, zk1)`, is the unique zero of
       `f''`, and is the UNIQUE strict global maximizer of `f'` on `[zk, zk1]`.
    5. **Section 2.3 Erratum 1 Audit**: for `M = 5`, uniform knots `ζ = (0, 1, 2, 3)`, and
       `m* = 3` (1-based) with `γ = (0, 0, 1, 0, 0)`, the exact inflection point is `t* = 3/2`
       inside `[ζ_2, ζ_3] = [1, 2]`, strictly OUTSIDE the paper's printed `[ζ_1, ζ_2] = [0, 1]`;
       moreover, non-strict unimodality allows a flat plateau `γ = (0, 1, 1, 1, 0)` with
       `f''(t) = 0` identically on `[1, 2]` (non-unique inflection point). -/
theorem solution_spline_shape_and_inflection_interval :
    (∀ tkm1 zk zk1 tk4 t : ℝ, tkm1 ≤ zk → zk < zk1 → zk1 ≤ tk4 → zk ≤ t → t ≤ zk1 →
      quadB0 tkm1 zk zk1 t + quadB1 tkm1 zk zk1 tk4 t + quadB2 zk zk1 tk4 t = 1 ∧
      0 ≤ quadB0 tkm1 zk zk1 t ∧ 0 ≤ quadB1 tkm1 zk zk1 tk4 t ∧ 0 ≤ quadB2 zk zk1 tk4 t) ∧
    (∀ tkm1 zk zk1 tk4 gk gk1 gk2 t : ℝ, tkm1 ≤ zk → zk < zk1 → zk1 ≤ tk4 →
      HasDerivAt (quadSplineDeriv tkm1 zk zk1 tk4 gk gk1 gk2)
        (quadSplineSecondDeriv tkm1 zk zk1 tk4 gk gk1 gk2 t) t) ∧
    (∀ zk zk1 tk4 gk2 : ℝ, zk < zk1 → zk1 ≤ tk4 →
      quadSplineDeriv zk zk zk1 tk4 0 0 gk2 zk = 0 ∧
      quadSplineSecondDeriv zk zk zk1 tk4 0 0 gk2 zk = 0) ∧
    (∀ tkm1 zk zk1 gk : ℝ, tkm1 ≤ zk → zk < zk1 →
      quadSplineDeriv tkm1 zk zk1 zk1 gk 0 0 zk1 = 0 ∧
      quadSplineSecondDeriv tkm1 zk zk1 zk1 gk 0 0 zk1 = 0) ∧
    (∀ tkm1 zk zk1 tk4 gk gk1 gk2 : ℝ, tkm1 ≤ zk → zk < zk1 → zk1 ≤ tk4 →
      gk < gk1 → gk2 < gk1 →
      let tStar := inflectionPointFormula tkm1 zk zk1 tk4 gk gk1 gk2
      zk < tStar ∧ tStar < zk1 ∧
      quadSplineSecondDeriv tkm1 zk zk1 tk4 gk gk1 gk2 tStar = 0 ∧
      (∀ t : ℝ, zk ≤ t → t < tStar →
        0 < quadSplineSecondDeriv tkm1 zk zk1 tk4 gk gk1 gk2 t) ∧
      (∀ t : ℝ, tStar < t → t ≤ zk1 →
        quadSplineSecondDeriv tkm1 zk zk1 tk4 gk gk1 gk2 t < 0) ∧
      (∀ t : ℝ, zk ≤ t → t ≤ zk1 → t ≠ tStar →
        quadSplineDeriv tkm1 zk zk1 tk4 gk gk1 gk2 t <
        quadSplineDeriv tkm1 zk zk1 tk4 gk gk1 gk2 tStar)) ∧
    (inflectionPointFormula 0 1 2 3 0 1 0 = 3 / 2 ∧
      (1 : ℝ) < inflectionPointFormula 0 1 2 3 0 1 0 ∧
      inflectionPointFormula 0 1 2 3 0 1 0 < 2 ∧
      (∀ t : ℝ, quadSplineSecondDeriv 0 1 2 3 1 1 1 t = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tkm1 zk zk1 tk4 t hL hmid hR hlo hhi
    refine ⟨quadB_partition_of_unity hL hmid hR t, ?_, ?_, ?_⟩
    · unfold quadB0
      have h1 : 0 < (zk1 - zk) * (zk1 - tkm1) := mul_pos (by linarith) (by linarith)
      exact div_nonneg (sq_nonneg _) (le_of_lt h1)
    · unfold quadB1
      have h1 : 0 < (zk1 - zk) * (zk1 - tkm1) := mul_pos (by linarith) (by linarith)
      have h2 : 0 < (zk1 - zk) * (tk4 - zk) := mul_pos (by linarith) (by linarith)
      have ha : 0 ≤ (t - tkm1) * (zk1 - t) := mul_nonneg (by linarith) (by linarith)
      have hb : 0 ≤ (tk4 - t) * (t - zk) := mul_nonneg (by linarith) (by linarith)
      exact add_nonneg (div_nonneg ha (le_of_lt h1)) (div_nonneg hb (le_of_lt h2))
    · unfold quadB2
      have h2 : 0 < (zk1 - zk) * (tk4 - zk) := mul_pos (by linarith) (by linarith)
      exact div_nonneg (sq_nonneg _) (le_of_lt h2)
  · intro tkm1 zk zk1 tk4 gk gk1 gk2 t hL hmid hR
    exact quadSplineDeriv_hasDerivAt hL hmid hR gk gk1 gk2 t
  · intro zk zk1 tk4 gk2 hmid hR
    unfold quadSplineDeriv quadSplineSecondDeriv quadB0 quadB1 quadB2
      deBoorDiffLeft deBoorDiffRight
    have h1 : zk1 - zk ≠ 0 := ne_of_gt (by linarith)
    have h2 : tk4 - zk ≠ 0 := ne_of_gt (by linarith)
    constructor <;> (field_simp [h1, h2]; ring)
  · intro tkm1 zk zk1 gk hL hmid
    unfold quadSplineDeriv quadSplineSecondDeriv quadB0 quadB1 quadB2
      deBoorDiffLeft deBoorDiffRight
    have h1 : zk1 - zk ≠ 0 := ne_of_gt (by linarith)
    have h2 : zk1 - tkm1 ≠ 0 := ne_of_gt (by linarith)
    constructor <;> (field_simp [h1, h2]; ring)
  · intro tkm1 zk zk1 tk4 gk gk1 gk2 hL hmid hR hup hdn
    dsimp only
    set dL := deBoorDiffLeft tkm1 zk1 gk gk1
    set dR := deBoorDiffRight zk tk4 gk1 gk2
    set tStar := inflectionPointFormula tkm1 zk zk1 tk4 gk gk1 gk2
    have hdL : 0 < dL := by
      unfold dL deBoorDiffLeft
      exact div_pos (by linarith) (by linarith)
    have hdR : dR < 0 := by
      unfold dR deBoorDiffRight
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hden : 0 < dL - dR := by linarith
    have hh : 0 < zk1 - zk := by linarith
    have ht_eq : tStar = (dL * zk1 - dR * zk) / (dL - dR) := rfl
    have hlo : zk < tStar := by
      rw [ht_eq, lt_div_iff₀ hden]
      nlinarith
    have hhi : tStar < zk1 := by
      rw [ht_eq, div_lt_iff₀ hden]
      nlinarith
    have hform : ∀ t : ℝ,
        quadSplineSecondDeriv tkm1 zk zk1 tk4 gk gk1 gk2 t =
          (dL - dR) * (tStar - t) / (zk1 - zk) := by
      intro t
      unfold quadSplineSecondDeriv
      change dL * ((zk1 - t) / (zk1 - zk)) + dR * ((t - zk) / (zk1 - zk)) =
        (dL - dR) * (tStar - t) / (zk1 - zk)
      rw [ht_eq]
      have h1 : dL - dR ≠ 0 := ne_of_gt hden
      have h2 : zk1 - zk ≠ 0 := ne_of_gt hh
      field_simp [h1, h2]
      ring
    have hzero : quadSplineSecondDeriv tkm1 zk zk1 tk4 gk gk1 gk2 tStar = 0 := by
      rw [hform tStar]; simp
    have hpos_left : ∀ t : ℝ, zk ≤ t → t < tStar →
        0 < quadSplineSecondDeriv tkm1 zk zk1 tk4 gk gk1 gk2 t := by
      intro t _ hlt
      rw [hform t]
      exact div_pos (mul_pos hden (by linarith)) hh
    have hneg_right : ∀ t : ℝ, tStar < t → t ≤ zk1 →
        quadSplineSecondDeriv tkm1 zk zk1 tk4 gk gk1 gk2 t < 0 := by
      intro t hgt _
      rw [hform t]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hden (by linarith)) hh
    refine ⟨hlo, hhi, hzero, hpos_left, hneg_right, ?_⟩
    intro t ht_lo ht_hi hne
    set f := quadSplineDeriv tkm1 zk zk1 tk4 gk gk1 gk2
    have hdiff : ∀ x : ℝ, HasDerivAt f (quadSplineSecondDeriv tkm1 zk zk1 tk4 gk gk1 gk2 x) x :=
      fun x => quadSplineDeriv_hasDerivAt hL hmid hR gk gk1 gk2 x
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcont : ContinuousOn f (Set.Icc t tStar) :=
        fun x _ => (hdiff x).continuousAt.continuousWithinAt
      have hmvt := exists_hasDerivAt_eq_slope f _ hlt hcont (fun x _ => hdiff x)
      rcases hmvt with ⟨ξ, ⟨hξ1, hξ2⟩, hξeq⟩
      have hξpos : 0 < quadSplineSecondDeriv tkm1 zk zk1 tk4 gk gk1 gk2 ξ :=
        hpos_left ξ (by linarith) hξ2
      rw [hξeq, div_pos_iff_of_pos_right (by linarith)] at hξpos
      linarith
    · have hcont : ContinuousOn f (Set.Icc tStar t) :=
        fun x _ => (hdiff x).continuousAt.continuousWithinAt
      have hmvt := exists_hasDerivAt_eq_slope f _ hgt hcont (fun x _ => hdiff x)
      rcases hmvt with ⟨ξ, ⟨hξ1, hξ2⟩, hξeq⟩
      have hξneg : quadSplineSecondDeriv tkm1 zk zk1 tk4 gk gk1 gk2 ξ < 0 :=
        hneg_right ξ hξ1 (by linarith)
      rw [hξeq, div_neg_iff] at hξneg
      rcases hξneg with ⟨_, hbad⟩ | ⟨hnum, _⟩
      · linarith
      · linarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold inflectionPointFormula deBoorDiffLeft deBoorDiffRight; norm_num
    · unfold inflectionPointFormula deBoorDiffLeft deBoorDiffRight; norm_num
    · unfold inflectionPointFormula deBoorDiffLeft deBoorDiffRight; norm_num
    · intro t
      unfold quadSplineSecondDeriv deBoorDiffLeft deBoorDiffRight
      ring

/-- **Theorem 2 (Planck-Taper Window Discontinuity Erratum & McKechan Repair, Section 2.4)**:
    1. On the entire left taper `0 < m' < 0.1 M'`, the published exponent satisfies
       `planckExponentPub M' m' > 8 / 9`, whence `planckWindowPub M' m' < 1 / 3` and the
       window exhibits a universal jump discontinuity `> 2 / 3` at `m' = 0.1 M'`.
    2. At the paper's `M = 24` (`M' = 20`, `m' = 1`), `planckExponentPub 20 1 = 36 / 19`,
       whereas the repaired McKechan exponent equals `0` and `planckWindowRepaired (1/10) 20 1 = 1/2`.
    3. For the index shift (`m ∈ {1, 2}` boundary vs. `3 ≤ m ≤ M - 2` interior), `m + 2 > 0`
       fails to hit `m' ≤ 0`, while `m - 2` maps `{1, 2} ↦ {-1, 0}` and `{3..M-2} ↦ {1..M-4}`.
    4. The repaired McKechan window `planckWindowRepaired ε M'` maps `(0, ε M')` strictly
       monotonically into `(0, 1)`, equals `1/2` at the midpoint `ε M' / 2`, and satisfies
       exact continuous boundary limits `→ 0` as `m' → 0⁺` and `→ 1` as `m' → (ε M')⁻`. -/
theorem solution_planck_taper_erratum_and_repair :
    (∀ Mp mp : ℝ, 0 < Mp → 0 < mp → mp < Mp / 10 →
      (8 : ℝ) / 9 < planckExponentPub Mp mp ∧
      planckWindowPub Mp mp < 1 / 3 ∧
      (2 : ℝ) / 3 < 1 - planckWindowPub Mp mp) ∧
    (planckExponentPub 20 1 = 36 / 19 ∧
      planckExponentRepaired (1 / 10) 20 1 = 0 ∧
      planckWindowRepaired (1 / 10) 20 1 = 1 / 2) ∧
    ((∀ m : ℤ, 1 ≤ m → m ≤ 2 → 0 < m + 2 ∧ m - 2 ≤ 0) ∧
      (∀ M m : ℤ, 5 ≤ M → 3 ≤ m → m ≤ M - 2 → 1 ≤ m - 2 ∧ m - 2 ≤ M - 4)) ∧
    (∀ eps Mp : ℝ, 0 < eps → 0 < Mp →
      StrictMonoOn (planckWindowRepaired eps Mp) (Set.Ioo 0 (eps * Mp)) ∧
      (∀ mp : ℝ, 0 < mp → mp < eps * Mp →
        0 < planckWindowRepaired eps Mp mp ∧ planckWindowRepaired eps Mp mp < 1) ∧
      planckWindowRepaired eps Mp (eps * Mp / 2) = 1 / 2 ∧
      Tendsto (planckWindowRepaired eps Mp) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Tendsto (planckWindowRepaired eps Mp) (nhdsWithin (eps * Mp) (Set.Iio (eps * Mp))) (nhds 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Mp mp hMp hmp hlt
    have h1 : (1 : ℝ) < (Mp / 10) / mp := by
      rw [one_lt_div hmp]; linarith
    have h2 : (Mp / 10) / (Mp - mp) < 1 / 9 := by
      have hden : 0 < Mp - mp := by linarith
      rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 9)]
      linarith
    have hZ : (8 : ℝ) / 9 < planckExponentPub Mp mp := by
      unfold planckExponentPub
      linarith
    have hexp : (2 : ℝ) < Real.exp (planckExponentPub Mp mp) :=
      lt_trans exp_eight_ninths_gt_two (Real.exp_lt_exp.mpr hZ)
    have hwin : planckWindowPub Mp mp < 1 / 3 := by
      unfold planckWindowPub
      rw [inv_eq_one_div, div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]
      linarith
    exact ⟨hZ, hwin, by linarith⟩
  · refine ⟨?_, ?_, ?_⟩
    · unfold planckExponentPub; norm_num
    · unfold planckExponentRepaired; norm_num
    · unfold planckWindowRepaired planckExponentRepaired; norm_num
  · refine ⟨?_, ?_⟩
    · intro m h1 h2; omega
    · intro M m hM h1 h2; omega
  · intro eps Mp heps hMp
    set w := eps * Mp
    have hw : 0 < w := mul_pos heps hMp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      unfold planckWindowRepaired planckExponentRepaired
      have hx1 : 0 < x := hx.1
      have hx2 : 0 < w - x := by linarith [hx.2]
      have hy1 : 0 < y := hy.1
      have hy2 : 0 < w - y := by linarith [hy.2]
      have hterm1 : w / y < w / x := div_lt_div_of_pos_left hw hx1 hxy
      have hterm2 : w / (w - x) < w / (w - y) :=
        div_lt_div_of_pos_left hw hy2 (by linarith)
      have hZlt : w / y - w / (w - y) < w / x - w / (w - x) := by linarith
      have hexplt : Real.exp (w / y - w / (w - y)) < Real.exp (w / x - w / (w - x)) :=
        Real.exp_lt_exp.mpr hZlt
      have hpos : 0 < 1 + Real.exp (w / y - w / (w - y)) := by
        have := Real.exp_pos (w / y - w / (w - y)); linarith
      exact inv_strictAnti₀ hpos (by linarith)
    · intro mp hlo hhi
      unfold planckWindowRepaired
      have hexp : 0 < Real.exp (planckExponentRepaired eps Mp mp) := Real.exp_pos _
      have hden : 0 < 1 + Real.exp (planckExponentRepaired eps Mp mp) := by linarith
      refine ⟨inv_pos.mpr hden, ?_⟩
      rw [inv_lt_one_iff₀]
      right; linarith
    · unfold planckWindowRepaired planckExponentRepaired
      have hne : w ≠ 0 := ne_of_gt hw
      have h0 : w / (w / 2) - w / (w - w / 2) = 0 := by field_simp [hne]; ring
      change (1 + Real.exp (w / (w / 2) - w / (w - w / 2)))⁻¹ = 1 / 2
      rw [h0, Real.exp_zero]
      norm_num
    · -- Limit as mp → 0⁺ is 0: Z(mp) → +∞
      have h1 : Tendsto (fun x : ℝ => w / x) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        Tendsto.const_mul_atTop hw tendsto_inv_nhdsGT_zero
      have hid0 : Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hsub : Tendsto (fun x : ℝ => w - x) (nhdsWithin 0 (Set.Ioi 0)) (nhds w) := by
        simpa using (tendsto_const_nhds (x := w)).sub hid0
      have h2 : Tendsto (fun x : ℝ => w / (w - x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hdiv : Tendsto (fun x : ℝ => w / (w - x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (w / w)) :=
          (tendsto_const_nhds (x := w)).div hsub (ne_of_gt hw)
        simpa [div_self (ne_of_gt hw)] using hdiv
      have hZ : Tendsto (planckExponentRepaired eps Mp) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        unfold planckExponentRepaired
        exact h1.atTop_add h2.neg
      have hexp : Tendsto (fun x => Real.exp (planckExponentRepaired eps Mp x))
          (nhdsWithin 0 (Set.Ioi 0)) atTop := Real.tendsto_exp_atTop.comp hZ
      have hden : Tendsto (fun x => 1 + Real.exp (planckExponentRepaired eps Mp x))
          (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        tendsto_atTop_add_const_left _ 1 hexp
      exact tendsto_inv_atTop_zero.comp hden
    · -- Limit as mp → w⁻ is 1: Z(mp) → -∞
      have hidw : Tendsto (fun x : ℝ => x) (nhdsWithin w (Set.Iio w)) (nhds w) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun x : ℝ => w / x) (nhdsWithin w (Set.Iio w)) (nhds 1) := by
        have hdiv : Tendsto (fun x : ℝ => w / x) (nhdsWithin w (Set.Iio w)) (nhds (w / w)) :=
          (tendsto_const_nhds (x := w)).div hidw (ne_of_gt hw)
        simpa [div_self (ne_of_gt hw)] using hdiv
      have hsub : Tendsto (fun x : ℝ => w - x) (nhdsWithin w (Set.Iio w))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · simpa using (tendsto_const_nhds (x := w)).sub hidw
        · filter_upwards [self_mem_nhdsWithin] with x hx
          show 0 < w - x
          linarith [Set.mem_Iio.mp hx]
      have h2 : Tendsto (fun x : ℝ => w / (w - x)) (nhdsWithin w (Set.Iio w)) atTop :=
        (Tendsto.const_mul_atTop hw tendsto_inv_nhdsGT_zero).comp hsub
      have hZ : Tendsto (planckExponentRepaired eps Mp) (nhdsWithin w (Set.Iio w)) atBot := by
        unfold planckExponentRepaired
        have hneg : Tendsto (fun x : ℝ => -(w / (w - x))) (nhdsWithin w (Set.Iio w)) atBot :=
          tendsto_neg_atTop_atBot.comp h2
        simpa [sub_eq_add_neg] using h1.add_atBot hneg
      have hexp : Tendsto (fun x => Real.exp (planckExponentRepaired eps Mp x))
          (nhdsWithin w (Set.Iio w)) (nhds 0) := Real.tendsto_exp_atBot.comp hZ
      have hden : Tendsto (fun x => 1 + Real.exp (planckExponentRepaired eps Mp x))
          (nhdsWithin w (Set.Iio w)) (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hexp
      have hinv : Tendsto (fun x => (1 + Real.exp (planckExponentRepaired eps Mp x))⁻¹)
          (nhdsWithin w (Set.Iio w)) (nhds (1 : ℝ)⁻¹) := hden.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
      change Tendsto (fun x => (1 + Real.exp (planckExponentRepaired eps Mp x))⁻¹)
        (nhdsWithin w (Set.Iio w)) (nhds 1)
      simpa only [inv_one] using hinv

/-- **Theorem 3 (Prior Precision Matrix Positive-Definiteness, Spectral Lower Bound &
    Supplement S2 Minus-Sign Erratum)**:
    1. The interior Dirichlet path-Laplacian `dirichletSmoothnessQuad` is positive definite
       (`Q_Dir(γ) ≥ 0`, with equality iff `γ = 0`).
    2. For any `σ_s > 0, σ_v > 0` and window weights `0 < α_i ≤ 1`, the sign-corrected prior
       quadratic form satisfies the sharp spectral lower bound
       `Q_+(γ) ≥ (∑ γ_i²) / σ_v²`, and is strictly positive for all `γ ≠ 0`.
    3. **Supplement S2 Erratum 3 Audit**: the printed Supplement S2 formula `priorQuadFormPub`
       (with minus sign on the vanishing-derivative term) evaluates on EVERY nonzero constant
       vector `γ = c · 1` to `-(c² / σ_v²) ∑ α_i⁻¹ < 0`, proving it is NOT positive semidefinite. -/
theorem solution_prior_precision_pd_and_sign_erratum :
    (∀ (n : ℕ) (hn : 0 < n) (γ : Fin n → ℝ),
      0 ≤ dirichletSmoothnessQuad hn γ ∧
      (dirichletSmoothnessQuad hn γ = 0 ↔ ∀ i : Fin n, γ i = 0)) ∧
    (∀ (n : ℕ) (hn : 0 < n) (σs σv : ℝ) (α γ : Fin n → ℝ),
      0 < σs → 0 < σv → (∀ i, 0 < α i ∧ α i ≤ 1) →
      (∑ i : Fin n, (γ i) ^ 2) / σv ^ 2 ≤ priorQuadFormCorrected hn σs σv α γ ∧
      ((∃ i : Fin n, γ i ≠ 0) → 0 < priorQuadFormCorrected hn σs σv α γ)) ∧
    (∀ (n : ℕ) (_hn : 0 < n) (σs σv c : ℝ) (α : Fin n → ℝ),
      0 < σs → 0 < σv → c ≠ 0 → (∀ i, 0 < α i) →
      priorQuadFormPub σs σv α (fun _ => c) =
        -(c ^ 2 / σv ^ 2) * (∑ i : Fin n, (α i)⁻¹) ∧
      priorQuadFormPub σs σv α (fun _ => c) < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn γ
    exact ⟨dirichletSmoothnessQuad_nonneg hn γ, dirichletSmoothnessQuad_eq_zero_iff hn γ⟩
  · intro n hn σs σv α γ hσs hσv hα
    have hsm : 0 ≤ dirichletSmoothnessQuad hn γ / σs ^ 2 :=
      div_nonneg (dirichletSmoothnessQuad_nonneg hn γ) (sq_nonneg _)
    have hterm : ∀ i : Fin n, (γ i) ^ 2 ≤ (γ i) ^ 2 / α i := by
      intro i
      have ha_pos : 0 < α i := (hα i).1
      have ha_le : α i ≤ 1 := (hα i).2
      rw [le_div_iff₀ ha_pos]
      nlinarith [sq_nonneg (γ i)]
    have hsum_le : ∑ i : Fin n, (γ i) ^ 2 ≤ ∑ i : Fin n, (γ i) ^ 2 / α i :=
      Finset.sum_le_sum (fun i _ => hterm i)
    have hdiv_le : (∑ i : Fin n, (γ i) ^ 2) / σv ^ 2 ≤
        (∑ i : Fin n, (γ i) ^ 2 / α i) / σv ^ 2 :=
      div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
    have hbound : (∑ i : Fin n, (γ i) ^ 2) / σv ^ 2 ≤ priorQuadFormCorrected hn σs σv α γ := by
      unfold priorQuadFormCorrected
      linarith
    refine ⟨hbound, ?_⟩
    rintro ⟨i0, hi0⟩
    have hsq_pos : 0 < (γ i0) ^ 2 := sq_pos_of_ne_zero hi0
    have hsum_pos : 0 < ∑ i : Fin n, (γ i) ^ 2 :=
      lt_of_lt_of_le hsq_pos
        (Finset.single_le_sum (fun i _ => sq_nonneg (γ i)) (Finset.mem_univ i0))
    have hfrac_pos : 0 < (∑ i : Fin n, (γ i) ^ 2) / σv ^ 2 := div_pos hsum_pos (sq_pos_of_pos hσv)
    linarith
  · intro n hn σs σv c α _ hσv hc hα
    have heq : priorQuadFormPub σs σv α (fun _ => c) =
        -(c ^ 2 / σv ^ 2) * (∑ i : Fin n, (α i)⁻¹) := by
      unfold priorQuadFormPub
      simp only [sub_self, sq, zero_mul, Finset.sum_const_zero, zero_div, zero_sub]
      have hfactor : ∑ i : Fin n, c * c / α i = c * c * ∑ i : Fin n, (α i)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      rw [hfactor]
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    have hi0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hinv_pos : 0 < (α ⟨0, hn⟩)⁻¹ := inv_pos.mpr (hα ⟨0, hn⟩)
    have hsum_pos : 0 < ∑ i : Fin n, (α i)⁻¹ :=
      lt_of_lt_of_le hinv_pos
        (Finset.single_le_sum (fun i _ => le_of_lt (inv_pos.mpr (hα i))) hi0)
    have hc_pos : 0 < c ^ 2 / σv ^ 2 := div_pos (sq_pos_of_ne_zero hc) (sq_pos_of_pos hσv)
    nlinarith

/-- **Theorem 4 (Unimodal Cone Geometry, Non-Convexity of Union & Measure-Zero Partition)**:
    1. Each `Γ_{m*}` is a convex cone (closed under nonnegative linear combinations).
    2. For `M = 3`, the union `Γ = ⋃_{m*} Γ_{m*}` is NON-CONVEX: `![1, 0, 0] ∈ Γ_0` and
       `![0, 0, 1] ∈ Γ_2`, yet their midpoint `![1/2, 0, 1/2] ∉ Γ` (justifying discrete
       Gibbs sampling of `m*` prior to truncated Gaussian sampling of `γ`).
    3. For `m1* < m2*`, every `γ ∈ Γ_{m1*} ∩ Γ_{m2*}` is constant on `[m1*, m2*]` (hence lies
       in the codimension-1 hyperplane `{γ : γ_{m1*} = γ_{m2*}}`, justifying additive Gaussian
       normalizing-constant decomposition `Z(Γ) = ∑ Z(Γ_{m*})`).
    4. Under `VanishingBoundary` (`γ_0 = γ_1 = γ_{M-2} = γ_{M-1} = 0`), every boundary cone
       `m* ∈ {0, 1, M-2, M-1}` collapses to the singleton `{0}`. -/
theorem solution_unimodal_cone_geometry_and_partition :
    (∀ (M : ℕ) (mStar : Fin M) (γ η : Fin M → ℝ) (a b : ℝ),
      0 ≤ a → 0 ≤ b → InUnimodalCone mStar γ → InUnimodalCone mStar η →
      InUnimodalCone mStar (fun i => a * γ i + b * η i)) ∧
    (InUnimodalUnion (![1, 0, 0] : Fin 3 → ℝ) ∧
      InUnimodalUnion (![0, 0, 1] : Fin 3 → ℝ) ∧
      ¬ InUnimodalUnion (![(1 : ℝ) / 2, 0, 1 / 2] : Fin 3 → ℝ)) ∧
    (∀ (M : ℕ) (m1 m2 : Fin M) (γ : Fin M → ℝ),
      m1 < m2 → InUnimodalCone m1 γ → InUnimodalCone m2 γ →
      ∀ k : Fin M, m1 ≤ k → k ≤ m2 → γ k = γ m1) ∧
    (∀ (M : ℕ) (mStar : Fin M) (γ : Fin M → ℝ),
      5 ≤ M → VanishingBoundary γ → InUnimodalCone mStar γ →
      (mStar.val ≤ 1 ∨ M - 2 ≤ mStar.val) → ∀ i : Fin M, γ i = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M mStar γ η a b ha hb ⟨hγ0, hγL, hγR⟩ ⟨hη0, hηL, hηR⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i; exact add_nonneg (mul_nonneg ha (hγ0 i)) (mul_nonneg hb (hη0 i))
    · intro i j hij hj
      exact add_le_add (mul_le_mul_of_nonneg_left (hγL i j hij hj) ha)
        (mul_le_mul_of_nonneg_left (hηL i j hij hj) hb)
    · intro i j hi hij
      exact add_le_add (mul_le_mul_of_nonneg_left (hγR i j hi hij) ha)
        (mul_le_mul_of_nonneg_left (hηR i j hi hij) hb)
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨0, by omega⟩, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · intro i j hij hj; fin_cases i <;> fin_cases j <;> simp_all
      · intro i j hi hij; fin_cases i <;> fin_cases j <;> simp_all
    · refine ⟨⟨2, by omega⟩, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · intro i j hij hj; fin_cases i <;> fin_cases j <;> simp_all
      · intro i j hi hij; fin_cases i <;> fin_cases j <;> simp_all
    · rintro ⟨m, _, hL, hR⟩
      fin_cases m
      · have h := hR ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide)
        norm_num at h
      · have h := hL ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) (by decide)
        norm_num at h
      · have h := hL ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) (by decide)
        norm_num at h
  · intro M m1 m2 γ hlt ⟨_, _, hR1⟩ ⟨_, hL2, _⟩ k hk1 hk2
    have hle : γ k ≤ γ m1 := hR1 m1 k le_rfl hk1
    have hge : γ m1 ≤ γ k := hL2 m1 k hk1 hk2
    linarith
  · intro M mStar γ _ hvb ⟨h0, hL, hR⟩ hbd i
    have hm0 : γ mStar = 0 := hvb mStar hbd
    have hi_le : γ i ≤ γ mStar := by
      rcases le_total i mStar with h | h
      · exact hL i mStar h le_rfl
      · exact hR mStar i le_rfl h
    linarith [h0 i]

/-- **Theorem 5 (Hierarchical Bayes Conjugate Updates & Supplement S2 MCMC Errata)**:
    1. Exact completing-the-square identity for the subject-level random effect `ω_{ik}`
       (Supplement S2 lines 785–786), verifying posterior variance `omegaPostVar` and mean
       `omegaPostMean`.
    2. **Supplement S2 Erratum 4 Audit (line 783)**: combining prior `InvGamma(α0, β0)` with
       `K * N` i.i.d. `N(0, v)` random effects gives exact power exponent `-(α0 + K*N/2 + 1)`
       (true shape `3 + K*N/2`, NOT printed `3 + K*N`). The resulting posterior mean ratio
       `E_true / E_pub` equals `(2 + K*N) / (2 + K*N/2) > 1` (exact `5570 / 2787 ≈ 1.9986`
       at BIOCARD `K = 11, N = 253`).
    3. **Supplement S2 Erratum 5 Audit (line 759)**: omitting the square root on
       `det(V_γ⁻¹)` introduces a spurious factor `λ^{-d/2}` per biomarker under scaling
       `V_γ = λ V_0` (`λ > 0, d > 0`). -/
theorem solution_conjugate_posterior_updates_and_mcmc_errata :
    (∀ (J : ℕ) (σr2 σo2 ω : ℝ) (r : Fin J → ℝ), 0 < σr2 → 0 < σo2 →
      let vStar := omegaPostVar σr2 σo2 (J : ℝ)
      let μStar := omegaPostMean σr2 σo2 (J : ℝ) (∑ j : Fin J, r j)
      0 < vStar ∧
      ω ^ 2 / (2 * σr2) + (∑ j : Fin J, (r j - ω) ^ 2) / (2 * σo2) =
        (ω - μStar) ^ 2 / (2 * vStar) +
          ((∑ j : Fin J, (r j) ^ 2) / (2 * σo2) - μStar ^ 2 / (2 * vStar))) ∧
    (∀ (v α0 K N : ℝ), 0 < v →
      v ^ (-(α0 + 1)) * v ^ (-(K * N / 2)) = v ^ (-((α0 + K * N / 2) + 1))) ∧
    (∀ (K N β : ℝ), 0 < K → 0 < N → 0 < β →
      invGammaMean (sigmaRndPostShapeTrue K N) β /
          invGammaMean (sigmaRndPostShapePub K N) β =
        (2 + K * N) / (2 + K * N / 2) ∧
      1 < invGammaMean (sigmaRndPostShapeTrue K N) β /
          invGammaMean (sigmaRndPostShapePub K N) β) ∧
    (invGammaMean (sigmaRndPostShapeTrue 11 253) (1 / 2) /
        invGammaMean (sigmaRndPostShapePub 11 253) (1 / 2) = 5570 / 2787) ∧
    (∀ (lam d : ℝ), 0 < lam →
      lam ^ (-d) / lam ^ (-d / 2) = lam ^ (-d / 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro J σr2 σo2 ω r hsr hso
    dsimp only
    set Sr := ∑ j : Fin J, r j
    set Sr2 := ∑ j : Fin J, (r j) ^ 2
    set prec := 1 / σr2 + (J : ℝ) / σo2
    have hprec : 0 < prec := by positivity
    have hv : 0 < omegaPostVar σr2 σo2 (J : ℝ) := inv_pos.mpr hprec
    refine ⟨hv, ?_⟩
    have hsum_exp : ∑ j : Fin J, (r j - ω) ^ 2 = Sr2 - 2 * ω * Sr + (J : ℝ) * ω ^ 2 := by
      have h1 : ∀ j : Fin J, (r j - ω) ^ 2 = (r j) ^ 2 + (-2 * ω * r j + ω ^ 2) := by
        intro j; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      change Sr2 + (-2 * ω * Sr + (J : ℝ) * ω ^ 2) = Sr2 - 2 * ω * Sr + (J : ℝ) * ω ^ 2
      ring
    rw [hsum_exp]
    unfold omegaPostVar omegaPostMean
    have hsrne : σr2 ≠ 0 := ne_of_gt hsr
    have hsone : σo2 ≠ 0 := ne_of_gt hso
    have hpne : prec ≠ 0 := ne_of_gt hprec
    change ω ^ 2 / (2 * σr2) + (Sr2 - 2 * ω * Sr + (J : ℝ) * ω ^ 2) / (2 * σo2) =
      (ω - Sr / σo2 / prec) ^ 2 / (2 * prec⁻¹) +
        (Sr2 / (2 * σo2) - (Sr / σo2 / prec) ^ 2 / (2 * prec⁻¹))
    field_simp [hsrne, hsone, hpne]
    unfold prec
    field_simp [hsrne, hsone]
    ring
  · intro v α0 K N hv
    rw [← Real.rpow_add hv]
    congr 1
    ring
  · intro K N β hK hN hβ
    unfold invGammaMean sigmaRndPostShapeTrue sigmaRndPostShapePub
    have h1 : 0 < 2 + K * N / 2 := by positivity
    have h2 : 0 < 2 + K * N := by positivity
    have hβne : β ≠ 0 := ne_of_gt hβ
    have h1ne : 3 + K * N / 2 - 1 ≠ 0 := by linarith
    have h2ne : 3 + K * N - 1 ≠ 0 := by linarith
    have h1eq : 3 + K * N / 2 - 1 = 2 + K * N / 2 := by ring
    have h2eq : 3 + K * N - 1 = 2 + K * N := by ring
    have heq : (β / (3 + K * N / 2 - 1)) / (β / (3 + K * N - 1)) =
        (2 + K * N) / (2 + K * N / 2) := by
      rw [h1eq, h2eq]
      have h1' : 2 + K * N / 2 ≠ 0 := ne_of_gt h1
      have h2' : 2 + K * N ≠ 0 := ne_of_gt h2
      field_simp [hβne, h1', h2']
    refine ⟨heq, ?_⟩
    rw [heq, one_lt_div h1]
    nlinarith
  · unfold invGammaMean sigmaRndPostShapeTrue sigmaRndPostShapePub
    norm_num
  · intro lam d hlam
    rw [← Real.rpow_sub hlam]
    congr 1
    ring

/-- **Theorem 6 (Beta KDE Unimodality, Strict Variance Monotonicity & Supplement S1
    Raw-Age Erratum)**:
    1. For `ν > 0` and `s ∈ (0, 1)`, `betaKernelUnnorm ν s` has exact derivative
       `ν (s - u) u^{ν s - 1} (1 - u)^{ν(1-s) - 1}` on `(0, 1)` and attains its UNIQUE strict
       global maximum on `(0, 1)` at `u = s`.
    2. For all `s ∈ [0, 1]`, `betaKdeVar ν s` is STRICTLY DECREASING in `ν > 0`.
    3. **Supplement S1 Erratum 6 Audit (line 665)**: passing raw age `t > 1 + 1 / ν` directly
       into `β(t) = ν (1 - t) + 1` makes `β(t) < 0` (at BIOCARD `t = 60, ν = 10`: `β(60) = -589`),
       violating the Beta domain `β > 0`; rescaling `s = t / 120 ∈ (0, 1)` restores `α > 1, β > 1`. -/
theorem solution_beta_kde_mode_and_scale_erratum :
    (∀ ν s : ℝ, 0 < ν → 0 < s → s < 1 →
      (∀ u : ℝ, 0 < u → u < 1 →
        HasDerivAt (betaKernelUnnorm ν s)
          (ν * (s - u) * u ^ (ν * s - 1) * (1 - u) ^ (ν * (1 - s) - 1)) u) ∧
      (∀ u : ℝ, 0 < u → u < 1 → u ≠ s →
        betaKernelUnnorm ν s u < betaKernelUnnorm ν s s)) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      StrictAntiOn (fun ν => betaKdeVar ν s) (Set.Ioi 0)) ∧
    (∀ ν t : ℝ, 0 < ν → 1 + 1 / ν < t → betaKdeBeta ν t < 0) ∧
    (betaKdeBeta 10 60 = -589 ∧
      ∀ ν t : ℝ, 0 < ν → 0 < t → t < 120 →
        1 < betaKdeAlpha ν (t / 120) ∧ 1 < betaKdeBeta ν (t / 120)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ν s hν hs0 hs1
    have hderiv : ∀ u : ℝ, 0 < u → u < 1 →
        HasDerivAt (betaKernelUnnorm ν s)
          (ν * (s - u) * u ^ (ν * s - 1) * (1 - u) ^ (ν * (1 - s) - 1)) u := by
      intro u hu0 hu1
      unfold betaKernelUnnorm
      have h1 : HasDerivAt (fun x : ℝ => x ^ (ν * s)) ((ν * s) * u ^ (ν * s - 1)) u := by
        simpa using Real.hasDerivAt_rpow_const (p := ν * s) (Or.inl (ne_of_gt hu0))
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := hasDerivAt_const_sub 1 u
      have hr : HasDerivAt (fun y : ℝ => y ^ (ν * (1 - s)))
          ((ν * (1 - s)) * (1 - u) ^ (ν * (1 - s) - 1)) (1 - u) := by
        simpa using Real.hasDerivAt_rpow_const (p := ν * (1 - s))
          (Or.inl (ne_of_gt (by linarith : 0 < 1 - u)))
      have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (ν * (1 - s)))
          ((ν * (1 - s)) * (1 - u) ^ (ν * (1 - s) - 1) * (-1)) u :=
        hr.comp u hsub
      have hmul := h1.mul h2
      refine hmul.congr_deriv ?_
      have hsplit1 : u ^ (ν * s) = u ^ (ν * s - 1) * u := by
        rw [← Real.rpow_add_one (ne_of_gt hu0)]
        congr 1; ring
      have hsplit2 : (1 - u) ^ (ν * (1 - s)) = (1 - u) ^ (ν * (1 - s) - 1) * (1 - u) := by
        rw [← Real.rpow_add_one (ne_of_gt (by linarith : 0 < 1 - u))]
        congr 1; ring
      rw [hsplit1, hsplit2]
      ring
    refine ⟨hderiv, ?_⟩
    intro u hu0 hu1 hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcont : ContinuousOn (betaKernelUnnorm ν s) (Set.Icc u s) :=
        fun x hx => (hderiv x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
      have hmvt := exists_hasDerivAt_eq_slope (betaKernelUnnorm ν s) _ hlt hcont
        (fun x hx => hderiv x (by linarith [hx.1]) (by linarith [hx.2]))
      rcases hmvt with ⟨ξ, ⟨hξ1, hξ2⟩, hξeq⟩
      have hξ0 : 0 < ξ := by linarith
      have hξ1' : 0 < 1 - ξ := by linarith
      have hpos : 0 < ν * (s - ξ) * ξ ^ (ν * s - 1) * (1 - ξ) ^ (ν * (1 - s) - 1) := by
        have ha : 0 < ν * (s - ξ) := mul_pos hν (by linarith)
        have hb : 0 < ξ ^ (ν * s - 1) := Real.rpow_pos_of_pos hξ0 _
        have hc : 0 < (1 - ξ) ^ (ν * (1 - s) - 1) := Real.rpow_pos_of_pos hξ1' _
        exact mul_pos (mul_pos ha hb) hc
      rw [hξeq, div_pos_iff_of_pos_right (by linarith)] at hpos
      linarith
    · have hcont : ContinuousOn (betaKernelUnnorm ν s) (Set.Icc s u) :=
        fun x hx => (hderiv x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
      have hmvt := exists_hasDerivAt_eq_slope (betaKernelUnnorm ν s) _ hgt hcont
        (fun x hx => hderiv x (by linarith [hx.1]) (by linarith [hx.2]))
      rcases hmvt with ⟨ξ, ⟨hξ1, hξ2⟩, hξeq⟩
      have hξ0 : 0 < ξ := by linarith
      have hξ1' : 0 < 1 - ξ := by linarith
      have hneg : ν * (s - ξ) * ξ ^ (ν * s - 1) * (1 - ξ) ^ (ν * (1 - s) - 1) < 0 := by
        have ha : ν * (s - ξ) < 0 := mul_neg_of_pos_of_neg hν (by linarith)
        have hb : 0 < ξ ^ (ν * s - 1) := Real.rpow_pos_of_pos hξ0 _
        have hc : 0 < (1 - ξ) ^ (ν * (1 - s) - 1) := Real.rpow_pos_of_pos hξ1' _
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha hb) hc
      rw [hξeq, div_neg_iff] at hneg
      rcases hneg with ⟨_, hbad⟩ | ⟨hnum, _⟩
      · linarith
      · linarith
  · intro s hs0 hs1
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · intro x hx
      exact (betaKdeVar_hasDerivAt hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hd := (betaKdeVar_hasDerivAt (s := s) hx).deriv
      rw [hd]
      set a := s * (1 - s)
      have ha0 : 0 ≤ a := mul_nonneg hs0 (by linarith)
      have ha14 : a ≤ 1 / 4 := by
        have : (s - 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
        unfold a; linarith
      have hnum_pos : 0 < a * x ^ 3 + 2 * (1 - a) * x ^ 2 + 6 * (1 - 2 * a) * x + 2 := by
        have hx0 : 0 < x := hx
        have h1 : 0 ≤ a * x ^ 3 := by positivity
        have h2 : 0 ≤ 2 * (1 - a) * x ^ 2 := by nlinarith
        have h3 : 0 ≤ 6 * (1 - 2 * a) * x := by nlinarith
        linarith
      have hden_pos : 0 < (x + 2) ^ 3 * (x + 3) ^ 2 := by
        have hx0 : 0 < x := hx
        positivity
      exact div_neg_of_neg_of_pos (by linarith) hden_pos
  · intro ν t hν ht
    unfold betaKdeBeta
    have hmul : ν * (1 + 1 / ν) < ν * t := mul_lt_mul_of_pos_left ht hν
    have hsimp : ν * (1 + 1 / ν) = ν + 1 := by field_simp [ne_of_gt hν]
    linarith
  · refine ⟨by unfold betaKdeBeta; norm_num, ?_⟩
    intro ν t hν ht0 ht120
    unfold betaKdeAlpha betaKdeBeta
    constructor
    · have : 0 < ν * (t / 120) := mul_pos hν (div_pos ht0 (by norm_num))
      linarith
    · have : 0 < ν * (1 - t / 120) := mul_pos hν (by linarith)
      linarith

/-- **Theorem 7 (Biomarker Standardization Invariance & Logistic vs. Asymmetric Benchmark
    S-Curves, Sections 3.3 & 4.1)**:
    1. Standardization `standardizeCurve` maps `0 ↦ 0`, `120 ↦ 1`, and is strictly invariant
       under positive affine rescalings `f ↦ a f + b` (`a > 0`).
    2. For `fLogit c s h` (`s > 0, h > 0`), `f' > 0`, `f''(t)` changes sign uniquely at `t = c`,
       and `fLogit c s h c = h / 2` (symmetric inflection = 50% threshold); for `(70, 5, 2)`,
       more than `98%` of total progression lies in `[30, 90]`.
    3. For the generalized asymmetric piecewise-cubic curve `fAsymGen L c U h` (`L < c < U, h > 0`),
       the left and right cubic branches match in value `h (c - L) / (U - L)` and first derivative
       `3 h / (U - L)` at `t = c` (`C¹` smoothness), while the second derivative jumps from
       `+6 h / ((c - L)(U - L)) > 0` to `-6 h / ((U - c)(U - L)) < 0` (unique inflection at `c`).
    4. For `fAsymPaper` (`L = 30, c = 75, U = 90, h = 2`), `fAsymPaper 75 = 3/2` (75% height),
       peak slope `= 1/10`, and `fAsymPaper (693 / 10) < 1 < fAsymPaper (6932 / 100)`, proving
       the 50% threshold lies in `(69.3, 69.32)`, separated by `> 5.68` years from the inflection
       point `t* = 75`. -/
theorem solution_benchmark_curves_and_standardization :
    (∀ (f : ℝ → ℝ) (a b t : ℝ), f 0 < f 120 → 0 < a →
      standardizeCurve f 0 = 0 ∧
      standardizeCurve f 120 = 1 ∧
      standardizeCurve (fun x => a * f x + b) t = standardizeCurve f t) ∧
    (∀ (c s h t : ℝ), 0 < s → 0 < h →
      fLogit c s h c = h / 2 ∧
      HasDerivAt (fLogit c s h)
        ((h / s) * Real.exp (-(t - c) / s) / (1 + Real.exp (-(t - c) / s)) ^ 2) t ∧
      0 < (h / s) * Real.exp (-(t - c) / s) / (1 + Real.exp (-(t - c) / s)) ^ 2 ∧
      HasDerivAt
        (fun x => (h / s) * Real.exp (-(x - c) / s) / (1 + Real.exp (-(x - c) / s)) ^ 2)
        ((h / s ^ 2) * Real.exp (-(t - c) / s) * (Real.exp (-(t - c) / s) - 1) /
          (1 + Real.exp (-(t - c) / s)) ^ 3) t ∧
      (t < c → 0 < (h / s ^ 2) * Real.exp (-(t - c) / s) * (Real.exp (-(t - c) / s) - 1) /
          (1 + Real.exp (-(t - c) / s)) ^ 3) ∧
      (c < t → (h / s ^ 2) * Real.exp (-(t - c) / s) * (Real.exp (-(t - c) / s) - 1) /
          (1 + Real.exp (-(t - c) / s)) ^ 3 < 0)) ∧
    ((98 : ℝ) / 100 < (fLogit 70 5 2 90 - fLogit 70 5 2 30) / 2) ∧
    (∀ (L c U h : ℝ), L < c → c < U → 0 < h →
      let fL := fun t : ℝ => h * (t - L) ^ 3 / ((c - L) ^ 2 * (U - L))
      let fR := fun t : ℝ => h * (1 - (U - t) ^ 3 / ((U - c) ^ 2 * (U - L)))
      fL c = h * (c - L) / (U - L) ∧
      fR c = h * (c - L) / (U - L) ∧
      HasDerivAt fL (3 * h / (U - L)) c ∧
      HasDerivAt fR (3 * h / (U - L)) c ∧
      (∀ t : ℝ, L < t → t < c →
        HasDerivAt (fun x => 3 * h * (x - L) ^ 2 / ((c - L) ^ 2 * (U - L)))
          (6 * h * (t - L) / ((c - L) ^ 2 * (U - L))) t ∧
        0 < 6 * h * (t - L) / ((c - L) ^ 2 * (U - L))) ∧
      (∀ t : ℝ, c < t → t < U →
        HasDerivAt (fun x => 3 * h * (U - x) ^ 2 / ((U - c) ^ 2 * (U - L)))
          (-(6 * h * (U - t) / ((U - c) ^ 2 * (U - L)))) t ∧
        -(6 * h * (U - t) / ((U - c) ^ 2 * (U - L))) < 0)) ∧
    (fAsymPaper 75 = 3 / 2 ∧
      (3 * (2 : ℝ)) / (90 - 30) = 1 / 10 ∧
      fAsymPaper (693 / 10) < 1 ∧
      1 < fAsymPaper (6932 / 100)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f a b t hlt ha
    unfold standardizeCurve
    have hden : f 120 - f 0 ≠ 0 := ne_of_gt (by linarith)
    have hane : a ≠ 0 := ne_of_gt ha
    refine ⟨by simp, by rw [div_self hden], ?_⟩
    have hnum : a * f t + b - (a * f 0 + b) = a * (f t - f 0) := by ring
    have hden' : a * f 120 + b - (a * f 0 + b) = a * (f 120 - f 0) := by ring
    rw [hnum, hden', mul_div_mul_left _ _ hane]
  · intro c s h t hs hh
    refine ⟨?_, fLogit_hasDerivAt hs t, ?_, fLogit_deriv_hasDerivAt hs t, ?_, ?_⟩
    · unfold fLogit; norm_num
    · have hexp : 0 < Real.exp (-(t - c) / s) := Real.exp_pos _
      positivity
    · intro htc
      have hu : 0 < -(t - c) / s := div_pos (by linarith) hs
      have hexp1 : 1 < Real.exp (-(t - c) / s) := Real.one_lt_exp_iff.mpr hu
      have hexp : 0 < Real.exp (-(t - c) / s) := Real.exp_pos _
      have hnum : 0 < (h / s ^ 2) * Real.exp (-(t - c) / s) * (Real.exp (-(t - c) / s) - 1) := by
        have ha : 0 < h / s ^ 2 := div_pos hh (sq_pos_of_pos hs)
        exact mul_pos (mul_pos ha hexp) (by linarith)
      exact div_pos hnum (by positivity)
    · intro hct
      have hu : -(t - c) / s < 0 := div_neg_of_neg_of_pos (by linarith) hs
      have hexp1 : Real.exp (-(t - c) / s) < 1 := Real.exp_lt_one_iff.mpr hu
      have hexp : 0 < Real.exp (-(t - c) / s) := Real.exp_pos _
      have hnum : (h / s ^ 2) * Real.exp (-(t - c) / s) * (Real.exp (-(t - c) / s) - 1) < 0 := by
        have ha : 0 < h / s ^ 2 := div_pos hh (sq_pos_of_pos hs)
        exact mul_neg_of_pos_of_neg (mul_pos ha hexp) (by linarith)
      exact div_neg_of_neg_of_pos hnum (by positivity)
  · unfold fLogit
    have h_e4 : (54 : ℝ) < Real.exp 4 := by
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hpow : (2.7182818283 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      have hexp4 : (Real.exp 1) ^ (4 : ℕ) = Real.exp 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp4] at hpow
      norm_num at hpow
      linarith
    have h_e8 : (2916 : ℝ) < Real.exp 8 := by
      have hexp8 : Real.exp 8 = (Real.exp 4) ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [hexp8]
      nlinarith
    have h_em4 : Real.exp (-4 : ℝ) = (Real.exp 4)⁻¹ := Real.exp_neg 4
    have h1 : (-(90 - 70 : ℝ) / 5) = -4 := by norm_num
    have h2 : (-(30 - 70 : ℝ) / 5) = 8 := by norm_num
    rw [h1, h2, h_em4]
    have hterm1 : (54 : ℝ) / 55 < 1 / (1 + (Real.exp 4)⁻¹) := by
      have he4_pos : 0 < Real.exp 4 := by linarith
      have hden : 0 < 1 + (Real.exp 4)⁻¹ := by positivity
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 55) hden]
      have hinv : (Real.exp 4)⁻¹ < 1 / 54 := by
        rw [inv_eq_one_div]
        exact div_lt_div_of_pos_left (by norm_num) (by norm_num) h_e4
      linarith
    have hterm2 : 1 / (1 + Real.exp 8) < 1 / 2917 := by
      exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    have hcancel : (2 / (1 + (Real.exp 4)⁻¹) - 2 / (1 + Real.exp 8)) / 2 =
        1 / (1 + (Real.exp 4)⁻¹) - 1 / (1 + Real.exp 8) := by ring
    rw [hcancel]
    linarith
  · intro L c U h hLc hcU hh
    dsimp only
    have hcL : c - L ≠ 0 := ne_of_gt (by linarith)
    have hUc : U - c ≠ 0 := ne_of_gt (by linarith)
    have hUL : U - L ≠ 0 := ne_of_gt (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hcL, hUL]
    · field_simp [hUc, hUL]; ring
    · have h2 := (((hasDerivAt_sub_const L c).pow 3).const_mul h).div_const ((c - L) ^ 2 * (U - L))
      refine h2.congr_deriv ?_
      field_simp [hcL, hUL]
      ring
    · have h2 := ((hasDerivAt_const c (1 : ℝ)).sub
        (((hasDerivAt_const_sub U c).pow 3).div_const ((U - c) ^ 2 * (U - L)))).const_mul h
      refine h2.congr_deriv ?_
      field_simp [hUc, hUL]
      ring
    · intro t htL htc
      refine ⟨?_, div_pos (mul_pos (mul_pos (by norm_num) hh) (by linarith))
        (mul_pos (sq_pos_of_pos (by linarith)) (by linarith))⟩
      have h2 := (((hasDerivAt_sub_const L t).pow 2).const_mul (3 * h)).div_const
        ((c - L) ^ 2 * (U - L))
      exact h2.congr_deriv (by ring)
    · intro t hct htU
      refine ⟨?_, neg_lt_zero.mpr (div_pos (mul_pos (mul_pos (by norm_num) hh) (by linarith))
        (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)))⟩
      have h2 := (((hasDerivAt_const_sub U t).pow 2).const_mul (3 * h)).div_const
        ((U - c) ^ 2 * (U - L))
      exact h2.congr_deriv (by ring)
  · unfold fAsymPaper fAsymGen
    norm_num

end

end BioProblems.AlzheimerBiomarkerShapeSpline
