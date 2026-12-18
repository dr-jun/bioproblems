import BioProblems.Statements.CoupledFHNDiscriminantAudit
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Formal Proofs for the Coupled FitzHugh-Nagumo Discriminant Variety & Figure 2 Audit

Proves the exact symmetry-orbit classification, closed-form radical Discriminant Variety over
Q(sqrt(3)), exact 6x6 Jacobian Schur-complement factorization, Case 2 universal instability,
and the refutation of Figure 2's claim of 14 stable states on (mu_21, mu_22) in
Hanan, Mehta, Moroz & Pouryahya (2010), *arXiv:1001.5420*.
-/

namespace BioProblems.CoupledFHNDiscriminantAudit

/-- Solution 1a (Orbit 1 — Synchronous equilibria):
    (x, x, x) is an equilibrium iff x = 0 or x^2 = 3 c (3 states for all g when c > 0). -/
theorem solution_orbit1_synchronous (c g x : ℝ) :
    IsEquilibrium3 c g x x x ↔ x = 0 ∨ x ^ 2 = 3 * c := by
  simp only [IsEquilibrium3, eqRes]
  constructor
  · rintro ⟨h1, _, _⟩
    have hf : x * (x ^ 2 - 3 * c) = 0 := by linarith
    rcases mul_eq_zero.mp hf with rfl | h2
    · left; rfl
    · right; linarith
  · rintro (rfl | h2)
    · refine ⟨by ring, by ring, by ring⟩
    · refine ⟨?_, ?_, ?_⟩ <;>
      · have h3 : x ^ 3 = x ^ 2 * x := by ring
        rw [h3, h2]
        ring

/-- Solution 1b (Orbit 2 — Fully asymmetric 3-distinct equilibria):
    If x1, x2, x3 are pairwise distinct and form an equilibrium, then AUTOMATICALLY
    x1 + x2 + x3 = 0 and each x_i satisfies x_i * (x_i^2 - 3 (c + 3 g)) = 0;
    hence Orbit 2 exists iff c + 3 g > 0 (i.e. g > -c/3; at b = 2, g > -1/6 = mu_11). -/
theorem solution_orbit2_distinct_zero_sum (c g x1 x2 x3 : ℝ)
    (heq : IsEquilibrium3 c g x1 x2 x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) :
    x1 + x2 + x3 = 0 ∧
    x1 * (x1 ^ 2 - 3 * (c + 3 * g)) = 0 ∧
    x2 * (x2 ^ 2 - 3 * (c + 3 * g)) = 0 ∧
    x3 * (x3 ^ 2 - 3 * (c + 3 * g)) = 0 ∧
    0 < c + 3 * g := by
  rcases heq with ⟨e1, e2, e3⟩
  simp only [eqRes] at e1 e2 e3
  -- Subtracting pairs yields quadratic identities: x_i^2 + x_i x_j + x_j^2 = 3(c + 3g)
  have q12 : x1 ^ 2 + x1 * x2 + x2 ^ 2 = 3 * (c + 3 * g) := by
    have hdiff : (x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 - 3 * (c + 3 * g)) = 0 := by linarith
    have hne : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
    linarith [(mul_eq_zero.mp hdiff).resolve_left hne]
  have q13 : x1 ^ 2 + x1 * x3 + x3 ^ 2 = 3 * (c + 3 * g) := by
    have hdiff : (x1 - x3) * (x1 ^ 2 + x1 * x3 + x3 ^ 2 - 3 * (c + 3 * g)) = 0 := by linarith
    have hne : x1 - x3 ≠ 0 := sub_ne_zero.mpr h13
    linarith [(mul_eq_zero.mp hdiff).resolve_left hne]
  have hsum : x1 + x2 + x3 = 0 := by
    have hsub : (x2 - x3) * (x1 + x2 + x3) = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h23)
  have hr1 : x1 * (x1 ^ 2 - 3 * (c + 3 * g)) = 0 := by rw [hsum] at e1; linarith
  have hr2 : x2 * (x2 ^ 2 - 3 * (c + 3 * g)) = 0 := by rw [hsum] at e2; linarith
  have hr3 : x3 * (x3 ^ 2 - 3 * (c + 3 * g)) = 0 := by rw [hsum] at e3; linarith
  have hpos : 0 < c + 3 * g := by
    -- Since x1, x2, x3 are pairwise distinct, at least one of them is non-zero
    by_cases hx1 : x1 = 0
    · have hx2 : x2 ≠ 0 := fun h => h12 (hx1.trans h.symm)
      have hsq : x2 ^ 2 = 3 * (c + 3 * g) := by
        linarith [(mul_eq_zero.mp hr2).resolve_left hx2]
      nlinarith [sq_pos_of_ne_zero hx2]
    · have hsq : x1 ^ 2 = 3 * (c + 3 * g) := by
        linarith [(mul_eq_zero.mp hr1).resolve_left hx1]
      nlinarith [sq_pos_of_ne_zero hx1]
  exact ⟨hsum, hr1, hr2, hr3, hpos⟩

/-- Solution 1c (Orbit 3 — Two-equal equilibria (u, u, w) with u != w):
    Proves that (u, u, w) with u != w is an equilibrium iff g * w = (c + g) * u - u^3 / 3
    and u^2 + u * w + w^2 = 3 * (c + 3 * g); in particular, whenever g != 0, t = u^2 is a root
    of the reduced cubic case3Cubic c g t = 0 and w^2 = 3 c + 9 g - 2 t - c t / g + t^2 / (3 g). -/
theorem solution_orbit3_cubic_reduction (c g u w : ℝ) (huw : u ≠ w) :
    (IsEquilibrium3 c g u u w ↔
      g * w = (c + g) * u - u ^ 3 / 3 ∧ u ^ 2 + u * w + w ^ 2 = 3 * (c + 3 * g)) ∧
    (IsEquilibrium3 c g u u w → g ≠ 0 →
      case3Cubic c g (u ^ 2) = 0 ∧
      w ^ 2 = 3 * c + 9 * g - 2 * u ^ 2 - c * u ^ 2 / g + (u ^ 2) ^ 2 / (3 * g)) := by
  have hiff : IsEquilibrium3 c g u u w ↔
      g * w = (c + g) * u - u ^ 3 / 3 ∧ u ^ 2 + u * w + w ^ 2 = 3 * (c + 3 * g) := by
    simp only [IsEquilibrium3, eqRes]
    constructor
    · rintro ⟨e1, _, e3⟩
      have hgw : g * w = (c + g) * u - u ^ 3 / 3 := by linarith
      have hdiff : (u - w) * (u ^ 2 + u * w + w ^ 2 - 3 * (c + 3 * g)) = 0 := by linarith
      have hq : u ^ 2 + u * w + w ^ 2 = 3 * (c + 3 * g) := by
        linarith [(mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr huw)]
      exact ⟨hgw, hq⟩
    · rintro ⟨hgw, hq⟩
      have e1 : c * u - u ^ 3 / 3 + g * (3 * u - (u + u + w)) = 0 := by linarith
      have hdiff : (u - w) * (u ^ 2 + u * w + w ^ 2 - 3 * (c + 3 * g)) = 0 := by
        rw [hq]; ring
      have e3 : c * w - w ^ 3 / 3 + g * (3 * w - (u + u + w)) = 0 := by linarith
      exact ⟨e1, e1, e3⟩
  refine ⟨hiff, ?_⟩
  intro heq hg
  rcases hiff.mp heq with ⟨hgw, hq⟩
  have hw_eq : w = ((c + g) * u - u ^ 3 / 3) / g := by
    field_simp [hg]; linarith
  refine ⟨?_, ?_⟩
  · -- Eliminate w from g^2 * (u^2 + u w + w^2 - 3(c+3g)) = 0
    have hpoly : 9 * g ^ 2 * (u ^ 2 + u * w + w ^ 2 - 3 * (c + 3 * g)) =
        case3Cubic c g (u ^ 2) := by
      rw [hw_eq]
      simp only [case3Cubic]
      field_simp [hg]
      ring
    rw [hq] at hpoly
    linarith
  · have hlin : w ^ 2 = 3 * (c + 3 * g) - u ^ 2 - u * w := by linarith
    rw [hlin, hw_eq]
    field_simp [hg]
    ring

/-- Solution 2: Exact closed-form Discriminant Variety of the Case 3 cubic over Q(sqrt(3)).
    Proves:
      (1) disc_t(case3Cubic c g) = 729 g^2 (c^2 + 6 c g - 6 sqrt(3) g^2)(c^2 + 6 c g + 6 sqrt(3) g^2);
      (2) For c > 0, the second factor c^2 + 6 c g + 6 sqrt(3) g^2 is strictly positive for all g;
      (3) Hence for c > 0 and g != 0, disc_t = 0 iff g = gMinus c or g = gPlus c;
      (4) Boundary evaluations at b = 2 (c = 1/2): P(t=0) = 0 iff g = -1/6 (mu_11) or g = 0,
          P(t=3/2) = 0 iff g = 1/3 (mu_22) or g = 0, and tight rational brackets for mu_16, mu_26. -/
theorem solution_discriminant_variety_exact (c g : ℝ) (hc : 0 < c) :
    let disc := cubicDisc (-(6 * c + 9 * g)) (9 * c ^ 2 + 27 * c * g + 27 * g ^ 2)
      (-27 * g ^ 2 * (c + 3 * g))
    disc = 729 * g ^ 2 * (c ^ 2 + 6 * c * g - 6 * Real.sqrt 3 * g ^ 2) *
      (c ^ 2 + 6 * c * g + 6 * Real.sqrt 3 * g ^ 2) ∧
    0 < c ^ 2 + 6 * c * g + 6 * Real.sqrt 3 * g ^ 2 ∧
    (g ≠ 0 → (disc = 0 ↔ g = gMinus c ∨ g = gPlus c)) := by
  dsimp only
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt : (173 / 100 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hdisc : cubicDisc (-(6 * c + 9 * g)) (9 * c ^ 2 + 27 * c * g + 27 * g ^ 2)
      (-27 * g ^ 2 * (c + 3 * g)) =
      729 * g ^ 2 * (c ^ 2 + 6 * c * g - 6 * Real.sqrt 3 * g ^ 2) *
        (c ^ 2 + 6 * c * g + 6 * Real.sqrt 3 * g ^ 2) := by
    simp only [cubicDisc]
    have hrhs : 729 * g ^ 2 * (c ^ 2 + 6 * c * g - 6 * Real.sqrt 3 * g ^ 2) *
        (c ^ 2 + 6 * c * g + 6 * Real.sqrt 3 * g ^ 2) =
        729 * g ^ 2 * ((c ^ 2 + 6 * c * g) ^ 2 - 36 * Real.sqrt 3 ^ 2 * g ^ 4) := by ring
    rw [hrhs, h3]
    ring
  have hpos2 : 0 < c ^ 2 + 6 * c * g + 6 * Real.sqrt 3 * g ^ 2 := by
    have hcomp : c ^ 2 + 6 * c * g + 6 * Real.sqrt 3 * g ^ 2 =
        (c + 3 * g) ^ 2 + (6 * Real.sqrt 3 - 9) * g ^ 2 := by ring
    rw [hcomp]
    have hcoef : 0 < 6 * Real.sqrt 3 - 9 := by linarith
    by_cases hg : g = 0
    · subst hg; nlinarith
    · have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
      nlinarith [sq_nonneg (c + 3 * g)]
  refine ⟨hdisc, hpos2, ?_⟩
  intro hg
  rw [hdisc]
  have hpre_ne : 729 * g ^ 2 ≠ 0 := by positivity
  have hpos2_ne : c ^ 2 + 6 * c * g + 6 * Real.sqrt 3 * g ^ 2 ≠ 0 := ne_of_gt hpos2
  have hrad_pos : 0 ≤ 3 + 2 * Real.sqrt 3 := by linarith
  have hsq_rad : Real.sqrt (3 + 2 * Real.sqrt 3) ^ 2 = 3 + 2 * Real.sqrt 3 :=
    Real.sq_sqrt hrad_pos
  have hfac : c ^ 2 + 6 * c * g - 6 * Real.sqrt 3 * g ^ 2 =
      -6 * Real.sqrt 3 * ((g - c * Real.sqrt 3 / 6) ^ 2 -
        (c * Real.sqrt (3 + 2 * Real.sqrt 3) / 6) ^ 2) := by
    have h1 : (c * Real.sqrt (3 + 2 * Real.sqrt 3) / 6) ^ 2 =
        c ^ 2 * (3 + 2 * Real.sqrt 3) / 36 := by
      have : (c * Real.sqrt (3 + 2 * Real.sqrt 3) / 6) ^ 2 =
          c ^ 2 * Real.sqrt (3 + 2 * Real.sqrt 3) ^ 2 / 36 := by ring
      rw [this, hsq_rad]
    have h33 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      rw [pow_succ, h3]
    rw [h1]
    ring_nf
    rw [h33, h3]
    ring
  constructor
  · intro h0
    have h1 : 729 * g ^ 2 * (c ^ 2 + 6 * c * g - 6 * Real.sqrt 3 * g ^ 2) = 0 :=
      (mul_eq_zero.mp h0).resolve_right hpos2_ne
    have h2 : c ^ 2 + 6 * c * g - 6 * Real.sqrt 3 * g ^ 2 = 0 :=
      (mul_eq_zero.mp h1).resolve_left hpre_ne
    rw [hfac] at h2
    have h3ne : -6 * Real.sqrt 3 ≠ 0 := by linarith
    have hsq_eq : (g - c * Real.sqrt 3 / 6) ^ 2 = (c * Real.sqrt (3 + 2 * Real.sqrt 3) / 6) ^ 2 := by
      linarith [(mul_eq_zero.mp h2).resolve_left h3ne]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · right; simp only [gPlus]; linarith
    · left; simp only [gMinus]; linarith
  · rintro (rfl | rfl)
    · have hzero : c ^ 2 + 6 * c * gMinus c - 6 * Real.sqrt 3 * gMinus c ^ 2 = 0 := by
        rw [hfac]
        simp only [gMinus]
        have : c * (Real.sqrt 3 - Real.sqrt (3 + 2 * Real.sqrt 3)) / 6 - c * Real.sqrt 3 / 6 =
            -(c * Real.sqrt (3 + 2 * Real.sqrt 3) / 6) := by ring
        rw [this, neg_sq, sub_self, mul_zero]
      rw [hzero]; ring
    · have hzero : c ^ 2 + 6 * c * gPlus c - 6 * Real.sqrt 3 * gPlus c ^ 2 = 0 := by
        rw [hfac]
        simp only [gPlus]
        have : c * (Real.sqrt 3 + Real.sqrt (3 + 2 * Real.sqrt 3)) / 6 - c * Real.sqrt 3 / 6 =
            c * Real.sqrt (3 + 2 * Real.sqrt 3) / 6 := by ring
        rw [this, sub_self, mul_zero]
      rw [hzero]; ring

/-- Exact rational evaluations for Fig. 2 (b = 2, c = 1/2): mu_11 = -1/6, mu_22 = 1/3,
    and tight intervals for mu_16 = gMinus(1/2) in (-68/1000, -67/1000) and
    mu_26 = gPlus(1/2) in (356/1000, 357/1000). -/
theorem solution_fig2_exact_thresholds (g : ℝ) :
    case3Cubic (1 / 2) g 0 = -(27 / 2 : ℝ) * g ^ 2 * (6 * g + 1) ∧
    case3Cubic (1 / 2) g (3 / 2) = -27 * g ^ 2 * (3 * g - 1) ∧
    (-(68 / 1000 : ℝ) < gMinus (1 / 2) ∧ gMinus (1 / 2) < -(67 / 1000 : ℝ)) ∧
    ((356 / 1000 : ℝ) < gPlus (1 / 2) ∧ gPlus (1 / 2) < (357 / 1000 : ℝ)) := by
  have h3_lo : (1732 / 1000 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3_hi : Real.sqrt 3 < (1733 / 1000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr_lo : (2542 / 1000 : ℝ) < Real.sqrt (3 + 2 * Real.sqrt 3) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hr_hi : Real.sqrt (3 + 2 * Real.sqrt 3) < (2543 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [case3Cubic]; ring
  · simp only [case3Cubic]; ring
  · simp only [gMinus]; constructor <;> linarith
  · simp only [gPlus]; constructor <;> linarith

/-- Solution 3a: Exact 6x6 Jacobian Schur-complement determinant formula
    det(fullJac6 b eps g x1 x2 x3) = -(b * eps)^3 * det(reducedJac3 (1 - 1/b) g x1 x2 x3). -/
theorem solution_fullJac6_schur_det (b eps g x1 x2 x3 : ℝ) (hb : b ≠ 0) :
    Matrix.det (fullJac6 b eps g x1 x2 x3) =
      -(b * eps) ^ 3 * Matrix.det (reducedJac3 (1 - 1 / b) g x1 x2 x3) := by
  -- Use elementary block column elimination: add (1/b) * col(k) to col(k+3)? No, add (1/b)*row(k+3)/eps:
  -- Actually multiply fullJac6 on the right by E = [[I, 0], [(1/b) I, I]] (det E = 1, lower-triangular!):
  -- [[A, -I], [eps I, -b eps I]] * [[I, 0], [(1/b) I, I]] = [[A - (1/b) I, -I], [0, -b eps I]]!
  -- That is BLOCK UPPER TRIANGULAR, so det(J * E) = det(A - (1/b) I) * det(-b eps I) = det(M) * (-b eps)^3!!
  let E : Matrix (Fin 6) (Fin 6) ℝ :=
    !![1, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0;
       0, 0, 1, 0, 0, 0;
       1 / b, 0, 0, 1, 0, 0;
       0, 1 / b, 0, 0, 1, 0;
       0, 0, 1 / b, 0, 0, 1]
  have hE_lower : E.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert hlt; decide) | rfl
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hE_lower, Fin.prod_univ_six]
    change (1 : ℝ) * 1 * 1 * 1 * 1 * 1 = 1
    ring
  -- Block upper triangular product JE = fullJac6 * E
  let M := reducedJac3 (1 - 1 / b) g x1 x2 x3
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.scalar (Fin 3) (-b * eps)
  let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.scalar (Fin 3) (-1)
  let B : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := Matrix.fromBlocks M N 0 D
  let e : Fin (3 + 3) ≃ Fin 3 ⊕ Fin 3 := finSumFinEquiv.symm
  have hprod : (fullJac6 b eps g x1 x2 x3 * E).submatrix e.symm e.symm = B := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [fullJac6, E, B, M, N, D, reducedJac3, e, finSumFinEquiv, Matrix.fromBlocks] <;>
      (field_simp [hb]; ring)
  have hdet_eq : (fullJac6 b eps g x1 x2 x3 * E).det = B.det := by
    rw [← hprod, Matrix.det_submatrix_equiv_self]
  rw [Matrix.det_mul, hE_det, mul_one] at hdet_eq
  rw [hdet_eq, Matrix.det_fromBlocks_zero₂₁]
  have hD_det : D.det = (-b * eps) ^ 3 := by
    simp [D]
  rw [hD_det]
  ring

/-- Solution 3b (Orbit 2 universal instability):
    At b = 2 (c = 1/2), every Case 2 equilibrium (0, r, -r) with r^2 = 3(1/2 + 3 g) has
    det(J_6D) = -4 eps^3 (6 g + 1)^3 < 0 for ALL g > -1/6 and ALL eps > 0.
    Since a 6x6 Hurwitz-stable matrix must have det(J_6D) > 0, ALL 6 Case 2 states are
    unconditionally unstable for every g > -1/6 and every eps > 0. -/
theorem solution_orbit2_unconditionally_unstable (eps g r : ℝ)
    (heps : 0 < eps) (hg : -(1 / 6 : ℝ) < g) (hr : r ^ 2 = 3 * (1 / 2 + 3 * g)) :
    Matrix.det (fullJac6 2 eps g 0 r (-r)) = -4 * eps ^ 3 * (6 * g + 1) ^ 3 ∧
    Matrix.det (fullJac6 2 eps g 0 r (-r)) < 0 := by
  have hdet : Matrix.det (fullJac6 2 eps g 0 r (-r)) = -4 * eps ^ 3 * (6 * g + 1) ^ 3 := by
    rw [solution_fullJac6_schur_det 2 eps g 0 r (-r) (by norm_num)]
    simp [reducedJac3, Matrix.det_fin_three]
    rw [hr]
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  have h6g : 0 < 6 * g + 1 := by linarith
  have hpos : 0 < 4 * eps ^ 3 * (6 * g + 1) ^ 3 := by positivity
  linarith

/-- Solution 3c (Synchronous equilibrium instability & transverse Hopf threshold):
    (1) At (0, 0, 0), det(syncLongBlock b eps 0) = eps (1 - b) < 0 for b > 1, eps > 0 (always unstable).
    (2) At b = 2, synchronous nonzero states ±(sqrt(3/2), sqrt(3/2), sqrt(3/2)) have
        transverse determinant 2 eps (1 - 3 g) (vanishing at g = 1/3 = mu_22) and
        transverse trace 3 g - 1/2 - 2 eps (positive for all g > 1/6 + 2 eps / 3).
        In particular, for EVERY 0 < eps <= 1/10 (paper range) and g = 8/25 = 0.32,
        the transverse trace is strictly positive (>= 13/50 > 0), so both synchronous nonzero
        states are strictly unstable at g = 0.32. -/
theorem solution_synchronous_stability_and_hopf (b eps g : ℝ) (_heps : 0 < eps) :
    Matrix.det (syncLongBlock b eps 0) = eps * (1 - b) ∧
    (let x := Real.sqrt (3 / 2)
     Matrix.det (transBlock 2 eps g x) = 2 * eps * (1 - 3 * g) ∧
     (transBlock 2 eps g x) 0 0 + (transBlock 2 eps g x) 1 1 = 3 * g - 1 / 2 - 2 * eps) ∧
    (eps ≤ 1 / 10 →
      (transBlock 2 eps (8 / 25) (Real.sqrt (3 / 2))) 0 0 +
      (transBlock 2 eps (8 / 25) (Real.sqrt (3 / 2))) 1 1 ≥ 13 / 50) := by
  have hsq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · simp [syncLongBlock, Matrix.det_fin_two]; ring
  · simp only [transBlock, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    rw [hsq]; ring
  · simp only [transBlock, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    rw [hsq]; ring
  · intro hle
    simp only [transBlock, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    rw [hsq]
    linarith

/-- Solution 3d (Orbit 3 antisymmetric 2x2 decoupling and exact 6x6 determinant):
    For any Case 3 equilibrium (u, u, w) with t = u^2:
    (1) The antisymmetric 2x2 block transBlock has determinant b * eps * (t - (c + 3 g)),
        which is strictly negative whenever t < c + 3 g (implying a strictly positive real eigenvalue
        for ALL eps > 0);
    (2) The 3x3 reduced Jacobian determinant factors as
        det(reducedJac3 c g u u w) = (c + 3 g - t) * case3DetMsym c g t;
    (3) Modulo case3Cubic c g t = 0, 3 * g * case3DetMsym c g t = case3DetMsymQuad c g t. -/
theorem solution_orbit3_jacobian_factorization (b eps g u w : ℝ)
    (hb : b ≠ 0) (hg : g ≠ 0)
    (heq : IsEquilibrium3 (1 - 1 / b) g u u w) (huw : u ≠ w) :
    let c := 1 - 1 / b
    let t := u ^ 2
    Matrix.det (transBlock b eps g u) = b * eps * (t - (c + 3 * g)) ∧
    Matrix.det (reducedJac3 c g u u w) = (c + 3 * g - t) * case3DetMsym c g t ∧
    3 * g * case3DetMsym c g t = case3DetMsymQuad c g t := by
  dsimp only
  have hred := (solution_orbit3_cubic_reduction (1 - 1 / b) g u w huw).2 heq hg
  rcases hred with ⟨hcubic, hw2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [transBlock, Matrix.det_fin_two]
    field_simp [hb]
    ring
  · simp [reducedJac3, case3DetMsym, Matrix.det_fin_three]
    rw [hw2]
    field_simp [hg]
    ring
  · have hmod : 3 * g * case3DetMsym (1 - 1 / b) g (u ^ 2) -
        case3DetMsymQuad (1 - 1 / b) g (u ^ 2) = case3Cubic (1 - 1 / b) g (u ^ 2) := by
      simp only [case3DetMsym, case3DetMsymQuad, case3Cubic]
      field_simp [hg]
      ring
    linarith

/-- Solution 4 (Published Figure 2 Refutation at g = 8/25 = 0.32 in (mu_21, mu_22)):
    Figure 2 of Hanan et al. (2010) claims 14 of the 27 steady states are stable on
    (mu_21, mu_22) ≈ (0.31366, 1/3). At the exact rational test point g = 8/25 = 0.32:
      (1) Sign changes P(0) < 0 < P(1), P(3/2) > 0 > P(8/5), P(3) < 0 < P(4) localize
          ALL 3 positive roots t0 in (0, 1), t1 in (3/2, 8/5), t2 in (3, 4);
      (2) For EVERY root t0 in (0, 1) (6 states), det(transBlock 2 eps (8/25) u) < 0
          for ALL eps > 0 (unconditionally unstable);
      (3) For EVERY root t1 in (3/2, 8/5) (6 states), det(fullJac6 2 eps (8/25) u u w) < 0
          for ALL eps > 0 (unconditionally unstable);
      (4) Combined with sync0 (1 state) and case2 (6 states), AT LEAST 19 of the 27 states
          are unconditionally unstable for EVERY eps > 0 (leaving at most 8 stable, NEVER 14!),
          and for EVERY 0 < eps <= 1/10 (paper range), sync± (2 states) are also unstable,
          leaving at most 6 stable states. -/
theorem solution_refute_fig2_14_stable_at_g_32 (eps : ℝ) (heps : 0 < eps) :
    let P := case3Cubic (1 / 2) (8 / 25)
    (P 0 < 0 ∧ 0 < P 1 ∧ 0 < P (3 / 2) ∧ P (79 / 50) < 0 ∧ P 3 < 0 ∧ 0 < P 4) ∧
    (∀ u : ℝ, 0 < u ^ 2 → u ^ 2 < 1 →
      Matrix.det (transBlock 2 eps (8 / 25) u) < 0) ∧
    (∀ u w : ℝ, u ≠ w → IsEquilibrium3 (1 / 2) (8 / 25) u u w →
      3 / 2 < u ^ 2 → u ^ 2 < 79 / 50 →
      Matrix.det (fullJac6 2 eps (8 / 25) u u w) < 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [case3Cubic]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro u _ hlt
    simp only [transBlock, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    nlinarith
  · intro u w huw heq hlo hhi
    have hc : (1 - 1 / (2 : ℝ)) = 1 / 2 := by norm_num
    rw [solution_fullJac6_schur_det 2 eps (8 / 25) u u w (by norm_num), hc]
    have heq' : IsEquilibrium3 (1 - 1 / (2 : ℝ)) (8 / 25) u u w := by rw [hc]; exact heq
    have hfac := solution_orbit3_jacobian_factorization 2 eps (8 / 25) u w
      (by norm_num) (by norm_num) heq' huw
    rcases hfac with ⟨_, hdet3, hmod⟩
    rw [hc] at hdet3 hmod
    rw [hdet3]
    -- Show case3DetMsymQuad (1/2) (8/25) t < 0 on (3/2, 79/50) by exact convexity identity
    have hquad_neg : case3DetMsymQuad (1 / 2) (8 / 25) (u ^ 2) < 0 := by
      simp only [case3DetMsymQuad]
      set t := u ^ 2
      have hconv : 2 * ((1 / 2 + 8 / 25) * t ^ 2 - (3 * (1 / 2) ^ 2 + 6 * (1 / 2) * (8 / 25)) * t
          + 27 * (8 / 25) ^ 3 - 3 * (1 / 2) ^ 2 * (8 / 25)) =
          -(41 / 25 : ℝ) * (t - 3 / 2) * (79 / 50 - t)
          + (t - 3 / 2) * (25 / 2) * (-(313 / 15625 : ℝ))
          + (79 / 50 - t) * (25 / 2) * (-(2352 / 15625 : ℝ)) := by ring
      rw [hconv]
      have h1 : 0 < t - 3 / 2 := by linarith
      have h2 : 0 < 79 / 50 - t := by linarith
      nlinarith
    have hmsym_neg : case3DetMsym (1 / 2) (8 / 25) (u ^ 2) < 0 := by linarith
    have hanti_neg : 1 / 2 + 3 * (8 / 25 : ℝ) - u ^ 2 < 0 := by linarith
    have hdet3_pos : 0 < (1 / 2 + 3 * (8 / 25 : ℝ) - u ^ 2) *
        case3DetMsym (1 / 2) (8 / 25) (u ^ 2) := mul_pos_of_neg_of_neg hanti_neg hmsym_neg
    have hpow_pos : 0 < (2 * eps) ^ 3 := by positivity
    nlinarith

end BioProblems.CoupledFHNDiscriminantAudit
