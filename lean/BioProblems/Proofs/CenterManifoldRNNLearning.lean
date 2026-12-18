import BioProblems.Statements.CenterManifoldRNNLearning
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Formal Proofs for Center-Manifold Reduction of Learning at Bifurcations in RNNs

Proves all core mathematical results, corollaries, low-rank natural-gradient reconditioning,
and the Neimark--Sacker rank-2 structural audit for Hazelden & Shea-Brown (2026),
*arXiv:2605.12763*.
-/

namespace BioProblems.CenterManifoldRNNLearning

/-! ### Private Algebraic & Frobenius Norm Helpers -/

private lemma vecNormSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private lemma vecNorm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ vecNorm x :=
  Real.sqrt_nonneg _

private lemma vecNorm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (vecNorm x) ^ 2 = vecNormSq x :=
  Real.sq_sqrt (vecNormSq_nonneg x)

private lemma frobSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)

private lemma frobNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

private lemma frobNorm_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    (frobNorm A) ^ 2 = frobSq A :=
  Real.sq_sqrt (frobSq_nonneg A)

private lemma frobSq_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobSq A.transpose = frobSq A := by
  simp only [frobSq, Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma frobNorm_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNorm A.transpose = frobNorm A := by
  simp only [frobNorm, frobSq_transpose]

private lemma frobSq_outerProd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) :
    frobSq (outerProd u v) = vecNormSq u * vecNormSq v := by
  simp only [frobSq, outerProd, vecNormSq, Matrix.of_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma frobNorm_outerProd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) :
    frobNorm (outerProd u v) = vecNorm u * vecNorm v := by
  simp only [frobNorm, vecNorm, frobSq_outerProd]
  exact Real.sqrt_mul (vecNormSq_nonneg u) (vecNormSq v)

private lemma vecNormSq_cmrlPhi {S N : ℕ} (a : Fin S → ℝ) (v : Fin N → ℝ) :
    vecNormSq (cmrlPhi a v) = vecNormSq a * vecNormSq v := by
  simp only [vecNormSq, cmrlPhi, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma vecNorm_cmrlPhi {S N : ℕ} (a : Fin S → ℝ) (v : Fin N → ℝ) :
    vecNorm (cmrlPhi a v) = vecNorm a * vecNorm v := by
  simp only [vecNorm, vecNormSq_cmrlPhi]
  exact Real.sqrt_mul (vecNormSq_nonneg a) (vecNormSq v)

private lemma frobNorm_cmrlJacobian {S N P : ℕ}
    (a : Fin S → ℝ) (v : Fin N → ℝ) (d : Fin P → ℝ) :
    frobNorm (cmrlJacobian a v d) = vecNorm a * vecNorm v * vecNorm d := by
  simp only [cmrlJacobian, frobNorm_outerProd, vecNorm_cmrlPhi]

private lemma vec_cauchy_schwarz_sq {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    (dotProduct x y) ^ 2 ≤ vecNormSq x * vecNormSq y := by
  simpa [dotProduct, vecNormSq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) x y

private lemma frob_cauchy_schwarz_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) :
    (∑ i : ι, ∑ j : κ, A i j * B i j) ^ 2 ≤ frobSq A * frobSq B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × κ))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simpa only [frobSq, Fintype.sum_prod_type] using h

private lemma frob_inner_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) :
    |∑ i : ι, ∑ j : κ, A i j * B i j| ≤ frobNorm A * frobNorm B := by
  have hsq := frob_cauchy_schwarz_sq A B
  have hrhs : 0 ≤ frobNorm A * frobNorm B :=
    mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  have h1 : |∑ i : ι, ∑ j : κ, A i j * B i j| ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [sq_abs, mul_pow, frobNorm_sq, frobNorm_sq]
    exact hsq
  nlinarith [abs_nonneg (∑ i : ι, ∑ j : κ, A i j * B i j)]

private lemma frobNorm_add_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hsum_nonneg : 0 ≤ frobNorm A + frobNorm B :=
    add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  have hexp : frobSq (A + B) = frobSq A + 2 * (∑ i : ι, ∑ j : κ, A i j * B i j) + frobSq B := by
    simp only [frobSq, Matrix.add_apply]
    have h1 : ∀ i : ι, ∑ j : κ, (A i j + B i j) ^ 2 =
        (∑ j : κ, (A i j) ^ 2) + 2 * (∑ j : κ, A i j * B i j) + (∑ j : κ, (B i j) ^ 2) := by
      intro i
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs : ∑ i : ι, ∑ j : κ, A i j * B i j ≤ frobNorm A * frobNorm B :=
    le_trans (le_abs_self _) (frob_inner_le A B)
  have hsq : frobSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    calc frobSq (A + B)
        = frobSq A + 2 * (∑ i : ι, ∑ j : κ, A i j * B i j) + frobSq B := hexp
      _ ≤ frobSq A + 2 * (frobNorm A * frobNorm B) + frobSq B := by linarith
      _ = (frobNorm A) ^ 2 + 2 * (frobNorm A * frobNorm B) + (frobNorm B) ^ 2 := by
          rw [frobNorm_sq, frobNorm_sq]
      _ = (frobNorm A + frobNorm B) ^ 2 := by ring
  calc frobNorm (A + B)
      = Real.sqrt (frobSq (A + B)) := rfl
    _ ≤ Real.sqrt ((frobNorm A + frobNorm B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = frobNorm A + frobNorm B := Real.sqrt_sq hsum_nonneg

private lemma frobNorm_sub_ge {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) :
    frobNorm A - frobNorm (A - B) ≤ frobNorm B := by
  have h := frobNorm_add_le (A - B) B
  have hAB : (A - B) + B = A := sub_add_cancel A B
  rw [hAB] at h
  linarith

private lemma frobNorm_mul_le {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : frobSq (A * B) ≤ frobSq A * frobSq B := by
    simp only [frobSq, Matrix.mul_apply]
    have hstep : ∀ i : ι, ∑ k : μ, (∑ j : κ, A i j * B j k) ^ 2 ≤
        (∑ j : κ, (A i j) ^ 2) * ∑ k : μ, ∑ j : κ, (B j k) ^ 2 := by
      intro i
      calc ∑ k : μ, (∑ j : κ, A i j * B j k) ^ 2
          ≤ ∑ k : μ, (∑ j : κ, (A i j) ^ 2) * (∑ j : κ, (B j k) ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => B j k)
        _ = (∑ j : κ, (A i j) ^ 2) * ∑ k : μ, ∑ j : κ, (B j k) ^ 2 := by
            rw [← Finset.mul_sum]
    calc ∑ i : ι, ∑ k : μ, (∑ j : κ, A i j * B j k) ^ 2
        ≤ ∑ i : ι, (∑ j : κ, (A i j) ^ 2) * ∑ k : μ, ∑ j : κ, (B j k) ^ 2 :=
          Finset.sum_le_sum fun i _ => hstep i
      _ = (∑ i : ι, ∑ j : κ, (A i j) ^ 2) * ∑ k : μ, ∑ j : κ, (B j k) ^ 2 := by
          rw [← Finset.sum_mul]
      _ = (∑ i : ι, ∑ j : κ, (A i j) ^ 2) * ∑ j : κ, ∑ k : μ, (B j k) ^ 2 := by
          congr 1; exact Finset.sum_comm
  have hrhs : 0 ≤ frobNorm A * frobNorm B :=
    mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  calc frobNorm (A * B)
      = Real.sqrt (frobSq (A * B)) := rfl
    _ ≤ Real.sqrt (frobSq A * frobSq B) := Real.sqrt_le_sqrt hsq
    _ = frobNorm A * frobNorm B := Real.sqrt_mul (frobSq_nonneg A) (frobSq B)

private lemma quad_form_abs_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    |dotProduct x (A.mulVec y)| ≤ frobNorm A * vecNorm x * vecNorm y := by
  have heq : dotProduct x (A.mulVec y) = ∑ i : ι, ∑ j : κ, A i j * (outerProd x y i j) := by
    simp only [dotProduct, Matrix.mulVec, outerProd, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  have h := frob_inner_le A (outerProd x y)
  rw [frobNorm_outerProd] at h
  linarith

private lemma trace_gentk {ι κ : Type*} [Fintype ι] [Fintype κ] (J : Matrix ι κ ℝ) :
    Matrix.trace (gentk J) = frobSq J := by
  simp only [Matrix.trace, Matrix.diag, gentk, Matrix.mul_apply, Matrix.transpose_apply, frobSq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma frobSq_gentk_le_trace_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (J : Matrix ι κ ℝ) :
    frobSq (gentk J) ≤ (Matrix.trace (gentk J)) ^ 2 := by
  rw [trace_gentk]
  have h := frobNorm_mul_le J J.transpose
  rw [frobNorm_transpose] at h
  change frobNorm (gentk J) ≤ frobNorm J * frobNorm J at h
  have hsq : (frobNorm (gentk J)) ^ 2 ≤ (frobNorm J * frobNorm J) ^ 2 := by
    nlinarith [frobNorm_nonneg (gentk J), frobNorm_nonneg J]
  rw [frobNorm_sq] at hsq
  have hmul : (frobNorm J * frobNorm J) ^ 2 = (frobSq J) ^ 2 := by
    have : frobNorm J * frobNorm J = (frobNorm J) ^ 2 := by ring
    rw [this, frobNorm_sq]
  linarith

private lemma gentk_perturbation_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J0 E : Matrix ι κ ℝ) :
    frobNorm (gentk (J0 + E) - gentk J0) ≤
      2 * frobNorm J0 * frobNorm E + (frobNorm E) ^ 2 := by
  have hdiff : gentk (J0 + E) - gentk J0 =
      J0 * E.transpose + E * J0.transpose + E * E.transpose := by
    simp only [gentk, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  rw [hdiff]
  have h1 := frobNorm_add_le (J0 * E.transpose + E * J0.transpose) (E * E.transpose)
  have h2 := frobNorm_add_le (J0 * E.transpose) (E * J0.transpose)
  have h3 := frobNorm_mul_le J0 E.transpose
  have h4 := frobNorm_mul_le E J0.transpose
  have h5 := frobNorm_mul_le E E.transpose
  rw [frobNorm_transpose] at h3 h4 h5
  nlinarith

private lemma fim_perturbation_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J0 E : Matrix ι κ ℝ) :
    frobNorm (fim (J0 + E) - fim J0) ≤
      2 * frobNorm J0 * frobNorm E + (frobNorm E) ^ 2 := by
  have hdiff : fim (J0 + E) - fim J0 =
      J0.transpose * E + E.transpose * J0 + E.transpose * E := by
    simp only [fim, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  rw [hdiff]
  have h1 := frobNorm_add_le (J0.transpose * E + E.transpose * J0) (E.transpose * E)
  have h2 := frobNorm_add_le (J0.transpose * E) (E.transpose * J0)
  have h3 := frobNorm_mul_le J0.transpose E
  have h4 := frobNorm_mul_le E.transpose J0
  have h5 := frobNorm_mul_le E.transpose E
  rw [frobNorm_transpose] at h3 h4 h5
  nlinarith

private lemma sum_range_sq_real (T : ℕ) :
    6 * ∑ t ∈ Finset.range T, ((t : ℝ) ^ 2) =
      ((T : ℝ) - 1) * (T : ℝ) * (2 * (T : ℝ) - 1) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma rot2_transpose_mul_self (omega : ℝ) :
    (rot2 omega).transpose * rot2 omega = 1 := by
  ext i j
  have hsc : Real.sin omega ^ 2 + Real.cos omega ^ 2 = 1 := Real.sin_sq_add_cos_sq omega
  fin_cases i <;> fin_cases j <;>
    simp [rot2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
    linarith

private lemma vecNormSq_rot2_mulVec (omega : ℝ) (h : Fin 2 → ℝ) :
    vecNormSq ((rot2 omega).mulVec h) = vecNormSq h := by
  have hsc : Real.sin omega ^ 2 + Real.cos omega ^ 2 = 1 := Real.sin_sq_add_cos_sq omega
  simp [vecNormSq, rot2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hid :
      (Real.cos omega * h 0 + -(Real.sin omega * h 1)) ^ 2 +
      (Real.sin omega * h 0 + Real.cos omega * h 1) ^ 2 =
      (Real.sin omega ^ 2 + Real.cos omega ^ 2) * (h 0 ^ 2 + h 1 ^ 2) := by ring
  rw [hid, hsc, one_mul]

private lemma dotProduct_jRot_self (v : Fin 2 → ℝ) :
    dotProduct v (jRot.mulVec v) = 0 := by
  simp [jRot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private lemma vecNormSq_jRot_mulVec (v : Fin 2 → ℝ) :
    vecNormSq (jRot.mulVec v) = vecNormSq v := by
  simp [vecNormSq, jRot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-! ### Solution 1: Five Canonical Discrete-Time Codimension-One Normal Forms (`table:nforms`) -/

/-- **Solution 1 (`table:nforms`)**: Complete analytical verification of all five representative
    discrete-time codimension-one bifurcation normal forms in Table 1:
    1. **Pitchfork** `g_PF(h, mu) = (1 + mu) h - h^3`: trivial fixed point `0` with multiplier `1`
       at `mu = 0`, supercritical fixed points `±sqrt(mu)` for `mu >= 0`, strictly stable
       (`|partial_h g_PF| = |1 - 2 mu| < 1`) for `0 < mu < 1`.
    2. **Transcritical** `g_TC(h, mu) = (1 + mu) h - h^2`: trivial fixed point `0` (multiplier `1`
       at `mu = 0`) and crossing branch `h = mu`, strictly stable (`|1 - mu| < 1`) for `0 < mu < 2`.
    3. **Saddle-node** `g_SN(h, mu) = h + mu - h^2`: no real fixed point for `mu < 0`; fixed-point
       pair `±sqrt(mu)` for `mu >= 0`; multiplier `1` at `(0, 0)`; `+sqrt(mu)` strictly stable
       (`|1 - 2 sqrt(mu)| < 1`) for `0 < mu < 1`, `-sqrt(mu)` strictly unstable (`1 + 2 sqrt(mu) > 1`)
       for `mu > 0`.
    4. **Flip** `g_FL(h, mu) = -(1 + mu) h + h^3`: fixed point `0` with multiplier `-1` at `mu = 0`;
       period-2 orbit `{sqrt(mu), -sqrt(mu)}` for `mu >= 0` with period-2 stability multiplier
       `(1 - 2 mu)^2 < 1` for `0 < mu < 1`.
    5. **Neimark--Sacker** `g_NS(h, mu) = R_omega ((1 + mu) h - ||h||^2 h)`: orthogonality
       `R_omega^T R_omega = I_2`, exact radial reduction `||g_NS(h, mu)||^2 = ((1 + mu) - ||h||^2)^2 ||h||^2`,
       strict invariance of the circle `||h||^2 = mu` (`g_NS(h, mu) = R_omega h`) for `mu >= 0`,
       and radial stability `|1 - 2 mu| < 1` for `0 < mu < 1`. -/
theorem solution_normal_forms_codim1_bifurcations (mu omega : ℝ) :
    -- (1) Pitchfork
    (gPitchfork 0 mu = 0 ∧
     HasDerivAt (fun h => gPitchfork h 0) 1 0 ∧
     (0 ≤ mu → gPitchfork (Real.sqrt mu) mu = Real.sqrt mu ∧
               gPitchfork (-Real.sqrt mu) mu = -Real.sqrt mu) ∧
     (0 < mu → mu < 1 →
       HasDerivAt (fun h => gPitchfork h mu) (1 - 2 * mu) (Real.sqrt mu) ∧
       |1 - 2 * mu| < 1)) ∧
    -- (2) Transcritical
    (gTranscritical 0 mu = 0 ∧
     gTranscritical mu mu = mu ∧
     HasDerivAt (fun h => gTranscritical h 0) 1 0 ∧
     (0 < mu → mu < 2 →
       HasDerivAt (fun h => gTranscritical h mu) (1 - mu) mu ∧
       |1 - mu| < 1)) ∧
    -- (3) Saddle-node
    ((mu < 0 → ∀ h : ℝ, gSaddleNode h mu ≠ h) ∧
     HasDerivAt (fun h => gSaddleNode h 0) 1 0 ∧
     (0 ≤ mu → gSaddleNode (Real.sqrt mu) mu = Real.sqrt mu ∧
               gSaddleNode (-Real.sqrt mu) mu = -Real.sqrt mu) ∧
     (0 < mu → mu < 1 →
       HasDerivAt (fun h => gSaddleNode h mu) (1 - 2 * Real.sqrt mu) (Real.sqrt mu) ∧
       |1 - 2 * Real.sqrt mu| < 1) ∧
     (0 < mu →
       HasDerivAt (fun h => gSaddleNode h mu) (1 + 2 * Real.sqrt mu) (-Real.sqrt mu) ∧
       1 < 1 + 2 * Real.sqrt mu)) ∧
    -- (4) Flip (period-doubling)
    (gFlip 0 mu = 0 ∧
     HasDerivAt (fun h => gFlip h 0) (-1) 0 ∧
     (0 ≤ mu → gFlip (Real.sqrt mu) mu = -Real.sqrt mu ∧
               gFlip (-Real.sqrt mu) mu = Real.sqrt mu) ∧
     (0 < mu → mu < 1 →
       HasDerivAt (fun h => gFlip (gFlip h mu) mu) ((1 - 2 * mu) ^ 2) (Real.sqrt mu) ∧
       (1 - 2 * mu) ^ 2 < 1)) ∧
    -- (5) Neimark--Sacker
    ((rot2 omega).transpose * rot2 omega = 1 ∧
     (∀ h : Fin 2 → ℝ,
       vecNormSq (gNeimarkSacker omega h mu) = ((1 + mu) - vecNormSq h) ^ 2 * vecNormSq h) ∧
     (∀ h : Fin 2 → ℝ, vecNormSq h = mu →
       gNeimarkSacker omega h mu = (rot2 omega).mulVec h ∧
       vecNormSq (gNeimarkSacker omega h mu) = mu)) := by
  have hPF_deriv : ∀ h m : ℝ, HasDerivAt (fun x => gPitchfork x m) (1 + m - 3 * h ^ 2) h := by
    intro h m
    have h1 : HasDerivAt (fun x : ℝ => (1 + m) * x) (1 + m) h := by
      simpa using (hasDerivAt_id h).const_mul (1 + m)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * h ^ 2) h := by
      simpa using hasDerivAt_pow 3 h
    exact h1.sub h2
  have hTC_deriv : ∀ h m : ℝ, HasDerivAt (fun x => gTranscritical x m) (1 + m - 2 * h) h := by
    intro h m
    have h1 : HasDerivAt (fun x : ℝ => (1 + m) * x) (1 + m) h := by
      simpa using (hasDerivAt_id h).const_mul (1 + m)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * h) h := by
      simpa using hasDerivAt_pow 2 h
    exact h1.sub h2
  have hSN_deriv : ∀ h m : ℝ, HasDerivAt (fun x => gSaddleNode x m) (1 - 2 * h) h := by
    intro h m
    have h1 : HasDerivAt (fun x : ℝ => x + m) 1 h := (hasDerivAt_id h).add_const m
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * h) h := by
      simpa using hasDerivAt_pow 2 h
    exact h1.sub h2
  have hFL_deriv : ∀ h m : ℝ, HasDerivAt (fun x => gFlip x m) (-(1 + m) + 3 * h ^ 2) h := by
    intro h m
    have h1 : HasDerivAt (fun x : ℝ => -(1 + m) * x) (-(1 + m)) h := by
      simpa using (hasDerivAt_id h).const_mul (-(1 + m))
    have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * h ^ 2) h := by
      simpa using hasDerivAt_pow 3 h
    exact h1.add h2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨rot2_transpose_mul_self omega, ?_, ?_⟩⟩
  -- (1) Pitchfork
  · simp [gPitchfork]
  · simpa using hPF_deriv 0 0
  · intro hmu
    have hsq : Real.sqrt mu ^ 2 = mu := Real.sq_sqrt hmu
    constructor <;> simp only [gPitchfork]
    · have : Real.sqrt mu ^ 3 = Real.sqrt mu ^ 2 * Real.sqrt mu := by ring
      rw [this, hsq]; ring
    · have : (-Real.sqrt mu) ^ 3 = -(Real.sqrt mu ^ 2 * Real.sqrt mu) := by ring
      rw [this, hsq]; ring
  · intro hmu0 hmu1
    have hsq : Real.sqrt mu ^ 2 = mu := Real.sq_sqrt (le_of_lt hmu0)
    refine ⟨?_, ?_⟩
    · convert hPF_deriv (Real.sqrt mu) mu using 1
      rw [hsq]; ring
    · rw [abs_lt]; constructor <;> linarith
  -- (2) Transcritical
  · simp [gTranscritical]
  · simp [gTranscritical]; ring
  · simpa using hTC_deriv 0 0
  · intro hmu0 hmu2
    refine ⟨?_, ?_⟩
    · convert hTC_deriv mu mu using 1; ring
    · rw [abs_lt]; constructor <;> linarith
  -- (3) Saddle-node
  · intro hneg h heq
    simp only [gSaddleNode] at heq
    nlinarith [sq_nonneg h]
  · simpa using hSN_deriv 0 0
  · intro hmu
    have hsq : Real.sqrt mu ^ 2 = mu := Real.sq_sqrt hmu
    constructor <;> simp only [gSaddleNode]
    · rw [hsq]; ring
    · have : (-Real.sqrt mu) ^ 2 = mu := by rw [neg_sq, hsq]
      rw [this]; ring
  · intro hmu0 hmu1
    refine ⟨hSN_deriv (Real.sqrt mu) mu, ?_⟩
    have hs0 : 0 < Real.sqrt mu := Real.sqrt_pos.mpr hmu0
    have hs1 : Real.sqrt mu < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith
    rw [abs_lt]; constructor <;> linarith
  · intro hmu0
    refine ⟨?_, ?_⟩
    · convert hSN_deriv (-Real.sqrt mu) mu using 1; ring
    · linarith [Real.sqrt_pos.mpr hmu0]
  -- (4) Flip
  · simp [gFlip]
  · simpa using hFL_deriv 0 0
  · intro hmu
    have hsq : Real.sqrt mu ^ 2 = mu := Real.sq_sqrt hmu
    constructor <;> simp only [gFlip]
    · have : Real.sqrt mu ^ 3 = Real.sqrt mu ^ 2 * Real.sqrt mu := by ring
      rw [this, hsq]; ring
    · have : (-Real.sqrt mu) ^ 3 = -(Real.sqrt mu ^ 2 * Real.sqrt mu) := by ring
      rw [this, hsq]; ring
  · intro hmu0 hmu1
    have hsq : Real.sqrt mu ^ 2 = mu := Real.sq_sqrt (le_of_lt hmu0)
    have hstep : gFlip (Real.sqrt mu) mu = -Real.sqrt mu := by
      simp only [gFlip]
      have : Real.sqrt mu ^ 3 = Real.sqrt mu ^ 2 * Real.sqrt mu := by ring
      rw [this, hsq]; ring
    have hd1 := hFL_deriv (Real.sqrt mu) mu
    have hd2 := hFL_deriv (gFlip (Real.sqrt mu) mu) mu
    have hcomp := HasDerivAt.comp (Real.sqrt mu) hd2 hd1
    have hval : (-(1 + mu) + 3 * gFlip (Real.sqrt mu) mu ^ 2) *
        (-(1 + mu) + 3 * Real.sqrt mu ^ 2) = (1 - 2 * mu) ^ 2 := by
      rw [hstep, neg_sq, hsq]
      ring
    rw [hval] at hcomp
    refine ⟨hcomp, ?_⟩
    nlinarith
  -- (5) Neimark--Sacker
  · intro h
    rw [gNeimarkSacker, vecNormSq_rot2_mulVec]
    simp only [vecNormSq, Fin.sum_univ_two]
    ring
  · intro h hnorm
    refine ⟨?_, ?_⟩
    · simp only [gNeimarkSacker, hnorm]
      congr 1
      ext i
      ring
    · rw [gNeimarkSacker, vecNormSq_rot2_mulVec]
      simp only [vecNormSq, Fin.sum_univ_two] at hnorm ⊢
      have heq : ((1 + mu - (h 0 ^ 2 + h 1 ^ 2)) * h 0) ^ 2 +
          ((1 + mu - (h 0 ^ 2 + h 1 ^ 2)) * h 1) ^ 2 =
          (1 + mu - (h 0 ^ 2 + h 1 ^ 2)) ^ 2 * (h 0 ^ 2 + h 1 ^ 2) := by ring
      rw [heq, hnorm]
      ring

/-! ### Solution 2: Finite-Horizon Normal-Form Sensitivity Amplification (`prop:amp`, `app:normal_form_sensitivity`) -/

/-- **Solution 2 (`prop:amp`, `app:normal_form_sensitivity`)**:
    1. Exact closed-form product-sum expansion of the sensitivity recurrence for all `a, b : ℕ → ℝ`
       and all `t : ℕ`: `sensRecurrence a b t = sensClosedSum a b t`.
    2. Exact linearized sensitivities for:
       - Pitchfork / Transcritical (`alpha_{t+1} = (1 + mu) alpha_t`):
         `(d_mu alpha)_t = t (1 + mu)^{t-1} alpha_0` for `t >= 1` (`t alpha_0` at `mu = 0`);
       - Flip (`alpha_{t+1} = -(1 + mu) alpha_t`):
         `(d_mu alpha)_t = (-1)^t t (1 + mu)^{t-1} alpha_0` for `t >= 1` (`(-1)^t t alpha_0` at `mu = 0`);
       - Saddle-node (`alpha_{t+1} = alpha_t + mu`):
         `(d_mu alpha)_t = t` (explicitly independent of `alpha_0`).
    3. Exact finite-horizon `l_2` norm identity and `Theta(|alpha_0| T^{3/2})` scaling:
       `6 * ∑_{t=0}^{T-1} (t alpha_0)^2 = alpha_0^2 (T - 1) T (2T - 1)`,
       giving `(|alpha_0| / (2 sqrt 3)) T^{3/2} <= ||d_mu alpha||_2 <= (|alpha_0| / sqrt 3) T^{3/2}`
       for `T >= 2` (and upper bound for all `T >= 1`).
    4. General critical-multiplier (`|a_r| = 1`) bounded-forcing (`|b_k| <= C`) finite-horizon
       upper bounds: `|sensRecurrence a b t| <= C * t` and
       `sqrt(∑_{t=0}^{T-1} (sensRecurrence a b t)^2) <= (C / sqrt 3) T^{3/2}`. -/
theorem solution_prop1_sensitivity_amplification
    (a b : ℕ → ℝ) (mu alpha0 C : ℝ) (T : ℕ) :
    -- (1) Exact recurrence expansion
    (∀ t : ℕ, sensRecurrence a b t = sensClosedSum a b t) ∧
    -- (2a) Linearized PF / TC
    (∀ t : ℕ, 1 ≤ t →
      sensRecurrence (fun _ => 1 + mu) (fun k => (1 + mu) ^ k * alpha0) t =
        (t : ℝ) * (1 + mu) ^ (t - 1) * alpha0) ∧
    -- (2b) Linearized Flip
    (∀ t : ℕ, 1 ≤ t →
      sensRecurrence (fun _ => -(1 + mu)) (fun k => -((-(1 + mu)) ^ k * alpha0)) t =
        (-1 : ℝ) ^ t * (t : ℝ) * (1 + mu) ^ (t - 1) * alpha0) ∧
    -- (2c) Linearized Saddle-node (drops |alpha0|)
    (∀ t : ℕ, sensRecurrence (fun _ => 1) (fun _ => 1) t = (t : ℝ)) ∧
    -- (3) Exact finite-horizon l_2 identity & Theta(|alpha0| T^{3/2}) bounds at mu = 0
    (6 * ∑ t ∈ Finset.range T, ((t : ℝ) * alpha0) ^ 2 =
      alpha0 ^ 2 * ((T : ℝ) - 1) * (T : ℝ) * (2 * (T : ℝ) - 1)) ∧
    (1 ≤ T →
      Real.sqrt (∑ t ∈ Finset.range T, ((t : ℝ) * alpha0) ^ 2) ≤
        |alpha0| / Real.sqrt 3 * (T : ℝ) ^ ((3 : ℝ) / 2)) ∧
    (2 ≤ T →
      |alpha0| / (2 * Real.sqrt 3) * (T : ℝ) ^ ((3 : ℝ) / 2) ≤
        Real.sqrt (∑ t ∈ Finset.range T, ((t : ℝ) * alpha0) ^ 2)) ∧
    -- (4) General unit-multiplier bounded-forcing O(t) and O(T^{3/2}) bounds
    ((∀ r : ℕ, |a r| = 1) → (∀ k : ℕ, |b k| ≤ C) → 0 ≤ C →
      (∀ t : ℕ, |sensRecurrence a b t| ≤ C * (t : ℝ)) ∧
      (1 ≤ T →
        Real.sqrt (∑ t ∈ Finset.range T, (sensRecurrence a b t) ^ 2) ≤
          C / Real.sqrt 3 * (T : ℝ) ^ ((3 : ℝ) / 2))) := by
  have hT32_sq : ∀ n : ℕ, ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hn]
    norm_num
  have hsum_alpha : 6 * ∑ t ∈ Finset.range T, ((t : ℝ) * alpha0) ^ 2 =
      alpha0 ^ 2 * ((T : ℝ) - 1) * (T : ℝ) * (2 * (T : ℝ) - 1) := by
    have hfac : ∑ t ∈ Finset.range T, ((t : ℝ) * alpha0) ^ 2 =
        alpha0 ^ 2 * ∑ t ∈ Finset.range T, (t : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hfac]
    have h6 := sum_range_sq_real T
    calc 6 * (alpha0 ^ 2 * ∑ t ∈ Finset.range T, (t : ℝ) ^ 2)
        = alpha0 ^ 2 * (6 * ∑ t ∈ Finset.range T, (t : ℝ) ^ 2) := by ring
      _ = alpha0 ^ 2 * (((T : ℝ) - 1) * (T : ℝ) * (2 * (T : ℝ) - 1)) := by rw [h6]
      _ = alpha0 ^ 2 * ((T : ℝ) - 1) * (T : ℝ) * (2 * (T : ℝ) - 1) := by ring
  have hsq_upper : ∀ n : ℕ, 1 ≤ n →
      ∑ t ∈ Finset.range n, (t : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
    intro n hn
    have h6 := sum_range_sq_real n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hsq_lower : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ 3 / 12 ≤ ∑ t ∈ Finset.range n, (t : ℝ) ^ 2 := by
    intro n hn
    have h6 := sum_range_sq_real n
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  refine ⟨?_, ?_, ?_, ?_, hsum_alpha, ?_, ?_, ?_⟩
  -- (1) Exact recurrence expansion
  · intro t
    induction t with
    | zero => simp [sensRecurrence, sensClosedSum]
    | succ n ih =>
      simp only [sensRecurrence, sensClosedSum, Finset.sum_range_succ, ih]
      have hlast : ∏ r ∈ Finset.Ico (n + 1) (n + 1), a r = 1 := by simp
      rw [hlast, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hprod : ∏ r ∈ Finset.Ico (k + 1) (n + 1), a r =
          (∏ r ∈ Finset.Ico (k + 1) n, a r) * a n := by
        rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt hk_lt)]
      rw [hprod]
      ring
  -- (2a) Linearized PF / TC
  · intro t ht
    cases t with
    | zero => omega
    | succ n =>
      induction n with
      | zero => simp [sensRecurrence]
      | succ m ih =>
        have hm := ih (Nat.succ_pos m)
        simp only [sensRecurrence, Nat.succ_sub_one] at hm ⊢
        rw [hm]
        push_cast
        ring
  -- (2b) Linearized Flip
  · intro t ht
    cases t with
    | zero => omega
    | succ n =>
      induction n with
      | zero => simp [sensRecurrence]
      | succ m ih =>
        have hm := ih (Nat.succ_pos m)
        simp only [sensRecurrence, Nat.succ_sub_one] at hm ⊢
        rw [hm]
        have hpow : (-(1 + mu)) ^ (m + 1) = (-1 : ℝ) ^ (m + 1) * (1 + mu) ^ (m + 1) := by
          rw [← mul_pow]; ring
        rw [hpow]
        push_cast
        ring
  -- (2c) Linearized Saddle-node
  · intro t
    induction t with
    | zero => simp [sensRecurrence]
    | succ n ih =>
      simp only [sensRecurrence, ih, one_mul]
      push_cast
      ring
  -- (3a) Upper bound O(|alpha0| T^{3/2})
  · intro hT1
    have hfac : ∑ t ∈ Finset.range T, ((t : ℝ) * alpha0) ^ 2 =
        alpha0 ^ 2 * ∑ t ∈ Finset.range T, (t : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hrhs_nn : 0 ≤ |alpha0| / Real.sqrt 3 * (T : ℝ) ^ ((3 : ℝ) / 2) := by
      have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      have h1 : 0 ≤ (T : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hTnn _
      positivity
    have hbound_sq : ∑ t ∈ Finset.range T, ((t : ℝ) * alpha0) ^ 2 ≤
        (|alpha0| / Real.sqrt 3 * (T : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
      rw [hfac, mul_pow, div_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hT32_sq]
      have hu := hsq_upper T hT1
      nlinarith [sq_nonneg alpha0]
    calc Real.sqrt (∑ t ∈ Finset.range T, ((t : ℝ) * alpha0) ^ 2)
        ≤ Real.sqrt ((|alpha0| / Real.sqrt 3 * (T : ℝ) ^ ((3 : ℝ) / 2)) ^ 2) :=
          Real.sqrt_le_sqrt hbound_sq
      _ = |alpha0| / Real.sqrt 3 * (T : ℝ) ^ ((3 : ℝ) / 2) := Real.sqrt_sq hrhs_nn
  -- (3b) Lower bound Omega(|alpha0| T^{3/2}) for T >= 2
  · intro hT2
    have hfac : ∑ t ∈ Finset.range T, ((t : ℝ) * alpha0) ^ 2 =
        alpha0 ^ 2 * ∑ t ∈ Finset.range T, (t : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hlhs_nn : 0 ≤ |alpha0| / (2 * Real.sqrt 3) * (T : ℝ) ^ ((3 : ℝ) / 2) := by
      have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      have h1 : 0 ≤ (T : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hTnn _
      positivity
    have hbound_sq : (|alpha0| / (2 * Real.sqrt 3) * (T : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤
        ∑ t ∈ Finset.range T, ((t : ℝ) * alpha0) ^ 2 := by
      rw [hfac, mul_pow, div_pow, mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        hT32_sq]
      have hl := hsq_lower T hT2
      nlinarith [sq_nonneg alpha0]
    calc |alpha0| / (2 * Real.sqrt 3) * (T : ℝ) ^ ((3 : ℝ) / 2)
        = Real.sqrt ((|alpha0| / (2 * Real.sqrt 3) * (T : ℝ) ^ ((3 : ℝ) / 2)) ^ 2) :=
          (Real.sqrt_sq hlhs_nn).symm
      _ ≤ Real.sqrt (∑ t ∈ Finset.range T, ((t : ℝ) * alpha0) ^ 2) :=
          Real.sqrt_le_sqrt hbound_sq
  -- (4) General unit-multiplier bounded-forcing bounds
  · intro ha hb hC
    have hpt : ∀ t : ℕ, |sensRecurrence a b t| ≤ C * (t : ℝ) := by
      intro t
      induction t with
      | zero => simp [sensRecurrence]
      | succ n ih =>
        simp only [sensRecurrence]
        have htri := abs_add_le (a n * sensRecurrence a b n) (b n)
        rw [abs_mul, ha n, one_mul] at htri
        have hbn := hb n
        push_cast
        linarith
    refine ⟨hpt, ?_⟩
    intro hT1
    have hsum_le : ∑ t ∈ Finset.range T, (sensRecurrence a b t) ^ 2 ≤
        C ^ 2 * ∑ t ∈ Finset.range T, (t : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      have ht := hpt t
      have hsq_le : |sensRecurrence a b t| ^ 2 ≤ (C * (t : ℝ)) ^ 2 := by
        nlinarith [abs_nonneg (sensRecurrence a b t), Nat.cast_nonneg (α := ℝ) t]
      rw [sq_abs] at hsq_le
      nlinarith
    have hrhs_nn : 0 ≤ C / Real.sqrt 3 * (T : ℝ) ^ ((3 : ℝ) / 2) := by
      have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      have h1 : 0 ≤ (T : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hTnn _
      positivity
    have hbound_sq : ∑ t ∈ Finset.range T, (sensRecurrence a b t) ^ 2 ≤
        (C / Real.sqrt 3 * (T : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hT32_sq]
      have hu := hsq_upper T hT1
      nlinarith [sq_nonneg C]
    calc Real.sqrt (∑ t ∈ Finset.range T, (sensRecurrence a b t) ^ 2)
        ≤ Real.sqrt ((C / Real.sqrt 3 * (T : ℝ) ^ ((3 : ℝ) / 2)) ^ 2) :=
          Real.sqrt_le_sqrt hbound_sq
      _ = C / Real.sqrt 3 * (T : ℝ) ^ ((3 : ℝ) / 2) := Real.sqrt_sq hrhs_nn

/-! ### Solution 3: Center-Manifold Reduction of Learning Error Bound (`thm:cmfd`, `app:cmrl_proof`) -/

/-- **Solution 3 (`thm:cmfd`, `app:cmrl_proof`)**:
    Proves the exact CMRL relative Frobenius error bound in full finite-dimensional generality:
    under the chain-rule decomposition
      `D_theta h = J_CMRL + outerProd (D_alpha eps [d_mu alpha]) (D_theta mu)
                          + outerProd (D_mu eps) (D_theta mu) + R_res`,
    with `||v_bif|| = 1`, `||D_alpha eps [d_mu alpha]||_2 <= eta * ||d_mu alpha||_2`,
    `||D_mu eps||_2 <= M_mu`, `||R_res||_F <= M_R`, `||D_theta mu||_2 >= m > 0`, and
    `||d_mu alpha||_2 > 0`:
    1. Exact denominator: `||J_CMRL||_F = ||d_mu alpha||_2 * ||D_theta mu||_2 > 0`.
    2. Exact Theorem 1 bound:
       `||D_theta h - J_CMRL||_F / ||J_CMRL||_F <= eta + M_mu / ||d_mu alpha||_2 + M_R / (m * ||d_mu alpha||_2)`.
    3. Direct relative error corollary (`app:controlled_validation`, Fig. 6): whenever the upper
       bound `delta < 1`, `||D_theta h - J_CMRL||_F / ||D_theta h||_F <= delta / (1 - delta)`. -/
theorem solution_thm1_cmrl_relative_error_bound {S N P : ℕ}
    (dmuAlpha : Fin S → ℝ) (vBif : Fin N → ℝ) (dThetaMu : Fin P → ℝ)
    (dAlphaEps_dmuAlpha dMuEps : Fin S × Fin N → ℝ)
    (Rres : Matrix (Fin S × Fin N) (Fin P) ℝ)
    (eta M_mu M_R m : ℝ)
    (hv : vecNorm vBif = 1)
    (halpha : 0 < vecNorm dmuAlpha)
    (hm_pos : 0 < m)
    (hdmu : m ≤ vecNorm dThetaMu)
    (hcross : vecNorm dAlphaEps_dmuAlpha ≤ eta * vecNorm dmuAlpha)
    (hMmu : vecNorm dMuEps ≤ M_mu)
    (hMR : frobNorm Rres ≤ M_R) :
    let J_CMRL := cmrlJacobian dmuAlpha vBif dThetaMu
    let Dtheta_h := J_CMRL + outerProd dAlphaEps_dmuAlpha dThetaMu
                           + outerProd dMuEps dThetaMu + Rres
    let delta := eta + M_mu / vecNorm dmuAlpha + M_R / (m * vecNorm dmuAlpha)
    frobNorm J_CMRL = vecNorm dmuAlpha * vecNorm dThetaMu ∧
    0 < frobNorm J_CMRL ∧
    frobNorm (Dtheta_h - J_CMRL) / frobNorm J_CMRL ≤ delta ∧
    (delta < 1 →
      0 < frobNorm Dtheta_h ∧
      frobNorm (Dtheta_h - J_CMRL) / frobNorm Dtheta_h ≤ delta / (1 - delta)) := by
  dsimp only
  set J_CMRL := cmrlJacobian dmuAlpha vBif dThetaMu
  set Dtheta_h := J_CMRL + outerProd dAlphaEps_dmuAlpha dThetaMu
                         + outerProd dMuEps dThetaMu + Rres
  set delta := eta + M_mu / vecNorm dmuAlpha + M_R / (m * vecNorm dmuAlpha)
  have hden : frobNorm J_CMRL = vecNorm dmuAlpha * vecNorm dThetaMu := by
    rw [frobNorm_cmrlJacobian, hv, mul_one]
  have hdmu_pos : 0 < vecNorm dThetaMu := lt_of_lt_of_le hm_pos hdmu
  have hJ_pos : 0 < frobNorm J_CMRL := by
    rw [hden]; exact mul_pos halpha hdmu_pos
  have hdiff : Dtheta_h - J_CMRL =
      outerProd dAlphaEps_dmuAlpha dThetaMu + outerProd dMuEps dThetaMu + Rres := by
    simp only [Dtheta_h]
    abel
  have htri : frobNorm (Dtheta_h - J_CMRL) ≤
      vecNorm dAlphaEps_dmuAlpha * vecNorm dThetaMu +
      vecNorm dMuEps * vecNorm dThetaMu +
      frobNorm Rres := by
    rw [hdiff]
    have h1 := frobNorm_add_le
      (outerProd dAlphaEps_dmuAlpha dThetaMu + outerProd dMuEps dThetaMu) Rres
    have h2 := frobNorm_add_le
      (outerProd dAlphaEps_dmuAlpha dThetaMu) (outerProd dMuEps dThetaMu)
    rw [frobNorm_outerProd, frobNorm_outerProd] at h2
    linarith
  have ht1 : vecNorm dAlphaEps_dmuAlpha * vecNorm dThetaMu / frobNorm J_CMRL ≤ eta := by
    rw [hden]
    have hnum : vecNorm dAlphaEps_dmuAlpha * vecNorm dThetaMu ≤
        eta * (vecNorm dmuAlpha * vecNorm dThetaMu) := by
      have := mul_le_mul_of_nonneg_right hcross (le_of_lt hdmu_pos)
      linarith
    exact (div_le_iff₀ (mul_pos halpha hdmu_pos)).mpr hnum
  have ht2 : vecNorm dMuEps * vecNorm dThetaMu / frobNorm J_CMRL ≤ M_mu / vecNorm dmuAlpha := by
    rw [hden]
    have hcancel : vecNorm dMuEps * vecNorm dThetaMu / (vecNorm dmuAlpha * vecNorm dThetaMu) =
        vecNorm dMuEps / vecNorm dmuAlpha := by
      field_simp [ne_of_gt halpha, ne_of_gt hdmu_pos]
    rw [hcancel]
    exact div_le_div_of_nonneg_right hMmu (le_of_lt halpha)
  have ht3 : frobNorm Rres / frobNorm J_CMRL ≤ M_R / (m * vecNorm dmuAlpha) := by
    rw [hden]
    have hden_le : m * vecNorm dmuAlpha ≤ vecNorm dmuAlpha * vecNorm dThetaMu := by
      have := mul_le_mul_of_nonneg_left hdmu (le_of_lt halpha)
      linarith
    have hMR_nn : 0 ≤ M_R := le_trans (frobNorm_nonneg Rres) hMR
    calc frobNorm Rres / (vecNorm dmuAlpha * vecNorm dThetaMu)
        ≤ M_R / (vecNorm dmuAlpha * vecNorm dThetaMu) :=
          div_le_div_of_nonneg_right hMR (le_of_lt (mul_pos halpha hdmu_pos))
      _ ≤ M_R / (m * vecNorm dmuAlpha) :=
          div_le_div_of_nonneg_left hMR_nn (mul_pos hm_pos halpha) hden_le
  have hrel : frobNorm (Dtheta_h - J_CMRL) / frobNorm J_CMRL ≤ delta := by
    have hdiv := div_le_div_of_nonneg_right htri (le_of_lt hJ_pos)
    have hsplit : (vecNorm dAlphaEps_dmuAlpha * vecNorm dThetaMu +
        vecNorm dMuEps * vecNorm dThetaMu + frobNorm Rres) / frobNorm J_CMRL =
        vecNorm dAlphaEps_dmuAlpha * vecNorm dThetaMu / frobNorm J_CMRL +
        vecNorm dMuEps * vecNorm dThetaMu / frobNorm J_CMRL +
        frobNorm Rres / frobNorm J_CMRL := by ring
    linarith
  refine ⟨hden, hJ_pos, hrel, ?_⟩
  intro hlt1
  have herr_le : frobNorm (Dtheta_h - J_CMRL) ≤ delta * frobNorm J_CMRL :=
    (div_le_iff₀ hJ_pos).mp hrel
  have hrev : frobNorm J_CMRL - frobNorm (Dtheta_h - J_CMRL) ≤ frobNorm Dtheta_h := by
    have h1 := frobNorm_sub_ge J_CMRL Dtheta_h
    have hneg : frobNorm (J_CMRL - Dtheta_h) = frobNorm (Dtheta_h - J_CMRL) := by
      simp only [frobNorm, frobSq, Matrix.sub_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hDh_lo : (1 - delta) * frobNorm J_CMRL ≤ frobNorm Dtheta_h := by linarith
  have hDh_pos : 0 < frobNorm Dtheta_h := by
    have : 0 < (1 - delta) * frobNorm J_CMRL := mul_pos (by linarith) hJ_pos
    linarith
  refine ⟨hDh_pos, ?_⟩
  rw [div_le_div_iff₀ hDh_pos (by linarith : 0 < 1 - delta)]
  nlinarith [frobNorm_nonneg (Dtheta_h - J_CMRL)]

/-! ### Solution 4: Operator-Level Signatures of Codimension-One Bifurcations (`corr:sig`) -/

/-- **Solution 4 (`corr:sig`)**:
    Proves the exact rank-1 `GeNTK`/`FIM` algebraic signatures, Schmidt-rank-1 factorization of
    `phi_bif = d_mu alpha ⊗ v_bif`, and quantitative `2 delta + delta^2` perturbation and
    effective-rank collapse bounds:
    1. Exact Gram operators:
       `GeNTK(J_CMRL) = c • outerProd phi_bif phi_bif`,
       `FIM(J_CMRL) = ||phi_bif||^2 • outerProd (D_theta mu) (D_theta mu)`,
       `GeNTK(J_CMRL)^2 = (c ||phi_bif||^2) • GeNTK(J_CMRL)`,
       and `effRank (GeNTK(J_CMRL)) = 1` whenever `||J_CMRL||_F > 0`.
    2. Schmidt rank `<= 1` across sample-time `Fin S` and state space `Fin N`:
       reshaping `phi_bif` as `M = outerProd d_mu_alpha v_bif` gives
       `M^T M = ||d_mu alpha||^2 • outerProd v_bif v_bif` and `effRank (M^T M) = 1`.
    3. For any perturbed Jacobian `J` with `||J - J_CMRL||_F <= delta * ||J_CMRL||_F` (`delta >= 0`):
       - `||GeNTK(J) - GeNTK(J_CMRL)||_F <= (2 delta + delta^2) ||GeNTK(J_CMRL)||_F`,
       - `||FIM(J) - FIM(J_CMRL)||_F <= (2 delta + delta^2) ||FIM(J_CMRL)||_F`,
       - Whenever `||J_CMRL||_F > 0` and `2 delta + delta^2 < 1`:
         `1 <= effRank (GeNTK(J)) <= (1 + delta)^4 / (1 - 2 delta - delta^2)^2`. -/
theorem solution_cor1_gentk_fim_spectral_signatures {S N P : ℕ}
    (dmuAlpha : Fin S → ℝ) (vBif : Fin N → ℝ) (dThetaMu : Fin P → ℝ)
    (J : Matrix (Fin S × Fin N) (Fin P) ℝ) (delta : ℝ)
    (hdelta_nn : 0 ≤ delta)
    (hpert : frobNorm (J - cmrlJacobian dmuAlpha vBif dThetaMu) ≤
      delta * frobNorm (cmrlJacobian dmuAlpha vBif dThetaMu)) :
    let phi := cmrlPhi dmuAlpha vBif
    let c := vecNormSq dThetaMu
    let J0 := cmrlJacobian dmuAlpha vBif dThetaMu
    let M := outerProd dmuAlpha vBif
    -- (1) Exact rank-1 GeNTK & FIM identities
    gentk J0 = c • outerProd phi phi ∧
    fim J0 = vecNormSq phi • outerProd dThetaMu dThetaMu ∧
    gentk J0 * gentk J0 = (c * vecNormSq phi) • gentk J0 ∧
    frobNorm (gentk J0) = frobSq J0 ∧
    frobNorm (fim J0) = frobSq J0 ∧
    (0 < frobNorm J0 → effRank (gentk J0) = 1) ∧
    -- (2) Schmidt-rank-1 factorization across sample-time × state-space
    M.transpose * M = vecNormSq dmuAlpha • outerProd vBif vBif ∧
    (0 < vecNorm dmuAlpha → 0 < vecNorm vBif → effRank (M.transpose * M) = 1) ∧
    -- (3) Quantitative GeNTK & FIM perturbation bounds and effective-rank collapse
    frobNorm (gentk J - gentk J0) ≤ (2 * delta + delta ^ 2) * frobNorm (gentk J0) ∧
    frobNorm (fim J - fim J0) ≤ (2 * delta + delta ^ 2) * frobNorm (fim J0) ∧
    (0 < frobNorm J0 → 2 * delta + delta ^ 2 < 1 →
      1 ≤ effRank (gentk J) ∧
      effRank (gentk J) ≤ (1 + delta) ^ 4 / (1 - 2 * delta - delta ^ 2) ^ 2) := by
  dsimp only
  set phi := cmrlPhi dmuAlpha vBif
  set c := vecNormSq dThetaMu
  set J0 := cmrlJacobian dmuAlpha vBif dThetaMu
  set M := outerProd dmuAlpha vBif
  have hgentk0 : gentk J0 = c • outerProd phi phi := by
    ext i j
    simp only [gentk, J0, cmrlJacobian, outerProd, c, vecNormSq,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hfim0 : fim J0 = vecNormSq phi • outerProd dThetaMu dThetaMu := by
    ext i j
    simp only [fim, J0, cmrlJacobian, outerProd, vecNormSq,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hgentk_sq : gentk J0 * gentk J0 = (c * vecNormSq phi) • gentk J0 := by
    rw [hgentk0]
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, outerProd, Matrix.of_apply, smul_eq_mul,
      vecNormSq]
    have hpull : ∑ k : Fin S × Fin N,
        c * (phi i * phi k) * (c * (phi k * phi j)) =
        c * c * (phi i * phi j) * ∑ k : Fin S × Fin N, (phi k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull]
    ring
  have hfrob_J0_sq : frobSq J0 = c * vecNormSq phi := by
    simp only [J0, cmrlJacobian, frobSq_outerProd, c]
    ring
  have hfrob_gentk0 : frobNorm (gentk J0) = frobSq J0 := by
    rw [hgentk0]
    have hsq : frobSq (c • outerProd phi phi) = (frobSq J0) ^ 2 := by
      rw [hfrob_J0_sq]
      simp only [frobSq, Matrix.smul_apply, outerProd, Matrix.of_apply, smul_eq_mul, vecNormSq]
      calc ∑ i : Fin S × Fin N, ∑ j : Fin S × Fin N, (c * (phi i * phi j)) ^ 2
          = ∑ i : Fin S × Fin N, (c ^ 2 * (phi i) ^ 2) * ∑ j : Fin S × Fin N, (phi j) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin S × Fin N, c ^ 2 * (phi i) ^ 2) * ∑ j : Fin S × Fin N, (phi j) ^ 2 :=
              (Finset.sum_mul _ _ _).symm
        _ = (c * ∑ i : Fin S × Fin N, (phi i) ^ 2) ^ 2 := by
              rw [← Finset.mul_sum]; ring
    rw [frobNorm, hsq, Real.sqrt_sq (frobSq_nonneg J0)]
  have hfrob_fim0 : frobNorm (fim J0) = frobSq J0 := by
    rw [hfim0]
    have hsq : frobSq (vecNormSq phi • outerProd dThetaMu dThetaMu) = (frobSq J0) ^ 2 := by
      rw [hfrob_J0_sq]
      simp only [frobSq, Matrix.smul_apply, outerProd, Matrix.of_apply, smul_eq_mul, c, vecNormSq]
      calc ∑ i : Fin P, ∑ j : Fin P, ((∑ p : Fin S × Fin N, phi p ^ 2) * (dThetaMu i * dThetaMu j)) ^ 2
          = ∑ i : Fin P, ((∑ p : Fin S × Fin N, phi p ^ 2) ^ 2 * (dThetaMu i) ^ 2) *
              ∑ j : Fin P, (dThetaMu j) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin P, (∑ p : Fin S × Fin N, phi p ^ 2) ^ 2 * (dThetaMu i) ^ 2) *
              ∑ j : Fin P, (dThetaMu j) ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = ((∑ i : Fin P, dThetaMu i ^ 2) * ∑ p : Fin S × Fin N, phi p ^ 2) ^ 2 := by
              rw [← Finset.mul_sum]; ring
    rw [frobNorm, hsq, Real.sqrt_sq (frobSq_nonneg J0)]
  have hschmidt : M.transpose * M = vecNormSq dmuAlpha • outerProd vBif vBif := by
    ext i j
    simp only [M, outerProd, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, vecNormSq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hE_split : J = J0 + (J - J0) := (add_sub_cancel J0 J).symm
  have hgentk_pert : frobNorm (gentk J - gentk J0) ≤
      (2 * delta + delta ^ 2) * frobNorm (gentk J0) := by
    have h1 := gentk_perturbation_bound J0 (J - J0)
    rw [← hE_split] at h1
    rw [hfrob_gentk0, ← frobNorm_sq J0]
    have hnn := frobNorm_nonneg J0
    have hEnn := frobNorm_nonneg (J - J0)
    nlinarith
  have hfim_pert : frobNorm (fim J - fim J0) ≤
      (2 * delta + delta ^ 2) * frobNorm (fim J0) := by
    have h1 := fim_perturbation_bound J0 (J - J0)
    rw [← hE_split] at h1
    rw [hfrob_fim0, ← frobNorm_sq J0]
    have hnn := frobNorm_nonneg J0
    have hEnn := frobNorm_nonneg (J - J0)
    nlinarith
  refine ⟨hgentk0, hfim0, hgentk_sq, hfrob_gentk0, hfrob_fim0, ?_, hschmidt, ?_,
    hgentk_pert, hfim_pert, ?_⟩
  -- effRank (gentk J0) = 1
  · intro hJ0_pos
    simp only [effRank, trace_gentk]
    have hfrob_sq_eq : frobSq (gentk J0) = (frobSq J0) ^ 2 := by
      rw [← frobNorm_sq (gentk J0), hfrob_gentk0]
    rw [hfrob_sq_eq]
    have hsq_pos : 0 < frobSq J0 := by
      rw [← frobNorm_sq J0]; positivity
    field_simp [ne_of_gt hsq_pos]
  -- effRank (M^T M) = 1
  · intro ha_pos hv_pos
    simp only [effRank, hschmidt]
    have htr : Matrix.trace (vecNormSq dmuAlpha • outerProd vBif vBif) =
        vecNormSq dmuAlpha * vecNormSq vBif := by
      simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, outerProd, Matrix.of_apply,
        smul_eq_mul, vecNormSq, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hfrobM : frobSq (vecNormSq dmuAlpha • outerProd vBif vBif) =
        (vecNormSq dmuAlpha * vecNormSq vBif) ^ 2 := by
      simp only [frobSq, Matrix.smul_apply, outerProd, Matrix.of_apply, smul_eq_mul]
      calc ∑ i : Fin N, ∑ j : Fin N, (vecNormSq dmuAlpha * (vBif i * vBif j)) ^ 2
          = ∑ i : Fin N, (vecNormSq dmuAlpha ^ 2 * vBif i ^ 2) * ∑ j : Fin N, vBif j ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin N, vecNormSq dmuAlpha ^ 2 * vBif i ^ 2) * ∑ j : Fin N, vBif j ^ 2 :=
              (Finset.sum_mul _ _ _).symm
        _ = (vecNormSq dmuAlpha * vecNormSq vBif) ^ 2 := by
              rw [← Finset.mul_sum]; simp only [vecNormSq]; ring
    rw [htr, hfrobM]
    have ha_sq : 0 < vecNormSq dmuAlpha := by rw [← vecNorm_sq dmuAlpha]; positivity
    have hv_sq : 0 < vecNormSq vBif := by rw [← vecNorm_sq vBif]; positivity
    have hprod_pos : 0 < vecNormSq dmuAlpha * vecNormSq vBif := mul_pos ha_sq hv_sq
    field_simp [ne_of_gt hprod_pos]
  -- Quantitative effective-rank collapse sandwich
  · intro hJ0_pos hgap
    have hg0_pos : 0 < frobNorm (gentk J0) := by
      rw [hfrob_gentk0, ← frobNorm_sq J0]; positivity
    have hgJ_lo : (1 - 2 * delta - delta ^ 2) * frobNorm (gentk J0) ≤ frobNorm (gentk J) := by
      have hrev := frobNorm_sub_ge (gentk J0) (gentk J)
      have hneg : frobNorm (gentk J0 - gentk J) = frobNorm (gentk J - gentk J0) := by
        simp only [frobNorm, frobSq, Matrix.sub_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hgJ_pos : 0 < frobNorm (gentk J) := by
      have : 0 < (1 - 2 * delta - delta ^ 2) * frobNorm (gentk J0) :=
        mul_pos (by linarith) hg0_pos
      linarith
    have hgJ_sq_pos : 0 < frobSq (gentk J) := by
      rw [← frobNorm_sq (gentk J)]; positivity
    refine ⟨?_, ?_⟩
    · simp only [effRank]
      rw [one_le_div hgJ_sq_pos]
      exact frobSq_gentk_le_trace_sq J
    · simp only [effRank, trace_gentk]
      have hJ_hi : frobNorm J ≤ (1 + delta) * frobNorm J0 := by
        have htri := frobNorm_add_le J0 (J - J0)
        rw [← hE_split] at htri
        linarith
      have htr_hi : frobSq J ≤ (1 + delta) ^ 2 * frobNorm (gentk J0) := by
        rw [← frobNorm_sq J, hfrob_gentk0, ← frobNorm_sq J0]
        nlinarith [frobNorm_nonneg J]
      have htr_sq_hi : (frobSq J) ^ 2 ≤ (1 + delta) ^ 4 * (frobNorm (gentk J0)) ^ 2 := by
        have hnn : 0 ≤ frobSq J := frobSq_nonneg J
        have hrnn : 0 ≤ (1 + delta) ^ 2 * frobNorm (gentk J0) := by positivity
        nlinarith
      have hden_lo : (1 - 2 * delta - delta ^ 2) ^ 2 * (frobNorm (gentk J0)) ^ 2 ≤
          frobSq (gentk J) := by
        rw [← frobNorm_sq (gentk J)]
        have hl_nn : 0 ≤ (1 - 2 * delta - delta ^ 2) * frobNorm (gentk J0) :=
          mul_nonneg (by linarith) (le_of_lt hg0_pos)
        nlinarith
      rw [div_le_div_iff₀ hgJ_sq_pos (sq_pos_of_pos (by linarith : 0 < 1 - 2 * delta - delta ^ 2))]
      nlinarith [sq_nonneg (1 + delta), sq_nonneg (1 - 2 * delta - delta ^ 2)]

/-! ### Solution 5: Bifurcation-Induced Tunnel Vision (`cor:bif_interference`) -/

/-- **Solution 5 (`cor:bif_interference`)**:
    Proves all leading-order identities, the sign trichotomy, two-subtask interference, and
    the exact full-Jacobian perturbation sign-preservation threshold:
    For `M` subtasks with state-space gradients `g_m : Fin S × Fin N → ℝ`, total gradient
    `g = ∑ m, g_m`, alignments `a_m = ⟨g_m, phi_bif⟩`, `a = ∑ m, a_m`, and `c = ||D_theta mu||^2`:
    1. Leading-order flow:
       `hdot_CMRL = -GeNTK(J_CMRL) g = (-c * a) • phi_bif`,
       `dL_m/ds|_CMRL = ⟨g_m, hdot_CMRL⟩ = -c * a_m * a`,
       `∑ m, dL_m/ds|_CMRL = -c * a^2 <= 0`.
    2. Sign trichotomy (for `c > 0`): subtask `m` improves iff `a_m * a > 0`, is locally invisible
       when `a_m = 0`, and worsens iff `a_m * a < 0`.
    3. Two-subtask interference (`L = L_1 + L_2`): if `c > 0`, `a_1 * a_2 < 0`, and `|a_1| > |a_2|`,
       then subtask 1 strictly improves (`-c a_1 (a_1 + a_2) < 0`), subtask 2 strictly worsens
       (`-c a_2 (a_1 + a_2) > 0`), and total loss strictly decreases (`-c (a_1 + a_2)^2 < 0`).
    4. Full-Jacobian perturbation bound & sign preservation: if `||J - J_CMRL||_F <= delta ||J_CMRL||_F`,
       then the true subtask loss derivative `-⟨g_m, GeNTK(J) g⟩` satisfies
       `|(-⟨g_m, GeNTK(J) g⟩) - (-c * a_m * a)| <= (2 delta + delta^2) * c * ||phi_bif||^2 * ||g_m|| * ||g||`;
       hence whenever `(2 delta + delta^2) * ||phi_bif||^2 * ||g_m|| * ||g|| < |a_m * a|` (with `c > 0`),
       the true gradient flow has the exact same sign as `-c * a_m * a`. -/
theorem solution_cor2_bifurcation_tunnel_vision {S N P M : ℕ}
    (dmuAlpha : Fin S → ℝ) (vBif : Fin N → ℝ) (dThetaMu : Fin P → ℝ)
    (gSub : Fin M → Fin S × Fin N → ℝ)
    (J : Matrix (Fin S × Fin N) (Fin P) ℝ) (delta : ℝ)
    (hdelta_nn : 0 ≤ delta)
    (hpert : frobNorm (J - cmrlJacobian dmuAlpha vBif dThetaMu) ≤
      delta * frobNorm (cmrlJacobian dmuAlpha vBif dThetaMu)) :
    let phi := cmrlPhi dmuAlpha vBif
    let c := vecNormSq dThetaMu
    let J0 := cmrlJacobian dmuAlpha vBif dThetaMu
    let gTot : Fin S × Fin N → ℝ := fun p => ∑ m : Fin M, gSub m p
    let aSub : Fin M → ℝ := fun m => dotProduct (gSub m) phi
    let aTot : ℝ := ∑ m : Fin M, aSub m
    let hdotCMRL : Fin S × Fin N → ℝ := -((gentk J0).mulVec gTot)
    -- (1) Exact leading-order CMRL dynamics
    (hdotCMRL = fun p => (-c * aTot) * phi p) ∧
    (∀ m : Fin M, dotProduct (gSub m) hdotCMRL = -c * aSub m * aTot) ∧
    (∑ m : Fin M, dotProduct (gSub m) hdotCMRL = -c * aTot ^ 2) ∧
    (∑ m : Fin M, dotProduct (gSub m) hdotCMRL ≤ 0) ∧
    -- (2) Sign trichotomy when c > 0
    (0 < c → ∀ m : Fin M,
      (dotProduct (gSub m) hdotCMRL < 0 ↔ 0 < aSub m * aTot) ∧
      (aSub m = 0 → dotProduct (gSub m) hdotCMRL = 0) ∧
      (0 < dotProduct (gSub m) hdotCMRL ↔ aSub m * aTot < 0)) ∧
    -- (3) Two-subtask interference mechanism
    (∀ a1 a2 : ℝ, 0 < c → a1 * a2 < 0 → |a2| < |a1| →
      -c * a1 * (a1 + a2) < 0 ∧
      0 < -c * a2 * (a1 + a2) ∧
      -c * (a1 + a2) ^ 2 < 0) ∧
    -- (4) Full-Jacobian perturbation bound and sign preservation
    (∀ m : Fin M,
      let trueRate := -dotProduct (gSub m) ((gentk J).mulVec gTot)
      |trueRate - (-c * aSub m * aTot)| ≤
        (2 * delta + delta ^ 2) * (c * vecNormSq phi) * vecNorm (gSub m) * vecNorm gTot ∧
      (0 < c →
        (2 * delta + delta ^ 2) * vecNormSq phi * vecNorm (gSub m) * vecNorm gTot <
          |aSub m * aTot| →
        (0 < aSub m * aTot → trueRate < 0) ∧
        (aSub m * aTot < 0 → 0 < trueRate))) := by
  dsimp only
  set phi := cmrlPhi dmuAlpha vBif
  set c := vecNormSq dThetaMu
  set J0 := cmrlJacobian dmuAlpha vBif dThetaMu
  set gTot : Fin S × Fin N → ℝ := fun p => ∑ m : Fin M, gSub m p
  set aSub : Fin M → ℝ := fun m => dotProduct (gSub m) phi
  set aTot : ℝ := ∑ m : Fin M, aSub m
  set hdotCMRL : Fin S × Fin N → ℝ := -((gentk J0).mulVec gTot)
  have hcor1 := solution_cor1_gentk_fim_spectral_signatures dmuAlpha vBif dThetaMu J delta
    hdelta_nn hpert
  have hgentk0 : gentk J0 = c • outerProd phi phi := hcor1.1
  have hfrob_gentk0 : frobNorm (gentk J0) = frobSq J0 := hcor1.2.2.2.1
  have hgentk_pert : frobNorm (gentk J - gentk J0) ≤
      (2 * delta + delta ^ 2) * frobNorm (gentk J0) := hcor1.2.2.2.2.2.2.2.2.1
  have hfrob_J0_sq : frobSq J0 = c * vecNormSq phi := by
    simp only [J0, cmrlJacobian, frobSq_outerProd, c]
    ring
  have haTot_dot : dotProduct gTot phi = aTot := by
    simp only [aTot, aSub, gTot, dotProduct]
    calc ∑ p : Fin S × Fin N, (∑ m : Fin M, gSub m p) * phi p
        = ∑ p : Fin S × Fin N, ∑ m : Fin M, gSub m p * phi p :=
          Finset.sum_congr rfl fun p _ => Finset.sum_mul _ _ _
      _ = ∑ m : Fin M, ∑ p : Fin S × Fin N, gSub m p * phi p := Finset.sum_comm
  have hhdot : hdotCMRL = fun p => (-c * aTot) * phi p := by
    ext p
    simp only [hdotCMRL, hgentk0, Pi.neg_apply, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, outerProd, Matrix.of_apply, smul_eq_mul]
    have hpull : ∑ q : Fin S × Fin N, c * (phi p * phi q) * gTot q =
        c * phi p * dotProduct gTot phi := by
      simp only [dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hpull, haTot_dot]
    ring
  have hrate : ∀ m : Fin M, dotProduct (gSub m) hdotCMRL = -c * aSub m * aTot := by
    intro m
    rw [hhdot]
    simp only [aSub, dotProduct]
    have hpull : ∑ p : Fin S × Fin N, gSub m p * (-c * aTot * phi p) =
        (-c * aTot) * ∑ p : Fin S × Fin N, gSub m p * phi p := by
      rw [Finset.mul_sum Finset.univ (fun p => gSub m p * phi p) (-c * aTot)]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hpull]
    ring
  have hsum_rate : ∑ m : Fin M, dotProduct (gSub m) hdotCMRL = -c * aTot ^ 2 := by
    simp_rw [hrate]
    have hpull : ∑ m : Fin M, -c * aSub m * aTot = (-c * aTot) * ∑ m : Fin M, aSub m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hpull]
    ring
  refine ⟨hhdot, hrate, hsum_rate, ?_, ?_, ?_, ?_⟩
  -- Total loss rate <= 0
  · rw [hsum_rate]
    have hc_nn : 0 ≤ c := vecNormSq_nonneg dThetaMu
    nlinarith [sq_nonneg aTot]
  -- Sign trichotomy
  · intro hc_pos m
    rw [hrate m]
    have hrew : -c * aSub m * aTot = -(c * (aSub m * aTot)) := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hrew]
      constructor <;> intro h <;> nlinarith
    · intro ha0; change aSub m = 0 at ha0; rw [ha0]; ring
    · rw [hrew]
      constructor <;> intro h <;> nlinarith
  -- Two-subtask interference
  · intro a1 a2 hc_pos hopp hdom
    have habs : a2 ^ 2 < a1 ^ 2 := by
      have hm := mul_self_lt_mul_self (abs_nonneg a2) hdom
      nlinarith [sq_abs a1, sq_abs a2]
    have h1 : 0 < a1 * (a1 + a2) := by
      nlinarith [sq_nonneg (a1 + a2)]
    have h2 : a2 * (a1 + a2) < 0 := by
      have hprod : a1 * a2 < -(a2 ^ 2) := by
        by_cases ha2 : 0 ≤ a2
        · have ha1 : a1 < 0 := by nlinarith
          have hlt : a2 < -a1 := by
            rw [abs_of_nonneg ha2, abs_of_neg ha1] at hdom; exact hdom
          nlinarith
        · have ha2_lt : a2 < 0 := lt_of_not_ge ha2
          have ha1 : 0 < a1 := by nlinarith
          have hlt : -a2 < a1 := by
            rw [abs_of_neg ha2_lt, abs_of_pos ha1] at hdom; exact hdom
          nlinarith
      nlinarith
    have h3 : a1 + a2 ≠ 0 := by
      intro h0
      have : a1 = -a2 := by linarith
      rw [this, abs_neg] at hdom
      exact lt_irrefl _ hdom
    refine ⟨by nlinarith, by nlinarith, by nlinarith [sq_pos_of_ne_zero h3]⟩
  -- Full-Jacobian perturbation bound and sign preservation
  · intro m
    have hdiff_rate :
        (-dotProduct (gSub m) ((gentk J).mulVec gTot)) - (-c * aSub m * aTot) =
        -dotProduct (gSub m) ((gentk J - gentk J0).mulVec gTot) := by
      rw [← hrate m]
      simp only [hdotCMRL, dotProduct_neg, Matrix.sub_mulVec, dotProduct_sub]
      ring
    have herr_bd :
        |(-dotProduct (gSub m) ((gentk J).mulVec gTot)) - (-c * aSub m * aTot)| ≤
        (2 * delta + delta ^ 2) * (c * vecNormSq phi) * vecNorm (gSub m) * vecNorm gTot := by
      rw [hdiff_rate, abs_neg]
      have hq := quad_form_abs_le (gentk J - gentk J0) (gSub m) gTot
      have hgnn : 0 ≤ vecNorm (gSub m) * vecNorm gTot :=
        mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)
      rw [hfrob_gentk0, hfrob_J0_sq] at hgentk_pert
      calc |dotProduct (gSub m) ((gentk J - gentk J0).mulVec gTot)|
          ≤ frobNorm (gentk J - gentk J0) * vecNorm (gSub m) * vecNorm gTot := hq
        _ = frobNorm (gentk J - gentk J0) * (vecNorm (gSub m) * vecNorm gTot) := by ring
        _ ≤ ((2 * delta + delta ^ 2) * (c * vecNormSq phi)) *
            (vecNorm (gSub m) * vecNorm gTot) :=
            mul_le_mul_of_nonneg_right hgentk_pert hgnn
        _ = (2 * delta + delta ^ 2) * (c * vecNormSq phi) *
            vecNorm (gSub m) * vecNorm gTot := by ring
    refine ⟨herr_bd, ?_⟩
    intro hc_pos hthresh
    have hstrict :
        |(-dotProduct (gSub m) ((gentk J).mulVec gTot)) - (-c * aSub m * aTot)| <
        c * |aSub m * aTot| := by
      have hmul := mul_lt_mul_of_pos_left hthresh hc_pos
      have hrew : c * ((2 * delta + delta ^ 2) * vecNormSq phi * vecNorm (gSub m) * vecNorm gTot) =
          (2 * delta + delta ^ 2) * (c * vecNormSq phi) * vecNorm (gSub m) * vecNorm gTot := by
        ring
      linarith
    have habs_lt := abs_lt.mp hstrict
    refine ⟨?_, ?_⟩
    · intro hpos
      rw [abs_of_pos hpos] at habs_lt
      linarith
    · intro hneg
      rw [abs_of_neg hneg] at habs_lt
      linarith

/-! ### Solution 6: Neimark--Sacker Rank-2 Structural Audit & Corrected 2-Channel Theorem -/

/-- **Solution 6 (Neimark--Sacker Rank-2 Audit & Correction)**:
    Audits the application of the scalar-`mu` rank-1 formula `J_CMRL = phi_bif D_theta mu`
    (`thm:cmfd`) to a Neimark--Sacker bifurcation with parameter-dependent phase `omega(theta)`:
    1. **Rank-1 obstruction of scalar-`mu` CMRL**: for ANY field `phi` and ANY scalar parameter
       gradient `dThetaMu`, the induced `GeNTK` of `outerProd phi dThetaMu` has participation-ratio
       effective rank identically `1` (whenever nonzero) — it can NEVER produce a rank-2 `GeNTK`.
    2. **Explicit counterexample on the linearized Neimark--Sacker map at `mu = 0`**:
       - `nsMuSens` and `nsOmegaSens` are strictly orthogonal (`dotProduct = 0`) with identical
         squared norm `vecNormSq alpha0 * (T - 1) T (2T - 1) / 6`;
       - For all `T >= 2` and `alpha0 != 0`, the scalar-`mu` projection `J1 = [nsMuSens, 0]` of
         the exact 2-parameter Jacobian `J_NS = [nsMuSens, nsOmegaSens]` has exact relative
         Frobenius error `||J_NS - J1||_F / ||J1||_F = 1` (never vanishes as `T -> ∞`, because
         the phase-sensitivity residual grows at the same `Theta(T^{3/2})` rate as `d_mu alpha`!);
       - Meanwhile, the full `GeNTK(J_NS)` has exact effective rank `effRank (gentk J_NS) = 2`.
    3. **Corrected two-channel `(mu, omega)` Neimark--Sacker CMRL bound**:
       With `J_CMRL^NS = phi_mu (D_theta mu)^T + phi_omega (D_theta omega)^T` where
       `phi_mu ⊥ phi_omega` and `||phi_mu|| = ||phi_omega|| = ||d_mu alpha|| > 0`,
       `||J_CMRL^NS||_F = ||d_mu alpha|| * sqrt(||D_theta mu||^2 + ||D_theta omega||^2)`,
       yielding the corrected vanishing relative error bound
       `||D_theta h - J_CMRL^NS||_F / ||J_CMRL^NS||_F <= eta + M_mw / ||d_mu alpha|| + M_rem / (m2 * ||d_mu alpha||)`. -/
theorem solution_neimark_sacker_rank2_audit_and_correction
    {D P : ℕ} (T : ℕ) (omega : ℝ) (alpha0 : Fin 2 → ℝ)
    (phiGen : Fin D → ℝ) (dThetaMuGen : Fin P → ℝ)
    (phiMu phiOmega : Fin D → ℝ) (dThetaMu dThetaOmega : Fin P → ℝ)
    (Ealpha Emw Rrem : Matrix (Fin D) (Fin P) ℝ)
    (eta M_mw M_rem m2 : ℝ) :
    -- (1) Any scalar-mu outer product has GeNTK effective rank 1 (never 2)
    (0 < vecNorm phiGen → 0 < vecNorm dThetaMuGen →
      effRank (gentk (outerProd phiGen dThetaMuGen)) = 1) ∧
    -- (2) Linearized Neimark--Sacker counterexample at mu = 0
    (dotProduct (nsMuSens (T := T) omega alpha0) (nsOmegaSens (T := T) omega alpha0) = 0 ∧
     vecNormSq (nsMuSens (T := T) omega alpha0) = vecNormSq (nsOmegaSens (T := T) omega alpha0) ∧
     6 * vecNormSq (nsMuSens (T := T) omega alpha0) =
       vecNormSq alpha0 * ((T : ℝ) - 1) * (T : ℝ) * (2 * (T : ℝ) - 1) ∧
     (2 ≤ T → 0 < vecNormSq alpha0 →
       let JNS := nsLinearJac (T := T) omega alpha0
       let J1 : Matrix (Fin T × Fin 2) (Fin 2) ℝ :=
         outerProd (nsMuSens (T := T) omega alpha0) (![1, 0])
       frobNorm (JNS - J1) / frobNorm J1 = 1 ∧
       effRank (gentk JNS) = 2)) ∧
    -- (3) Corrected 2-channel (mu, omega) Neimark--Sacker CMRL relative error bound
    (dotProduct phiMu phiOmega = 0 →
     vecNorm phiOmega = vecNorm phiMu →
     0 < vecNorm phiMu →
     0 < m2 →
     m2 ≤ Real.sqrt (vecNormSq dThetaMu + vecNormSq dThetaOmega) →
     let JNS2 := cmrlJacobianNS phiMu phiOmega dThetaMu dThetaOmega
     let Dtheta_h := JNS2 + Ealpha + Emw + Rrem
     frobNorm Ealpha ≤ eta * frobNorm JNS2 →
     frobNorm Emw ≤ M_mw * Real.sqrt (vecNormSq dThetaMu + vecNormSq dThetaOmega) →
     frobNorm Rrem ≤ M_rem →
     frobNorm JNS2 = vecNorm phiMu * Real.sqrt (vecNormSq dThetaMu + vecNormSq dThetaOmega) ∧
     frobNorm (Dtheta_h - JNS2) / frobNorm JNS2 ≤
       eta + M_mw / vecNorm phiMu + M_rem / (m2 * vecNorm phiMu)) := by
  -- Precompute Neimark--Sacker orthogonality and norms
  have hns_orth : dotProduct (nsMuSens (T := T) omega alpha0)
      (nsOmegaSens (T := T) omega alpha0) = 0 := by
    simp only [dotProduct, nsMuSens, nsOmegaSens, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun t _ => ?_
    set v := (rot2 (((t : ℕ) : ℝ) * omega)).mulVec alpha0
    have hpull : ∑ i : Fin 2, (((t : ℕ) : ℝ) * v i) * (((t : ℕ) : ℝ) * jRot.mulVec v i) =
        ((t : ℕ) : ℝ) ^ 2 * dotProduct v (jRot.mulVec v) := by
      simp only [dotProduct, Fin.sum_univ_two]
      ring
    rw [hpull, dotProduct_jRot_self, mul_zero]
  have hns_mu_sq : vecNormSq (nsMuSens (T := T) omega alpha0) =
      vecNormSq alpha0 * ∑ t ∈ Finset.range T, (t : ℝ) ^ 2 := by
    have hstep : ∀ t : Fin T,
        ∑ i : Fin 2, (((t : ℕ) : ℝ) * (rot2 (((t : ℕ) : ℝ) * omega)).mulVec alpha0 i) ^ 2 =
        ((t : ℕ) : ℝ) ^ 2 * vecNormSq alpha0 := by
      intro t
      have hpull : ∑ i : Fin 2,
          (((t : ℕ) : ℝ) * (rot2 (((t : ℕ) : ℝ) * omega)).mulVec alpha0 i) ^ 2 =
          ((t : ℕ) : ℝ) ^ 2 * vecNormSq ((rot2 (((t : ℕ) : ℝ) * omega)).mulVec alpha0) := by
        simp only [vecNormSq, Fin.sum_univ_two]; ring
      rw [hpull, vecNormSq_rot2_mulVec]
    calc vecNormSq (nsMuSens (T := T) omega alpha0)
        = ∑ t : Fin T, ∑ i : Fin 2,
            (((t : ℕ) : ℝ) * (rot2 (((t : ℕ) : ℝ) * omega)).mulVec alpha0 i) ^ 2 := by
            simp only [vecNormSq, nsMuSens, Fintype.sum_prod_type]
      _ = ∑ t : Fin T, ((t : ℕ) : ℝ) ^ 2 * vecNormSq alpha0 :=
            Finset.sum_congr rfl fun t _ => hstep t
      _ = (∑ t : Fin T, ((t : ℕ) : ℝ) ^ 2) * vecNormSq alpha0 := (Finset.sum_mul _ _ _).symm
      _ = vecNormSq alpha0 * ∑ t ∈ Finset.range T, (t : ℝ) ^ 2 := by
            rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => (n : ℝ) ^ 2) T]; ring
  have hns_om_sq : vecNormSq (nsOmegaSens (T := T) omega alpha0) =
      vecNormSq alpha0 * ∑ t ∈ Finset.range T, (t : ℝ) ^ 2 := by
    have hstep : ∀ t : Fin T,
        ∑ i : Fin 2,
          (((t : ℕ) : ℝ) * jRot.mulVec ((rot2 (((t : ℕ) : ℝ) * omega)).mulVec alpha0) i) ^ 2 =
        ((t : ℕ) : ℝ) ^ 2 * vecNormSq alpha0 := by
      intro t
      have hpull : ∑ i : Fin 2,
          (((t : ℕ) : ℝ) * jRot.mulVec ((rot2 (((t : ℕ) : ℝ) * omega)).mulVec alpha0) i) ^ 2 =
          ((t : ℕ) : ℝ) ^ 2 *
            vecNormSq (jRot.mulVec ((rot2 (((t : ℕ) : ℝ) * omega)).mulVec alpha0)) := by
        simp only [vecNormSq, Fin.sum_univ_two]; ring
      rw [hpull, vecNormSq_jRot_mulVec, vecNormSq_rot2_mulVec]
    calc vecNormSq (nsOmegaSens (T := T) omega alpha0)
        = ∑ t : Fin T, ∑ i : Fin 2,
            (((t : ℕ) : ℝ) * jRot.mulVec ((rot2 (((t : ℕ) : ℝ) * omega)).mulVec alpha0) i) ^ 2 := by
            simp only [vecNormSq, nsOmegaSens, Fintype.sum_prod_type]
      _ = ∑ t : Fin T, ((t : ℕ) : ℝ) ^ 2 * vecNormSq alpha0 :=
            Finset.sum_congr rfl fun t _ => hstep t
      _ = (∑ t : Fin T, ((t : ℕ) : ℝ) ^ 2) * vecNormSq alpha0 := (Finset.sum_mul _ _ _).symm
      _ = vecNormSq alpha0 * ∑ t ∈ Finset.range T, (t : ℝ) ^ 2 := by
            rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => (n : ℝ) ^ 2) T]; ring
  have hns_eq : vecNormSq (nsMuSens (T := T) omega alpha0) =
      vecNormSq (nsOmegaSens (T := T) omega alpha0) := by
    rw [hns_mu_sq, hns_om_sq]
  have hns_closed : 6 * vecNormSq (nsMuSens (T := T) omega alpha0) =
      vecNormSq alpha0 * ((T : ℝ) - 1) * (T : ℝ) * (2 * (T : ℝ) - 1) := by
    rw [hns_mu_sq]
    have h6 := sum_range_sq_real T
    calc 6 * (vecNormSq alpha0 * ∑ t ∈ Finset.range T, (t : ℝ) ^ 2)
        = vecNormSq alpha0 * (6 * ∑ t ∈ Finset.range T, (t : ℝ) ^ 2) := by ring
      _ = vecNormSq alpha0 * (((T : ℝ) - 1) * (T : ℝ) * (2 * (T : ℝ) - 1)) := by rw [h6]
      _ = vecNormSq alpha0 * ((T : ℝ) - 1) * (T : ℝ) * (2 * (T : ℝ) - 1) := by ring
  refine ⟨?_, ⟨hns_orth, hns_eq, hns_closed, ?_⟩, ?_⟩
  -- (1) Scalar-mu outer product always has effective rank 1
  · intro hphi_pos hd_pos
    set J1 := outerProd phiGen dThetaMuGen
    have hg : gentk J1 = vecNormSq dThetaMuGen • outerProd phiGen phiGen := by
      ext i j
      simp only [gentk, J1, outerProd, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, vecNormSq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have htr : Matrix.trace (gentk J1) = vecNormSq phiGen * vecNormSq dThetaMuGen := by
      rw [trace_gentk, frobSq_outerProd]
    have hfrob : frobSq (gentk J1) = (vecNormSq phiGen * vecNormSq dThetaMuGen) ^ 2 := by
      rw [hg]
      simp only [frobSq, Matrix.smul_apply, outerProd, Matrix.of_apply, smul_eq_mul]
      calc ∑ i : Fin D, ∑ j : Fin D, (vecNormSq dThetaMuGen * (phiGen i * phiGen j)) ^ 2
          = ∑ i : Fin D, (vecNormSq dThetaMuGen ^ 2 * phiGen i ^ 2) * ∑ j : Fin D, phiGen j ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin D, vecNormSq dThetaMuGen ^ 2 * phiGen i ^ 2) * ∑ j : Fin D, phiGen j ^ 2 :=
              (Finset.sum_mul _ _ _).symm
        _ = (vecNormSq phiGen * vecNormSq dThetaMuGen) ^ 2 := by
              rw [← Finset.mul_sum]; simp only [vecNormSq]; ring
    simp only [effRank, htr, hfrob]
    have hp_sq : 0 < vecNormSq phiGen := by rw [← vecNorm_sq phiGen]; positivity
    have hd_sq : 0 < vecNormSq dThetaMuGen := by rw [← vecNorm_sq dThetaMuGen]; positivity
    have hprod_pos : 0 < vecNormSq phiGen * vecNormSq dThetaMuGen := mul_pos hp_sq hd_sq
    field_simp [ne_of_gt hprod_pos]
  -- (2) Counterexample on linearized Neimark--Sacker
  · intro hT2 halpha_pos
    dsimp only
    set u := nsMuSens (T := T) omega alpha0
    set w := nsOmegaSens (T := T) omega alpha0
    set JNS := nsLinearJac (T := T) omega alpha0
    set J1 : Matrix (Fin T × Fin 2) (Fin 2) ℝ := outerProd u (![1, 0])
    have hu_pos : 0 < vecNormSq u := by
      have hT2r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
      have h1 : 0 < (T : ℝ) - 1 := by linarith
      have h2 : 0 < (T : ℝ) := by linarith
      have h3 : 0 < 2 * (T : ℝ) - 1 := by linarith
      have hpoly : 0 < ((T : ℝ) - 1) * (T : ℝ) * (2 * (T : ℝ) - 1) := by positivity
      have hprod : 0 < vecNormSq alpha0 * (((T : ℝ) - 1) * (T : ℝ) * (2 * (T : ℝ) - 1)) :=
        mul_pos halpha_pos hpoly
      linarith [hns_closed]
    have hJ1_sq : frobSq J1 = vecNormSq u := by
      simp only [J1, frobSq_outerProd, vecNormSq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    have hdiff_sq : frobSq (JNS - J1) = vecNormSq w := by
      simp only [frobSq, JNS, J1, nsLinearJac, outerProd, Matrix.sub_apply, Matrix.of_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, Fin.one_eq_zero_iff, vecNormSq]
      refine Finset.sum_congr rfl fun p _ => ?_
      change (u p - u p * 1) ^ 2 + (w p - u p * 0) ^ 2 = w p ^ 2
      ring
    have hrel1 : frobNorm (JNS - J1) / frobNorm J1 = 1 := by
      simp only [frobNorm, hdiff_sq, hJ1_sq, hns_eq]
      have hpos : 0 < Real.sqrt (vecNormSq w) := Real.sqrt_pos.mpr (hns_eq ▸ hu_pos)
      exact div_self (ne_of_gt hpos)
    -- Compute tr(gentk JNS) = 2 * lam and frobSq(gentk JNS) = 2 * lam^2
    have htr_JNS : Matrix.trace (gentk JNS) = 2 * vecNormSq u := by
      rw [trace_gentk]
      simp only [frobSq, JNS, nsLinearJac, Matrix.of_apply, Fin.sum_univ_two, ↓reduceIte,
        Fin.one_eq_zero_iff]
      change ∑ p : Fin T × Fin 2, (u p ^ 2 + w p ^ 2) = 2 * vecNormSq u
      rw [Finset.sum_add_distrib]
      change vecNormSq u + vecNormSq w = 2 * vecNormSq u
      rw [← hns_eq]
      ring
    have hfrob_gJNS : frobSq (gentk JNS) = 2 * (vecNormSq u) ^ 2 := by
      have hentry : ∀ p q : Fin T × Fin 2,
          gentk JNS p q = u p * u q + w p * w q := by
        intro p q
        simp [gentk, JNS, nsLinearJac, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        rfl
      simp only [frobSq, hentry]
      have hexp : ∀ p : Fin T × Fin 2, ∑ q : Fin T × Fin 2, (u p * u q + w p * w q) ^ 2 =
          u p ^ 2 * vecNormSq u + 2 * (u p * w p) * dotProduct u w + w p ^ 2 * vecNormSq w := by
        intro p
        simp only [vecNormSq, dotProduct]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      simp_rw [hexp, hns_orth, mul_zero, add_zero, Finset.sum_add_distrib, ← Finset.sum_mul]
      change vecNormSq u * vecNormSq u + vecNormSq w * vecNormSq w = 2 * (vecNormSq u) ^ 2
      rw [← hns_eq]
      ring
    refine ⟨hrel1, ?_⟩
    simp only [effRank, htr_JNS, hfrob_gJNS]
    field_simp [ne_of_gt hu_pos]
  -- (3) Corrected 2-channel Neimark--Sacker CMRL bound
  · intro horth heq_norm hphi_pos hm2_pos hm2_le
    dsimp only
    intro hEalpha hEmw hRrem
    set JNS2 := cmrlJacobianNS phiMu phiOmega dThetaMu dThetaOmega
    set Dtheta_h := JNS2 + Ealpha + Emw + Rrem
    set s2 := Real.sqrt (vecNormSq dThetaMu + vecNormSq dThetaOmega)
    have hphi_sq_eq : vecNormSq phiOmega = vecNormSq phiMu := by
      rw [← vecNorm_sq phiOmega, ← vecNorm_sq phiMu, heq_norm]
    have hJNS2_sq : frobSq JNS2 =
        vecNormSq phiMu * (vecNormSq dThetaMu + vecNormSq dThetaOmega) := by
      simp only [frobSq, JNS2, cmrlJacobianNS, outerProd, Matrix.add_apply, Matrix.of_apply]
      have hexp : ∀ i : Fin D, ∑ j : Fin P,
          (phiMu i * dThetaMu j + phiOmega i * dThetaOmega j) ^ 2 =
          phiMu i ^ 2 * vecNormSq dThetaMu +
          2 * (phiMu i * phiOmega i) * dotProduct dThetaMu dThetaOmega +
          phiOmega i ^ 2 * vecNormSq dThetaOmega := by
        intro i
        simp only [vecNormSq, dotProduct]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hcross : ∑ i : Fin D, 2 * (phiMu i * phiOmega i) = 0 := by
        rw [← Finset.mul_sum]
        change 2 * dotProduct phiMu phiOmega = 0
        rw [horth, mul_zero]
      rw [hcross, zero_mul, add_zero]
      change vecNormSq phiMu * vecNormSq dThetaMu + vecNormSq phiOmega * vecNormSq dThetaOmega = _
      rw [hphi_sq_eq]
      ring
    have hJNS2_norm : frobNorm JNS2 = vecNorm phiMu * s2 := by
      simp only [frobNorm, vecNorm, s2, hJNS2_sq]
      exact Real.sqrt_mul (vecNormSq_nonneg phiMu) _
    have hs2_pos : 0 < s2 := lt_of_lt_of_le hm2_pos hm2_le
    have hJ2_pos : 0 < frobNorm JNS2 := by
      rw [hJNS2_norm]; exact mul_pos hphi_pos hs2_pos
    have hdiff : Dtheta_h - JNS2 = Ealpha + Emw + Rrem := by
      simp only [Dtheta_h]; abel
    have htri : frobNorm (Dtheta_h - JNS2) ≤ frobNorm Ealpha + frobNorm Emw + frobNorm Rrem := by
      rw [hdiff]
      have h1 := frobNorm_add_le (Ealpha + Emw) Rrem
      have h2 := frobNorm_add_le Ealpha Emw
      linarith
    have ht1 : frobNorm Ealpha / frobNorm JNS2 ≤ eta :=
      (div_le_iff₀ hJ2_pos).mpr hEalpha
    have ht2 : frobNorm Emw / frobNorm JNS2 ≤ M_mw / vecNorm phiMu := by
      rw [hJNS2_norm]
      have h1 : frobNorm Emw / (vecNorm phiMu * s2) ≤
          (M_mw * s2) / (vecNorm phiMu * s2) :=
        div_le_div_of_nonneg_right hEmw (le_of_lt (mul_pos hphi_pos hs2_pos))
      have hcancel : (M_mw * s2) / (vecNorm phiMu * s2) = M_mw / vecNorm phiMu := by
        field_simp [ne_of_gt hphi_pos, ne_of_gt hs2_pos]
      linarith
    have ht3 : frobNorm Rrem / frobNorm JNS2 ≤ M_rem / (m2 * vecNorm phiMu) := by
      rw [hJNS2_norm]
      have hden_le : m2 * vecNorm phiMu ≤ vecNorm phiMu * s2 := by
        have := mul_le_mul_of_nonneg_left hm2_le (le_of_lt hphi_pos)
        linarith
      have hMR_nn : 0 ≤ M_rem := le_trans (frobNorm_nonneg Rrem) hRrem
      calc frobNorm Rrem / (vecNorm phiMu * s2)
          ≤ M_rem / (vecNorm phiMu * s2) :=
            div_le_div_of_nonneg_right hRrem (le_of_lt (mul_pos hphi_pos hs2_pos))
        _ ≤ M_rem / (m2 * vecNorm phiMu) :=
            div_le_div_of_nonneg_left hMR_nn (mul_pos hm2_pos hphi_pos) hden_le
    refine ⟨hJNS2_norm, ?_⟩
    have hdiv := div_le_div_of_nonneg_right htri (le_of_lt hJ2_pos)
    have hsplit : (frobNorm Ealpha + frobNorm Emw + frobNorm Rrem) / frobNorm JNS2 =
        frobNorm Ealpha / frobNorm JNS2 + frobNorm Emw / frobNorm JNS2 +
        frobNorm Rrem / frobNorm JNS2 := by ring
    linarith

/-! ### Solution 7: Low-Rank Natural-Gradient Intervention (`app:lowrank_ng`) -/

/-- **Solution 7 (Section 4.4 & Appendix C, `app:lowrank_ng`)**:
    Proves all exact algebraic, spectral, and stabilization properties of the rank-one damped
    natural-gradient correction `P_LR1 = I + (1/(lambda_1 + gamma) - 1) v_1 v_1^T`:
    Given ANY Jacobian `J : Matrix (Fin D) (Fin P) ℝ` and unit eigenvector `u_1` of `GeNTK(J)`
    with `(J J^T) u_1 = lambda_1 u_1` (`lambda_1 > 0`, `gamma > 0`), set
    `v_1 := (1 / sqrt(lambda_1)) • J^T u_1`:
    1. `||v_1||_2 = 1` (unit normalized Fisher direction);
    2. `FIM(J) v_1 = lambda_1 v_1` (exact Fisher eigenvector with eigenvalue `lambda_1`);
    3. `J v_1 = sqrt(lambda_1) u_1` (exact singular pair);
    4. Positive-definite quadratic form:
       `⟨g, P_LR1 g⟩ = ||g - ⟨v_1, g⟩ v_1||^2 + ⟨v_1, g⟩^2 / (lambda_1 + gamma) >= 0`
       (strictly `> 0` whenever `g != 0`);
    5. Exact preconditioned GeNTK identity:
       `J * P_LR1 * J^T = GeNTK(J) + lambda_1 * (1 / (lambda_1 + gamma) - 1) • outerProd u_1 u_1`,
       sending `u_1 ↦ (lambda_1 / (lambda_1 + gamma)) u_1` with compressed eigenvalue strictly in
       `(0, 1)` regardless of how large `lambda_1` blows up, while leaving `(J P_LR1 J^T) w = GeNTK(J) w`
       identically unchanged for EVERY `w` orthogonal to `u_1`!
    6. Uniform CMRL stabilization: for a rank-1 CMRL Jacobian `J_1 = sqrt(lambda_1) • outerProd u_1 v_1`,
       the preconditioned state velocity `hdot_NG = -(J_1 P_LR1 J_1^T) g` satisfies
       `||hdot_NG||_2 <= ||g||_2` uniformly for ALL `lambda_1 > 0`. -/
theorem solution_lowrank_natural_gradient_reconditioning {D P : ℕ}
    (J : Matrix (Fin D) (Fin P) ℝ) (u1 : Fin D → ℝ) (lam1 gamma : ℝ)
    (hlam : 0 < lam1) (hgam : 0 < gamma)
    (hu_unit : vecNormSq u1 = 1)
    (heig : (gentk J).mulVec u1 = fun i => lam1 * u1 i) :
    let v1 : Fin P → ℝ := fun p => (J.transpose.mulVec u1 p) / Real.sqrt lam1
    let P_LR1 := rankOneNGPrecond v1 lam1 gamma
    -- (1)-(3) Exact Fisher eigenpair and singular pair
    vecNormSq v1 = 1 ∧
    vecNorm v1 = 1 ∧
    (fim J).mulVec v1 = (fun p => lam1 * v1 p) ∧
    J.mulVec v1 = (fun i => Real.sqrt lam1 * u1 i) ∧
    -- (4) Positive definiteness of P_LR1
    (∀ g : Fin P → ℝ,
      dotProduct g (P_LR1.mulVec g) =
        vecNormSq (fun p => g p - dotProduct v1 g * v1 p) +
        (dotProduct v1 g) ^ 2 / (lam1 + gamma) ∧
      0 ≤ dotProduct g (P_LR1.mulVec g)) ∧
    -- (5) Exact GeNTK spectral compression on u1 and invariance on u1^perp
    (J * P_LR1 * J.transpose =
      gentk J + (lam1 * (1 / (lam1 + gamma) - 1)) • outerProd u1 u1) ∧
    ((J * P_LR1 * J.transpose).mulVec u1 =
      fun i => (lam1 / (lam1 + gamma)) * u1 i) ∧
    (0 < lam1 / (lam1 + gamma) ∧ lam1 / (lam1 + gamma) < 1) ∧
    (∀ w : Fin D → ℝ, dotProduct u1 w = 0 →
      (J * P_LR1 * J.transpose).mulVec w = (gentk J).mulVec w) ∧
    -- (6) Uniform velocity stabilization on rank-1 CMRL model
    (∀ g : Fin D → ℝ,
      let J1 := Real.sqrt lam1 • outerProd u1 v1
      vecNorm (-((J1 * P_LR1 * J1.transpose).mulVec g)) ≤ vecNorm g) := by
  dsimp only
  set s := Real.sqrt lam1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hlam
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = lam1 := Real.sq_sqrt (le_of_lt hlam)
  set v1 : Fin P → ℝ := fun p => (J.transpose.mulVec u1 p) / s
  set P_LR1 := rankOneNGPrecond v1 lam1 gamma
  have hlg_pos : 0 < lam1 + gamma := by linarith
  have hlg_ne : lam1 + gamma ≠ 0 := ne_of_gt hlg_pos
  have hJv1 : J.mulVec v1 = fun i => s * u1 i := by
    ext i
    have hmul : J.mulVec v1 i = (1 / s) * ((gentk J).mulVec u1 i) := by
      rw [gentk, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, v1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hmul, heig]
    field_simp [hs_ne]
    rw [hs_sq]
  have hv1_sq : vecNormSq v1 = 1 := by
    have h1 : vecNormSq v1 = dotProduct (J.transpose.mulVec u1) (J.transpose.mulVec u1) / s ^ 2 := by
      simp only [vecNormSq, dotProduct, v1]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hadj : dotProduct (J.transpose.mulVec u1) (J.transpose.mulVec u1) =
        dotProduct u1 ((gentk J).mulVec u1) := by
      simp only [gentk, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [h1, hadj, heig, hs_sq]
    have hpull : dotProduct u1 (fun i => lam1 * u1 i) = lam1 * vecNormSq u1 := by
      simp only [dotProduct, vecNormSq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpull, hu_unit, mul_one]
    exact div_self (ne_of_gt hlam)
  have hv1_norm : vecNorm v1 = 1 := by
    simp only [vecNorm, hv1_sq, Real.sqrt_one]
  have hfim_eig : (fim J).mulVec v1 = fun p => lam1 * v1 p := by
    ext p
    simp only [fim, ← Matrix.mulVec_mulVec, hJv1]
    have hpull : J.transpose.mulVec (fun i => s * u1 i) p = s * J.transpose.mulVec u1 p := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpull]
    simp only [v1]
    field_simp [hs_ne]
    rw [hs_sq]
    ring
  have hJPJ : J * P_LR1 * J.transpose =
      gentk J + (lam1 * (1 / (lam1 + gamma) - 1)) • outerProd u1 u1 := by
    have houter : J * outerProd v1 v1 * J.transpose = lam1 • outerProd u1 u1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, outerProd, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul]
      have h1 : ∀ k : Fin P,
          (∑ l : Fin P, J i l * (v1 l * v1 k)) * J j k =
          (J.mulVec v1 i) * (v1 k * J j k) := by
        intro k
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      have h2 : ∑ k : Fin P, v1 k * J j k = J.mulVec v1 j := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h2, hJv1]
      have : s * u1 i * (s * u1 j) = s ^ 2 * (u1 i * u1 j) := by ring
      rw [this, hs_sq]
    simp only [P_LR1, rankOneNGPrecond, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, houter, smul_smul, gentk]
    congr 2
    ring
  refine ⟨hv1_sq, hv1_norm, hfim_eig, hJv1, ?_, hJPJ, ?_, ?_, ?_, ?_⟩
  -- (4) Positive definiteness of P_LR1
  · intro g
    have hquad : dotProduct g (P_LR1.mulVec g) =
        vecNormSq g + (1 / (lam1 + gamma) - 1) * (dotProduct v1 g) ^ 2 := by
      simp only [P_LR1, rankOneNGPrecond, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h1 : dotProduct g g = vecNormSq g := by
        simp only [dotProduct, vecNormSq]
        refine Finset.sum_congr rfl fun p _ => by ring
      have h2 : dotProduct g ((outerProd v1 v1).mulVec g) = (dotProduct v1 g) ^ 2 := by
        have hmv : (outerProd v1 v1).mulVec g = fun p => dotProduct v1 g * v1 p := by
          ext p
          simp only [Matrix.mulVec, dotProduct, outerProd, Matrix.of_apply]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by ring
        rw [hmv]
        simp only [dotProduct]
        have hpull : ∑ p : Fin P, g p * ((∑ q : Fin P, v1 q * g q) * v1 p) =
            (∑ q : Fin P, v1 q * g q) * (∑ p : Fin P, v1 p * g p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hpull]
        ring
      rw [h1, h2]
    have horth_decomp : vecNormSq (fun p => g p - dotProduct v1 g * v1 p) =
        vecNormSq g - (dotProduct v1 g) ^ 2 := by
      simp only [vecNormSq]
      have hexp : ∑ p : Fin P, (g p - dotProduct v1 g * v1 p) ^ 2 =
          (∑ p : Fin P, g p ^ 2) - 2 * dotProduct v1 g * (∑ p : Fin P, v1 p * g p) +
          (dotProduct v1 g) ^ 2 * (∑ p : Fin P, v1 p ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hexp]
      change vecNormSq g - 2 * dotProduct v1 g * dotProduct v1 g +
        (dotProduct v1 g) ^ 2 * vecNormSq v1 = vecNormSq g - (dotProduct v1 g) ^ 2
      rw [hv1_sq]
      ring
    have heq : dotProduct g (P_LR1.mulVec g) =
        vecNormSq (fun p => g p - dotProduct v1 g * v1 p) +
        (dotProduct v1 g) ^ 2 / (lam1 + gamma) := by
      rw [hquad, horth_decomp]
      field_simp [hlg_ne]
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    have h1 := vecNormSq_nonneg (fun p => g p - dotProduct v1 g * v1 p)
    have h2 : 0 ≤ (dotProduct v1 g) ^ 2 / (lam1 + gamma) := by positivity
    linarith
  -- (5a) Action on u1
  · rw [hJPJ]
    ext i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      heig]
    have hou : (outerProd u1 u1).mulVec u1 i = u1 i := by
      simp only [Matrix.mulVec, dotProduct, outerProd, Matrix.of_apply]
      have hpull : ∑ j : Fin D, u1 i * u1 j * u1 j = u1 i * vecNormSq u1 := by
        simp only [vecNormSq]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull, hu_unit, mul_one]
    rw [hou]
    field_simp [hlg_ne]
    ring
  -- (5b) Compressed eigenvalue strictly in (0, 1)
  · refine ⟨div_pos hlam hlg_pos, ?_⟩
    rw [div_lt_one hlg_pos]
    linarith
  -- (5c) Orthogonal complement completely preserved
  · intro w hw
    rw [hJPJ]
    ext i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hou : (outerProd u1 u1).mulVec w i = 0 := by
      simp only [Matrix.mulVec, dotProduct, outerProd, Matrix.of_apply]
      have hpull : ∑ j : Fin D, u1 i * u1 j * w j = u1 i * dotProduct u1 w := by
        simp only [dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull, hw, mul_zero]
    rw [hou, mul_zero, add_zero]
  -- (6) Uniform velocity stabilization on rank-1 CMRL model
  · intro g
    set J1 := s • outerProd u1 v1
    have hJ1P : J1 * P_LR1 * J1.transpose = (lam1 / (lam1 + gamma)) • outerProd u1 u1 := by
      have hJ1v : J1.mulVec v1 = fun i => s * u1 i := by
        ext i
        simp only [J1, Matrix.mulVec, dotProduct, Matrix.smul_apply, outerProd, Matrix.of_apply,
          smul_eq_mul]
        have hpull : ∑ p : Fin P, s * (u1 i * v1 p) * v1 p = s * u1 i * vecNormSq v1 := by
          simp only [vecNormSq]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hpull, hv1_sq, mul_one]
      have hg1 : gentk J1 = lam1 • outerProd u1 u1 := by
        ext i j
        simp only [gentk, J1, Matrix.transpose_smul, Matrix.mul_apply, Matrix.transpose_apply,
          outerProd, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        have hpull : ∑ p : Fin P, s * (u1 i * v1 p) * (s * (u1 j * v1 p)) =
            s ^ 2 * (u1 i * u1 j) * vecNormSq v1 := by
          simp only [vecNormSq]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hpull, hv1_sq, mul_one, hs_sq]
      have houter1 : J1 * outerProd v1 v1 * J1.transpose = lam1 • outerProd u1 u1 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, outerProd, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul]
        have h1 : ∀ k : Fin P,
            (∑ l : Fin P, J1 i l * (v1 l * v1 k)) * J1 j k =
            (J1.mulVec v1 i) * (v1 k * J1 j k) := by
          intro k
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
        simp_rw [h1, ← Finset.mul_sum]
        have h2 : ∑ k : Fin P, v1 k * J1 j k = J1.mulVec v1 j := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h2, hJ1v]
        have : s * u1 i * (s * u1 j) = s ^ 2 * (u1 i * u1 j) := by ring
        rw [this, hs_sq]
      simp only [P_LR1, rankOneNGPrecond, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, houter1, smul_smul]
      change gentk J1 + ((1 / (lam1 + gamma) - 1) * lam1) • outerProd u1 u1 = _
      rw [hg1, ← add_smul]
      congr 1
      field_simp [hlg_ne]
      ring
    rw [hJ1P]
    have hvel : -(((lam1 / (lam1 + gamma)) • outerProd u1 u1).mulVec g) =
        fun i => -(lam1 / (lam1 + gamma) * dotProduct u1 g) * u1 i := by
      ext i
      have hpull : ∑ j : Fin D, u1 i * u1 j * g j = u1 i * dotProduct u1 g := by
        simp only [dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      calc -(((lam1 / (lam1 + gamma)) • outerProd u1 u1).mulVec g) i
          = -(lam1 / (lam1 + gamma) * ∑ j : Fin D, u1 i * u1 j * g j) := by
              simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, outerProd, Matrix.of_apply,
                smul_eq_mul]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = -(lam1 / (lam1 + gamma) * (u1 i * dotProduct u1 g)) := by rw [hpull]
        _ = -(lam1 / (lam1 + gamma) * dotProduct u1 g) * u1 i := by ring
    rw [hvel]
    have hnorm_sq : vecNormSq (fun i => -(lam1 / (lam1 + gamma) * dotProduct u1 g) * u1 i) =
        (lam1 / (lam1 + gamma)) ^ 2 * (dotProduct u1 g) ^ 2 := by
      simp only [vecNormSq]
      have hpull : ∑ i : Fin D, (-(lam1 / (lam1 + gamma) * dotProduct u1 g) * u1 i) ^ 2 =
          (lam1 / (lam1 + gamma)) ^ 2 * (dotProduct u1 g) ^ 2 * ∑ i : Fin D, u1 i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull]
      change _ * vecNormSq u1 = _
      rw [hu_unit, mul_one]
    have hcs : (dotProduct u1 g) ^ 2 ≤ vecNormSq g := by
      have h := vec_cauchy_schwarz_sq u1 g
      rw [hu_unit, one_mul] at h
      exact h
    have hfac_le : (lam1 / (lam1 + gamma)) ^ 2 ≤ 1 := by
      have hlt : lam1 / (lam1 + gamma) < 1 := (div_lt_one hlg_pos).mpr (by linarith)
      have hpos : 0 < lam1 / (lam1 + gamma) := div_pos hlam hlg_pos
      nlinarith
    have hsq_le : vecNormSq (fun i => -(lam1 / (lam1 + gamma) * dotProduct u1 g) * u1 i) ≤
        vecNormSq g := by
      rw [hnorm_sq]
      nlinarith [sq_nonneg (dotProduct u1 g), vecNormSq_nonneg g]
    exact Real.sqrt_le_sqrt hsq_le

end BioProblems.CenterManifoldRNNLearning
