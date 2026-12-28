import BioProblems.Statements.AlzheimerGraphPathologySpread
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Formal Proofs for Graph Models of Pathology Spread in Alzheimer's Disease

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 6 analytical theorem suites
covering Table 1 (`M1`-`M9`), Table 2 (`M10`-`M27`), and all 5 verbatim-verified mathematical
and notational errata audited directly against `PMC8817711.html` for:

Ashish Raj (2021),
*Graph Models of Pathology Spread in Alzheimer's Disease: An Alternative to Conventional Graph
Theoretic Analysis*,
Brain Connectivity 11(10):799-814, DOI: 10.1089/brain.2020.0905, PMID: 33858198, PMCID: PMC8817711.

All 6 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.AlzheimerGraphPathologySpread

noncomputable section

open Finset Matrix

/-! ### Auxiliary Graph Laplacian, Calculus & Product Helpers -/

private lemma combLaplacian_mulVec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    (combLaplacian W).mulVec x i = nodeDeg W i * x i - ∑ j : Fin n, W i j * x j := by
  simp only [combLaplacian, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hsub :
      ∑ j : Fin n, ((if i = j then nodeDeg W i else 0) - W i j) * x j =
        (∑ j : Fin n, (if i = j then nodeDeg W i * x j else 0)) -
          ∑ j : Fin n, W i j * x j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [h, sub_mul]
  rw [hsub]
  simp [Finset.sum_ite_eq]

private lemma combLaplacian_mulVec_sum_diff {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    (combLaplacian W).mulVec x i = ∑ j : Fin n, W i j * (x i - x j) := by
  rw [combLaplacian_mulVec, nodeDeg, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma combLaplacian_mulVec_uniform {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (i : Fin n) :
    (combLaplacian W).mulVec (uniformVec c) i = 0 := by
  rw [combLaplacian_mulVec_sum_diff]
  simp [uniformVec]

private lemma sum_combLaplacian_mulVec {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : ∀ i j, W i j = W j i) (x : Fin n → ℝ) :
    ∑ i : Fin n, (combLaplacian W).mulVec x i = 0 := by
  have h1 :
      ∑ i : Fin n, (combLaplacian W).mulVec x i =
        (∑ i : Fin n, ∑ j : Fin n, W i j * x i) -
          ∑ i : Fin n, ∑ j : Fin n, W i j * x j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [combLaplacian_mulVec, nodeDeg, Finset.sum_mul]
  rw [h1]
  have hswap :
      ∑ i : Fin n, ∑ j : Fin n, W i j * x j =
        ∑ i : Fin n, ∑ j : Fin n, W i j * x i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hSymm j i]
  rw [hswap, sub_self]

private lemma dirichlet_identity {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : ∀ i j, W i j = W j i) (x : Fin n → ℝ) :
    vecDot x ((combLaplacian W).mulVec x) = dirichletEnergy W x := by
  have h1 :
      vecDot x ((combLaplacian W).mulVec x) =
        ∑ i : Fin n, ∑ j : Fin n, W i j * x i * (x i - x j) := by
    unfold vecDot
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [combLaplacian_mulVec_sum_diff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 :
      ∑ i : Fin n, ∑ j : Fin n, W i j * x i * (x i - x j) =
        ∑ i : Fin n, ∑ j : Fin n, W i j * x j * (x j - x i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hSymm j i]
  have hsum :
      2 * vecDot x ((combLaplacian W).mulVec x) =
        ∑ i : Fin n, ∑ j : Fin n, W i j * (x i - x j) ^ 2 := by
    calc
      2 * vecDot x ((combLaplacian W).mulVec x)
          = (∑ i : Fin n, ∑ j : Fin n, W i j * x i * (x i - x j)) +
              (∑ i : Fin n, ∑ j : Fin n, W i j * x j * (x j - x i)) := by
            rw [h1, ← h2]; ring
      _ = ∑ i : Fin n, ∑ j : Fin n, (W i j * x i * (x i - x j) + W i j * x j * (x j - x i)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin n, ∑ j : Fin n, W i j * (x i - x j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold dirichletEnergy
  linarith

private lemma symNormLaplacian_mulVec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    (symNormLaplacian W).mulVec x i =
      x i - ∑ j : Fin n, W i j / Real.sqrt (nodeDeg W i * nodeDeg W j) * x j := by
  simp only [symNormLaplacian, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hsub :
      ∑ j : Fin n,
          ((if i = j then (1 : ℝ) else 0) - W i j / Real.sqrt (nodeDeg W i * nodeDeg W j)) * x j =
        (∑ j : Fin n, if i = j then x j else 0) -
          ∑ j : Fin n, W i j / Real.sqrt (nodeDeg W i * nodeDeg W j) * x j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [h, sub_mul]
  rw [hsub]
  simp [Finset.sum_ite_eq]

private lemma sum_sqrtDeg_symNormLaplacian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : ∀ i j, W i j = W j i) (hDegPos : ∀ i, 0 < nodeDeg W i) (x : Fin n → ℝ) :
    sqrtDegWeightedMass W ((symNormLaplacian W).mulVec x) = 0 := by
  unfold sqrtDegWeightedMass
  have hstep :
      ∑ i : Fin n, Real.sqrt (nodeDeg W i) * (symNormLaplacian W).mulVec x i =
        (∑ i : Fin n, Real.sqrt (nodeDeg W i) * x i) -
          ∑ i : Fin n, ∑ j : Fin n, W i j / Real.sqrt (nodeDeg W j) * x j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [symNormLaplacian_mulVec, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsi : 0 < Real.sqrt (nodeDeg W i) := Real.sqrt_pos.mpr (hDegPos i)
    have hsq : Real.sqrt (nodeDeg W i * nodeDeg W j) =
        Real.sqrt (nodeDeg W i) * Real.sqrt (nodeDeg W j) :=
      Real.sqrt_mul (le_of_lt (hDegPos i)) (nodeDeg W j)
    rw [hsq]
    have hne : Real.sqrt (nodeDeg W i) ≠ 0 := ne_of_gt hsi
    field_simp [hne]
  rw [hstep]
  have hswap :
      ∑ i : Fin n, ∑ j : Fin n, W i j / Real.sqrt (nodeDeg W j) * x j =
        ∑ j : Fin n, Real.sqrt (nodeDeg W j) * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcol : ∑ i : Fin n, W i j / Real.sqrt (nodeDeg W j) * x j =
        (∑ i : Fin n, W i j) / Real.sqrt (nodeDeg W j) * x j := by
      rw [Finset.sum_div, Finset.sum_mul]
    rw [hcol]
    have hdeg : ∑ i : Fin n, W i j = nodeDeg W j := by
      unfold nodeDeg
      refine Finset.sum_congr rfl fun i _ => hSymm i j
    rw [hdeg]
    have hsj : Real.sqrt (nodeDeg W j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hDegPos j))
    have hmul : Real.sqrt (nodeDeg W j) * Real.sqrt (nodeDeg W j) = nodeDeg W j :=
      Real.mul_self_sqrt (le_of_lt (hDegPos j))
    calc
      nodeDeg W j / Real.sqrt (nodeDeg W j) * x j
          = (Real.sqrt (nodeDeg W j) * Real.sqrt (nodeDeg W j)) / Real.sqrt (nodeDeg W j) * x j := by
            rw [hmul]
      _ = Real.sqrt (nodeDeg W j) * x j := by field_simp [hsj]
  rw [hswap, sub_self]

private lemma symNormLaplacian_ones_quad {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : ∀ i j, W i j = W j i) (hDegPos : ∀ i, 0 < nodeDeg W i) :
    vecDot (uniformVec 1) ((symNormLaplacian W).mulVec (uniformVec 1)) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        W i j * (1 / Real.sqrt (nodeDeg W i) - 1 / Real.sqrt (nodeDeg W j)) ^ 2 := by
  let u : Fin n → ℝ := fun i => 1 / Real.sqrt (nodeDeg W i)
  have h1 :
      vecDot (uniformVec 1) ((symNormLaplacian W).mulVec (uniformVec 1)) =
        ∑ i : Fin n, ∑ j : Fin n, W i j * (u i ^ 2 - u i * u j) := by
    unfold vecDot uniformVec
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul, symNormLaplacian_mulVec]
    have hdi : 0 < nodeDeg W i := hDegPos i
    have hsqi : Real.sqrt (nodeDeg W i) ^ 2 = nodeDeg W i := Real.sq_sqrt (le_of_lt hdi)
    have hone : (1 : ℝ) = ∑ j : Fin n, W i j * u i ^ 2 := by
      rw [← Finset.sum_mul]
      change (1 : ℝ) = nodeDeg W i * (1 / Real.sqrt (nodeDeg W i)) ^ 2
      have hne : nodeDeg W i ≠ 0 := ne_of_gt hdi
      rw [div_pow, one_pow, hsqi]
      field_simp [hne]
    have hmul1 : ∀ j : Fin n, W i j / Real.sqrt (nodeDeg W i * nodeDeg W j) * (1 : ℝ) =
        W i j / Real.sqrt (nodeDeg W i * nodeDeg W j) := fun _ => mul_one _
    simp_rw [hmul1]
    rw [hone, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq : Real.sqrt (nodeDeg W i * nodeDeg W j) =
        Real.sqrt (nodeDeg W i) * Real.sqrt (nodeDeg W j) :=
      Real.sqrt_mul (le_of_lt hdi) (nodeDeg W j)
    rw [hsq]
    dsimp only [u]
    ring
  have h2 :
      ∑ i : Fin n, ∑ j : Fin n, W i j * (u i ^ 2 - u i * u j) =
        ∑ i : Fin n, ∑ j : Fin n, W i j * (u j ^ 2 - u j * u i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hSymm j i]
  have hdouble :
      2 * vecDot (uniformVec 1) ((symNormLaplacian W).mulVec (uniformVec 1)) =
        ∑ i : Fin n, ∑ j : Fin n, W i j * (u i - u j) ^ 2 := by
    calc
      2 * vecDot (uniformVec 1) ((symNormLaplacian W).mulVec (uniformVec 1))
          = (∑ i : Fin n, ∑ j : Fin n, W i j * (u i ^ 2 - u i * u j)) +
              (∑ i : Fin n, ∑ j : Fin n, W i j * (u j ^ 2 - u j * u i)) := by
            rw [h1, ← h2]; ring
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (W i j * (u i ^ 2 - u i * u j) + W i j * (u j ^ 2 - u j * u i)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin n, ∑ j : Fin n, W i j * (u i - u j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

private lemma prod_one_sub_bounds {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ k ∈ s, 0 ≤ a k ∧ a k ≤ 1) :
    0 ≤ ∏ k ∈ s, (1 - a k) ∧ ∏ k ∈ s, (1 - a k) ≤ 1 ∧
      1 - ∏ k ∈ s, (1 - a k) ≤ ∑ k ∈ s, a k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hx := ha x (Finset.mem_insert_self x s)
    have hs : ∀ k ∈ s, 0 ≤ a k ∧ a k ≤ 1 := fun k hk =>
      ha k (Finset.mem_insert_of_mem hk)
    obtain ⟨hP0, hP1, hweier⟩ := ih hs
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma hasDerivAt_ndmEigenSol {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (β : ℝ) (evals : Fin m → ℝ) (evecs : Fin m → Fin n → ℝ)
    (hEig : ∀ k, (combLaplacian W).mulVec (evecs k) = fun i => evals k * evecs k i)
    (c₀ : Fin m → ℝ) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun s => ndmEigenSol β evals evecs c₀ s i)
      (-β * ((combLaplacian W).mulVec (ndmEigenSol β evals evecs c₀ t) i)) t := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun s => c₀ k * Real.exp (-β * evals k * s) * evecs k i)
        (c₀ k * (Real.exp (-β * evals k * t) * (-β * evals k)) * evecs k i) t := by
    intro k _
    have hlin : HasDerivAt (fun s => -β * evals k * s) (-β * evals k) t := by
      simpa using (hasDerivAt_id t).const_mul (-β * evals k)
    have hexp : HasDerivAt (fun s => Real.exp (-β * evals k * s))
        (Real.exp (-β * evals k * t) * (-β * evals k)) t := hlin.exp
    exact (hexp.const_mul (c₀ k)).mul_const (evecs k i)
  have hsum := HasDerivAt.fun_sum hterm
  have hrhs :
      (∑ k : Fin m, c₀ k * (Real.exp (-β * evals k * t) * (-β * evals k)) * evecs k i) =
        -β * ((combLaplacian W).mulVec (ndmEigenSol β evals evecs c₀ t) i) := by
    have hL :
        (combLaplacian W).mulVec (ndmEigenSol β evals evecs c₀ t) i =
          ∑ k : Fin m, c₀ k * Real.exp (-β * evals k * t) * (evals k * evecs k i) := by
      simp only [Matrix.mulVec, dotProduct, ndmEigenSol]
      calc
        ∑ j : Fin n, combLaplacian W i j *
            ∑ k : Fin m, c₀ k * Real.exp (-β * evals k * t) * evecs k j
            = ∑ j : Fin n, ∑ k : Fin m,
                c₀ k * Real.exp (-β * evals k * t) * (combLaplacian W i j * evecs k j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin m, ∑ j : Fin n,
                c₀ k * Real.exp (-β * evals k * t) * (combLaplacian W i j * evecs k j) :=
              Finset.sum_comm
        _ = ∑ k : Fin m, c₀ k * Real.exp (-β * evals k * t) *
                ((combLaplacian W).mulVec (evecs k) i) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.mul_sum]
              rfl
        _ = ∑ k : Fin m, c₀ k * Real.exp (-β * evals k * t) * (evals k * evecs k i) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hEig k]
    rw [hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simpa only [ndmEigenSol, hrhs] using hsum

/-! ### Suite 1: Graph Laplacian Algebra, Dirichlet Energy & NDM Mass-Conservation Dichotomy -/

/-- **Suite 1 (`Table 2 Row 1, M10-M11` & Verbatim Erratum 1)**:
    Establishes symmetry, constant nullspace, Dirichlet energy PSD characterization, exact
    forced/homogeneous combinatorial NDM mass balance (`sum (NDM_rhs) = sum a_i`, refuting
    unqualified mass-preservation for nonzero source `a`), `L^2` Lyapunov dissipation, and the
    exact conservation dichotomy for the symmetrically normalized Laplacian `L_sym` (Raj et al.
    2012, 2015): `L_sym` conserves `sqrt(d)`-weighted mass while strictly dissipating unweighted
    total mass from uniform states on every non-regular connectome. -/
theorem solution_ndm_laplacian_and_conservation
    {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsUndirectedConnectome W) :
    (combLaplacian W)ᵀ = combLaplacian W ∧
    (∀ c i, (combLaplacian W).mulVec (uniformVec c) i = 0) ∧
    (∀ x, vecDot x ((combLaplacian W).mulVec x) = dirichletEnergy W x) ∧
    (∀ x, 0 ≤ dirichletEnergy W x) ∧
    (∀ x, dirichletEnergy W x = 0 ↔ ∀ i j, 0 < W i j → x i = x j) ∧
    (∀ β a x, totalMass (ndmRhs W β a x) = totalMass a) ∧
    (∀ β x, 0 ≤ β → vecDot x (ndmRhs W β 0 x) = -β * dirichletEnergy W x ∧
      vecDot x (ndmRhs W β 0 x) ≤ 0) ∧
    ((∀ i, 0 < nodeDeg W i) →
      (∀ β x, sqrtDegWeightedMass W (ndmSymRhs W β 0 x) = 0) ∧
      vecDot (uniformVec 1) ((symNormLaplacian W).mulVec (uniformVec 1)) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          W i j * (1 / Real.sqrt (nodeDeg W i) - 1 / Real.sqrt (nodeDeg W j)) ^ 2 ∧
      (vecDot (uniformVec 1) ((symNormLaplacian W).mulVec (uniformVec 1)) = 0 ↔
        ∀ i j, 0 < W i j → nodeDeg W i = nodeDeg W j) ∧
      (∀ β, 0 < β → (∃ i j, 0 < W i j ∧ nodeDeg W i ≠ nodeDeg W j) →
        totalMass (ndmSymRhs W β 0 (uniformVec 1)) < 0)) := by
  rcases hW with ⟨hSymm, hNonneg, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, combLaplacian, Matrix.of_apply]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h', hSymm j i]
  · intro c i; exact combLaplacian_mulVec_uniform W c i
  · intro x; exact dirichlet_identity hSymm x
  · intro x
    unfold dirichletEnergy
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hNonneg i j) (sq_nonneg _))
  · intro x
    unfold dirichletEnergy
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ ∑ j : Fin n, W i j * (x i - x j) ^ 2 := fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hNonneg i j) (sq_nonneg _)
    constructor
    · intro h0 i j hpos
      have hsum0 : ∑ i' : Fin n, ∑ j' : Fin n, W i' j' * (x i' - x j') ^ 2 = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hsum0
      have hi := hsum0 i (Finset.mem_univ i)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => mul_nonneg (hNonneg i j') (sq_nonneg _))] at hi
      have hij := hi j (Finset.mem_univ j)
      rcases mul_eq_zero.mp hij with hW0 | hsq0
      · linarith
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro hconst
      have hsum0 : ∑ i : Fin n, ∑ j : Fin n, W i j * (x i - x j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rcases eq_or_lt_of_le (hNonneg i j) with h0 | hpos
        · simp [← h0]
        · rw [hconst i j hpos, sub_self]; ring
      rw [hsum0]; ring
  · intro β a x
    unfold totalMass ndmRhs
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_combLaplacian_mulVec hSymm x]
    ring
  · intro β x hβ
    have hdot : vecDot x (ndmRhs W β 0 x) = -β * dirichletEnergy W x := by
      unfold vecDot ndmRhs
      simp only [Pi.zero_apply, add_zero]
      have hpull :
          ∑ i : Fin n, x i * (-β * (combLaplacian W).mulVec x i) =
            -β * vecDot x ((combLaplacian W).mulVec x) := by
        unfold vecDot
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, dirichlet_identity hSymm x]
    have hE : 0 ≤ dirichletEnergy W x := by
      unfold dirichletEnergy
      exact mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (hNonneg i j) (sq_nonneg _))
    exact ⟨hdot, by nlinarith⟩
  · intro hDegPos
    have hquad := symNormLaplacian_ones_quad hSymm hDegPos
    have hiff :
        vecDot (uniformVec 1) ((symNormLaplacian W).mulVec (uniformVec 1)) = 0 ↔
          ∀ i j, 0 < W i j → nodeDeg W i = nodeDeg W j := by
      rw [hquad]
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ ∑ j : Fin n,
            W i j * (1 / Real.sqrt (nodeDeg W i) - 1 / Real.sqrt (nodeDeg W j)) ^ 2 :=
        fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hNonneg i j) (sq_nonneg _)
      constructor
      · intro h0 i j hpos
        have hsum0 :
            ∑ i' : Fin n, ∑ j' : Fin n,
              W i' j' * (1 / Real.sqrt (nodeDeg W i') - 1 / Real.sqrt (nodeDeg W j')) ^ 2 = 0 := by
          linarith
        rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hsum0
        have hi := hsum0 i (Finset.mem_univ i)
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => mul_nonneg (hNonneg i j') (sq_nonneg _))] at hi
        rcases mul_eq_zero.mp (hi j (Finset.mem_univ j)) with hW0 | hsq0
        · linarith
        · have heq : 1 / Real.sqrt (nodeDeg W i) = 1 / Real.sqrt (nodeDeg W j) :=
            sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          have hsi : Real.sqrt (nodeDeg W i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hDegPos i))
          have hsj : Real.sqrt (nodeDeg W j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hDegPos j))
          have hsqr : Real.sqrt (nodeDeg W i) = Real.sqrt (nodeDeg W j) := by
            have := congrArg Inv.inv heq
            simpa using this
          exact (Real.sqrt_inj (le_of_lt (hDegPos i)) (le_of_lt (hDegPos j))).mp hsqr
      · intro hreg
        have hsum0 :
            ∑ i : Fin n, ∑ j : Fin n,
              W i j * (1 / Real.sqrt (nodeDeg W i) - 1 / Real.sqrt (nodeDeg W j)) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          rcases eq_or_lt_of_le (hNonneg i j) with h0 | hpos
          · simp [← h0]
          · rw [hreg i j hpos, sub_self]; ring
        rw [hsum0]; ring
    refine ⟨?_, hquad, hiff, ?_⟩
    · intro β x
      unfold sqrtDegWeightedMass ndmSymRhs
      simp only [Pi.zero_apply, add_zero]
      have hpull :
          ∑ i : Fin n, Real.sqrt (nodeDeg W i) * (-β * (symNormLaplacian W).mulVec x i) =
            -β * sqrtDegWeightedMass W ((symNormLaplacian W).mulVec x) := by
        unfold sqrtDegWeightedMass
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, sum_sqrtDeg_symNormLaplacian hSymm hDegPos x, mul_zero]
    · intro β hβ ⟨i₀, j₀, hWpos, hne⟩
      have hqnn : 0 ≤ vecDot (uniformVec 1) ((symNormLaplacian W).mulVec (uniformVec 1)) := by
        rw [hquad]
        exact mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg (hNonneg i j) (sq_nonneg _))
      have hqpos : 0 < vecDot (uniformVec 1) ((symNormLaplacian W).mulVec (uniformVec 1)) := by
        rcases eq_or_lt_of_le hqnn with h0 | hpos
        · exfalso
          exact hne ((hiff.mp h0.symm) i₀ j₀ hWpos)
        · exact hpos
      have hmass :
          totalMass (ndmSymRhs W β 0 (uniformVec 1)) =
            -β * vecDot (uniformVec 1) ((symNormLaplacian W).mulVec (uniformVec 1)) := by
        unfold totalMass ndmSymRhs vecDot uniformVec
        simp only [Pi.zero_apply, add_zero, one_mul]
        rw [Finset.mul_sum]
      rw [hmass]
      nlinarith

/-! ### Suite 2: Closed-Form Spectral, Duhamel & Sparse Impulse NDM Solutions -/

/-- **Suite 2 (`Table 2 Rows 1 & 3, M10, M11, M18` & Verbatim Erratum 2)**:
    Proves exact `HasDerivAt` ODE satisfaction for homogeneous NDM eigenmode solutions (`M11`),
    constant-source Duhamel closed-form modes (`M10`), and the exact Green's-function closed-form
    solution of the linear Sparse Impulse Sources model (`M18`, Yang et al. 2019) with jump `alpha`
    at `t_0` — formally refuting Table 2 Row 1's claim that homogeneous NDM is the "Only model
    with closed-form solution" / "only analytical model" — plus monotone spectral `L^2` contraction. -/
theorem solution_ndm_closed_form_and_sparse_impulse
    {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (evals : Fin m → ℝ) (evecs : Fin m → Fin n → ℝ)
    (hEig : ∀ k, (combLaplacian W).mulVec (evecs k) = fun i => evals k * evecs k i) :
    (∀ β c₀ i, ndmEigenSol β evals evecs c₀ 0 i = ∑ k : Fin m, c₀ k * evecs k i) ∧
    (∀ β c₀ t i,
      HasDerivAt (fun s => ndmEigenSol β evals evecs c₀ s i)
        (-β * ((combLaplacian W).mulVec (ndmEigenSol β evals evecs c₀ t) i)) t) ∧
    (∀ β lam x₀ a₀, ndmConstSourceMode β lam x₀ a₀ 0 = x₀) ∧
    (∀ β lam x₀ a₀ t,
      HasDerivAt (fun s => ndmConstSourceMode β lam x₀ a₀ s)
        (-β * lam * ndmConstSourceMode β lam x₀ a₀ t + a₀) t) ∧
    (∀ β t₀ c₀ cα t i, t < t₀ →
      sparseImpulseEigenSol β t₀ evals evecs c₀ cα t i = ndmEigenSol β evals evecs c₀ t i) ∧
    (∀ β t₀ c₀ cα i,
      sparseImpulseEigenSol β t₀ evals evecs c₀ cα t₀ i - ndmEigenSol β evals evecs c₀ t₀ i =
        ∑ k : Fin m, cα k * evecs k i) ∧
    (∀ β t₀ c₀ cα t i, t₀ < t →
      HasDerivAt (fun s => sparseImpulseEigenSol β t₀ evals evecs c₀ cα s i)
        (-β * ((combLaplacian W).mulVec (sparseImpulseEigenSol β t₀ evals evecs c₀ cα t) i)) t) ∧
    (∀ β (c₀ : Fin m → ℝ) t₁ t₂, 0 ≤ β → (∀ k, 0 ≤ evals k) → t₁ ≤ t₂ →
      ∑ k : Fin m, (c₀ k * Real.exp (-β * evals k * t₂)) ^ 2 ≤
        ∑ k : Fin m, (c₀ k * Real.exp (-β * evals k * t₁)) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β c₀ i
    simp [ndmEigenSol]
  · intro β c₀ t i
    exact hasDerivAt_ndmEigenSol W β evals evecs hEig c₀ t i
  · intro β lam x₀ a₀
    unfold ndmConstSourceMode
    by_cases h : β * lam = 0 <;> simp [h]
  · intro β lam x₀ a₀ t
    unfold ndmConstSourceMode
    by_cases h : β * lam = 0
    · simp only [h, ite_true]
      have hneg : -β * lam = 0 := by linarith
      rw [hneg, zero_mul, zero_add]
      have hd : HasDerivAt (fun s => x₀ + a₀ * s) (0 + a₀ * 1) t :=
        (hasDerivAt_const t x₀).fun_add ((hasDerivAt_id t).const_mul a₀)
      simpa using hd
    · simp only [h, ite_false]
      have hlin : HasDerivAt (fun s => -β * lam * s) (-β * lam) t := by
        simpa using (hasDerivAt_id t).const_mul (-β * lam)
      have hexp : HasDerivAt (fun s => Real.exp (-β * lam * s))
          (Real.exp (-β * lam * t) * (-β * lam)) t := hlin.exp
      have h1 : HasDerivAt (fun s => x₀ * Real.exp (-β * lam * s))
          (x₀ * (Real.exp (-β * lam * t) * (-β * lam))) t := hexp.const_mul x₀
      have hsub : HasDerivAt (fun s => 1 - Real.exp (-β * lam * s))
          (0 - Real.exp (-β * lam * t) * (-β * lam)) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_sub hexp
      have h2 : HasDerivAt (fun s => a₀ * (1 - Real.exp (-β * lam * s)) / (β * lam))
          (a₀ * (0 - Real.exp (-β * lam * t) * (-β * lam)) / (β * lam)) t :=
        (hsub.const_mul a₀).div_const (β * lam)
      have htot := h1.fun_add h2
      have hval :
          x₀ * (Real.exp (-β * lam * t) * (-β * lam)) +
            a₀ * (0 - Real.exp (-β * lam * t) * (-β * lam)) / (β * lam) =
          -β * lam * (x₀ * Real.exp (-β * lam * t) +
            a₀ * (1 - Real.exp (-β * lam * t)) / (β * lam)) + a₀ := by
        obtain ⟨hβne, hlamne⟩ := mul_ne_zero_iff.mp h
        field_simp [hβne, hlamne]
        ring
      rwa [hval] at htot
  · intro β t₀ c₀ cα t i hlt
    unfold sparseImpulseEigenSol
    have hnot : ¬ (t₀ ≤ t) := not_le.mpr hlt
    simp [hnot]
  · intro β t₀ c₀ cα i
    unfold sparseImpulseEigenSol ndmEigenSol
    simp
  · intro β t₀ c₀ cα t i ht
    have h1 := hasDerivAt_ndmEigenSol W β evals evecs hEig c₀ t i
    have hshift : HasDerivAt (fun s => s - t₀) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t₀
    have h2 : HasDerivAt (fun s => ndmEigenSol β evals evecs cα (s - t₀) i)
        (-β * ((combLaplacian W).mulVec (ndmEigenSol β evals evecs cα (t - t₀)) i)) t := by
      have hc := (hasDerivAt_ndmEigenSol W β evals evecs hEig cα (t - t₀) i).comp t hshift
      simpa only [Function.comp_def, mul_one] using hc
    have hsum := h1.add h2
    have hev :
        (fun s => sparseImpulseEigenSol β t₀ evals evecs c₀ cα s i) =ᶠ[nhds t]
          (fun s => ndmEigenSol β evals evecs c₀ s i + ndmEigenSol β evals evecs cα (s - t₀) i) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hle : t₀ ≤ s := le_of_lt hs
      simp [sparseImpulseEigenSol, hle]
    have hadd :
        -β * ((combLaplacian W).mulVec (ndmEigenSol β evals evecs c₀ t) i) +
          -β * ((combLaplacian W).mulVec (ndmEigenSol β evals evecs cα (t - t₀)) i) =
        -β * ((combLaplacian W).mulVec (sparseImpulseEigenSol β t₀ evals evecs c₀ cα t) i) := by
      have hle : t₀ ≤ t := le_of_lt ht
      have hvec :
          sparseImpulseEigenSol β t₀ evals evecs c₀ cα t =
            ndmEigenSol β evals evecs c₀ t + ndmEigenSol β evals evecs cα (t - t₀) := by
        ext j
        simp [sparseImpulseEigenSol, hle]
      rw [hvec, Matrix.mulVec_add, Pi.add_apply]
      ring
    rw [← hadd]
    exact hsum.congr_of_eventuallyEq hev
  · intro β c₀ t₁ t₂ hβ hEval hle
    refine Finset.sum_le_sum fun k _ => ?_
    have hexp_le : Real.exp (-β * evals k * t₂) ≤ Real.exp (-β * evals k * t₁) := by
      apply Real.exp_le_exp.mpr
      have hprod : 0 ≤ β * evals k := mul_nonneg hβ (hEval k)
      nlinarith
    have hexp_pos2 : 0 ≤ Real.exp (-β * evals k * t₂) := le_of_lt (Real.exp_pos _)
    have hexp_pos1 : 0 ≤ Real.exp (-β * evals k * t₁) := le_of_lt (Real.exp_pos _)
    have hsq : Real.exp (-β * evals k * t₂) ^ 2 ≤ Real.exp (-β * evals k * t₁) ^ 2 := by
      nlinarith
    have hc : 0 ≤ c₀ k ^ 2 := sq_nonneg (c₀ k)
    calc
      (c₀ k * Real.exp (-β * evals k * t₂)) ^ 2 = c₀ k ^ 2 * Real.exp (-β * evals k * t₂) ^ 2 := by ring
      _ ≤ c₀ k ^ 2 * Real.exp (-β * evals k * t₁) ^ 2 := mul_le_mul_of_nonneg_left hsq hc
      _ = (c₀ k * Real.exp (-β * evals k * t₁)) ^ 2 := by ring

/-! ### Suite 3: Logistic Network Diffusion / Graph Fisher-Kolmogorov Dynamics -/

/-- **Suite 3 (`Table 1 Row 1, M1` & `Table 2 Row 2, M16`)**:
    Proves positive invariance of `[0, 1]^n` (Nagumo subtangentiality), exact uniform equilibria
    `0` and `1`, exact diffusion-independence of total burden rate
    `sum (dx_i/dt) = alpha sum x_i (1 - x_i) <= alpha n / 4`, and the exact closed-form Verhulst
    ODE solution on the spatially uniform invariant subspace. -/
theorem solution_logistic_ndm_invariance_and_verhulst
    {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsUndirectedConnectome W) :
    (∀ β α i, logisticNDMRhs W β α (uniformVec 0) i = 0 ∧
      logisticNDMRhs W β α (uniformVec 1) i = 0) ∧
    (∀ β α x i, 0 ≤ β → (∀ j, 0 ≤ x j ∧ x j ≤ 1) → x i = 0 →
      0 ≤ logisticNDMRhs W β α x i) ∧
    (∀ β α x i, 0 ≤ β → (∀ j, 0 ≤ x j ∧ x j ≤ 1) → x i = 1 →
      logisticNDMRhs W β α x i ≤ 0) ∧
    (∀ β α x, totalMass (logisticNDMRhs W β α x) = α * ∑ i : Fin n, x i * (1 - x i)) ∧
    (∀ β α x, 0 ≤ α → (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
      0 ≤ totalMass (logisticNDMRhs W β α x) ∧
      totalMass (logisticNDMRhs W β α x) ≤ α * (n : ℝ) / 4) ∧
    (∀ β α c₀ t i, 0 < c₀ → c₀ < 1 →
      0 < 1 - c₀ + c₀ * Real.exp (α * t) ∧
      0 < verhulstClosedForm c₀ α t ∧ verhulstClosedForm c₀ α t < 1 ∧
      verhulstClosedForm c₀ α 0 = c₀ ∧
      HasDerivAt (fun s => verhulstClosedForm c₀ α s)
        (logisticNDMRhs W β α (uniformVec (verhulstClosedForm c₀ α t)) i) t) := by
  rcases hW with ⟨hSymm, hNonneg, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β α i
    simp [logisticNDMRhs, combLaplacian_mulVec_uniform, uniformVec]
  · intro β α x i hβ hbox hxi
    unfold logisticNDMRhs
    rw [combLaplacian_mulVec_sum_diff, hxi]
    have hsum : 0 ≤ ∑ j : Fin n, W i j * x j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hNonneg i j) (hbox j).1
    have hrew : ∑ j : Fin n, W i j * (0 - x j) = -(∑ j : Fin n, W i j * x j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    nlinarith
  · intro β α x i hβ hbox hxi
    unfold logisticNDMRhs
    rw [combLaplacian_mulVec_sum_diff, hxi]
    have hsum : 0 ≤ ∑ j : Fin n, W i j * (1 - x j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hNonneg i j) (by linarith [(hbox j).2])
    nlinarith
  · intro β α x
    unfold totalMass logisticNDMRhs
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_combLaplacian_mulVec hSymm x, mul_zero, zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  · intro β α x hα hbox
    have htot : totalMass (logisticNDMRhs W β α x) = α * ∑ i : Fin n, x i * (1 - x i) := by
      unfold totalMass logisticNDMRhs
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_combLaplacian_mulVec hSymm x, mul_zero, zero_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [htot]
    have hnn : 0 ≤ ∑ i : Fin n, x i * (1 - x i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hbox i).1 (by linarith [(hbox i).2])
    have hub : ∑ i : Fin n, x i * (1 - x i) ≤ (n : ℝ) / 4 := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i * (1 - x i) ≤ (1 / 4 : ℝ) := by
        intro i _
        have hsq : 0 ≤ (x i - 1 / 2) ^ 2 := sq_nonneg _
        linarith
      calc
        ∑ i : Fin n, x i * (1 - x i) ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := Finset.sum_le_sum hterm
        _ = (n : ℝ) / 4 := by simp [div_eq_mul_inv]
    exact ⟨mul_nonneg hα hnn, by nlinarith⟩
  · intro β α c₀ t i hc0 hc1
    have hexp : 0 < Real.exp (α * t) := Real.exp_pos (α * t)
    have hden : 0 < 1 - c₀ + c₀ * Real.exp (α * t) := by nlinarith
    have hnum : 0 < c₀ * Real.exp (α * t) := mul_pos hc0 hexp
    have hv_pos : 0 < verhulstClosedForm c₀ α t := div_pos hnum hden
    have hv_lt1 : verhulstClosedForm c₀ α t < 1 := by
      unfold verhulstClosedForm
      rw [div_lt_one hden]
      linarith
    have hv0 : verhulstClosedForm c₀ α 0 = c₀ := by
      unfold verhulstClosedForm
      simp
    have hlin : HasDerivAt (fun s => α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have hexpd : HasDerivAt (fun s => Real.exp (α * s)) (Real.exp (α * t) * α) t := hlin.exp
    have hnumd : HasDerivAt (fun s => c₀ * Real.exp (α * s)) (c₀ * (Real.exp (α * t) * α)) t :=
      hexpd.const_mul c₀
    have hdend : HasDerivAt (fun s => 1 - c₀ + c₀ * Real.exp (α * s))
        (0 + c₀ * (Real.exp (α * t) * α)) t :=
      (hasDerivAt_const t (1 - c₀)).fun_add hnumd
    have hdiv : HasDerivAt (fun s => c₀ * Real.exp (α * s) / (1 - c₀ + c₀ * Real.exp (α * s)))
        ((c₀ * (Real.exp (α * t) * α) * (1 - c₀ + c₀ * Real.exp (α * t)) -
          c₀ * Real.exp (α * t) * (0 + c₀ * (Real.exp (α * t) * α))) /
            (1 - c₀ + c₀ * Real.exp (α * t)) ^ 2) t :=
      HasDerivAt.div hnumd hdend (ne_of_gt hden)
    have hrhs :
        (c₀ * (Real.exp (α * t) * α) * (1 - c₀ + c₀ * Real.exp (α * t)) -
          c₀ * Real.exp (α * t) * (0 + c₀ * (Real.exp (α * t) * α))) /
            (1 - c₀ + c₀ * Real.exp (α * t)) ^ 2 =
          logisticNDMRhs W β α (uniformVec (verhulstClosedForm c₀ α t)) i := by
      unfold logisticNDMRhs
      rw [combLaplacian_mulVec_uniform]
      unfold uniformVec verhulstClosedForm
      have hne : 1 - c₀ + c₀ * Real.exp (α * t) ≠ 0 := ne_of_gt hden
      field_simp [hne]
      ring
    exact ⟨hden, hv_pos, hv_lt1, hv0, by simpa only [verhulstClosedForm, hrhs] using hdiv⟩

/-! ### Suite 4: Graph Heterodimer Kinetics, Stability Threshold `R_0` & Exact FK Reduction -/

/-- **Suite 4 (`Table 1 Row 2, M2-M3` & Verbatim Erratum 4c)**:
    Establishes exact disease-free `(k_0/k_1, 0)` and endemic `(k_2/k_12, q_dagger)` equilibria,
    transcritical threshold `R_0 = k_0 k_12 / (k_1 k_2)`, exact Hurwitz Jacobian stability switch
    at `R_0 = 1`, global Nagumo box invariance on `[0, k_0/k_1]^n x [0, inf)^n`, sub-threshold
    global Lyapunov extinction rate `k_2 (1 - R_0)`, and the exact algebraic reduction from the
    2-species Graph Heterodimer model to 1-species Logistic NDM on the homeostatic manifold
    `p + q = k_0 / k_1` under equal clearance `k_1 = k_2` (plus exact drift `(k_1 - k_2) q`
    breaking invariance when `k_1 != k_2`). -/
theorem solution_heterodimer_threshold_stability_and_fk_reduction
    {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsUndirectedConnectome W)
    {k₀ k₁ k₂ k₁₂ : ℝ} (hk0 : 0 < k₀) (hk1 : 0 < k₁) (hk2 : 0 < k₂) (hk12 : 0 < k₁₂) :
    (∀ β i,
      heterodimerHealthyRhs W β k₀ k₁ k₁₂ (uniformVec (heterodimerHealthyEq k₀ k₁)) (uniformVec 0) i = 0 ∧
      heterodimerToxicRhs W β k₂ k₁₂ (uniformVec (heterodimerHealthyEq k₀ k₁)) (uniformVec 0) i = 0) ∧
    (∀ β i,
      heterodimerHealthyRhs W β k₀ k₁ k₁₂
        (uniformVec (heterodimerEndemicP k₂ k₁₂)) (uniformVec (heterodimerEndemicQ k₀ k₁ k₂ k₁₂)) i = 0 ∧
      heterodimerToxicRhs W β k₂ k₁₂
        (uniformVec (heterodimerEndemicP k₂ k₁₂)) (uniformVec (heterodimerEndemicQ k₀ k₁ k₂ k₁₂)) i = 0) ∧
    (0 < heterodimerEndemicQ k₀ k₁ k₂ k₁₂ ↔ 1 < heterodimerR0 k₀ k₁ k₂ k₁₂) ∧
    (hetJacTrace k₁ k₂ k₁₂ (heterodimerHealthyEq k₀ k₁) 0 = -k₁ + k₂ * (heterodimerR0 k₀ k₁ k₂ k₁₂ - 1) ∧
      hetJacDet k₁ k₂ k₁₂ (heterodimerHealthyEq k₀ k₁) 0 = k₁ * k₂ * (1 - heterodimerR0 k₀ k₁ k₂ k₁₂) ∧
      ((hetJacTrace k₁ k₂ k₁₂ (heterodimerHealthyEq k₀ k₁) 0 < 0 ∧
        0 < hetJacDet k₁ k₂ k₁₂ (heterodimerHealthyEq k₀ k₁) 0) ↔ heterodimerR0 k₀ k₁ k₂ k₁₂ < 1)) ∧
    (1 < heterodimerR0 k₀ k₁ k₂ k₁₂ →
      hetJacTrace k₁ k₂ k₁₂ (heterodimerEndemicP k₂ k₁₂) (heterodimerEndemicQ k₀ k₁ k₂ k₁₂) =
        -k₁ * heterodimerR0 k₀ k₁ k₂ k₁₂ ∧
      hetJacTrace k₁ k₂ k₁₂ (heterodimerEndemicP k₂ k₁₂) (heterodimerEndemicQ k₀ k₁ k₂ k₁₂) < 0 ∧
      hetJacDet k₁ k₂ k₁₂ (heterodimerEndemicP k₂ k₁₂) (heterodimerEndemicQ k₀ k₁ k₂ k₁₂) =
        k₁ * k₂ * (heterodimerR0 k₀ k₁ k₂ k₁₂ - 1) ∧
      0 < hetJacDet k₁ k₂ k₁₂ (heterodimerEndemicP k₂ k₁₂) (heterodimerEndemicQ k₀ k₁ k₂ k₁₂)) ∧
    (∀ β p q i, 0 ≤ β → (∀ j, 0 ≤ p j ∧ p j ≤ heterodimerHealthyEq k₀ k₁) → (∀ j, 0 ≤ q j) →
      (p i = 0 → 0 < heterodimerHealthyRhs W β k₀ k₁ k₁₂ p q i) ∧
      (p i = heterodimerHealthyEq k₀ k₁ → heterodimerHealthyRhs W β k₀ k₁ k₁₂ p q i ≤ 0) ∧
      (q i = 0 → 0 ≤ heterodimerToxicRhs W β k₂ k₁₂ p q i)) ∧
    (∀ β p q, (∀ j, p j ≤ heterodimerHealthyEq k₀ k₁) → (∀ j, 0 ≤ q j) →
      totalMass (heterodimerToxicRhs W β k₂ k₁₂ p q) ≤
        -k₂ * (1 - heterodimerR0 k₀ k₁ k₂ k₁₂) * totalMass q) ∧
    (∀ β p q i,
      heterodimerHealthyRhs W β k₀ k₁ k₁₂ p q i + heterodimerToxicRhs W β k₂ k₁₂ p q i =
        -β * ((combLaplacian W).mulVec (fun j => p j + q j) i) +
          k₀ - k₁ * (p i + q i) + (k₁ - k₂) * q i) ∧
    (k₁ = k₂ → ∀ β c i,
      heterodimerHealthyRhs W β k₀ k₁ k₁₂
        (fun j => heterodimerHealthyEq k₀ k₁ - heterodimerEndemicQ k₀ k₁ k₁ k₁₂ * c j)
        (fun j => heterodimerEndemicQ k₀ k₁ k₁ k₁₂ * c j) i +
      heterodimerToxicRhs W β k₁ k₁₂
        (fun j => heterodimerHealthyEq k₀ k₁ - heterodimerEndemicQ k₀ k₁ k₁ k₁₂ * c j)
        (fun j => heterodimerEndemicQ k₀ k₁ k₁ k₁₂ * c j) i = 0 ∧
      heterodimerToxicRhs W β k₁ k₁₂
        (fun j => heterodimerHealthyEq k₀ k₁ - heterodimerEndemicQ k₀ k₁ k₁ k₁₂ * c j)
        (fun j => heterodimerEndemicQ k₀ k₁ k₁ k₁₂ * c j) i =
        heterodimerEndemicQ k₀ k₁ k₁ k₁₂ *
          logisticNDMRhs W β (k₁ * (heterodimerR0 k₀ k₁ k₁ k₁₂ - 1)) c i) := by
  rcases hW with ⟨hSymm, hNonneg, _⟩
  have hk1ne : k₁ ≠ 0 := ne_of_gt hk1
  have hk2ne : k₂ ≠ 0 := ne_of_gt hk2
  have hk12ne : k₁₂ ≠ 0 := ne_of_gt hk12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β i
    unfold heterodimerHealthyRhs heterodimerToxicRhs heterodimerHealthyEq
    rw [combLaplacian_mulVec_uniform, combLaplacian_mulVec_uniform]
    unfold uniformVec
    constructor <;> field_simp [hk1ne] <;> ring
  · intro β i
    unfold heterodimerHealthyRhs heterodimerToxicRhs heterodimerEndemicP heterodimerEndemicQ
    rw [combLaplacian_mulVec_uniform, combLaplacian_mulVec_uniform]
    unfold uniformVec
    constructor <;> field_simp [hk2ne, hk12ne] <;> ring
  · unfold heterodimerEndemicQ heterodimerR0
    have hden1 : 0 < k₂ * k₁₂ := mul_pos hk2 hk12
    have hden2 : 0 < k₁ * k₂ := mul_pos hk1 hk2
    rw [div_pos_iff_of_pos_right hden1, one_lt_div hden2]
    constructor <;> intro h <;> linarith
  · have htr :
        hetJacTrace k₁ k₂ k₁₂ (heterodimerHealthyEq k₀ k₁) 0 =
          -k₁ + k₂ * (heterodimerR0 k₀ k₁ k₂ k₁₂ - 1) := by
      unfold hetJacTrace heterodimerHealthyEq heterodimerR0
      field_simp [hk1ne, hk2ne]; ring
    have hdet :
        hetJacDet k₁ k₂ k₁₂ (heterodimerHealthyEq k₀ k₁) 0 =
          k₁ * k₂ * (1 - heterodimerR0 k₀ k₁ k₂ k₁₂) := by
      unfold hetJacDet heterodimerHealthyEq heterodimerR0
      field_simp [hk1ne, hk2ne]; ring
    refine ⟨htr, hdet, ?_⟩
    rw [htr, hdet]
    constructor
    · intro ⟨_, hd⟩
      have hprod : 0 < k₁ * k₂ := mul_pos hk1 hk2
      nlinarith
    · intro hR
      have hprod : 0 < k₁ * k₂ := mul_pos hk1 hk2
      exact ⟨by nlinarith, by nlinarith⟩
  · intro hR
    have htr :
        hetJacTrace k₁ k₂ k₁₂ (heterodimerEndemicP k₂ k₁₂) (heterodimerEndemicQ k₀ k₁ k₂ k₁₂) =
          -k₁ * heterodimerR0 k₀ k₁ k₂ k₁₂ := by
      unfold hetJacTrace heterodimerEndemicP heterodimerEndemicQ heterodimerR0
      field_simp [hk1ne, hk2ne, hk12ne]; ring
    have hdet :
        hetJacDet k₁ k₂ k₁₂ (heterodimerEndemicP k₂ k₁₂) (heterodimerEndemicQ k₀ k₁ k₂ k₁₂) =
          k₁ * k₂ * (heterodimerR0 k₀ k₁ k₂ k₁₂ - 1) := by
      unfold hetJacDet heterodimerEndemicP heterodimerEndemicQ heterodimerR0
      field_simp [hk1ne, hk2ne, hk12ne]; ring
    have hRpos : 0 < heterodimerR0 k₀ k₁ k₂ k₁₂ := by linarith
    refine ⟨htr, by rw [htr]; nlinarith, hdet, by rw [hdet]; nlinarith [mul_pos hk1 hk2]⟩
  · intro β p q i hβ hp hq
    refine ⟨?_, ?_, ?_⟩
    · intro hpi
      unfold heterodimerHealthyRhs
      rw [combLaplacian_mulVec_sum_diff, hpi]
      have hsum : 0 ≤ ∑ j : Fin n, W i j * p j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hNonneg i j) (hp j).1
      have hrew : ∑ j : Fin n, W i j * (0 - p j) = -(∑ j : Fin n, W i j * p j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]
      nlinarith
    · intro hpi
      unfold heterodimerHealthyRhs
      rw [combLaplacian_mulVec_sum_diff, hpi]
      have hsum : 0 ≤ ∑ j : Fin n, W i j * (heterodimerHealthyEq k₀ k₁ - p j) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hNonneg i j) (by linarith [(hp j).2])
      have hclear : k₀ - k₁ * heterodimerHealthyEq k₀ k₁ = 0 := by
        unfold heterodimerHealthyEq; field_simp [hk1ne]; ring
      have hpeq : 0 ≤ heterodimerHealthyEq k₀ k₁ := le_of_lt (div_pos hk0 hk1)
      have hconv : 0 ≤ k₁₂ * heterodimerHealthyEq k₀ k₁ * q i :=
        mul_nonneg (mul_nonneg (le_of_lt hk12) hpeq) (hq i)
      nlinarith
    · intro hqi
      unfold heterodimerToxicRhs
      rw [combLaplacian_mulVec_sum_diff, hqi]
      have hsum : 0 ≤ ∑ j : Fin n, W i j * q j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hNonneg i j) (hq j)
      have hrew : ∑ j : Fin n, W i j * (0 - q j) = -(∑ j : Fin n, W i j * q j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]
      nlinarith
  · intro β p q hp hq
    have hmass :
        totalMass (heterodimerToxicRhs W β k₂ k₁₂ p q) =
          ∑ i : Fin n, (-k₂ + k₁₂ * p i) * q i := by
      unfold totalMass heterodimerToxicRhs
      have hsplit :
          ∑ i : Fin n, (-β * (combLaplacian W).mulVec q i - k₂ * q i + k₁₂ * p i * q i) =
            -β * (∑ i : Fin n, (combLaplacian W).mulVec q i) +
              ∑ i : Fin n, (-k₂ + k₁₂ * p i) * q i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit, sum_combLaplacian_mulVec hSymm q, mul_zero, zero_add]
    rw [hmass]
    have hrate : -k₂ + k₁₂ * heterodimerHealthyEq k₀ k₁ = -k₂ * (1 - heterodimerR0 k₀ k₁ k₂ k₁₂) := by
      unfold heterodimerHealthyEq heterodimerR0
      field_simp [hk1ne, hk2ne]; ring
    calc
      ∑ i : Fin n, (-k₂ + k₁₂ * p i) * q i
          ≤ ∑ i : Fin n, (-k₂ + k₁₂ * heterodimerHealthyEq k₀ k₁) * q i := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hle : -k₂ + k₁₂ * p i ≤ -k₂ + k₁₂ * heterodimerHealthyEq k₀ k₁ := by
          nlinarith [hp i]
        exact mul_le_mul_of_nonneg_right hle (hq i)
      _ = (-k₂ + k₁₂ * heterodimerHealthyEq k₀ k₁) * totalMass q := by
        unfold totalMass; rw [← Finset.mul_sum]
      _ = -k₂ * (1 - heterodimerR0 k₀ k₁ k₂ k₁₂) * totalMass q := by rw [hrate]
  · intro β p q i
    unfold heterodimerHealthyRhs heterodimerToxicRhs
    have hadd : (combLaplacian W).mulVec (fun j => p j + q j) i =
        (combLaplacian W).mulVec p i + (combLaplacian W).mulVec q i := by
      change (combLaplacian W).mulVec (p + q) i = _
      rw [Matrix.mulVec_add, Pi.add_apply]
    rw [hadd]
    ring
  · intro heq β c i
    subst heq
    set qd := heterodimerEndemicQ k₀ k₁ k₁ k₁₂
    constructor
    · unfold heterodimerHealthyRhs heterodimerToxicRhs
      have hadd :
          (combLaplacian W).mulVec (fun j => heterodimerHealthyEq k₀ k₁ - qd * c j) i +
            (combLaplacian W).mulVec (fun j => qd * c j) i = 0 := by
        have hsumvec :
            (fun j => heterodimerHealthyEq k₀ k₁ - qd * c j) + (fun j => qd * c j) =
              uniformVec (heterodimerHealthyEq k₀ k₁) := by
          ext j; simp [uniformVec]
        rw [← Pi.add_apply, ← Matrix.mulVec_add, hsumvec, combLaplacian_mulVec_uniform]
      have hclear : k₀ - k₁ * heterodimerHealthyEq k₀ k₁ = 0 := by
        unfold heterodimerHealthyEq; field_simp [hk1ne]; ring
      have hlap : -β * (combLaplacian W).mulVec (fun j => heterodimerHealthyEq k₀ k₁ - qd * c j) i +
          -β * (combLaplacian W).mulVec (fun j => qd * c j) i = 0 := by
        rw [← mul_add, hadd, mul_zero]
      dsimp only
      linarith [hlap, hclear]
    · unfold heterodimerToxicRhs logisticNDMRhs
      have hscale :
          (combLaplacian W).mulVec (fun j => qd * c j) i = qd * (combLaplacian W).mulVec c i := by
        change (combLaplacian W).mulVec (qd • c) i = _
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [hscale]
      have hcoeff :
          -k₁ * (qd * c i) + k₁₂ * (heterodimerHealthyEq k₀ k₁ - qd * c i) * (qd * c i) =
            qd * (k₁ * (heterodimerR0 k₀ k₁ k₁ k₁₂ - 1) * c i * (1 - c i)) := by
        dsimp only [qd]
        unfold heterodimerEndemicQ heterodimerHealthyEq heterodimerR0
        field_simp [hk1ne, hk12ne]
        ring
      linarith

/-! ### Suite 5: Epidemic Spreading Model (ESM), Noisy-OR Bounds & Exact Model Equivalence -/

/-- **Suite 5 (`Table 2 Row 4, M21-M22` & Verbatim Errata 3 & 5a)**:
    Proves continuous-time `[0, 1]^n` invariance of `M21`-`M22`, isolated carrying capacity
    `1 - delta / beta^int < 1` and extinction under `beta^int <= delta`, exact Noisy-OR
    probability range `[0, 1]` and Weierstrass union bound vs. Table 2's linear inflow,
    the EXACT algebraic Laplacian decomposition of autonomous zero-delay ESM, the exact
    nonlinear cross-diffusion gap `+P_i (L_W P)_i` between ESM and Logistic NDM, and the
    necessary-and-sufficient criterion `d_i^in + beta_i^int - delta_i = r` for linearized ESM
    to reduce to (rescaled) passive NDM — resolving the paper's speculative Equivalence section. -/
theorem solution_esm_invariance_decomposition_and_model_equivalence
    {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsDirectedConnectome W) :
    (∀ βInt δ P i, (∀ j, 0 ≤ βInt j) → (∀ j, 0 ≤ δ j) → (∀ j, 0 ≤ P j ∧ P j ≤ 1) →
      (P i = 0 → 0 ≤ esmRhs W βInt δ P i) ∧
      (P i = 1 → esmRhs W βInt δ P i = -δ i ∧ esmRhs W βInt δ P i ≤ 0)) ∧
    (∀ (b d : ℝ), 0 < b → 0 ≤ d → d < b →
      (1 - (1 - d / b)) * (b * (1 - d / b)) - d * (1 - d / b) = 0 ∧
      (0 < d → 1 - d / b < 1)) ∧
    (∀ (b d p : ℝ), 0 ≤ b → b ≤ d → 0 ≤ p → p ≤ 1 →
      (1 - p) * (b * p) - d * p ≤ 0) ∧
    (∀ βInt P i, (∀ j, 0 ≤ W i j * P j ∧ W i j * P j ≤ 1) →
      0 ≤ βInt i * P i → βInt i * P i ≤ 1 →
      0 ≤ esmNoisyORInflow W βInt P i ∧ esmNoisyORInflow W βInt P i ≤ 1 ∧
      esmNoisyORInflow W βInt P i ≤ esmLinearInflow W βInt P i) ∧
    (∀ βInt δ P i,
      esmRhs W βInt δ P i =
        -((combLaplacian W).mulVec P i) + P i * ((combLaplacian W).mulVec P i) +
          (nodeDeg W i + βInt i - δ i) * P i - (nodeDeg W i + βInt i) * (P i) ^ 2) ∧
    (∀ βInt P i,
      esmRhs W βInt 0 P i - logisticNDMRhs W 1 (nodeDeg W i + βInt i) P i =
        P i * ((combLaplacian W).mulVec P i)) ∧
    (∀ βInt δ P i,
      esmRhs W βInt δ P i - esmLinRhs W βInt δ P i = -P i * esmLinearInflow W βInt P i) ∧
    (∀ βInt δ r,
      (∀ P i, esmLinRhs W βInt δ P i = -((combLaplacian W).mulVec P i) + r * P i) ↔
        ∀ i, nodeDeg W i + βInt i - δ i = r) := by
  rcases hW with ⟨hNonneg, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro βInt δ P i hβ hδ hP
    constructor
    · intro hPi
      unfold esmRhs esmLinearInflow
      rw [hPi]
      have hsum : 0 ≤ ∑ j : Fin n, W i j * P j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hNonneg i j) (hP j).1
      nlinarith
    · intro hPi
      unfold esmRhs
      rw [hPi]
      exact ⟨by ring, by linarith [hδ i]⟩
  · intro b d hb _ hdb
    have hbne : b ≠ 0 := ne_of_gt hb
    refine ⟨by field_simp [hbne]; ring, fun hdpos => by
      have : 0 < d / b := div_pos hdpos hb
      linarith⟩
  · intro b d p hb hbd hp0 hp1
    have h1 : (1 - p) * (b * p) - d * p = (b - d) * p - b * p ^ 2 := by ring
    rw [h1]
    have hsq : 0 ≤ b * p ^ 2 := mul_nonneg hb (sq_nonneg p)
    nlinarith
  · intro βInt P i hWbox hb0 hb1
    obtain ⟨hP0, hP1, hweier⟩ :=
      prod_one_sub_bounds Finset.univ (fun j => W i j * P j) (fun j _ => hWbox j)
    unfold esmNoisyORInflow esmLinearInflow
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro βInt δ P i
    unfold esmRhs esmLinearInflow
    have hL := combLaplacian_mulVec W P i
    have hsum : ∑ j : Fin n, W i j * P j = nodeDeg W i * P i - (combLaplacian W).mulVec P i := by
      linarith
    rw [hsum]
    ring
  · intro βInt P i
    unfold esmRhs esmLinearInflow logisticNDMRhs
    simp only [Pi.zero_apply, zero_mul, sub_zero]
    have hL := combLaplacian_mulVec W P i
    have hsum : ∑ j : Fin n, W i j * P j = nodeDeg W i * P i - (combLaplacian W).mulVec P i := by
      linarith
    rw [hsum]
    ring
  · intro βInt δ P i
    unfold esmRhs esmLinRhs esmLinearInflow
    have hL := combLaplacian_mulVec W P i
    have hsum : ∑ j : Fin n, W i j * P j = nodeDeg W i * P i - (combLaplacian W).mulVec P i := by
      linarith
    rw [hsum]
    ring
  · intro βInt δ r
    constructor
    · intro h i
      have hi := h (uniformVec 1) i
      unfold esmLinRhs uniformVec at hi
      linarith
    · intro h P i
      unfold esmLinRhs
      rw [h i]

/-! ### Suite 6: Published `PMC8817711` Witnesses & Formal Counterexamples for All 5 Verbatim Errata -/

/-- **Suite 6 (Published `PMC8817711` Witnesses & All 5 Verbatim Errata Counterexamples)**:
    Certifies the exact published cohort/structural invariants of Raj (2021) and proves explicit
    concrete counterexamples for all 5 verbatim errata audited directly from `PMC8817711.html`:
    - **Erratum 1**: Forced NDM (`M10`) with `a = (1, 0, 0)` has `totalMass (ndmRhs) = 1 != 0`;
      homogeneous `symNormLaplacian` NDM on `P_3` strictly loses mass from `1` (`-(3 - 2 sqrt 2) < 0`)
      and from focal seed `(1, 0, 0)` (`-(1 - 1 / sqrt 2) < 0`), while conserving `sqrtDegWeightedMass`.
    - **Erratum 2**: Explicit Sparse Impulse NDM (`M18`) on `P_3` and uniform Verhulst Logistic NDM
      (`M16`, `c(t) = exp t / (1 + exp t)`) satisfy exact closed-form ODE solutions.
    - **Erratum 3**: On `K_3` with all factors in `[0, 1]`, Table 2 `M22` linear sum gives `3/2 > 1`
      and unit-step Euler exits `[0, 1]` at `5/4 > 1`, whereas Noisy-OR gives `7/8 in [0, 1]`;
      isolated ESM with `beta^int = 1, delta = 1/2` saturates at `1/2 < 1`; asymmetric axonal
      delays witness `tau_{ij} != tau_{ji}` for directed transmission `j -> i`.
    - **Erratum 4**: Unequal clearance `k_1 = 1 != 2 = k_2` breaks homeostatic total-tau invariance
      with explicit drift `-1/2 != 0` at `(p, q) = (1/2, 1/2)`.
    - **Erratum 5**: On non-regular `P_3` with uniform `beta^int = delta = 1`, no scalar `r` makes
      linearized ESM equal `-L P + r P` (hub-amplification obstruction); on regular `K_3` with
      `delta = 0`, heterogeneous state `(1/2, 1/4, 1/4)` yields nonlinear gap `ESM - FK = 1/4 != 0`. -/
theorem solution_published_witnesses_and_five_verbatim_errata :
    (witnessRaj2021.raj2015ADNISubjects = 418 ∧
      witnessRaj2021.iturriaMedina2014ADNISubjects = 733 ∧
      witnessRaj2021.iturriaMedina2014ROIs = 78 ∧
      witnessRaj2021.bodySectionCount = 8 ∧
      witnessRaj2021.table1ModelCount + witnessRaj2021.table2ModelCount = 7 ∧
      witnessRaj2021.mainFigureCount < witnessRaj2021.smoluchowskiGraphicIndex) ∧
    (totalMass (ndmRhs path3Adj 1 ![1, 0, 0] (uniformVec 0)) = 1 ∧
      totalMass (ndmSymRhs path3Adj 1 0 (uniformVec 1)) = -(3 - 2 * Real.sqrt 2) ∧
      totalMass (ndmSymRhs path3Adj 1 0 (uniformVec 1)) < 0 ∧
      totalMass (ndmSymRhs path3Adj 1 0 ![1, 0, 0]) = -(1 - 1 / Real.sqrt 2) ∧
      totalMass (ndmSymRhs path3Adj 1 0 ![1, 0, 0]) < 0 ∧
      sqrtDegWeightedMass path3Adj (ndmSymRhs path3Adj 1 0 ![1, 0, 0]) = 0) ∧
    (∀ t i, HasDerivAt (fun s => verhulstClosedForm (1 / 2) 1 s)
      (logisticNDMRhs path3Adj 1 1 (uniformVec (verhulstClosedForm (1 / 2) 1 t)) i) t) ∧
    (esmLinearInflow complete3Adj (fun _ => 1) (fun _ => 1 / 2) 0 = 3 / 2 ∧
      1 < esmLinearInflow complete3Adj (fun _ => 1) (fun _ => 1 / 2) 0 ∧
      esmUnitEulerNext complete3Adj (fun _ => 1) 0 (fun _ => 1 / 2) 0 = 5 / 4 ∧
      esmNoisyORInflow complete3Adj (fun _ => 1) (fun _ => 1 / 2) 0 = 7 / 8 ∧
      (∃ τ : Fin 2 → Fin 2 → ℝ, τ 0 1 ≠ τ 1 0)) ∧
    (heterodimerHealthyRhs path3Adj 1 1 1 3 (uniformVec (1 / 2)) (uniformVec (1 / 2)) 0 +
      heterodimerToxicRhs path3Adj 1 2 3 (uniformVec (1 / 2)) (uniformVec (1 / 2)) 0 = -(1 / 2)) ∧
    ((¬ ∃ r : ℝ, ∀ P i,
      esmLinRhs path3Adj (fun _ => 1) (fun _ => 1) P i =
        -((combLaplacian path3Adj).mulVec P i) + r * P i) ∧
      esmRhs complete3Adj 0 0 ![1 / 2, 1 / 4, 1 / 4] 0 -
        logisticNDMRhs complete3Adj 1 2 ![1 / 2, 1 / 4, 1 / 4] 0 = 1 / 4) := by
  have hp3 : IsUndirectedConnectome path3Adj := nonvacuous.1
  have hd0 : nodeDeg path3Adj 0 = 1 := by simp [nodeDeg, path3Adj, Fin.sum_univ_three]
  have hd1 : nodeDeg path3Adj 1 = 2 := by simp [nodeDeg, path3Adj, Fin.sum_univ_three]; norm_num
  have hd2 : nodeDeg path3Adj 2 = 1 := by simp [nodeDeg, path3Adj, Fin.sum_univ_three]
  have hDegPos : ∀ i, 0 < nodeDeg path3Adj i := by
    intro i; fin_cases i
    · change 0 < nodeDeg path3Adj 0; rw [hd0]; norm_num
    · change 0 < nodeDeg path3Adj 1; rw [hd1]; norm_num
    · change 0 < nodeDeg path3Adj 2; rw [hd2]; norm_num
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    have h1 : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using h1
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    have h2 : (2 : ℝ) < (3 / 2) ^ 2 := by norm_num
    have hsq : Real.sqrt 2 < Real.sqrt ((3 / 2) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h2
    rwa [Real.sqrt_sq (by norm_num)] at hsq
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩
  · have hmass_forced : totalMass (ndmRhs path3Adj 1 ![1, 0, 0] (uniformVec 0)) = 1 := by
      rw [(solution_ndm_laplacian_and_conservation path3Adj hp3).2.2.2.2.2.1]
      simp [totalMass, Fin.sum_univ_three]
    have hsym_unif : totalMass (ndmSymRhs path3Adj 1 0 (uniformVec 1)) = -(3 - 2 * Real.sqrt 2) := by
      unfold totalMass ndmSymRhs
      simp only [Fin.sum_univ_three, Pi.zero_apply, add_zero, symNormLaplacian_mulVec, uniformVec,
        hd0, hd1, hd2]
      simp [path3Adj]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsqrt2_ne]
      linarith [hsq2]
    have hsym_seed : totalMass (ndmSymRhs path3Adj 1 0 ![1, 0, 0]) = -(1 - 1 / Real.sqrt 2) := by
      unfold totalMass ndmSymRhs
      simp only [Fin.sum_univ_three, Pi.zero_apply, add_zero, symNormLaplacian_mulVec,
        hd0, hd1, hd2]
      simp [path3Adj]
      ring
    have hseed_lt : -(1 - 1 / Real.sqrt 2) < 0 := by
      have hdiv : 1 / Real.sqrt 2 < 1 := by
        rw [div_lt_one (by linarith)]
        exact hsqrt2_gt
      linarith
    have hw0 : sqrtDegWeightedMass path3Adj (ndmSymRhs path3Adj 1 0 ![1, 0, 0]) = 0 :=
      ((solution_ndm_laplacian_and_conservation path3Adj hp3).2.2.2.2.2.2.2 hDegPos).1 1 ![1, 0, 0]
    exact ⟨hmass_forced, hsym_unif, by linarith, hsym_seed, by linarith, hw0⟩
  · intro t i
    exact ((solution_logistic_ndm_invariance_and_verhulst path3Adj hp3).2.2.2.2.2 1 1 (1 / 2) t i
      (by norm_num) (by norm_num)).2.2.2.2
  · have hlin : esmLinearInflow complete3Adj (fun _ => 1) (fun _ => 1 / 2) 0 = 3 / 2 := by
      unfold esmLinearInflow complete3Adj
      simp [Fin.sum_univ_three]
      norm_num
    have heul : esmUnitEulerNext complete3Adj (fun _ => 1) 0 (fun _ => 1 / 2) 0 = 5 / 4 := by
      unfold esmUnitEulerNext esmRhs
      rw [hlin]
      simp
      norm_num
    have hor : esmNoisyORInflow complete3Adj (fun _ => 1) (fun _ => 1 / 2) 0 = 7 / 8 := by
      unfold esmNoisyORInflow complete3Adj
      simp [Fin.prod_univ_three]
      norm_num
    refine ⟨hlin, by linarith, heul, hor,
      ⟨fun i j => if i.val < j.val then 1 else 2, by norm_num⟩⟩
  · unfold heterodimerHealthyRhs heterodimerToxicRhs
    rw [combLaplacian_mulVec_uniform]
    unfold uniformVec
    norm_num
  · constructor
    · rintro ⟨r, hr⟩
      have hdir : IsDirectedConnectome path3Adj := ⟨hp3.2.1, hp3.2.2⟩
      have hall := ((solution_esm_invariance_decomposition_and_model_equivalence path3Adj hdir).2.2.2.2.2.2.2
        (fun _ => 1) (fun _ => 1) r).mp hr
      have h0 := hall 0
      have h1 := hall 1
      rw [hd0] at h0
      rw [hd1] at h1
      linarith
    · have hk3 : IsDirectedConnectome complete3Adj := ⟨nonvacuous.2.1.2.1, nonvacuous.2.1.2.2⟩
      have hdeg0 : nodeDeg complete3Adj 0 = 2 := by
        simp [nodeDeg, complete3Adj, Fin.sum_univ_three]; norm_num
      have hgap := (solution_esm_invariance_decomposition_and_model_equivalence complete3Adj hk3).2.2.2.2.2.1
        0 ![1 / 2, 1 / 4, 1 / 4] 0
      simp only [Pi.zero_apply, add_zero, hdeg0] at hgap
      rw [hgap, combLaplacian_mulVec, hdeg0]
      simp [complete3Adj, Fin.sum_univ_three]
      norm_num

end

end BioProblems.AlzheimerGraphPathologySpread
