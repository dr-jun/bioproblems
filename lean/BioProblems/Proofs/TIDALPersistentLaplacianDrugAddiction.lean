import BioProblems.Statements.TIDALPersistentLaplacianDrugAddiction

/-!
# Formal Proofs for TIDAL Persistent Combinatorial Laplacian & Molecular Indices

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim audit of `Eq. (3)` (omitted lower summation bound `i = 0`) for Zhu et al. (2022,
`arXiv:2212.01497`, `paper27_arXiv.tex`).
-/

namespace BioProblems.TIDALPersistentLaplacianDrugAddiction

noncomputable section

open Finset

/-! ### Suite 1: Persistent Combinatorial Hodge Laplacian Symmetry & PSD (`Eq. 6`) -/

theorem solution_persistent_laplacian_symmetry_and_psd :
    (∀ {n m k : ℕ} (Bup : Fin n → Fin m → ℝ) (Bdn : Fin k → Fin n → ℝ) (i j : Fin n),
      persLaplacian Bup Bdn i j = persLaplacian Bup Bdn j i) ∧
    (∀ {n m k : ℕ} (Bup : Fin n → Fin m → ℝ) (Bdn : Fin k → Fin n → ℝ) (v : Fin n → ℝ),
      lapQuadForm Bup Bdn v =
        (∑ r : Fin m, (∑ i : Fin n, Bup i r * v i) ^ 2) +
          ∑ c : Fin k, (∑ i : Fin n, Bdn c i * v i) ^ 2) ∧
    (∀ {n m k : ℕ} (Bup : Fin n → Fin m → ℝ) (Bdn : Fin k → Fin n → ℝ) (v : Fin n → ℝ),
      0 ≤ lapQuadForm Bup Bdn v) := by
  have hquad : ∀ {n m k : ℕ} (Bup : Fin n → Fin m → ℝ) (Bdn : Fin k → Fin n → ℝ) (v : Fin n → ℝ),
      lapQuadForm Bup Bdn v =
        (∑ r : Fin m, (∑ i : Fin n, Bup i r * v i) ^ 2) +
          ∑ c : Fin k, (∑ i : Fin n, Bdn c i * v i) ^ 2 := by
    intro n m k Bup Bdn v
    unfold lapQuadForm persLaplacian
    have hsplit : ∀ i j : Fin n, v i * ((∑ r : Fin m, Bup i r * Bup j r) +
        ∑ c : Fin k, Bdn c i * Bdn c j) * v j =
        (∑ r : Fin m, (Bup i r * v i) * (Bup j r * v j)) +
          ∑ c : Fin k, (Bdn c i * v i) * (Bdn c j * v j) := by
      intro i j
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => by ring
      · refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · calc ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin m, (Bup i r * v i) * (Bup j r * v j)
          = ∑ i : Fin n, ∑ r : Fin m, ∑ j : Fin n, (Bup i r * v i) * (Bup j r * v j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n, (Bup i r * v i) * (Bup j r * v j) := Finset.sum_comm
        _ = ∑ r : Fin m, (∑ i : Fin n, Bup i r * v i) ^ 2 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    · calc ∑ i : Fin n, ∑ j : Fin n, ∑ c : Fin k, (Bdn c i * v i) * (Bdn c j * v j)
          = ∑ i : Fin n, ∑ c : Fin k, ∑ j : Fin n, (Bdn c i * v i) * (Bdn c j * v j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ c : Fin k, ∑ i : Fin n, ∑ j : Fin n, (Bdn c i * v i) * (Bdn c j * v j) := Finset.sum_comm
        _ = ∑ c : Fin k, (∑ i : Fin n, Bdn c i * v i) ^ 2 := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  refine ⟨?_, hquad, ?_⟩
  · intro n m k Bup Bdn i j
    unfold persLaplacian
    congr 1
    · refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    · refine Finset.sum_congr rfl fun c _ => mul_comm _ _
  · intro n m k Bup Bdn v
    rw [hquad Bup Bdn v]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ### Suite 2: Exact Harmonic-Kernel Characterization of Persistent Betti Numbers (`Eq. 7`) -/

theorem solution_persistent_harmonic_kernel_characterization :
    ∀ {n m k : ℕ} (Bup : Fin n → Fin m → ℝ) (Bdn : Fin k → Fin n → ℝ) (v : Fin n → ℝ),
      lapQuadForm Bup Bdn v = 0 ↔
        (∀ r : Fin m, ∑ i : Fin n, Bup i r * v i = 0) ∧
        (∀ c : Fin k, ∑ i : Fin n, Bdn c i * v i = 0) := by
  intro n m k Bup Bdn v
  rw [solution_persistent_laplacian_symmetry_and_psd.2.1 Bup Bdn v]
  have h1 : 0 ≤ ∑ r : Fin m, (∑ i : Fin n, Bup i r * v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ c : Fin k, (∑ i : Fin n, Bdn c i * v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · intro h0
    have ha : ∑ r : Fin m, (∑ i : Fin n, Bup i r * v i) ^ 2 = 0 := by linarith
    have hb : ∑ c : Fin k, (∑ i : Fin n, Bdn c i * v i) ^ 2 = 0 := by linarith
    refine ⟨fun r => ?_, fun c => ?_⟩
    · have hr := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp ha r (Finset.mem_univ r)
      exact sq_eq_zero_iff.mp hr
    · have hc := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hb c (Finset.mem_univ c)
      exact sq_eq_zero_iff.mp hc
  · rintro ⟨ha, hb⟩
    simp [ha, hb]

/-! ### Suite 3: Intra-Cluster Molecular Similarity Index `S_i in [0, 1]` Enclosure (`Eq. 9`) -/

theorem solution_molecular_similarity_index_bounds :
    (∀ {C : ℕ} (d : Fin C → ℝ) (dMax : ℝ), 0 < C → 0 < dMax →
      (∀ j, 0 ≤ d j ∧ d j ≤ dMax) →
      0 ≤ similarityIndex d dMax ∧ similarityIndex d dMax ≤ 1) ∧
    (∀ {C : ℕ} (dMax : ℝ), 0 < C → similarityIndex (fun _ : Fin C => (0 : ℝ)) dMax = 1) := by
  refine ⟨?_, ?_⟩
  · intro C d dMax hC hdMax hb
    unfold similarityIndex
    have hCp : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
    have hterm : ∀ j : Fin C, 0 ≤ 1 - d j / dMax ∧ 1 - d j / dMax ≤ 1 := by
      intro j
      have h1 : 0 ≤ d j / dMax := div_nonneg (hb j).1 (le_of_lt hdMax)
      have h2 : d j / dMax ≤ 1 := (div_le_one hdMax).mpr (hb j).2
      exact ⟨by linarith, by linarith⟩
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (hterm j).1)
    · have hsum : ∑ j : Fin C, (1 - d j / dMax) ≤ (C : ℝ) := by
        calc ∑ j : Fin C, (1 - d j / dMax) ≤ ∑ _j : Fin C, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => (hterm j).2
          _ = (C : ℝ) := by simp
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (C : ℝ))
      have heq : 1 / (C : ℝ) * (C : ℝ) = 1 := by field_simp [ne_of_gt hCp]
      linarith
  · intro C dMax hC
    unfold similarityIndex
    have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hC)
    simp only [zero_div, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hC0]

/-! ### Suite 4: Inter-Cluster Rigidity Index Positivity & Scale Invariance (`Eq. 8`) -/

theorem solution_rigidity_index_scale_and_bound :
    (∀ {M : ℕ} (d : Fin M → ℝ) (rMax c : ℝ), c ≠ 0 →
      rigidityIndex (fun j => c * d j) (c * rMax) = rigidityIndex d rMax) ∧
    (∀ {M : ℕ} (d : Fin M → ℝ) (rMax dMax : ℝ), 0 < rMax →
      (∀ j, 0 ≤ d j ∧ d j ≤ dMax) →
      0 ≤ rigidityIndex d rMax ∧ rigidityIndex d rMax ≤ (M : ℝ) * dMax / rMax) := by
  refine ⟨?_, ?_⟩
  · intro M d rMax c hc
    unfold rigidityIndex
    rw [← Finset.mul_sum]
    field_simp [hc]
  · intro M d rMax dMax hr hb
    unfold rigidityIndex
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (hb j).1)
    · have hsum : ∑ j : Fin M, d j ≤ (M : ℝ) * dMax := by
        calc ∑ j : Fin M, d j ≤ ∑ _j : Fin M, dMax := Finset.sum_le_sum fun j _ => (hb j).2
          _ = (M : ℝ) * dMax := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / rMax)
      have heq : 1 / rMax * ((M : ℝ) * dMax) = (M : ℝ) * dMax / rMax := by ring
      linarith

/-! ### Suite 5: Verbatim Audit of `Eq. (3)` Omitted Lower Boundary Summation Index `i = 0` (`paper27_arXiv.tex`) -/

theorem solution_verbatim_audit_eq3_boundary_lower_limit :
    -- True simplicial boundary operator sums from `i = 0` to `q`; starting at `i = 1` drops the `0`-th face `(-1)^0 = +1`!
    (∀ (q : ℕ) (f : ℕ → ℝ),
      (∑ i ∈ Finset.Icc 0 q, (-1 : ℝ) ^ i * f i) - (∑ i ∈ Finset.Icc 1 q, (-1 : ℝ) ^ i * f i) = f 0) ∧
    -- Concrete 1-simplex (`q = 1`): `partial_1 [v0, v1] = v1 - v0` (weights +1, -1 sum to 0),
    -- whereas starting at `i = 1` leaves only `-v0` (sum = -1 != 0, violating `partial_0 o partial_1 = 0`!)
    ((∑ i ∈ Finset.Icc 0 1, (-1 : ℝ) ^ i) = 0 ∧ (∑ i ∈ Finset.Icc 1 1, (-1 : ℝ) ^ i) = -1) := by
  refine ⟨?_, ?_⟩
  · intro q f
    have hsplit : Finset.Icc 0 q = insert 0 (Finset.Icc 1 q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (0 : ℕ) ∉ Finset.Icc 1 q := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    norm_num
  · have h01 : Finset.Icc 0 1 = {0, 1} := by decide
    have h11 : Finset.Icc 1 1 = {1} := by decide
    rw [h01, h11, Finset.sum_pair (by decide), Finset.sum_singleton]
    norm_num

end

end BioProblems.TIDALPersistentLaplacianDrugAddiction
