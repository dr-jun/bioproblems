import BioProblems.Statements.SpontaneousSpikingGeometry

/-!
# Proofs for The Geometry of Spontaneous Spiking in Neuronal Networks

Complete machine-checked Lean 4 proofs for Georgi S. Medvedev and Svitlana Zhuravytska (2012),
*Journal of Nonlinear Science* 22(5):689-725, `arXiv:1105.2801`.
-/

namespace BioProblems.SpontaneousSpikingGeometry

/-! ### Auxiliary Helper Lemmas -/

private lemma localPotential_factor (x : ℝ) :
    localPotential x = (1 / 3 : ℝ) * (1 + x) ^ 2 * (2 - x) := by
  unfold localPotential
  ring

private lemma localPotential_nonneg {x : ℝ} (hx : x ≤ 2) : 0 ≤ localPotential x := by
  rw [localPotential_factor]
  have h1 : 0 ≤ (1 + x) ^ 2 := sq_nonneg (1 + x)
  have h2 : 0 ≤ 2 - x := by linarith
  positivity

private lemma localPotential_eq_zero_iff {x : ℝ} (hx : x ≤ 1) :
    localPotential x = 0 ↔ x = -1 := by
  rw [localPotential_factor]
  constructor
  · intro h
    have hpos : (0 : ℝ) < 2 - x := by linarith
    have hsq : (1 + x) ^ 2 = 0 := by nlinarith
    have h1 : 1 + x = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro h
    subst h
    norm_num

private lemma localPotential_one_sub (u : ℝ) :
    localPotential (1 - u) = 4 / 3 - u ^ 2 + u ^ 3 / 3 := by
  unfold localPotential
  ring

private lemma laplacianQuad_dirichlet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUndirectedGraph A) (z : Fin n → ℝ) :
    laplacianQuad A z =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * (z i - z j) ^ 2 := by
  rcases hG with ⟨hsym, _, _⟩
  have hdiag : ∀ i : Fin n,
      ∑ j : Fin n, z i * (Matrix.diagonal (vertexDegree A) i j * z j) =
        vertexDegree A i * (z i) ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq]
      ring
    · intro j _ hj
      simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hlhs : laplacianQuad A z =
      (∑ i : Fin n, vertexDegree A i * (z i) ^ 2) -
        ∑ i : Fin n, ∑ j : Fin n, A i j * (z i * z j) := by
    unfold laplacianQuad graphLaplacian
    simp only [Matrix.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro i _
      exact hdiag i
    · refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
  have hswap : (∑ i : Fin n, ∑ j : Fin n, A i j * (z j) ^ 2) =
      ∑ i : Fin n, vertexDegree A i * (z i) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    unfold vertexDegree
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hsym i j]
  have hfirst : (∑ i : Fin n, ∑ j : Fin n, A i j * (z i) ^ 2) =
      ∑ i : Fin n, vertexDegree A i * (z i) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold vertexDegree
    rw [Finset.sum_mul]
  have hexp : (∑ i : Fin n, ∑ j : Fin n, A i j * (z i - z j) ^ 2) =
      (∑ i : Fin n, ∑ j : Fin n, A i j * (z i) ^ 2) -
        2 * (∑ i : Fin n, ∑ j : Fin n, A i j * (z i * z j)) +
        (∑ i : Fin n, ∑ j : Fin n, A i j * (z j) ^ 2) := by
    have hpt : ∀ i j : Fin n,
        A i j * (z i - z j) ^ 2 =
          A i j * (z i) ^ 2 - 2 * (A i j * (z i * z j)) + A i j * (z j) ^ 2 := by
      intro i j; ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hlhs, hexp, hfirst, hswap]
  ring

private lemma laplacianQuad_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUndirectedGraph A) (z : Fin n → ℝ) : 0 ≤ laplacianQuad A z := by
  rw [laplacianQuad_dirichlet hG]
  have hnn := hG.2.2
  have hsum : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, A i j * (z i - z j) ^ 2 := by
    refine Finset.sum_nonneg ?_
    intro i _
    refine Finset.sum_nonneg ?_
    intro j _
    exact mul_nonneg (hnn i j) (sq_nonneg _)
  linarith

private lemma laplacianQuad_singleSpikeCorner {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUndirectedGraph A) (i : Fin n) :
    laplacianQuad A (singleSpikeCorner i) = 4 * vertexDegree A i := by
  rw [laplacianQuad_dirichlet hG]
  rcases hG with ⟨hsym, hdiag0, _⟩
  have hinner : ∀ a : Fin n,
      (∑ b : Fin n, A a b * (singleSpikeCorner i a - singleSpikeCorner i b) ^ 2) =
        if a = i then 4 * vertexDegree A i else 4 * A i a := by
    intro a
    by_cases ha : a = i
    · subst ha
      simp only [↓reduceIte, vertexDegree, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro b _
      by_cases hb : b = a
      · subst hb
        simp [singleSpikeCorner, hdiag0]
      · simp [singleSpikeCorner, hb]
        ring
    · simp only [ha, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp [singleSpikeCorner, ha, hsym a i]
        ring
      · intro b _ hb
        simp [singleSpikeCorner, ha, hb]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  have htotal : (∑ a : Fin n, ∑ b : Fin n,
      A a b * (singleSpikeCorner i a - singleSpikeCorner i b) ^ 2) =
      8 * vertexDegree A i := by
    simp only [hinner]
    have hsplit : (∑ a : Fin n, if a = i then 4 * vertexDegree A i else 4 * A i a) =
        4 * vertexDegree A i + ∑ a ∈ Finset.univ.erase i, 4 * A i a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro a ha
      simp [Finset.ne_of_mem_erase ha]
    rw [hsplit]
    have herase : (∑ a ∈ Finset.univ.erase i, 4 * A i a) = 4 * vertexDegree A i := by
      have h0 : 4 * A i i = 0 := by simp [hdiag0]
      have hadd := Finset.add_sum_erase Finset.univ (fun a => 4 * A i a) (Finset.mem_univ i)
      rw [h0, zero_add] at hadd
      rw [hadd, ← Finset.mul_sum]
      rfl
    rw [herase]
    ring
  rw [htotal]
  ring

private lemma uncoupledPotential_singleSpikeCorner {n : ℕ} (i : Fin n) :
    uncoupledPotential (singleSpikeCorner i) = 4 / 3 := by
  unfold uncoupledPotential
  rw [Finset.sum_eq_single i]
  · simp [singleSpikeCorner, localPotential]
    norm_num
  · intro j _ hj
    simp [singleSpikeCorner, hj, localPotential]
    norm_num
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma laplacian_row_sum_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∑ k : Fin n, graphLaplacian A j k = 0 := by
  unfold graphLaplacian
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib]
  have hd : ∑ k : Fin n, Matrix.diagonal (vertexDegree A) j k = vertexDegree A j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Matrix.diagonal_apply_ne _ (Ne.symm hk)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hd]
  unfold vertexDegree
  ring

private lemma am_hm_sum_inv {k : ℕ} (x : Fin k → ℝ) (hx : ∀ i : Fin k, 0 < x i) :
    ((k : ℝ) ^ 2) ≤ (∑ i : Fin k, x i) * (∑ j : Fin k, (x j)⁻¹) := by
  have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, (x i - x j) ^ 2 / (x i * x j) := by
    refine Finset.sum_nonneg ?_
    intro i _
    refine Finset.sum_nonneg ?_
    intro j _
    exact div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt (hx i)) (le_of_lt (hx j)))
  have hexp : ∀ i j : Fin k,
      (x i - x j) ^ 2 / (x i * x j) = x i * (x j)⁻¹ - 2 + x j * (x i)⁻¹ := by
    intro i j
    have hi : x i ≠ 0 := ne_of_gt (hx i)
    have hj : x j ≠ 0 := ne_of_gt (hx j)
    field_simp [hi, hj]
    ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hnn
  have h1 : (∑ i : Fin k, ∑ j : Fin k, x i * (x j)⁻¹) =
      (∑ i : Fin k, x i) * (∑ j : Fin k, (x j)⁻¹) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
  have h2 : (∑ i : Fin k, ∑ j : Fin k, x j * (x i)⁻¹) =
      (∑ i : Fin k, x i) * (∑ j : Fin k, (x j)⁻¹) := by
    rw [Finset.sum_comm]
    exact h1
  have h3 : (∑ _i : Fin k, ∑ _j : Fin k, (2 : ℝ)) = 2 * (k : ℝ) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1, h2, h3] at hnn
  linarith

/-! ### Proofs of the 5 Formal Theorems -/

theorem solution_single_cell_and_uncoupled_minima :
    StatementSingleCellAndUncoupledMinima := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro mu hmu
    have hsq : Real.sqrt mu ^ 2 = mu := Real.sq_sqrt (le_of_lt hmu)
    have hpos : 0 < Real.sqrt mu := Real.sqrt_pos.mpr hmu
    have hcube : Real.sqrt mu ^ 3 = mu * Real.sqrt mu := by
      calc Real.sqrt mu ^ 3 = Real.sqrt mu ^ 2 * Real.sqrt mu := by ring
        _ = mu * Real.sqrt mu := by rw [hsq]
    have hneg : singleCellPotential mu (-Real.sqrt mu) = 0 := by
      unfold singleCellPotential
      have h1 : (-Real.sqrt mu) ^ 3 = -(Real.sqrt mu ^ 3) := by ring
      rw [h1, hcube]
      ring
    have hval : singleCellPotential mu (Real.sqrt mu) = (4 / 3 : ℝ) * (Real.sqrt mu) ^ 3 := by
      unfold singleCellPotential
      rw [hcube]
      ring
    refine ⟨hneg, hval, ?_, ?_⟩
    · rw [hval]; ring
    · rw [hval]
      intro hEq
      have hpos3 : 0 < (Real.sqrt mu) ^ 3 := pow_pos hpos 3
      linarith
  · intro x
    refine ⟨localPotential_factor x, ?_⟩
    unfold localPotential localField
    have hd1 : HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) + t) 1 x :=
      (hasDerivAt_id x).const_add (2 / 3 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
      have h := (hasDerivAt_pow 3 x).div_const (3 : ℝ)
      have hv : ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 3 = x ^ 2 := by norm_num
      rwa [hv] at h
    have hsub := hd1.sub hd2
    have hv : (1 : ℝ) - x ^ 2 = -(x ^ 2 - 1) := by ring
    rwa [hv] at hsub
  · unfold localPotential localField
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro b hb
    rw [localPotential_factor]
    nlinarith [sq_nonneg b]
  · intro n b z hb hbd
    rcases hbd with ⟨hclos, i0, hi0⟩
    have hge : (4 / 3 : ℝ) ≤ uncoupledPotential z := by
      unfold uncoupledPotential
      have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i0, localPotential (z j) := by
        refine Finset.sum_nonneg ?_
        intro j _
        exact localPotential_nonneg (by linarith [(hclos j).2])
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      rcases hi0 with h1 | hneg
      · have hv : localPotential (z i0) = 4 / 3 := by
          rw [h1]; unfold localPotential; norm_num
        linarith
      · have hv : (4 / 3 : ℝ) < localPotential (z i0) := by
          rw [hneg, localPotential_factor]
          nlinarith [sq_nonneg b]
        linarith
    refine ⟨hge, uncoupledPotential_singleSpikeCorner, ?_⟩
    constructor
    · intro hEq
      have hrest0 : ∑ j ∈ Finset.univ.erase i0, localPotential (z j) = 0 := by
        have hsplit : uncoupledPotential z =
            localPotential (z i0) + ∑ j ∈ Finset.univ.erase i0, localPotential (z j) := by
          unfold uncoupledPotential
          exact (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
        have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i0, localPotential (z j) := by
          refine Finset.sum_nonneg ?_
          intro j _
          exact localPotential_nonneg (by linarith [(hclos j).2])
        rcases hi0 with h1 | hneg
        · have hv : localPotential (z i0) = 4 / 3 := by
            rw [h1]; unfold localPotential; norm_num
          linarith
        · have hv : (4 / 3 : ℝ) < localPotential (z i0) := by
            rw [hneg, localPotential_factor]
            nlinarith [sq_nonneg b]
          linarith
      have hi0_one : z i0 = 1 := by
        rcases hi0 with h1 | hneg
        · exact h1
        · exfalso
          have hsplit : uncoupledPotential z =
              localPotential (z i0) + ∑ j ∈ Finset.univ.erase i0, localPotential (z j) := by
            unfold uncoupledPotential
            exact (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
          have hv : (4 / 3 : ℝ) < localPotential (z i0) := by
            rw [hneg, localPotential_factor]
            nlinarith [sq_nonneg b]
          linarith
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        localPotential_nonneg (by linarith [(hclos j).2]))).mp hrest0
      refine ⟨i0, ?_⟩
      funext j
      by_cases hj : j = i0
      · subst hj
        simp [singleSpikeCorner, hi0_one]
      · simp only [singleSpikeCorner, hj, ↓reduceIte]
        have hmem : j ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        exact (localPotential_eq_zero_iff (hclos j).2).mp (hall0 j hmem)
    · rintro ⟨i, rfl⟩
      exact uncoupledPotential_singleSpikeCorner i

theorem solution_weak_coupling_expansion_and_two_neuron :
    StatementWeakCouplingExpansionAndExactTwoNeuron := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n A hG
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z
      exact ⟨laplacianQuad_dirichlet hG z, laplacianQuad_nonneg hG z⟩
    · intro i gamma
      have hq : laplacianQuad A (singleSpikeCorner i) = 4 * vertexDegree A i :=
        laplacianQuad_singleSpikeCorner hG i
      have hU : coupledPotential A gamma (singleSpikeCorner i) =
          4 / 3 + 2 * gamma * vertexDegree A i := by
        unfold coupledPotential
        rw [hq, uncoupledPotential_singleSpikeCorner]
        ring
      refine ⟨hq, hU, ?_⟩
      intro hg hd hEq
      rw [hU] at hEq
      have hprod : gamma * vertexDegree A i = 0 := by linarith
      exact (mul_ne_zero hg hd) hprod
    · intro i phi hphi0 hdiff
      have hq_diff : DifferentiableAt ℝ (fun g => laplacianQuad A (phi g)) 0 := by
        unfold laplacianQuad
        refine DifferentiableAt.fun_sum ?_
        intro a _
        refine DifferentiableAt.fun_sum ?_
        intro b _
        exact (hdiff a).mul ((hdiff b).const_mul (graphLaplacian A a b))
      have hd_first :
          HasDerivAt (fun g => (g / 2) * laplacianQuad A (phi g))
            (2 * vertexDegree A i) 0 := by
        have h1 : HasDerivAt (fun g : ℝ => g / 2) (1 / 2 : ℝ) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
        have h2 : HasDerivAt (fun g => laplacianQuad A (phi g))
            (deriv (fun g => laplacianQuad A (phi g)) 0) 0 := hq_diff.hasDerivAt
        have hmul := h1.mul h2
        have hv : (1 / 2 : ℝ) * laplacianQuad A (phi 0) +
            0 / 2 * deriv (fun g => laplacianQuad A (phi g)) 0 = 2 * vertexDegree A i := by
          rw [hphi0, laplacianQuad_singleSpikeCorner hG i]
          ring
        rwa [hv] at hmul
      have hd_second :
          HasDerivAt (fun g => uncoupledPotential (phi g)) 0 0 := by
        unfold uncoupledPotential
        have hsum : HasDerivAt (fun g => ∑ j : Fin n, localPotential (phi g j))
            (∑ j : Fin n, (-localField (phi 0 j)) * deriv (fun g => phi g j) 0) 0 := by
          refine HasDerivAt.fun_sum ?_
          intro j _
          have hdF : HasDerivAt localPotential (-localField (phi 0 j)) (phi 0 j) := by
            unfold localPotential localField
            have h1 := (hasDerivAt_id (phi 0 j)).const_add (2 / 3 : ℝ)
            have h2 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) ((phi 0 j) ^ 2) (phi 0 j) := by
              have h := (hasDerivAt_pow 3 (phi 0 j)).div_const (3 : ℝ)
              have hv : ((3 : ℕ) : ℝ) * (phi 0 j) ^ (3 - 1) / 3 = (phi 0 j) ^ 2 := by norm_num
              rwa [hv] at h
            have hsub := h1.sub h2
            have hv : (1 : ℝ) - (phi 0 j) ^ 2 = -((phi 0 j) ^ 2 - 1) := by ring
            rwa [hv] at hsub
          exact hdF.comp (0 : ℝ) (hdiff j).hasDerivAt
        have hsum0 : (∑ j : Fin n, (-localField (phi 0 j)) * deriv (fun g => phi g j) 0) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro j _
          rw [hphi0]
          by_cases hj : j = i
          · simp [singleSpikeCorner, localField, hj]
          · simp [singleSpikeCorner, localField, hj]
        rwa [hsum0] at hsum
      unfold coupledPotential
      have hadd := hd_first.add hd_second
      rwa [add_zero] at hadd
    · intro i j gamma hji
      unfold coupledGrad weakTangentCurve localField
      simp only [hji, ↓reduceIte]
      have hdecomp : ∀ k : Fin n,
          graphLaplacian A j k * (if k = i then (1 : ℝ) else -1 - gamma * graphLaplacian A k i) =
            -(graphLaplacian A j k) +
              (if k = i then 2 * graphLaplacian A j i else 0) +
              gamma * (graphLaplacian A j k *
                (if k = i then (0 : ℝ) else -graphLaplacian A k i)) := by
        intro k
        by_cases hk : k = i
        · subst hk; simp; ring
        · simp [hk]; ring
      simp only [hdecomp, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [laplacian_row_sum_zero A j]
      have hsingle : (∑ k : Fin n, if k = i then 2 * graphLaplacian A j i else (0 : ℝ)) =
          2 * graphLaplacian A j i := by
        simp
      rw [hsingle]
      ring
  · intro gamma y
    unfold coupledPotential laplacianQuad graphLaplacian vertexDegree
      uncoupledPotential localPotential twoCellAdj
    simp [Fin.sum_univ_two, Matrix.diagonal]
    ring
  · intro gamma _ hg2
    have hform : ∀ y : ℝ,
        coupledPotential twoCellAdj gamma ![1, y] =
          8 / 3 + (gamma / 2 - 1) * (1 - y) ^ 2 + (1 - y) ^ 3 / 3 := by
      intro y
      unfold coupledPotential laplacianQuad graphLaplacian vertexDegree
        uncoupledPotential localPotential twoCellAdj
      simp [Fin.sum_univ_two, Matrix.diagonal]
      ring
    have hval : coupledPotential twoCellAdj gamma ![1, -1 + gamma] =
        4 / 3 + 2 * gamma - gamma ^ 2 + gamma ^ 3 / 6 := by
      rw [hform]; ring
    refine ⟨hval, ?_⟩
    intro y hy
    have hdiff : coupledPotential twoCellAdj gamma ![1, y] -
        coupledPotential twoCellAdj gamma ![1, -1 + gamma] =
        (1 / 6 : ℝ) * (y - (-1 + gamma)) ^ 2 * (2 * (1 - y) + (2 - gamma)) := by
      rw [hform, hval]; ring
    have hpos : 0 < 2 * (1 - y) + (2 - gamma) := by linarith
    refine ⟨?_, ?_⟩
    · have hnn : 0 ≤ (1 / 6 : ℝ) * (y - (-1 + gamma)) ^ 2 * (2 * (1 - y) + (2 - gamma)) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt hpos)
      linarith
    · constructor
      · intro hEq
        have hzero : (y - (-1 + gamma)) ^ 2 * (2 * (1 - y) + (2 - gamma)) = 0 := by linarith
        have hsq : (y - (-1 + gamma)) ^ 2 = 0 := by nlinarith
        have hlin : y - (-1 + gamma) = 0 := sq_eq_zero_iff.mp hsq
        linarith
      · intro h; subst h; rfl
  · intro gamma hg2
    have hform : ∀ y : ℝ,
        coupledPotential twoCellAdj gamma ![1, y] =
          8 / 3 + (gamma / 2 - 1) * (1 - y) ^ 2 + (1 - y) ^ 3 / 3 := by
      intro y
      unfold coupledPotential laplacianQuad graphLaplacian vertexDegree
        uncoupledPotential localPotential twoCellAdj
      simp [Fin.sum_univ_two, Matrix.diagonal]
      ring
    have hval : coupledPotential twoCellAdj gamma ![1, 1] = 8 / 3 := by
      rw [hform]; ring
    refine ⟨hval, ?_⟩
    intro y hy
    have hdiff : coupledPotential twoCellAdj gamma ![1, y] -
        coupledPotential twoCellAdj gamma ![1, 1] =
        (gamma / 2 - 1) * (1 - y) ^ 2 + (1 - y) ^ 3 / 3 := by
      rw [hform, hval]; ring
    have hu : 0 ≤ 1 - y := by linarith
    refine ⟨?_, ?_⟩
    · have h1 : 0 ≤ (gamma / 2 - 1) * (1 - y) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h2 : 0 ≤ (1 - y) ^ 3 / 3 := by positivity
      linarith
    · constructor
      · intro hEq
        have h1 : 0 ≤ (gamma / 2 - 1) * (1 - y) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        have h2 : 0 ≤ (1 - y) ^ 3 / 3 := by positivity
        have hc0 : (1 - y) ^ 3 = 0 := by linarith
        have hlin : 1 - y = 0 := by
          rcases mul_eq_zero.mp (show (1 - y) * (1 - y) ^ 2 = 0 by linarith) with h | h
          · exact h
          · exact sq_eq_zero_iff.mp h
        linarith
      · intro h; subst h; rfl

theorem solution_strong_coupling_and_expander_refutation :
    StatementStrongCouplingAndExpanderRefutation := by
  intro n A hG
  have hshift : ∀ z : Fin n → ℝ, laplacianQuad A z = laplacianQuad A (fun j => 1 - z j) := by
    intro z
    rw [laplacianQuad_dirichlet hG, laplacianQuad_dirichlet hG]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hones : ∀ gamma : ℝ, coupledPotential A gamma (fun _ => 1) = (4 / 3 : ℝ) * (n : ℝ) := by
    intro gamma
    unfold coupledPotential uncoupledPotential
    have hq0 : laplacianQuad A (fun _ => (1 : ℝ)) = 0 := by
      rw [laplacianQuad_dirichlet hG]
      simp
    rw [hq0]
    have hF1 : localPotential 1 = 4 / 3 := by unfold localPotential; norm_num
    simp [hF1]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro gamma z
    refine ⟨hshift z, hones gamma, ?_, ?_⟩
    · intro hg
      unfold strongPotentialExact coupledPotential
      field_simp [hg]
    · intro lam
      unfold strongPotentialPrintedL1214 strongPotentialExact
      ring
  · intro lam1 gamma hlam1 hgam hspec z hz ⟨i0, hi0⟩
    set y : Fin n → ℝ := fun j => 1 - z j
    have hy_nn : ∀ j : Fin n, 0 ≤ y j := fun j => by dsimp only [y]; linarith [hz j]
    have hy_i0 : y i0 = 0 := by dsimp only [y]; linarith
    have hq : lam1 * (∑ j : Fin n, (y j) ^ 2) ≤ laplacianQuad A y := hspec i0 y hy_i0
    have hdiff : coupledPotential A gamma z - coupledPotential A gamma (fun _ => 1) =
        (gamma / 2) * laplacianQuad A y + ∑ j : Fin n, (-(y j) ^ 2 + (y j) ^ 3 / 3) := by
      rw [hones gamma]
      unfold coupledPotential uncoupledPotential
      rw [hshift z]
      have hFz : ∀ j : Fin n, localPotential (z j) = 4 / 3 - (y j) ^ 2 + (y j) ^ 3 / 3 := by
        intro j
        have hzj : z j = 1 - y j := by dsimp only [y]; ring
        rw [hzj, localPotential_one_sub]
      simp only [hFz]
      have hsum_split :
          (∑ j : Fin n, ((4 / 3 : ℝ) - (y j) ^ 2 + (y j) ^ 3 / 3)) =
            (4 / 3 : ℝ) * (n : ℝ) + ∑ j : Fin n, (-(y j) ^ 2 + (y j) ^ 3 / 3) := by
        have hpt : ∀ j : Fin n,
            (4 / 3 : ℝ) - (y j) ^ 2 + (y j) ^ 3 / 3 =
              (4 / 3 : ℝ) + (-(y j) ^ 2 + (y j) ^ 3 / 3) := by intro j; ring
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsum_split]
      ring
    have hgam_pos : 0 < gamma := by
      have : 0 < 2 / lam1 := div_pos (by norm_num) hlam1
      linarith
    have hgl : 1 ≤ (gamma / 2) * lam1 := by
      have h1 : 2 ≤ gamma * lam1 := (div_le_iff₀ hlam1).mp hgam
      linarith
    have hlb : (1 / 3 : ℝ) * (∑ j : Fin n, (y j) ^ 3) ≤
        coupledPotential A gamma z - coupledPotential A gamma (fun _ => 1) := by
      rw [hdiff]
      have h1 : (gamma / 2) * (lam1 * ∑ j : Fin n, (y j) ^ 2) ≤
          (gamma / 2) * laplacianQuad A y :=
        mul_le_mul_of_nonneg_left hq (by linarith)
      have hsum_nn : 0 ≤ ∑ j : Fin n, (y j) ^ 2 :=
        Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have hsum_split : (∑ j : Fin n, (-(y j) ^ 2 + (y j) ^ 3 / 3)) =
          -(∑ j : Fin n, (y j) ^ 2) + (1 / 3 : ℝ) * (∑ j : Fin n, (y j) ^ 3) := by
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div]
        ring
      rw [hsum_split]
      nlinarith
    have hcube_nn : 0 ≤ ∑ j : Fin n, (y j) ^ 3 :=
      Finset.sum_nonneg (fun j _ => pow_nonneg (hy_nn j) 3)
    refine ⟨by linarith, ?_⟩
    constructor
    · intro hEq
      have hc0 : ∑ j : Fin n, (y j) ^ 3 = 0 := by linarith
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => pow_nonneg (hy_nn j) 3)).mp hc0
      funext j
      have hc_j : (y j) ^ 3 = 0 := hall j (Finset.mem_univ j)
      have hj0 : y j = 0 := by
        rcases mul_eq_zero.mp (show y j * (y j) ^ 2 = 0 by linarith) with h | h
        · exact h
        · exact sq_eq_zero_iff.mp h
      dsimp only [y] at hj0
      linarith
    · intro h; subst h; rfl
  · intro hn2 i
    have hgi : groundedOnes i i = 0 := by simp [groundedOnes]
    have hq_one : laplacianQuad A (groundedOnes i) = vertexDegree A i := by
      rw [laplacianQuad_dirichlet hG]
      rcases hG with ⟨hsym, hdiag0, _⟩
      have hinner : ∀ a : Fin n,
          (∑ b : Fin n, A a b * (groundedOnes i a - groundedOnes i b) ^ 2) =
            if a = i then vertexDegree A i else A i a := by
        intro a
        by_cases ha : a = i
        · subst ha
          simp only [↓reduceIte, vertexDegree]
          refine Finset.sum_congr rfl ?_
          intro b _
          by_cases hb : b = a
          · subst hb; simp [groundedOnes, hdiag0]
          · simp [groundedOnes, hb]
        · simp only [ha, ↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp [groundedOnes, ha, hsym a i]
          · intro b _ hb; simp [groundedOnes, ha, hb]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      simp only [hinner]
      have hsplit : (∑ a : Fin n, if a = i then vertexDegree A i else A i a) =
          vertexDegree A i + ∑ a ∈ Finset.univ.erase i, A i a := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro a ha
        simp [Finset.ne_of_mem_erase ha]
      rw [hsplit]
      have herase : (∑ a ∈ Finset.univ.erase i, A i a) = vertexDegree A i := by
        have hadd := Finset.add_sum_erase Finset.univ (fun a => A i a) (Finset.mem_univ i)
        rw [hdiag0 i, zero_add] at hadd
        exact hadd
      rw [herase]
      ring
    have hnorm : (∑ j : Fin n, (groundedOnes i j) ^ 2) = (n : ℝ) - 1 := by
      have hadd := Finset.add_sum_erase Finset.univ
        (fun j : Fin n => (groundedOnes i j) ^ 2) (Finset.mem_univ i)
      rw [← hadd, hgi]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      have heq : (∑ j ∈ Finset.univ.erase i, (groundedOnes i j) ^ 2) =
          ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        simp [groundedOnes, Finset.ne_of_mem_erase hj]
      rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h1 : (1 : ℕ) ≤ n := by omega
      rw [Nat.cast_sub h1]
      simp
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    refine ⟨hgi, hq_one, hnorm, ?_, ?_⟩
    · intro lam1 hspec
      have hle := hspec (groundedOnes i) hgi
      rw [hnorm, hq_one] at hle
      have hbound : lam1 ≤ vertexDegree A i / ((n : ℝ) - 1) :=
        (le_div_iff₀ hn1_pos).mpr hle
      refine ⟨hbound, ?_⟩
      intro hlam_pos hdeg_pos
      rw [div_le_div_iff₀ hdeg_pos hlam_pos]
      nlinarith
    · intro gamma hdeg_pos hgam
      have hcorner : coupledPotential A gamma (singleSpikeCorner i) =
          4 / 3 + 2 * gamma * vertexDegree A i := by
        unfold coupledPotential
        rw [laplacianQuad_singleSpikeCorner hG i, uncoupledPotential_singleSpikeCorner i]
        ring
      rw [hcorner, hones gamma]
      have h1 : gamma * (3 * vertexDegree A i) < 2 * ((n : ℝ) - 1) :=
        (lt_div_iff₀ (by linarith)).mp hgam
      linarith

theorem solution_cluster_formation_threshold :
    StatementClusterFormationThreshold := by
  refine ⟨?_, ?_⟩
  · intro n A hG
    have hq_diff : ∀ (zHat : Fin n → ℝ) (i₂ : Fin n) (t : ℝ),
        zHat i₂ = 1 →
        laplacianQuad A (Function.update zHat i₂ (1 - t)) - laplacianQuad A zHat =
          vertexDegree A i₂ * t ^ 2 - 2 * t * ∑ j : Fin n, A i₂ j * (1 - zHat j) := by
      intro zHat i₂ t hi2
      rw [laplacianQuad_dirichlet hG, laplacianQuad_dirichlet hG]
      rcases hG with ⟨hsym, hdiag0, _⟩
      set zP := Function.update zHat i₂ (1 - t)
      have hzP_eq : zP i₂ = 1 - t := Function.update_self i₂ (1 - t) zHat
      have hzP_ne : ∀ j : Fin n, j ≠ i₂ → zP j = zHat j := fun j hj =>
        Function.update_of_ne hj (1 - t) zHat
      have hsub : (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, A a b * (zP a - zP b) ^ 2) -
          (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, A a b * (zHat a - zHat b) ^ 2) =
          (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
            A a b * ((zP a - zP b) ^ 2 - (zHat a - zHat b) ^ 2) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro b _
        ring
      rw [hsub]
      have hinner : ∀ a : Fin n,
          (∑ b : Fin n, A a b * ((zP a - zP b) ^ 2 - (zHat a - zHat b) ^ 2)) =
            if a = i₂ then
              ∑ b : Fin n, A i₂ b * (t ^ 2 - 2 * t * (1 - zHat b))
            else
              A i₂ a * (t ^ 2 - 2 * t * (1 - zHat a)) := by
        intro a
        by_cases ha : a = i₂
        · subst ha
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl ?_
          intro b _
          by_cases hb : b = a
          · subst hb; simp [hdiag0]
          · rw [hzP_eq, hzP_ne b hb, hi2]; ring
        · simp only [ha, ↓reduceIte]
          rw [Finset.sum_eq_single i₂]
          · rw [hzP_eq, hzP_ne a ha, hi2, hsym a i₂]; ring
          · intro b _ hb
            rw [hzP_ne a ha, hzP_ne b hb]; ring
          · intro hi; exact absurd (Finset.mem_univ i₂) hi
      simp only [hinner]
      have hsplit :
          (∑ a : Fin n, if a = i₂ then
              ∑ b : Fin n, A i₂ b * (t ^ 2 - 2 * t * (1 - zHat b))
            else A i₂ a * (t ^ 2 - 2 * t * (1 - zHat a))) =
          (∑ b : Fin n, A i₂ b * (t ^ 2 - 2 * t * (1 - zHat b))) +
            ∑ a ∈ Finset.univ.erase i₂, A i₂ a * (t ^ 2 - 2 * t * (1 - zHat a)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro a ha
        simp [Finset.ne_of_mem_erase ha]
      rw [hsplit]
      have herase :
          (∑ a ∈ Finset.univ.erase i₂, A i₂ a * (t ^ 2 - 2 * t * (1 - zHat a))) =
            ∑ b : Fin n, A i₂ b * (t ^ 2 - 2 * t * (1 - zHat b)) := by
        have hadd := Finset.add_sum_erase Finset.univ
          (fun b : Fin n => A i₂ b * (t ^ 2 - 2 * t * (1 - zHat b))) (Finset.mem_univ i₂)
        have h0 : A i₂ i₂ * (t ^ 2 - 2 * t * (1 - zHat i₂)) = 0 := by simp [hdiag0]
        rw [h0, zero_add] at hadd
        exact hadd
      rw [herase]
      have hexp : (∑ b : Fin n, A i₂ b * (t ^ 2 - 2 * t * (1 - zHat b))) =
          vertexDegree A i₂ * t ^ 2 - 2 * t * ∑ b : Fin n, A i₂ b * (1 - zHat b) := by
        have hpt : ∀ b : Fin n,
            A i₂ b * (t ^ 2 - 2 * t * (1 - zHat b)) =
              A i₂ b * t ^ 2 - 2 * t * (A i₂ b * (1 - zHat b)) := by intro b; ring
        simp only [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        rfl
      rw [hexp]
      ring
    have hU_bound : ∀ (zHat : Fin n → ℝ) (i₂ : Fin n) (gamma t : ℝ),
        (∀ j : Fin n, zHat j ≤ 1) → zHat i₂ = 1 → 0 ≤ gamma → 0 ≤ t →
        coupledPotential A gamma (Function.update zHat i₂ (1 - t)) -
          coupledPotential A gamma zHat ≤
          ((gamma / 2) * vertexDegree A i₂ - 1) * t ^ 2 + t ^ 3 / 3 := by
      intro zHat i₂ gamma t hz hi2 hgam ht
      set zP := Function.update zHat i₂ (1 - t)
      have hPhi : uncoupledPotential zP - uncoupledPotential zHat = -t ^ 2 + t ^ 3 / 3 := by
        unfold uncoupledPotential
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₂]
        · dsimp only [zP]
          rw [Function.update_self, hi2, localPotential_one_sub]
          have hF1 : localPotential 1 = 4 / 3 := by unfold localPotential; norm_num
          rw [hF1]; ring
        · intro j _ hj
          dsimp only [zP]
          rw [Function.update_of_ne hj]; ring
        · intro hi; exact absurd (Finset.mem_univ i₂) hi
      have hU : coupledPotential A gamma zP - coupledPotential A gamma zHat =
          (gamma / 2) * (laplacianQuad A zP - laplacianQuad A zHat) +
            (uncoupledPotential zP - uncoupledPotential zHat) := by
        unfold coupledPotential; ring
      rw [hU, hq_diff zHat i₂ t hi2, hPhi]
      have hcross : 0 ≤ ∑ j : Fin n, A i₂ j * (1 - zHat j) := by
        refine Finset.sum_nonneg ?_
        intro j _
        exact mul_nonneg (hG.2.2 i₂ j) (by linarith [hz j])
      have hsub_nn : 0 ≤ (gamma / 2) * (2 * t * ∑ j : Fin n, A i₂ j * (1 - zHat j)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) hcross)
      linarith
    refine ⟨hq_diff, hU_bound, ?_⟩
    intro b gamma zHat i₁ i₂ hb hgam hbd hne hi1 hi2 hmin
    have h2le : 2 ≤ gamma * vertexDegree A i₂ := by
      by_contra hlt
      push Not at hlt
      set eps : ℝ := 1 - (gamma / 2) * vertexDegree A i₂
      have heps : 0 < eps := by dsimp only [eps]; linarith
      set t : ℝ := min eps 1
      have ht_pos : 0 < t := lt_min heps (by norm_num)
      have ht_le_eps : t ≤ eps := min_le_left _ _
      have ht_le_one : t ≤ 1 := min_le_right _ _
      set zP := Function.update zHat i₂ (1 - t)
      have hzP_bd : onPosBoundary b zP := by
        refine ⟨?_, i₁, ?_⟩
        · intro j
          by_cases hj : j = i₂
          · subst hj
            dsimp only [zP]
            rw [Function.update_self]
            constructor <;> linarith
          · dsimp only [zP]
            rw [Function.update_of_ne hj]
            exact hbd.1 j
        · dsimp only [zP]
          rw [Function.update_of_ne hne, hi1]
      have hge := hmin zP hzP_bd
      have hle := hU_bound zHat i₂ gamma t (fun j => (hbd.1 j).2) hi2 hgam (le_of_lt ht_pos)
      have hneg : ((gamma / 2) * vertexDegree A i₂ - 1) * t ^ 2 + t ^ 3 / 3 < 0 := by
        have hstep : ((gamma / 2) * vertexDegree A i₂ - 1) * t ^ 2 + t ^ 3 / 3 =
            t ^ 2 * (t / 3 - eps) := by dsimp only [eps]; ring
        rw [hstep]
        have hneg2 : t / 3 - eps < 0 := by linarith
        have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
        nlinarith
      linarith
    refine ⟨h2le, ?_⟩
    intro dMax hdMax hdeg_le
    rw [div_le_iff₀ hdMax]
    have hmul : gamma * vertexDegree A i₂ ≤ gamma * dMax :=
      mul_le_mul_of_nonneg_left (hdeg_le i₂) hgam
    linarith
  · intro b hb
    have hd0 : vertexDegree twoCellAdj 0 = 1 := by
      unfold vertexDegree twoCellAdj; simp [Fin.sum_univ_two]
    have hd1 : vertexDegree twoCellAdj 1 = 1 := by
      unfold vertexDegree twoCellAdj; simp [Fin.sum_univ_two]
    have hbd11 : onPosBoundary b ![1, 1] := by
      refine ⟨?_, 0, by simp⟩
      intro j
      fin_cases j <;> simp <;> linarith
    refine ⟨hd0, hd1, hbd11, ?_⟩
    intro z hz
    have hform : ∀ a c : ℝ,
        coupledPotential twoCellAdj 2 ![a, c] =
          (a - c) ^ 2 + localPotential a + localPotential c := by
      intro a c
      unfold coupledPotential laplacianQuad graphLaplacian vertexDegree
        uncoupledPotential twoCellAdj
      simp [Fin.sum_univ_two, Matrix.diagonal]
      ring
    have hz_eq : z = ![z 0, z 1] := by
      funext j; fin_cases j <;> simp
    rw [hz_eq, hform 1 1, hform (z 0) (z 1)]
    rcases hz with ⟨hclos, i, hi⟩
    have hF1 : localPotential 1 = 4 / 3 := by unfold localPotential; norm_num
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      rw [hi, hF1]
      have h1 : z 1 = 1 - (1 - z 1) := by ring
      rw [h1, localPotential_one_sub]
      have hu : 0 ≤ 1 - z 1 := by linarith [(hclos 1).2]
      have hc : 0 ≤ (1 - z 1) ^ 3 / 3 := by positivity
      linarith
    · simp only [Fin.mk_one] at hi
      rw [hi, hF1]
      have h0 : z 0 = 1 - (1 - z 0) := by ring
      rw [h0, localPotential_one_sub]
      have hu : 0 ≤ 1 - z 0 := by linarith [(hclos 0).2]
      have hc : 0 ≤ (1 - z 0) ^ 3 / 3 := by positivity
      linarith

theorem solution_slow_fast_decomposition_and_cycle_stability :
    StatementSlowFastDecompositionAndCycleStability := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m L Ht S hn hLs hL1 hH1 hHS h1S hSH
    dsimp only
    set Lhat := Ht * L * S
    set Lam := Ht * Ht.transpose
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hLhat_eq : Lhat * Ht = Ht * L := by
      ext i j
      have hcol : ∀ z : Fin n → ℝ, (Lhat * Ht).mulVec z = (Ht * L).mulVec z := by
        intro z
        have hz_sub : S.mulVec (Ht.mulVec z) =
            z - ((∑ k : Fin n, z k) / (n : ℝ)) • (fun _ => (1 : ℝ)) :=
          eq_sub_of_add_eq' (hSH z).symm
        calc (Lhat * Ht).mulVec z
            = (Ht * L).mulVec (S.mulVec (Ht.mulVec z)) := by
                simp only [Lhat, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = (Ht * L).mulVec (z - ((∑ k : Fin n, z k) / (n : ℝ)) • (fun _ => (1 : ℝ))) := by
                rw [hz_sub]
          _ = (Ht * L).mulVec z -
                ((∑ k : Fin n, z k) / (n : ℝ)) • (Ht.mulVec (L.mulVec (fun _ => (1 : ℝ)))) := by
                rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
          _ = (Ht * L).mulVec z := by rw [hL1, Matrix.mulVec_zero, smul_zero, sub_zero]
      have hv := congrFun (hcol (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using hv
    have hLhat_uniq : ∀ M : Matrix (Fin m) (Fin m) ℝ, M * Ht = Ht * L → M = Lhat := by
      intro M hM
      calc M = M * 1 := (Matrix.mul_one M).symm
        _ = M * (Ht * S) := by rw [hHS]
        _ = (M * Ht) * S := by rw [Matrix.mul_assoc]
        _ = (Ht * L) * S := by rw [hM]
        _ = Lhat := rfl
    have hsym_LLam : (Lhat * Lam).transpose = Lhat * Lam := by
      have h1 : Lhat * Lam = Ht * L * Ht.transpose := by
        calc Lhat * Lam = (Lhat * Ht) * Ht.transpose := by
                simp only [Lam, Matrix.mul_assoc]
          _ = (Ht * L) * Ht.transpose := by rw [hLhat_eq]
      rw [h1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hLs,
        Matrix.mul_assoc]
    refine ⟨?_, ⟨hLhat_eq, hLhat_uniq⟩, hsym_LLam, ?_, ?_, ?_, ?_⟩
    · intro z xi eta
      constructor
      · intro hz
        rw [hz]
        constructor
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hH1, smul_zero, zero_add,
            Matrix.mulVec_mulVec, hHS, Matrix.one_mulVec]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one,
            Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, h1S xi, add_zero]
          field_simp [hn_ne]
      · rintro ⟨hxi, heta⟩
        rw [← hxi, ← heta]
        exact hSH z
    · intro LhatInv hR hL
      set V0 := LhatInv * Lam
      have hLam_sym : Lam.transpose = Lam := by
        simp [Lam, Matrix.transpose_mul]
      have hcomm : Lam * Lhat.transpose = Lhat * Lam := by
        calc Lam * Lhat.transpose = Lam.transpose * Lhat.transpose := by rw [hLam_sym]
          _ = (Lhat * Lam).transpose := (Matrix.transpose_mul Lhat Lam).symm
          _ = Lhat * Lam := hsym_LLam
      have hRL_T : Lhat.transpose * LhatInv.transpose = 1 := by
        rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
      have hV0_sym : V0.transpose = V0 := by
        calc V0.transpose = Lam.transpose * LhatInv.transpose := Matrix.transpose_mul LhatInv Lam
          _ = Lam * LhatInv.transpose := by rw [hLam_sym]
          _ = (1 * Lam) * LhatInv.transpose := by rw [Matrix.one_mul]
          _ = ((LhatInv * Lhat) * Lam) * LhatInv.transpose := by rw [hL]
          _ = LhatInv * (Lhat * Lam) * LhatInv.transpose := by simp only [Matrix.mul_assoc]
          _ = LhatInv * (Lam * Lhat.transpose) * LhatInv.transpose := by rw [← hcomm]
          _ = LhatInv * Lam * (Lhat.transpose * LhatInv.transpose) := by simp only [Matrix.mul_assoc]
          _ = LhatInv * Lam * 1 := by rw [hRL_T]
          _ = V0 := Matrix.mul_one _
      have hLhatV0 : Lhat * V0 = Lam := by
        calc Lhat * V0 = (Lhat * LhatInv) * Lam := by simp only [V0, Matrix.mul_assoc]
          _ = 1 * Lam := by rw [hR]
          _ = Lam := Matrix.one_mul Lam
      have hV0LhatT : V0 * Lhat.transpose = Lam := by
        calc V0 * Lhat.transpose = LhatInv * (Lam * Lhat.transpose) := by
                simp only [V0, Matrix.mul_assoc]
          _ = LhatInv * (Lhat * Lam) := by rw [hcomm]
          _ = (LhatInv * Lhat) * Lam := by simp only [Matrix.mul_assoc]
          _ = 1 * Lam := by rw [hL]
          _ = Lam := Matrix.one_mul Lam
      refine ⟨hV0_sym, ?_⟩
      intro gamma sigma hgam
      constructor
      · simp only [Matrix.mul_smul, Matrix.smul_mul, hLhatV0, hV0LhatT, ← add_smul, smul_smul]
        congr 1
        field_simp [hgam]
        ring
      · rw [Matrix.trace_smul, smul_eq_mul]
    · intro c C hLC
      symm
      apply hLhat_uniq
      rw [hLC]
      simp only [Lam, Matrix.mul_assoc]
    · intro htree
      have hLhat_Lam : Lhat = Lam := by
        symm
        apply hLhat_uniq
        rw [htree]
        simp only [Lam, Matrix.mul_assoc]
      refine ⟨hLhat_Lam, ?_⟩
      simp [Matrix.trace]
    · intro eta xi
      unfold localField
      have hpt : ∀ i : Fin n,
          ((eta + S.mulVec xi i) ^ 2 - 1) - (eta ^ 2 - 1) =
            2 * eta * S.mulVec xi i + (S.mulVec xi i) ^ 2 := by intro i; ring
      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, h1S xi, mul_zero, zero_add]
  · intro m theta hm htheta
    dsimp only
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hpos : ∀ k : Fin m, 0 < theta k := fun k => by linarith [htheta k]
    have h1mu : 1 + (∑ k : Fin m, (theta k - 1)) / (m : ℝ) = (∑ k : Fin m, theta k) / (m : ℝ) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      field_simp [ne_of_gt hm_pos]
      ring
    have hsum_pos : 0 < ∑ k : Fin m, theta k :=
      Finset.sum_pos (fun k _ => hpos k) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
    constructor
    · rw [h1mu, one_div_div, div_le_div_iff₀ hsum_pos hm_pos]
      have ham := am_hm_sum_inv theta hpos
      rw [← sq, mul_comm]
      exact ham
    · rw [div_le_one hm_pos]
      calc (∑ k : Fin m, (theta k)⁻¹) ≤ ∑ _k : Fin m, (1 : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro k _
            exact inv_le_one_of_one_le₀ (htheta k)
        _ = (m : ℝ) := by simp
  · intro m c cycLen Lmin Lmax hm hc hLmin hbounds
    dsimp only
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hpos : ∀ k : Fin c, 0 < cycLen k := fun k => lt_of_lt_of_le hLmin (hbounds k).1
    have hLmax_pos : 0 < Lmax :=
      lt_of_lt_of_le (hpos ⟨0, hc⟩) (hbounds ⟨0, hc⟩).2
    have hsum_pos : 0 < ∑ k : Fin c, cycLen k :=
      Finset.sum_pos (fun k _ => hpos k) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hc))
    have hform :
        (((m : ℝ) - (c : ℝ)) + ∑ k : Fin c, (cycLen k)⁻¹) / (m : ℝ) =
          1 - (c : ℝ) / (m : ℝ) * (1 - 1 / (c : ℝ) * ∑ k : Fin c, (cycLen k)⁻¹) := by
      field_simp [hm_ne, hc_ne]
      ring
    refine ⟨hform, ?_, ?_, ?_⟩
    · rw [hform]
      have hle : ∑ k : Fin c, (cycLen k)⁻¹ ≤ (c : ℝ) * Lmin⁻¹ := by
        calc (∑ k : Fin c, (cycLen k)⁻¹) ≤ ∑ _k : Fin c, Lmin⁻¹ := by
              refine Finset.sum_le_sum ?_
              intro k _
              exact inv_anti₀ hLmin (hbounds k).1
          _ = (c : ℝ) * Lmin⁻¹ := by simp
      have hdiv : 1 / (c : ℝ) * ∑ k : Fin c, (cycLen k)⁻¹ ≤ 1 / Lmin := by
        have h1 : 1 / (c : ℝ) * ∑ k : Fin c, (cycLen k)⁻¹ ≤ 1 / (c : ℝ) * ((c : ℝ) * Lmin⁻¹) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        have h2 : 1 / (c : ℝ) * ((c : ℝ) * Lmin⁻¹) = 1 / Lmin := by
          field_simp [hc_ne, ne_of_gt hLmin]
        linarith
      have hcm : 0 ≤ (c : ℝ) / (m : ℝ) := by positivity
      nlinarith
    · have hsum_le : ∑ k : Fin c, cycLen k ≤ (c : ℝ) * Lmax := by
        calc (∑ k : Fin c, cycLen k) ≤ ∑ _k : Fin c, Lmax :=
              Finset.sum_le_sum (fun k _ => (hbounds k).2)
          _ = (c : ℝ) * Lmax := by simp
      have hfrac : 1 / Lmax ≤ (c : ℝ) / ∑ k : Fin c, cycLen k := by
        rw [div_le_div_iff₀ hLmax_pos hsum_pos]
        linarith
      have hcm : 0 ≤ (c : ℝ) / (m : ℝ) := by positivity
      nlinarith
    · rw [hform]
      have ham := am_hm_sum_inv cycLen hpos
      have hfrac : (c : ℝ) / ∑ k : Fin c, cycLen k ≤
          1 / (c : ℝ) * ∑ k : Fin c, (cycLen k)⁻¹ := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ hsum_pos hc_pos, ← sq, mul_comm]
        exact ham
      have hcm : 0 ≤ (c : ℝ) / (m : ℝ) := by positivity
      nlinarith
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [reducedLaplacianP4Chord, treeCoboundaryP4, laplacianP4Chord,
          Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;> norm_num
    · intro hEq
      have h := congrFun (congrFun hEq 1) 2
      simp [reducedLaplacianP4Chord] at h
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [reducedLaplacianP4Chord, stationaryCovP4Chord, treeCoboundaryP4,
          Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [stationaryCovP4Chord]
    · simp [stationaryCovP4Chord, Matrix.trace, Fin.sum_univ_three]
      norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
          Fin.sum_univ_three, Fin.sum_univ_four]
         simp [reducedLaplacianP4Chord, stationaryCovP4Chord, treeCoboundaryP4]
         norm_num)
    · intro hEq
      have h := congrFun (congrFun hEq 0) 0
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_four] at h
      simp [reducedLaplacianP4Chord, stationaryCovP4Chord, treeCoboundaryP4] at h
      norm_num at h
    · intro hEq
      have h := congrFun (congrFun hEq 0) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
      simp [reducedLaplacianP4Chord, stationaryCovP4Chord] at h
      norm_num at h
  · intro delta h0 h1
    have hsq : (Real.sqrt delta) ^ 2 = delta := Real.sq_sqrt (le_of_lt h0)
    have hcube : (delta * Real.sqrt delta) ^ 2 = delta ^ 3 := by
      calc (delta * Real.sqrt delta) ^ 2 = delta ^ 2 * (Real.sqrt delta) ^ 2 := by ring
        _ = delta ^ 2 * delta := by rw [hsq]
        _ = delta ^ 3 := by ring
    refine ⟨hsq, hcube, ?_⟩
    rw [hcube]
    intro hEq
    have hsq1 : delta ^ 2 < 1 := by nlinarith
    have hlt : delta ^ 3 < delta := by nlinarith
    linarith
  · intro gamma sigma kappa hgam hsig hkap
    have hgam_ne : gamma ≠ 0 := ne_of_gt hgam
    have hsig_ne : sigma ≠ 0 := ne_of_gt hsig
    have hkap_ne : kappa ≠ 0 := ne_of_gt hkap
    refine ⟨?_, ?_⟩
    · field_simp [hgam_ne, hsig_ne, hkap_ne]
      ring
    · intro hne4 hEq
      have h1 : gamma ^ 2 = 16 := by
        have h2 : (8 * gamma⁻¹ ^ 3 * sigma ^ 2 * kappa) / ((sigma ^ 2 / (2 * gamma)) * kappa) =
            1 := by
          have hden : (sigma ^ 2 / (2 * gamma)) * kappa ≠ 0 := by positivity
          rw [hEq, div_self hden]
        have h3 : (8 * gamma⁻¹ ^ 3 * sigma ^ 2 * kappa) / ((sigma ^ 2 / (2 * gamma)) * kappa) =
            16 / gamma ^ 2 := by
          field_simp [hgam_ne, hsig_ne, hkap_ne]
          ring
        rw [h3] at h2
        have h4 : (16 : ℝ) = gamma ^ 2 := (div_eq_one_iff_eq (by positivity)).mp h2
        exact h4.symm
      have hfac : (gamma - 4) * (gamma + 4) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h4 | hm4
      · exact hne4 (by linarith)
      · linarith
  · intro a t gamma1 gamma2 ha ht hg1 hg12
    have hat : 0 < a * t := mul_pos ha ht
    constructor
    · exact Real.exp_lt_exp.mpr (by nlinarith)
    · have hinv : gamma2⁻¹ < gamma1⁻¹ := inv_strictAnti₀ hg1 hg12
      exact Real.exp_lt_exp.mpr (by nlinarith)

end BioProblems.SpontaneousSpikingGeometry
