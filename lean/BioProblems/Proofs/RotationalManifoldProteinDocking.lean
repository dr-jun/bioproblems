import BioProblems.Statements.RotationalManifoldProteinDocking
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Formal Proofs for Protein-Protein Docking by Generalized Fourier Transforms on 5D Rotational Manifolds

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites analyzing and auditing
D. Padhorny, A. Kazennov, B. S. Zerbe, K. Porter, B. Xia, S. E. Mottarella, Y. Kholodov,
D. W. Ritchie, S. Vajda & D. Kozakov (2016),
*Protein-protein docking by generalized Fourier transforms on 5D rotational manifolds*,
*PNAS* 2016, DOI:10.1073/pnas.1603929113, PMC4968711, PMID:27412858, arXiv:1609.06743:

1. `solution_cartesian_3d_fft_and_erratum1`
2. `solution_se3_to_5d_rotational_manifold`
3. `solution_wigner_d_manifold_fft_and_erratum3`
4. `solution_spherical_basis_and_erratum2`
5. `solution_complexity_n5_and_p_independence`
6. `solution_boltzmann_cluster_ranking_stability`
7. `solution_5d_sampling_nyquist_and_haar_audit`
-/

namespace BioProblems.RotationalManifoldProteinDocking

noncomputable section

/-! ### Private Helpers for Suite 1: Discrete Fourier Analysis on `Grid3 N` -/

private lemma omegaPhase_zero (N : ℕ) : omegaPhase N 0 = 1 := by
  unfold omegaPhase
  simp

private lemma omegaPhase_add (N : ℕ) (a b : ℤ) :
    omegaPhase N (a + b) = omegaPhase N a * omegaPhase N b := by
  unfold omegaPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma omegaPhase_conj (N : ℕ) (m : ℤ) :
    starRingEnd ℂ (omegaPhase N m) = omegaPhase N (-m) := by
  unfold omegaPhase
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat, Complex.conj_ofReal]

private lemma omegaPhase_periodic {N : ℕ} (hN : 0 < N) (m q : ℤ) :
    omegaPhase N (m + q * (N : ℤ)) = omegaPhase N m := by
  rw [omegaPhase_add]
  have h1 : omegaPhase N (q * (N : ℤ)) = 1 := by
    unfold omegaPhase
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hexp : -2 * (Real.pi : ℂ) * Complex.I * ((q * (N : ℤ) : ℤ) : ℂ) / (N : ℂ) =
        ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hN0]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

private lemma omegaPhase_pow (N : ℕ) (d : ℤ) (k : ℕ) :
    (omegaPhase N d) ^ k = omegaPhase N ((k : ℤ) * d) := by
  unfold omegaPhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma omegaPhase_eq_one_iff {N : ℕ} (hN : 0 < N) (m : ℤ) :
    omegaPhase N m = 1 ↔ (N : ℤ) ∣ m := by
  unfold omegaPhase
  rw [Complex.exp_eq_one_iff]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨q, hq⟩
    have h1 : -(m : ℂ) / (N : ℂ) = (q : ℂ) := by
      apply mul_left_cancel₀ hpi
      calc (2 * (Real.pi : ℂ) * Complex.I) * (-(m : ℂ) / (N : ℂ))
          = -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (N : ℂ) := by ring
        _ = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hq
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by ring
    have h2 : (m : ℂ) = ((-q : ℤ) : ℂ) * (N : ℂ) := by
      have := (div_eq_iff hN0).mp h1
      push_cast
      linear_combination -this
    have h3 : m = (N : ℤ) * (-q) := by
      have hcast : ((m : ℤ) : ℂ) = (((N : ℤ) * (-q) : ℤ) : ℂ) := by
        rw [h2]
        push_cast
        ring
      exact Int.cast_injective hcast
    exact ⟨-q, h3⟩
  · rintro ⟨q, rfl⟩
    refine ⟨-q, ?_⟩
    push_cast
    field_simp [hN0]

private lemma finAddMod_subMod {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    finSubMod hN ⟨(a.val + b.val) % N, Nat.mod_lt _ hN⟩ b = a := by
  apply Fin.ext
  change ((a.val + b.val) % N + N - b.val) % N = a.val
  have ha : a.val < N := a.isLt
  have hb : b.val < N := b.isLt
  by_cases h : a.val + b.val < N
  · rw [Nat.mod_eq_of_lt h]
    have h1 : a.val + b.val + N - b.val = a.val + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have hlt : a.val + b.val - N < N := by omega
    have hmod : (a.val + b.val) % N = a.val + b.val - N := by
      have hge : N ≤ a.val + b.val := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have h1 : a.val + b.val - N + N - b.val = a.val := by omega
    rw [h1, Nat.mod_eq_of_lt ha]

private lemma finSubMod_addMod {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    (⟨((finSubMod hN a b).val + b.val) % N, Nat.mod_lt _ hN⟩ : Fin N) = a := by
  apply Fin.ext
  change ((a.val + N - b.val) % N + b.val) % N = a.val
  have ha : a.val < N := a.isLt
  have hb : b.val < N := b.isLt
  by_cases h : b.val ≤ a.val
  · have hlt : a.val - b.val < N := by omega
    have hmod : (a.val + N - b.val) % N = a.val - b.val := by
      have heq : a.val + N - b.val = (a.val - b.val) + N := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have h1 : a.val - b.val + b.val = a.val := by omega
    rw [h1, Nat.mod_eq_of_lt ha]
  · have hlt : a.val + N - b.val < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : a.val + N - b.val + b.val = a.val + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private def finAddEquiv {N : ℕ} (hN : 0 < N) (b : Fin N) : Fin N ≃ Fin N where
  toFun y := ⟨(y.val + b.val) % N, Nat.mod_lt _ hN⟩
  invFun x := finSubMod hN x b
  left_inv y := finAddMod_subMod hN y b
  right_inv x := finSubMod_addMod hN x b

private def gridAddEquiv {N : ℕ} (hN : 0 < N) (τ : Grid3 N) : Grid3 N ≃ Grid3 N where
  toFun y := (finAddEquiv hN τ.1 y.1, finAddEquiv hN τ.2.1 y.2.1, finAddEquiv hN τ.2.2 y.2.2)
  invFun x := (finSubMod hN x.1 τ.1, finSubMod hN x.2.1 τ.2.1, finSubMod hN x.2.2 τ.2.2)
  left_inv y := Prod.ext (finAddMod_subMod hN y.1 τ.1)
    (Prod.ext (finAddMod_subMod hN y.2.1 τ.2.1) (finAddMod_subMod hN y.2.2 τ.2.2))
  right_inv x := Prod.ext (finSubMod_addMod hN x.1 τ.1)
    (Prod.ext (finSubMod_addMod hN x.2.1 τ.2.1) (finSubMod_addMod hN x.2.2 τ.2.2))

private lemma finAdd_val_mod_eq {N : ℕ} (hN : 0 < N) (y b : Fin N) :
    ∃ q : ℤ, ((finAddEquiv hN b y).val : ℤ) = (y.val : ℤ) + (b.val : ℤ) + q * (N : ℤ) := by
  have h1 : (y.val + b.val) % N + N * ((y.val + b.val) / N) = y.val + b.val :=
    Nat.mod_add_div (y.val + b.val) N
  have h1z : (((y.val + b.val) % N : ℕ) : ℤ) + (N : ℤ) * (((y.val + b.val) / N : ℕ) : ℤ) =
      (y.val : ℤ) + (b.val : ℤ) := by
    exact_mod_cast h1
  refine ⟨-(((y.val + b.val) / N : ℕ) : ℤ), ?_⟩
  change (((y.val + b.val) % N : ℕ) : ℤ) = _
  linarith

private lemma dft3D_shift {N : ℕ} (hN : 0 < N) (L : Grid3 N → ℂ) (τ k : Grid3 N) :
    dft3D (shift3D hN τ L) k = omegaPhase N (dotGrid k τ) * dft3D L k := by
  unfold dft3D
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (gridAddEquiv hN τ)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hshift : shift3D hN τ L (gridAddEquiv hN τ y) = L y := by
    unfold shift3D
    change L (finSubMod hN (finAddEquiv hN τ.1 y.1) τ.1,
              finSubMod hN (finAddEquiv hN τ.2.1 y.2.1) τ.2.1,
              finSubMod hN (finAddEquiv hN τ.2.2 y.2.2) τ.2.2) = L y
    have h1 : finSubMod hN (finAddEquiv hN τ.1 y.1) τ.1 = y.1 := (finAddEquiv hN τ.1).left_inv y.1
    have h2 : finSubMod hN (finAddEquiv hN τ.2.1 y.2.1) τ.2.1 = y.2.1 := (finAddEquiv hN τ.2.1).left_inv y.2.1
    have h3 : finSubMod hN (finAddEquiv hN τ.2.2 y.2.2) τ.2.2 = y.2.2 := (finAddEquiv hN τ.2.2).left_inv y.2.2
    rw [h1, h2, h3]
  rw [hshift]
  obtain ⟨q1, hq1⟩ := finAdd_val_mod_eq hN y.1 τ.1
  obtain ⟨q2, hq2⟩ := finAdd_val_mod_eq hN y.2.1 τ.2.1
  obtain ⟨q3, hq3⟩ := finAdd_val_mod_eq hN y.2.2 τ.2.2
  have hdot : dotGrid k (gridAddEquiv hN τ y) =
      (dotGrid k y + dotGrid k τ) +
      ((k.1.val : ℤ) * q1 + (k.2.1.val : ℤ) * q2 + (k.2.2.val : ℤ) * q3) * (N : ℤ) := by
    change (k.1.val : ℤ) * ((finAddEquiv hN τ.1 y.1).val : ℤ) +
        (k.2.1.val : ℤ) * ((finAddEquiv hN τ.2.1 y.2.1).val : ℤ) +
        (k.2.2.val : ℤ) * ((finAddEquiv hN τ.2.2 y.2.2).val : ℤ) = _
    unfold dotGrid
    rw [hq1, hq2, hq3]
    ring
  rw [hdot, omegaPhase_periodic hN, omegaPhase_add]
  ring

private lemma udft3D_shift {N : ℕ} (hN : 0 < N) (L : Grid3 N → ℂ) (τ k : Grid3 N) :
    udft3D (shift3D hN τ L) k = omegaPhase N (dotGrid k τ) * udft3D L k := by
  unfold udft3D
  rw [dft3D_shift hN]
  ring

private lemma char_orthog_1d {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    ∑ k : Fin N,
      starRingEnd ℂ (omegaPhase N ((k.val : ℤ) * (a.val : ℤ))) *
      omegaPhase N ((k.val : ℤ) * (b.val : ℤ)) =
      if a = b then (N : ℂ) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hterm : ∀ k : Fin N,
        starRingEnd ℂ (omegaPhase N ((k.val : ℤ) * (a.val : ℤ))) *
        omegaPhase N ((k.val : ℤ) * (a.val : ℤ)) = 1 := by
      intro k
      rw [omegaPhase_conj, ← omegaPhase_add, neg_add_cancel, omegaPhase_zero]
    simp [hterm]
  · simp only [hab, ↓reduceIte]
    set d : ℤ := (b.val : ℤ) - (a.val : ℤ) with hd
    set r : ℂ := omegaPhase N d with hr
    have hsum : ∑ k : Fin N,
        starRingEnd ℂ (omegaPhase N ((k.val : ℤ) * (a.val : ℤ))) *
        omegaPhase N ((k.val : ℤ) * (b.val : ℤ)) =
        ∑ k ∈ Finset.range N, r ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        starRingEnd ℂ (omegaPhase N ((k : ℤ) * (a.val : ℤ))) *
        omegaPhase N ((k : ℤ) * (b.val : ℤ)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [omegaPhase_conj, ← omegaPhase_add, hr, omegaPhase_pow]
      congr 1
      rw [hd]
      ring
    rw [hsum]
    have hr_ne : r ≠ 1 := by
      intro h1
      have hdvd : (N : ℤ) ∣ d := (omegaPhase_eq_one_iff hN d).mp h1
      obtain ⟨q, hq⟩ := hdvd
      have ha : a.val < N := a.isLt
      have hb : b.val < N := b.isLt
      have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hq0 : q = 0 := by
        by_contra hqne
        rcases lt_or_gt_of_ne hqne with hlt | hgt
        · have : q ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ q := by omega
          nlinarith
      rw [hq0, mul_zero] at hq
      omega
    have hrN : r ^ N = 1 := by
      rw [hr, omegaPhase_pow, omegaPhase_eq_one_iff hN]
      exact dvd_mul_right (N : ℤ) d
    have hgeom : (r - 1) * ∑ k ∈ Finset.range N, r ^ k = r ^ N - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [hrN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hr_ne)

private lemma char_orthog_3d {N : ℕ} (hN : 0 < N) (x y : Grid3 N) :
    ∑ k : Grid3 N,
      starRingEnd ℂ (omegaPhase N (dotGrid k x)) * omegaPhase N (dotGrid k y) =
      if x = y then ((N : ℂ) ^ 3) else 0 := by
  have hfactor : ∀ k : Grid3 N,
      starRingEnd ℂ (omegaPhase N (dotGrid k x)) * omegaPhase N (dotGrid k y) =
      (starRingEnd ℂ (omegaPhase N ((k.1.val : ℤ) * x.1.val)) *
        omegaPhase N ((k.1.val : ℤ) * y.1.val)) *
      ((starRingEnd ℂ (omegaPhase N ((k.2.1.val : ℤ) * x.2.1.val)) *
        omegaPhase N ((k.2.1.val : ℤ) * y.2.1.val)) *
      (starRingEnd ℂ (omegaPhase N ((k.2.2.val : ℤ) * x.2.2.val)) *
        omegaPhase N ((k.2.2.val : ℤ) * y.2.2.val))) := by
    intro k
    unfold dotGrid
    simp only [omegaPhase_add, map_mul]
    ring
  simp_rw [hfactor]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, char_orthog_1d hN]
  by_cases h1 : x.1 = y.1
  · by_cases h2 : x.2.1 = y.2.1
    · by_cases h3 : x.2.2 = y.2.2
      · have hxy : x = y := Prod.ext h1 (Prod.ext h2 h3)
        simp [hxy]
        ring
      · have hxy : x ≠ y := fun h => h3 (congrArg (fun p => p.2.2) h)
        simp [h1, h2, h3, hxy]
    · have hxy : x ≠ y := fun h => h2 (congrArg (fun p => p.2.1) h)
      simp [h1, h2, hxy]
  · have hxy : x ≠ y := fun h => h1 (congrArg Prod.fst h)
    simp [h1, hxy]

private lemma plancherel_3d {N : ℕ} (hN : 0 < N) (f g : Grid3 N → ℂ) :
    ∑ k : Grid3 N, starRingEnd ℂ (udft3D f k) * udft3D g k =
      ∑ x : Grid3 N, starRingEnd ℂ (f x) * g x := by
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hN) 3
  have hsqrt : ((Real.sqrt ((N : ℝ) ^ 3) : ℂ)⁻¹) * ((Real.sqrt ((N : ℝ) ^ 3) : ℂ)⁻¹) =
      (((N : ℂ) ^ 3)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hNpos)]
    push_cast
    rfl
  have hexpand : ∑ k : Grid3 N, starRingEnd ℂ (udft3D f k) * udft3D g k =
      (((N : ℂ) ^ 3)⁻¹) * ∑ k : Grid3 N, starRingEnd ℂ (dft3D f k) * dft3D g k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold udft3D
    rw [map_mul, map_inv₀, Complex.conj_ofReal]
    calc ((Real.sqrt ((N : ℝ) ^ 3) : ℂ)⁻¹) * starRingEnd ℂ (dft3D f k) *
          (((Real.sqrt ((N : ℝ) ^ 3) : ℂ)⁻¹) * dft3D g k)
        = (((Real.sqrt ((N : ℝ) ^ 3) : ℂ)⁻¹) * ((Real.sqrt ((N : ℝ) ^ 3) : ℂ)⁻¹)) *
          (starRingEnd ℂ (dft3D f k) * dft3D g k) := by ring
      _ = (((N : ℂ) ^ 3)⁻¹) * (starRingEnd ℂ (dft3D f k) * dft3D g k) := by rw [hsqrt]
  rw [hexpand]
  have hinner : ∑ k : Grid3 N, starRingEnd ℂ (dft3D f k) * dft3D g k =
      ∑ x : Grid3 N, ∑ y : Grid3 N,
        starRingEnd ℂ (f x) * g y *
        (∑ k : Grid3 N, starRingEnd ℂ (omegaPhase N (dotGrid k x)) * omegaPhase N (dotGrid k y)) := by
    calc ∑ k : Grid3 N, starRingEnd ℂ (dft3D f k) * dft3D g k
        = ∑ k : Grid3 N, ∑ x : Grid3 N, ∑ y : Grid3 N,
            starRingEnd ℂ (f x) * g y *
            (starRingEnd ℂ (omegaPhase N (dotGrid k x)) * omegaPhase N (dotGrid k y)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold dft3D
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [map_mul]
          ring
      _ = ∑ x : Grid3 N, ∑ k : Grid3 N, ∑ y : Grid3 N,
            starRingEnd ℂ (f x) * g y *
            (starRingEnd ℂ (omegaPhase N (dotGrid k x)) * omegaPhase N (dotGrid k y)) :=
          Finset.sum_comm
      _ = ∑ x : Grid3 N, ∑ y : Grid3 N, ∑ k : Grid3 N,
            starRingEnd ℂ (f x) * g y *
            (starRingEnd ℂ (omegaPhase N (dotGrid k x)) * omegaPhase N (dotGrid k y)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : Grid3 N, ∑ y : Grid3 N,
            starRingEnd ℂ (f x) * g y *
            (∑ k : Grid3 N, starRingEnd ℂ (omegaPhase N (dotGrid k x)) * omegaPhase N (dotGrid k y)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum]
  rw [hinner]
  simp_rw [char_orthog_3d hN]
  have hdiag : ∑ x : Grid3 N, ∑ y : Grid3 N,
      starRingEnd ℂ (f x) * g y * (if x = y then ((N : ℂ) ^ 3) else 0) =
      ((N : ℂ) ^ 3) * ∑ x : Grid3 N, starRingEnd ℂ (f x) * g x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hdiag, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))),
    one_mul]

private lemma parseval_3d {N : ℕ} (hN : 0 < N) (f : Grid3 N → ℂ) :
    ∑ k : Grid3 N, Complex.normSq (udft3D f k) = ∑ x : Grid3 N, Complex.normSq (f x) := by
  have h := congrArg Complex.re (plancherel_3d hN f f)
  rw [Complex.re_sum, Complex.re_sum] at h
  have hre : ∀ z : ℂ, (starRingEnd ℂ z * z).re = Complex.normSq z := by
    intro z
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hre] at h
  exact h

private lemma real_cauchy_schwarz {α : Type*} [Fintype α] (a b : α → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    ∑ x : α, a x * b x ≤ Real.sqrt (∑ x : α, a x ^ 2) * Real.sqrt (∑ x : α, b x ^ 2) := by
  have hA : 0 ≤ ∑ x : α, a x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hB : 0 ≤ ∑ x : α, b x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hsq : (∑ x : α, a x * b x) ^ 2 ≤ (∑ x : α, a x ^ 2) * (∑ x : α, b x ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hS : 0 ≤ ∑ x : α, a x * b x := Finset.sum_nonneg fun x _ => mul_nonneg (ha x) (hb x)
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq hS]
  exact Real.sqrt_le_sqrt hsq

private lemma norm_cartesian_energy_le {N P : ℕ} (hN : 0 < N)
    (R L : Fin P → Grid3 N → ℂ) (τ : Grid3 N) :
    ‖cartesianEnergy hN R L τ‖ ≤
      ∑ p : Fin P,
        Real.sqrt (∑ x : Grid3 N, Complex.normSq (R p x)) *
        Real.sqrt (∑ x : Grid3 N, Complex.normSq (L p x)) := by
  unfold cartesianEnergy
  calc ‖∑ p : Fin P, ∑ x : Grid3 N, starRingEnd ℂ (R p x) * shift3D hN τ (L p) x‖
      ≤ ∑ p : Fin P, ‖∑ x : Grid3 N, starRingEnd ℂ (R p x) * shift3D hN τ (L p) x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p : Fin P,
          Real.sqrt (∑ x : Grid3 N, Complex.normSq (R p x)) *
          Real.sqrt (∑ x : Grid3 N, Complex.normSq (L p x)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have htri : ‖∑ x : Grid3 N, starRingEnd ℂ (R p x) * shift3D hN τ (L p) x‖ ≤
            ∑ x : Grid3 N, ‖R p x‖ * ‖shift3D hN τ (L p) x‖ := by
          calc ‖∑ x : Grid3 N, starRingEnd ℂ (R p x) * shift3D hN τ (L p) x‖
              ≤ ∑ x : Grid3 N, ‖starRingEnd ℂ (R p x) * shift3D hN τ (L p) x‖ := norm_sum_le _ _
            _ = ∑ x : Grid3 N, ‖R p x‖ * ‖shift3D hN τ (L p) x‖ := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [norm_mul, Complex.norm_conj]
        have hcs := real_cauchy_schwarz (fun x => ‖R p x‖) (fun x => ‖shift3D hN τ (L p) x‖)
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        have hsqR : ∑ x : Grid3 N, ‖R p x‖ ^ 2 = ∑ x : Grid3 N, Complex.normSq (R p x) := by
          refine Finset.sum_congr rfl fun x _ => (Complex.normSq_eq_norm_sq (R p x)).symm
        have hsqL : ∑ x : Grid3 N, ‖shift3D hN τ (L p) x‖ ^ 2 =
            ∑ x : Grid3 N, Complex.normSq (L p x) := by
          calc ∑ x : Grid3 N, ‖shift3D hN τ (L p) x‖ ^ 2
              = ∑ x : Grid3 N, Complex.normSq (shift3D hN τ (L p) x) := by
                refine Finset.sum_congr rfl fun x _ => (Complex.normSq_eq_norm_sq _).symm
            _ = ∑ y : Grid3 N, Complex.normSq (shift3D hN τ (L p) (gridAddEquiv hN τ y)) :=
                (Equiv.sum_comp (gridAddEquiv hN τ) _).symm
            _ = ∑ y : Grid3 N, Complex.normSq (L p y) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                unfold shift3D
                change Complex.normSq (L p (finSubMod hN (finAddEquiv hN τ.1 y.1) τ.1,
                    finSubMod hN (finAddEquiv hN τ.2.1 y.2.1) τ.2.1,
                    finSubMod hN (finAddEquiv hN τ.2.2 y.2.2) τ.2.2)) = _
                have h1 : finSubMod hN (finAddEquiv hN τ.1 y.1) τ.1 = y.1 := (finAddEquiv hN τ.1).left_inv y.1
                have h2 : finSubMod hN (finAddEquiv hN τ.2.1 y.2.1) τ.2.1 = y.2.1 := (finAddEquiv hN τ.2.1).left_inv y.2.1
                have h3 : finSubMod hN (finAddEquiv hN τ.2.2 y.2.2) τ.2.2 = y.2.2 := (finAddEquiv hN τ.2.2).left_inv y.2.2
                rw [h1, h2, h3]
        rw [hsqR, hsqL] at hcs
        exact le_trans htri hcs

/-- **Theorem 1 (3D Cartesian FFT Docking Correlation, Parseval/Cauchy-Schwarz & Published Erratum 1)**:
    For Padhorny et al. (2016), Eqs. (1)-(3) (lines 130-155, 232):
    (1) Exact 3D discrete Fourier shift theorem (repaired Eq. 2);
    (2) Exact multi-term 3D discrete cross-correlation convolution theorem `E_cart = E_spec` (Eq. 1 = Eq. 3);
    (3) Unitary Parseval energy conservation and uniform Cauchy-Schwarz docking-energy envelope;
    (4) Exact Katchalski-Katzir shape-complementarity score `|L ∩ C| - |L ∩ S| >= -|S|` with global
        minimum iff `S ⊆ L` and `Disjoint L C`;
    (5) **Published Erratum 1**: Eq. (2)'s verbatim swapped phase `n*lambda + l*mu + m*nu` shifts along
        the transposed axis `(lambda, nu, mu)` instead of `(lambda, mu, nu)`, yielding `+1 != -1` on the
        `N = 2` concrete witness `tau = (0, 1, 0), k = (0, 1, 0)`, while Eq. (2)'s real-space argument
        `l_p(x, y, z)` yields `0 != -1` at `x = (1, 0, 0)`. -/
theorem solution_cartesian_3d_fft_and_erratum1 :
    (∀ {N : ℕ} (hN : 0 < N) (L : Grid3 N → ℂ) (τ k : Grid3 N),
      dft3D (shift3D hN τ L) k = omegaPhase N (dotGrid k τ) * dft3D L k ∧
      udft3D (shift3D hN τ L) k = omegaPhase N (dotGrid k τ) * udft3D L k) ∧
    (∀ {N P : ℕ} (hN : 0 < N) (R L : Fin P → Grid3 N → ℂ) (τ : Grid3 N),
      cartesianEnergy hN R L τ = cartesianSpectralEnergy R L τ) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (f : Grid3 N → ℂ),
      ∑ k : Grid3 N, Complex.normSq (udft3D f k) = ∑ x : Grid3 N, Complex.normSq (f x)) ∧
    (∀ {N P : ℕ} (hN : 0 < N) (R L : Fin P → Grid3 N → ℂ) (τ : Grid3 N),
      ‖cartesianEnergy hN R L τ‖ ≤
        ∑ p : Fin P,
          Real.sqrt (∑ x : Grid3 N, Complex.normSq (R p x)) *
          Real.sqrt (∑ x : Grid3 N, Complex.normSq (L p x))) ∧
    (∀ {α : Type*} [Fintype α] [DecidableEq α] (S C Lset : Finset α),
      Disjoint S C →
      kkEnergy S C Lset = ((Lset ∩ C).card : ℝ) - ((Lset ∩ S).card : ℝ) ∧
      -(S.card : ℝ) ≤ kkEnergy S C Lset ∧
      (kkEnergy S C Lset = -(S.card : ℝ) ↔ S ⊆ Lset ∧ Disjoint Lset C)) ∧
    (∀ {N : ℕ} (hN : 0 < N) (L : Grid3 N → ℂ) (τ k : Grid3 N),
      eq2SwappedShift τ (dft3D L) k = dft3D (shift3D hN (τ.1, τ.2.2, τ.2.1) L) k) ∧
    (let h2 : 0 < 2 := by decide
     let L0 : Grid3 2 → ℂ := fun x => if x = (0, 0, 0) then 1 else 0
     let τ0 : Grid3 2 := (0, 1, 0)
     let k0 : Grid3 2 := (0, 1, 0)
     let x1 : Grid3 2 := (1, 0, 0)
     dft3D (shift3D h2 τ0 L0) k0 = -1 ∧
     eq2SwappedShift τ0 (dft3D L0) k0 = 1 ∧
     eq2SwappedShift τ0 (dft3D L0) k0 ≠ dft3D (shift3D h2 τ0 L0) k0 ∧
     eq2RealArgShift τ0 L0 x1 k0 = 0 ∧
     eq2RealArgShift τ0 L0 x1 k0 ≠ dft3D (shift3D h2 τ0 L0) k0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN L τ k
    exact ⟨dft3D_shift hN L τ k, udft3D_shift hN L τ k⟩
  · intro N P hN R L τ
    unfold cartesianEnergy cartesianSpectralEnergy
    refine Finset.sum_congr rfl fun p _ => ?_
    have hshift : ∑ k : Grid3 N,
        starRingEnd ℂ (udft3D (R p) k) * udft3D (L p) k * omegaPhase N (dotGrid k τ) =
        ∑ k : Grid3 N, starRingEnd ℂ (udft3D (R p) k) * udft3D (shift3D hN τ (L p)) k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [udft3D_shift hN]
      ring
    rw [hshift, plancherel_3d hN]
  · intro N hN f
    exact parseval_3d hN f
  · intro N P hN R L τ
    exact norm_cartesian_energy_le hN R L τ
  · intro α _ _ S C Lset hdisj
    have hformula : kkEnergy S C Lset = ((Lset ∩ C).card : ℝ) - ((Lset ∩ S).card : ℝ) := by
      unfold kkEnergy kkReceptor
      have hterm : ∀ x : α,
          (if x ∈ C then (1 : ℝ) else if x ∈ S then -1 else 0) * (if x ∈ Lset then 1 else 0) =
          (if x ∈ Lset ∩ C then (1 : ℝ) else 0) - (if x ∈ Lset ∩ S then (1 : ℝ) else 0) := by
        intro x
        by_cases hL : x ∈ Lset
        · by_cases hC : x ∈ C
          · have hS : x ∉ S := Finset.disjoint_right.mp hdisj hC
            simp [hL, hC, hS]
          · by_cases hS : x ∈ S <;> simp [hL, hC, hS]
        · simp [hL]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hsub : (Lset ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
    have hsubR : ((Lset ∩ S).card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hsub
    have hCnonneg : (0 : ℝ) ≤ ((Lset ∩ C).card : ℝ) := Nat.cast_nonneg _
    refine ⟨hformula, by linarith, ?_⟩
    rw [hformula]
    constructor
    · intro heq
      have hC0 : (Lset ∩ C).card = 0 := by
        have : ((Lset ∩ C).card : ℝ) = 0 := by linarith
        exact Nat.cast_eq_zero.mp this
      have hScard : (Lset ∩ S).card = S.card := by
        have : ((Lset ∩ S).card : ℝ) = (S.card : ℝ) := by linarith
        exact Nat.cast_injective this
      have hSsub : S ⊆ Lset := by
        have heqS : Lset ∩ S = S :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (le_of_eq hScard.symm)
        intro x hx
        exact (Finset.mem_inter.mp (heqS ▸ hx)).1
      have hLC : Disjoint Lset C :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hC0)
      exact ⟨hSsub, hLC⟩
    · rintro ⟨hSsub, hLC⟩
      have h1 : Lset ∩ C = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hLC
      have h2 : Lset ∩ S = S := Finset.inter_eq_right.mpr hSsub
      rw [h1, h2]
      simp
  · intro N hN L τ k
    unfold eq2SwappedShift
    rw [dft3D_shift hN]
    congr 1
    unfold swappedDotGrid dotGrid
    ring
  · dsimp only
    have hL0 : dft3D (fun x : Grid3 2 => if x = (0, 0, 0) then (1 : ℂ) else 0) (0, 1, 0) = 1 := by
      unfold dft3D
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      unfold dotGrid
      simp [omegaPhase_zero]
    have htrue : dft3D (shift3D (by decide : 0 < 2) (0, 1, 0)
        (fun x : Grid3 2 => if x = (0, 0, 0) then (1 : ℂ) else 0)) (0, 1, 0) = -1 := by
      rw [dft3D_shift (by decide : 0 < 2), hL0, mul_one]
      have hd1 : dotGrid ((0, 1, 0) : Grid3 2) ((0, 1, 0) : Grid3 2) = 1 := by decide
      rw [hd1]
      unfold omegaPhase
      have harg : -2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
          -(Real.pi * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    have hswap : eq2SwappedShift (0, 1, 0)
        (dft3D (fun x : Grid3 2 => if x = (0, 0, 0) then (1 : ℂ) else 0)) (0, 1, 0) = 1 := by
      unfold eq2SwappedShift
      rw [hL0, mul_one]
      unfold swappedDotGrid
      simp [omegaPhase_zero]
    have hreal : eq2RealArgShift (0, 1, 0)
        (fun x : Grid3 2 => if x = (0, 0, 0) then (1 : ℂ) else 0) (1, 0, 0) (0, 1, 0) = 0 := by
      unfold eq2RealArgShift
      have hne : ((1, 0, 0) : Grid3 2) ≠ (0, 0, 0) := by decide
      simp [hne]
    refine ⟨htrue, hswap, ?_, hreal, ?_⟩
    · rw [hswap, htrue]; norm_num
    · rw [hreal, htrue]; norm_num

/-! ### Private Helpers for Suite 2: `SE(3)` to 5D Rotational Manifold Geometry -/

private lemma rotZ_orthog (θ : ℝ) : (rotZ θ).transpose * rotZ θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three]
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma rotZ_det (θ : ℝ) : (rotZ θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [rotZ]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma rotY_orthog (θ : ℝ) : (rotY θ).transpose * rotY θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotY, Matrix.mul_apply, Fin.sum_univ_three]
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma rotY_det (θ : ℝ) : (rotY θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [rotY]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma rotZ_transpose (θ : ℝ) : (rotZ θ).transpose = rotZ (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ, Real.cos_neg, Real.sin_neg]

private lemma rotY_transpose (θ : ℝ) : (rotY θ).transpose = rotY (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotY, Real.cos_neg, Real.sin_neg]

private lemma rotZ_add (θ₁ θ₂ : ℝ) : rotZ (θ₁ + θ₂) = rotZ θ₁ * rotZ θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

private lemma rotZ_zero : rotZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ]

private lemma eulerZYZ_transpose (α β γ : ℝ) :
    (eulerZYZ α β γ).transpose = eulerZYZ (-γ) (-β) (-α) := by
  unfold eulerZYZ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, rotZ_transpose, rotY_transpose, rotZ_transpose,
    Matrix.mul_assoc]

private lemma eulerZYZ_orthog (α β γ : ℝ) :
    (eulerZYZ α β γ).transpose * eulerZYZ α β γ = 1 := by
  unfold eulerZYZ
  calc (rotZ α * rotY β * rotZ γ).transpose * (rotZ α * rotY β * rotZ γ)
      = (rotZ γ).transpose * ((rotY β).transpose * (((rotZ α).transpose * rotZ α) * rotY β) * rotZ γ) := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (rotZ γ).transpose * (((rotY β).transpose * rotY β) * rotZ γ) := by
        rw [rotZ_orthog, Matrix.one_mul]
    _ = (rotZ γ).transpose * rotZ γ := by rw [rotY_orthog, Matrix.one_mul]
    _ = 1 := rotZ_orthog γ

private lemma eulerZYZ_det (α β γ : ℝ) : (eulerZYZ α β γ).det = 1 := by
  unfold eulerZYZ
  rw [Matrix.det_mul, Matrix.det_mul, rotZ_det, rotY_det, rotZ_det]
  ring

private lemma rotZ_mulVec_zAxis (α z : ℝ) : Matrix.mulVec (rotZ α) (zAxisVec z) = zAxisVec z := by
  ext i
  fin_cases i <;> simp [rotZ, zAxisVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma receptorTransVec_formula (z α β γ : ℝ) :
    receptorTransVec z α β γ =
      ![-z * Real.sin β * Real.cos γ, z * Real.sin β * Real.sin γ, z * Real.cos β] := by
  unfold receptorTransVec
  rw [eulerZYZ_transpose]
  unfold eulerZYZ
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, rotZ_mulVec_zAxis]
  ext i
  fin_cases i <;>
    simp [rotZ, rotY, zAxisVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Real.cos_neg, Real.sin_neg] <;> ring

private lemma receptorTransVec_surj (v : Fin 3 → ℝ) :
    ∃ z β γ : ℝ, 0 ≤ z ∧ 0 ≤ β ∧ β ≤ Real.pi ∧ receptorTransVec z 0 β γ = v := by
  set z : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) with hz
  have hsum_nn : 0 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
  have hz_nn : 0 ≤ z := Real.sqrt_nonneg _
  by_cases hz0 : z = 0
  · refine ⟨0, 0, 0, le_refl 0, le_refl 0, Real.pi_pos.le, ?_⟩
    have hsq0 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by
      have := congrArg (fun t => t ^ 2) hz0
      rw [hz, Real.sq_sqrt hsum_nn] at this
      simpa using this
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    rw [receptorTransVec_formula]
    ext i; fin_cases i <;> simp [hv0, hv1, hv2]
  · have hz_pos : 0 < z := lt_of_le_of_ne hz_nn (Ne.symm hz0)
    have hz_sq : z ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := Real.sq_sqrt hsum_nn
    have hv2_le : |v 2| ≤ z := by
      rw [← Real.sqrt_sq_eq_abs, hz]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    have hratio_lo : -1 ≤ v 2 / z := by
      rw [le_div_iff₀ hz_pos]
      linarith [(abs_le.mp hv2_le).1]
    have hratio_hi : v 2 / z ≤ 1 := by
      rw [div_le_iff₀ hz_pos]
      linarith [(abs_le.mp hv2_le).2]
    set β : ℝ := Real.arccos (v 2 / z) with hβ
    have hβ_lo : 0 ≤ β := Real.arccos_nonneg _
    have hβ_hi : β ≤ Real.pi := Real.arccos_le_pi _
    have hcosβ : Real.cos β = v 2 / z := Real.cos_arccos hratio_lo hratio_hi
    set ρ : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2) with hρ
    have hsinβ : Real.sin β = ρ / z := by
      rw [hβ, Real.sin_arccos]
      have h1 : 1 - (v 2 / z) ^ 2 = (v 0 ^ 2 + v 1 ^ 2) / z ^ 2 := by
        field_simp [ne_of_gt hz_pos]
        linarith
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hz_nn, hρ]
    by_cases hρ0 : ρ = 0
    · refine ⟨z, β, 0, hz_nn, hβ_lo, hβ_hi, ?_⟩
      have hsqρ : v 0 ^ 2 + v 1 ^ 2 = 0 := by
        have := congrArg (fun t => t ^ 2) hρ0
        rw [hρ, Real.sq_sqrt (by positivity)] at this
        simpa using this
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      rw [receptorTransVec_formula, hcosβ, hsinβ, hρ0]
      ext i
      fin_cases i
      · simp [hv0]
      · simp [hv1]
      · simp [mul_div_cancel₀ _ (ne_of_gt hz_pos)]
    · set w : ℂ := ⟨-v 0, v 1⟩ with hw
      have hwnorm : ‖w‖ = ρ := by
        rw [Complex.norm_def, Complex.normSq_apply, hρ]
        simp [w]
        ring_nf
      have hw0 : w ≠ 0 := by
        intro h
        apply hρ0
        rw [← hwnorm, h, norm_zero]
      set γ : ℝ := Complex.arg w with hγ
      have hcosγ : Real.cos γ = -v 0 / ρ := by
        rw [hγ, Complex.cos_arg hw0, hwnorm]
      have hsinγ : Real.sin γ = v 1 / ρ := by
        rw [hγ, Complex.sin_arg, hwnorm]
      refine ⟨z, β, γ, hz_nn, hβ_lo, hβ_hi, ?_⟩
      rw [receptorTransVec_formula, hcosβ, hsinβ, hcosγ, hsinγ]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        field_simp [ne_of_gt hz_pos, hρ0]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [ne_of_gt hz_pos, hρ0]
      · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
        field_simp [ne_of_gt hz_pos]

/-- **Theorem 2 (6-DOF Rigid-Body Reduction `SE(3) -> R>=0 x (S^1 \ SO(3)) x SO(3)` & Published Erratum 4a)**:
    (1) `rotZ`, `rotY`, and `eulerZYZ` lie in `SO(3)` (`R^T R = I`, `det R = 1`) with exact inverse
        `(eulerZYZ alpha beta gamma)^T = eulerZYZ (-gamma) (-beta) (-alpha)`;
    (2) `S^1 = {rotZ alpha}` is the exact stabilizer of the axial vector `(0, 0, z)`, making the
        induced 3D translation `v = R_R^T (z e_3)` strictly independent of `alpha`;
    (3) Exact `S^1` simultaneous gauge invariance `(alpha, alpha') -> (alpha + phi, alpha' + phi)`
        leaves both `v` and the relative ligand rotation `R_L = R_R^T R_L'` invariant, collapsing
        `alpha = 0` and proving exact isometric equivalence of Eq. (1) and Eq. (5);
    (4) Surjectivity: every 3D translation `v in R^3` is realized by `(z, beta, gamma)` with `z >= 0`,
        `beta in [0, pi]`;
    (5) **Published Erratum 4a**: quotient `S^1 \ SO(3) = S^2` has dimension `2` (`dim(S^2 x SO(3)) = 5`),
        whereas literal set difference `SO(3) \setminus S^1` leaves dimension `3` (`3 + 3 = 6 != 5`). -/
theorem solution_se3_to_5d_rotational_manifold :
    (∀ α β γ : ℝ,
      (rotZ α).transpose * rotZ α = 1 ∧ (rotZ α).det = 1 ∧
      (rotY β).transpose * rotY β = 1 ∧ (rotY β).det = 1 ∧
      (eulerZYZ α β γ).transpose * eulerZYZ α β γ = 1 ∧ (eulerZYZ α β γ).det = 1 ∧
      (eulerZYZ α β γ).transpose = eulerZYZ (-γ) (-β) (-α)) ∧
    (∀ z α β γ : ℝ,
      Matrix.mulVec (rotZ α) (zAxisVec z) = zAxisVec z ∧
      receptorTransVec z α β γ = receptorTransVec z 0 β γ ∧
      receptorTransVec z 0 β γ =
        ![-z * Real.sin β * Real.cos γ, z * Real.sin β * Real.sin γ, z * Real.cos β]) ∧
    (∀ α β γ α' β' γ' φ : ℝ,
      relativeLigandRot (α + φ) β γ (α' + φ) β' γ' = relativeLigandRot α β γ α' β' γ' ∧
      relativeLigandRot α β γ α' β' γ' = relativeLigandRot 0 β γ (α' - α) β' γ') ∧
    (∀ z β γ α' β' γ' : ℝ, ∀ x : Fin 3 → ℝ,
      Matrix.mulVec (eulerZYZ α' β' γ').transpose (Matrix.mulVec (eulerZYZ 0 β γ) x - zAxisVec z) =
        Matrix.mulVec (relativeLigandRot 0 β γ α' β' γ').transpose (x - receptorTransVec z 0 β γ)) ∧
    (∀ v : Fin 3 → ℝ, ∃ z β γ : ℝ, 0 ≤ z ∧ 0 ≤ β ∧ β ≤ Real.pi ∧ receptorTransVec z 0 β γ = v) ∧
    (dimQuotientS2 = 2 ∧ dimSearchManifold = 5 ∧ dimSE3 = 6 ∧
      dimSetDiffProduct = 6 ∧ dimSetDiffProduct ≠ dimSearchManifold) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α β γ
    exact ⟨rotZ_orthog α, rotZ_det α, rotY_orthog β, rotY_det β,
      eulerZYZ_orthog α β γ, eulerZYZ_det α β γ, eulerZYZ_transpose α β γ⟩
  · intro z α β γ
    exact ⟨rotZ_mulVec_zAxis α z,
      by rw [receptorTransVec_formula, receptorTransVec_formula],
      receptorTransVec_formula z 0 β γ⟩
  · intro α β γ α' β' γ' φ
    have hgauge : ∀ ψ : ℝ,
        relativeLigandRot (α + ψ) β γ (α' + ψ) β' γ' = relativeLigandRot α β γ α' β' γ' := by
      intro ψ
      unfold relativeLigandRot
      rw [eulerZYZ_transpose, eulerZYZ_transpose]
      unfold eulerZYZ
      have h1 : rotZ (-(α + ψ)) = rotZ (-α) * rotZ (-ψ) := by
        rw [← rotZ_add]; congr 1; ring
      have h2 : rotZ (α' + ψ) = rotZ ψ * rotZ α' := by
        rw [← rotZ_add]; congr 1; ring
      have h3 : rotZ (-ψ) * rotZ ψ = 1 := by
        rw [← rotZ_add, neg_add_cancel, rotZ_zero]
      rw [h1, h2]
      calc rotZ (-γ) * rotY (-β) * (rotZ (-α) * rotZ (-ψ)) * (rotZ ψ * rotZ α' * rotY β' * rotZ γ')
          = rotZ (-γ) * rotY (-β) * rotZ (-α) * ((rotZ (-ψ) * rotZ ψ) * (rotZ α' * rotY β' * rotZ γ')) := by
            simp [Matrix.mul_assoc]
        _ = rotZ (-γ) * rotY (-β) * rotZ (-α) * (rotZ α' * rotY β' * rotZ γ') := by
            rw [h3, Matrix.one_mul]
    refine ⟨hgauge φ, ?_⟩
    have h0 := (hgauge (-α)).symm
    have ha : α + -α = 0 := by ring
    have ha' : α' + -α = α' - α := by ring
    rwa [ha, ha'] at h0
  · intro z β γ α' β' γ' x
    unfold relativeLigandRot receptorTransVec
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_sub, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have h1 : (eulerZYZ α' β' γ').transpose * eulerZYZ 0 β γ * (eulerZYZ 0 β γ).transpose =
        (eulerZYZ α' β' γ').transpose := by
      have hRR : eulerZYZ 0 β γ * (eulerZYZ 0 β γ).transpose = 1 := by
        have h := eulerZYZ_orthog (-γ) (-β) 0
        rw [eulerZYZ_transpose] at h
        have hnn : eulerZYZ (-0) (- -β) (- -γ) = eulerZYZ 0 β γ := by simp
        have htr : eulerZYZ (-γ) (-β) 0 = (eulerZYZ 0 β γ).transpose := by
          rw [eulerZYZ_transpose]; simp
        rwa [hnn, htr] at h
      rw [Matrix.mul_assoc, hRR, Matrix.mul_one]
    rw [h1]
  · exact receptorTransVec_surj
  · decide

/-! ### Private Helpers for Suite 3: Wigner `d`/`D`-Matrices & 5D Manifold FFT Derivation -/

private lemma wignerD_unitary {M : Type*} [Fintype M] [DecidableEq M]
    (mVal : M → ℤ) (dMat : ℝ → Matrix M M ℝ) (α β γ : ℝ)
    (hd : (dMat β).transpose * dMat β = 1) :
    (Matrix.of (wignerD mVal dMat α β γ)).conjTranspose *
      Matrix.of (wignerD mVal dMat α β γ) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, wignerD,
    Matrix.one_apply, Complex.star_def]
  have hterm : ∀ k : M,
      starRingEnd ℂ (Complex.exp (-Complex.I * (mVal k : ℂ) * (α : ℂ)) *
        ((dMat β k i : ℝ) : ℂ) * Complex.exp (-Complex.I * (mVal i : ℂ) * (γ : ℂ))) *
      (Complex.exp (-Complex.I * (mVal k : ℂ) * (α : ℂ)) *
        ((dMat β k j : ℝ) : ℂ) * Complex.exp (-Complex.I * (mVal j : ℂ) * (γ : ℂ))) =
      Complex.exp (Complex.I * ((mVal i : ℂ) - (mVal j : ℂ)) * (γ : ℂ)) *
        (((dMat β k i * dMat β k j : ℝ) : ℂ)) := by
    intro k
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_intCast, Complex.conj_ofReal,
      ← Complex.exp_conj]
    have hα : Complex.exp (Complex.I * (mVal k : ℂ) * (α : ℂ)) *
        Complex.exp (-Complex.I * (mVal k : ℂ) * (α : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : Complex.I * (mVal k : ℂ) * (α : ℂ) + -Complex.I * (mVal k : ℂ) * (α : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    have hγ : Complex.exp (Complex.I * (mVal i : ℂ) * (γ : ℂ)) *
        Complex.exp (-Complex.I * (mVal j : ℂ) * (γ : ℂ)) =
        Complex.exp (Complex.I * ((mVal i : ℂ) - (mVal j : ℂ)) * (γ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; ring
    push_cast
    calc Complex.exp (Complex.I * (mVal k : ℂ) * (α : ℂ)) * (dMat β k i : ℂ) *
          Complex.exp (Complex.I * (mVal i : ℂ) * (γ : ℂ)) *
          (Complex.exp (-Complex.I * (mVal k : ℂ) * (α : ℂ)) * (dMat β k j : ℂ) *
            Complex.exp (-Complex.I * (mVal j : ℂ) * (γ : ℂ)))
        = (Complex.exp (Complex.I * (mVal k : ℂ) * (α : ℂ)) *
            Complex.exp (-Complex.I * (mVal k : ℂ) * (α : ℂ))) *
          (Complex.exp (Complex.I * (mVal i : ℂ) * (γ : ℂ)) *
            Complex.exp (-Complex.I * (mVal j : ℂ) * (γ : ℂ))) *
          ((dMat β k i : ℂ) * (dMat β k j : ℂ)) := by ring
      _ = Complex.exp (Complex.I * ((mVal i : ℂ) - (mVal j : ℂ)) * (γ : ℂ)) *
          ((dMat β k i : ℂ) * (dMat β k j : ℂ)) := by rw [hα, hγ, one_mul]
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum, ← Complex.ofReal_sum]
  have hd_ij : ∑ k : M, dMat β k i * dMat β k j = if i = j then (1 : ℝ) else 0 := by
    have h : ((dMat β).transpose * dMat β) i j = (1 : Matrix M M ℝ) i j := by rw [hd]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  rw [hd_ij]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private lemma wignerSmallD1_orthog (β : ℝ) :
    (wignerSmallD1 β).transpose * wignerSmallD1 β = 1 := by
  have h2m : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have htrig : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
  have hdiv : Real.sin β / Real.sqrt 2 * (Real.sin β / Real.sqrt 2) = Real.sin β ^ 2 / 2 := by
    rw [div_mul_div_comm, ← sq, h2m]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wignerSmallD1, Matrix.mul_apply, Fin.sum_univ_three]
  · linarith
  · ring
  · nlinarith
  · ring
  · linarith
  · ring
  · nlinarith
  · ring
  · linarith

private lemma wignerSmallD1_det (β : ℝ) : (wignerSmallD1 β).det = 1 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htrig : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  rw [Matrix.det_fin_three]
  simp [wignerSmallD1]
  field_simp [h2ne]
  rw [h2]
  nlinarith [htrig]

private lemma wignerSmallD1_add (β₁ β₂ : ℝ) :
    wignerSmallD1 β₁ * wignerSmallD1 β₂ = wignerSmallD1 (β₁ + β₂) := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wignerSmallD1, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;>
    (field_simp [h2ne]; (try rw [h2]); ring)

private lemma wignerSmallD1_zero : wignerSmallD1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wignerSmallD1]

private lemma sphToCartU_unitary : sphToCartU.conjTranspose * sphToCartU = 1 := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sphToCartU, Matrix.mul_apply, Fin.sum_univ_three, Complex.conj_ofReal] <;>
    (field_simp [h2ne]; (try rw [h2]); (try rw [Complex.I_sq]); ring)

private lemma sphToCartU_intertwines_rotZ (θ : ℝ) :
    sphToCartU.conjTranspose * realToComplexMat (rotZ θ) * sphToCartU =
      Matrix.diagonal ![Complex.exp (Complex.I * (θ : ℂ)), 1, Complex.exp (-Complex.I * (θ : ℂ))] := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hexp_pos : Complex.exp (Complex.I * (θ : ℂ)) = Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have hexp_neg : Complex.exp (-(Complex.I * (θ : ℂ))) = Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
    have h1 : -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I := by ring
    rw [h1, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sphToCartU, realToComplexMat, rotZ, Matrix.mul_apply, Fin.sum_univ_three,
      Complex.conj_ofReal, hexp_pos, hexp_neg] <;>
    (field_simp [h2ne]; ring_nf; (try rw [h2]); (try rw [Complex.I_sq]); ring)

private lemma sphToCartU_intertwines_rotY (β : ℝ) :
    sphToCartU.conjTranspose * realToComplexMat (rotY β) * sphToCartU =
      realToComplexMat (wignerSmallD1 β) := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sphToCartU, realToComplexMat, rotY, wignerSmallD1, Matrix.mul_apply,
      Fin.sum_univ_three, Complex.conj_ofReal] <;>
    (field_simp [h2ne] <;> ((try rw [h2]); (try rw [Complex.I_sq]); ring))

private lemma realToComplexMat_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    realToComplexMat (A * B) = realToComplexMat A * realToComplexMat B := by
  ext i j
  simp [realToComplexMat, Matrix.mul_apply]

private lemma sphToCartU_mul_conjTranspose : sphToCartU * sphToCartU.conjTranspose = 1 := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sphToCartU, Matrix.mul_apply, Fin.sum_univ_three, Complex.conj_ofReal] <;>
    (field_simp [h2ne]; simp only [h2, Complex.I_sq]; ring)

private lemma sphToCartU_intertwines_eulerZYZ (α β γ : ℝ) :
    sphToCartU.conjTranspose * realToComplexMat (eulerZYZ α β γ) * sphToCartU =
      wignerD1 α β γ := by
  unfold eulerZYZ
  rw [realToComplexMat_mul, realToComplexMat_mul]
  have hsplit : sphToCartU.conjTranspose *
      (realToComplexMat (rotZ α) * realToComplexMat (rotY β) * realToComplexMat (rotZ γ)) * sphToCartU =
      (sphToCartU.conjTranspose * realToComplexMat (rotZ α) * sphToCartU) *
      (sphToCartU.conjTranspose * realToComplexMat (rotY β) * sphToCartU) *
      (sphToCartU.conjTranspose * realToComplexMat (rotZ γ) * sphToCartU) := by
    calc sphToCartU.conjTranspose *
          (realToComplexMat (rotZ α) * realToComplexMat (rotY β) * realToComplexMat (rotZ γ)) * sphToCartU
        = sphToCartU.conjTranspose * realToComplexMat (rotZ α) *
          (1 * realToComplexMat (rotY β) * (1 * realToComplexMat (rotZ γ))) * sphToCartU := by
          simp [Matrix.mul_assoc]
      _ = sphToCartU.conjTranspose * realToComplexMat (rotZ α) *
          ((sphToCartU * sphToCartU.conjTranspose) * realToComplexMat (rotY β) *
            ((sphToCartU * sphToCartU.conjTranspose) * realToComplexMat (rotZ γ))) * sphToCartU := by
          rw [sphToCartU_mul_conjTranspose]
      _ = _ := by simp [Matrix.mul_assoc]
  rw [hsplit, sphToCartU_intertwines_rotZ, sphToCartU_intertwines_rotY, sphToCartU_intertwines_rotZ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wignerD1, wignerD, mVal1, realToComplexMat, Matrix.mul_apply, Fin.sum_univ_three]

/-- **Theorem 3 (Wigner `D`-Matrices, `SO(3)` Unitary Irrep, Exact Eq. 8 Derivation & Published Erratum 3)**:
    (1) Unitarity of general Wigner `D`-matrices `D^H D = I` for arbitrary degree whenever `d(beta)` is real orthogonal;
    (2) Exact `l = 1` Wigner `d^1(beta)` orthogonality, determinant `1`, group homomorphism `d^1(beta_1) d^1(beta_2) = d^1(beta_1 + beta_2)`,
        unitarity of `D^1`, and exact unitary intertwining `U^H * eulerZYZ(alpha, beta, gamma) * U = D^1(alpha, beta, gamma)`;
    (3) Exact derivation of Eq. (8) (`eq:ManiFFT`) from conjugated Eq. (5) at `(z, beta, -gamma, alpha', beta', gamma')`,
        plus exact `P`-contraction and 2-stage polar/azimuthal 5D FFT factorization;
    (4) **Published Erratum 3**: omitting complex conjugation on the receptor term in Eq. (5) (line 208) flips the
        azimuthal phase of `gamma` (`+I != -I` at `gamma = pi/2`), while omitting conjugation on `r_p` in Methods (line 310)
        breaks Hermitian self-overlap positivity (`I * I = -1 != 1 = conj(I) * I`). -/
theorem solution_wigner_d_manifold_fft_and_erratum3 :
    (∀ {M : Type*} [Fintype M] [DecidableEq M] (mVal : M → ℤ) (dMat : ℝ → Matrix M M ℝ) (α β γ : ℝ),
      (dMat β).transpose * dMat β = 1 →
      (Matrix.of (wignerD mVal dMat α β γ)).conjTranspose *
        Matrix.of (wignerD mVal dMat α β γ) = 1) ∧
    (∀ β β₁ β₂ α γ : ℝ,
      (wignerSmallD1 β).transpose * wignerSmallD1 β = 1 ∧
      (wignerSmallD1 β).det = 1 ∧
      wignerSmallD1 β₁ * wignerSmallD1 β₂ = wignerSmallD1 (β₁ + β₂) ∧
      wignerSmallD1 0 = 1 ∧
      sphToCartU.conjTranspose * sphToCartU = 1 ∧
      sphToCartU.conjTranspose * realToComplexMat (eulerZYZ α β γ) * sphToCartU = wignerD1 α β γ ∧
      (wignerD1 α β γ).conjTranspose * wignerD1 α β γ = 1) ∧
    (∀ {ιP ιN ιL ιM : Type*} [Fintype ιP] [Fintype ιN] [Fintype ιL] [Fintype ιM]
      (mVal : ιM → ℤ) (dMat : ιL → ℝ → Matrix ιM ιM ℝ)
      (rCoef lCoef : ιP → ιN → ιL → ιM → ℂ)
      (Tmat : ιN → ιL → ιN → ιL → ιM → ℝ → ℂ)
      (z β γ α' β' γ' : ℝ),
      fmftOverlapConj mVal dMat rCoef lCoef Tmat z β (-γ) α' β' γ' =
        fmftEq8 mVal dMat rCoef lCoef Tmat z β γ α' β' γ' ∧
      fmftEq8 mVal dMat rCoef lCoef Tmat z β γ α' β' γ' =
        fmftSeparated5D mVal dMat rCoef lCoef Tmat z β γ α' β' γ') ∧
    (let m1 : Unit → ℤ := fun _ => 1
     let d1 : Unit → ℝ → Matrix Unit Unit ℝ := fun _ _ => 1
     let T1 : Unit → Unit → Unit → Unit → Unit → ℝ → ℂ := fun _ _ _ _ _ _ => 1
     let r1 : Unit → Unit → Unit → Unit → ℂ := fun _ _ _ _ => 1
     let rI : Unit → Unit → Unit → Unit → ℂ := fun _ _ _ _ => Complex.I
     fmftOverlapConj m1 d1 r1 r1 T1 0 0 (-(Real.pi / 2)) 0 0 0 = -Complex.I ∧
     fmftEq8 m1 d1 r1 r1 T1 0 0 (Real.pi / 2) 0 0 0 = -Complex.I ∧
     fmftOverlapUnconj m1 d1 r1 r1 T1 0 0 (-(Real.pi / 2)) 0 0 0 = Complex.I ∧
     fmftOverlapUnconj m1 d1 r1 r1 T1 0 0 (-(Real.pi / 2)) 0 0 0 ≠
       fmftEq8 m1 d1 r1 r1 T1 0 0 (Real.pi / 2) 0 0 0 ∧
     fmftOverlapConj m1 d1 rI rI T1 0 0 0 0 0 0 = 1 ∧
     fmftOverlapUnconj m1 d1 rI rI T1 0 0 0 0 0 0 = -1 ∧
     fmftOverlapUnconj m1 d1 rI rI T1 0 0 0 0 0 0 ≠ fmftOverlapConj m1 d1 rI rI T1 0 0 0 0 0 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M _ _ mVal dMat α β γ hd
    exact wignerD_unitary mVal dMat α β γ hd
  · intro β β₁ β₂ α γ
    exact ⟨wignerSmallD1_orthog β, wignerSmallD1_det β, wignerSmallD1_add β₁ β₂,
      wignerSmallD1_zero, sphToCartU_unitary, sphToCartU_intertwines_eulerZYZ α β γ,
      wignerD_unitary mVal1 wignerSmallD1 α β γ (wignerSmallD1_orthog β)⟩
  · intro ιP ιN ιL ιM _ _ _ _ mVal dMat rCoef lCoef Tmat z β γ α' β' γ'
    have heq8 : fmftOverlapConj mVal dMat rCoef lCoef Tmat z β (-γ) α' β' γ' =
        fmftEq8 mVal dMat rCoef lCoef Tmat z β γ α' β' γ' := by
      unfold fmftOverlapConj fmftEq8
      have hterm : ∀ (p : ιP) (n₁ : ιN) (l₁ : ιL) (n : ιN) (l : ιL) (m : ιM),
          starRingEnd ℂ (∑ m₁ : ιM, wignerD mVal (dMat l₁) 0 β (-γ) m m₁ * rCoef p n₁ l₁ m₁) *
            (∑ m₂ : ιM, wignerD mVal (dMat l) α' β' γ' m m₂ * lCoef p n l m₂) *
            Tmat n l n₁ l₁ m z =
          ∑ m₁ : ιM, ∑ m₂ : ιM,
            starRingEnd ℂ (rCoef p n₁ l₁ m₁) * lCoef p n l m₂ * Tmat n l n₁ l₁ m z *
            ((dMat l₁ β m m₁ : ℝ) : ℂ) * ((dMat l β' m m₂ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((mVal m : ℂ) * α' + (mVal m₁ : ℂ) * γ + (mVal m₂ : ℂ) * γ')) := by
        intro p n₁ l₁ n l m
        rw [map_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        unfold wignerD
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
          map_mul, map_neg, Complex.conj_I, neg_neg, map_intCast, Complex.conj_ofReal,
          ← Complex.exp_conj, Complex.ofReal_neg]
        have hexp : Complex.exp (Complex.I * (mVal m₁ : ℂ) * -(γ : ℂ)) *
            Complex.exp (-Complex.I * (mVal m : ℂ) * (α' : ℂ)) *
            Complex.exp (-Complex.I * (mVal m₂ : ℂ) * (γ' : ℂ)) =
            Complex.exp (-Complex.I * ((mVal m : ℂ) * α' + (mVal m₁ : ℂ) * γ + (mVal m₂ : ℂ) * γ')) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; ring
        calc ((dMat l₁ β m m₁ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (mVal m₁ : ℂ) * -(γ : ℂ)) *
              starRingEnd ℂ (rCoef p n₁ l₁ m₁) *
              (Complex.exp (-Complex.I * (mVal m : ℂ) * (α' : ℂ)) *
                ((dMat l β' m m₂ : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (mVal m₂ : ℂ) * (γ' : ℂ)) *
                lCoef p n l m₂) * Tmat n l n₁ l₁ m z
            = starRingEnd ℂ (rCoef p n₁ l₁ m₁) * lCoef p n l m₂ * Tmat n l n₁ l₁ m z *
              ((dMat l₁ β m m₁ : ℝ) : ℂ) * ((dMat l β' m m₂ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (mVal m₁ : ℂ) * -(γ : ℂ)) *
                Complex.exp (-Complex.I * (mVal m : ℂ) * (α' : ℂ)) *
                Complex.exp (-Complex.I * (mVal m₂ : ℂ) * (γ' : ℂ))) := by ring
          _ = _ := by rw [hexp]
      simp_rw [hterm, Finset.sum_mul]
      let F : ιP × ιN × ιL × ιN × ιL × ιM × ιM × ιM → ℂ := fun u =>
        let p := u.1; let n₁ := u.2.1; let l₁ := u.2.2.1; let n := u.2.2.2.1
        let l := u.2.2.2.2.1; let m := u.2.2.2.2.2.1; let m₁ := u.2.2.2.2.2.2.1; let m₂ := u.2.2.2.2.2.2.2
        starRingEnd ℂ (rCoef p n₁ l₁ m₁) * lCoef p n l m₂ * Tmat n l n₁ l₁ m z *
          ((dMat l₁ β m m₁ : ℝ) : ℂ) * ((dMat l β' m m₂ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((mVal m : ℂ) * α' + (mVal m₁ : ℂ) * γ + (mVal m₂ : ℂ) * γ'))
      let e : (ιL × ιL × ιM × ιM × ιM × ιN × ιN × ιP) ≃
              (ιP × ιN × ιL × ιN × ιL × ιM × ιM × ιM) :=
        { toFun := fun u => (u.2.2.2.2.2.2.2, u.2.2.2.2.2.2.1, u.2.1, u.2.2.2.2.2.1, u.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1)
          invFun := fun v => (v.2.2.2.2.1, v.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2, v.2.2.2.1, v.2.1, v.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h1 := (Equiv.sum_comp e F).symm
      simp only [F, e, Equiv.coe_fn_mk, Fintype.sum_prod_type] at h1
      exact h1
    have hsep : fmftEq8 mVal dMat rCoef lCoef Tmat z β γ α' β' γ' =
        fmftSeparated5D mVal dMat rCoef lCoef Tmat z β γ α' β' γ' := by
      unfold fmftEq8 fmftSeparated5D fmftSpectralTensor
      have hinner : ∀ l l₁ m m₁ m₂,
          (∑ n : ιN, ∑ n₁ : ιN, ∑ p : ιP,
            starRingEnd ℂ (rCoef p n₁ l₁ m₁) * lCoef p n l m₂ * Tmat n l n₁ l₁ m z) =
          ∑ n : ιN, ∑ n₁ : ιN,
            (∑ p : ιP, starRingEnd ℂ (rCoef p n₁ l₁ m₁) * lCoef p n l m₂) * Tmat n l n₁ l₁ m z := by
        intro l l₁ m m₁ m₂
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.sum_mul]
      simp_rw [hinner]
      have hprod : ∀ m m₁ m₂,
          (∑ l₁ : ιL, ((dMat l₁ β m m₁ : ℝ) : ℂ) *
            (∑ l : ιL,
              (∑ n : ιN, ∑ n₁ : ιN,
                (∑ p : ιP, starRingEnd ℂ (rCoef p n₁ l₁ m₁) * lCoef p n l m₂) * Tmat n l n₁ l₁ m z) *
              ((dMat l β' m m₂ : ℝ) : ℂ))) *
            Complex.exp (-Complex.I * ((mVal m : ℂ) * α' + (mVal m₁ : ℂ) * γ + (mVal m₂ : ℂ) * γ')) =
          ∑ l : ιL, ∑ l₁ : ιL,
            (∑ n : ιN, ∑ n₁ : ιN,
              (∑ p : ιP, starRingEnd ℂ (rCoef p n₁ l₁ m₁) * lCoef p n l m₂) * Tmat n l n₁ l₁ m z) *
            ((dMat l₁ β m m₁ : ℝ) : ℂ) * ((dMat l β' m m₂ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((mVal m : ℂ) * α' + (mVal m₁ : ℂ) * γ + (mVal m₂ : ℂ) * γ')) := by
        intro m m₁ m₂
        rw [Finset.sum_mul]
        trans ∑ l₁ : ιL, ∑ l : ιL,
            (∑ n : ιN, ∑ n₁ : ιN,
              (∑ p : ιP, starRingEnd ℂ (rCoef p n₁ l₁ m₁) * lCoef p n l m₂) * Tmat n l n₁ l₁ m z) *
            ((dMat l₁ β m m₁ : ℝ) : ℂ) * ((dMat l β' m m₂ : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((mVal m : ℂ) * α' + (mVal m₁ : ℂ) * γ + (mVal m₂ : ℂ) * γ'))
        · refine Finset.sum_congr rfl fun l₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
        · exact Finset.sum_comm
      simp_rw [hprod]
      let G : ιL × ιL × ιM × ιM × ιM → ℂ := fun u =>
        let l := u.1; let l₁ := u.2.1; let m := u.2.2.1; let m₁ := u.2.2.2.1; let m₂ := u.2.2.2.2
        (∑ n : ιN, ∑ n₁ : ιN,
          (∑ p : ιP, starRingEnd ℂ (rCoef p n₁ l₁ m₁) * lCoef p n l m₂) * Tmat n l n₁ l₁ m z) *
        ((dMat l₁ β m m₁ : ℝ) : ℂ) * ((dMat l β' m m₂ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((mVal m : ℂ) * α' + (mVal m₁ : ℂ) * γ + (mVal m₂ : ℂ) * γ'))
      let e2 : (ιM × ιM × ιM × ιL × ιL) ≃ (ιL × ιL × ιM × ιM × ιM) :=
        { toFun := fun u => (u.2.2.2.1, u.2.2.2.2, u.1, u.2.1, u.2.2.1)
          invFun := fun v => (v.2.2.1, v.2.2.2.1, v.2.2.2.2, v.1, v.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h2 := (Equiv.sum_comp e2 G).symm
      simp only [G, e2, Equiv.coe_fn_mk, Fintype.sum_prod_type] at h2
      exact h2
    exact ⟨heq8, hsep⟩
  · dsimp only
    have hexp_neg : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
      have h1 : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I) := by
        push_cast; ring
      rw [h1, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have hexp_pos : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      have h1 : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.exp_pi_div_two_mul_I]
    let m1 : Unit → ℤ := fun _ => 1
    let d1 : Unit → ℝ → Matrix Unit Unit ℝ := fun _ _ => 1
    let T1 : Unit → Unit → Unit → Unit → Unit → ℝ → ℂ := fun _ _ _ _ _ _ => 1
    let r1 : Unit → Unit → Unit → Unit → ℂ := fun _ _ _ _ => 1
    let rI : Unit → Unit → Unit → Unit → ℂ := fun _ _ _ _ => Complex.I
    have hconj1 : fmftOverlapConj m1 d1 r1 r1 T1 0 0 (-(Real.pi / 2)) 0 0 0 = -Complex.I := by
      unfold fmftOverlapConj wignerD
      simp only [m1, d1, r1, T1, Fintype.sum_unique, Matrix.one_apply_eq, Int.cast_one, mul_one,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_one,
        map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
        ← Complex.exp_conj, Complex.ofReal_neg]
      have harg : Complex.I * -((Real.pi / 2 : ℝ) : ℂ) = -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by ring
      rw [harg, hexp_neg]
    have heq8_1 : fmftEq8 m1 d1 r1 r1 T1 0 0 (Real.pi / 2) 0 0 0 = -Complex.I := by
      unfold fmftEq8
      simp only [m1, d1, r1, T1, Fintype.sum_unique, Matrix.one_apply_eq, Int.cast_one, one_mul,
        mul_one, Complex.ofReal_zero, zero_add, add_zero, Complex.ofReal_one, map_one]
      exact hexp_neg
    have hunconj1 : fmftOverlapUnconj m1 d1 r1 r1 T1 0 0 (-(Real.pi / 2)) 0 0 0 = Complex.I := by
      unfold fmftOverlapUnconj wignerD
      simp only [m1, d1, r1, T1, Fintype.sum_unique, Matrix.one_apply_eq, Int.cast_one, mul_one,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_one,
        Complex.ofReal_neg]
      have harg : -Complex.I * -((Real.pi / 2 : ℝ) : ℂ) = Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by ring
      rw [harg, hexp_pos]
    have hconjI : fmftOverlapConj m1 d1 rI rI T1 0 0 0 0 0 0 = 1 := by
      unfold fmftOverlapConj wignerD
      simp [m1, d1, rI, T1]
    have hunconjI : fmftOverlapUnconj m1 d1 rI rI T1 0 0 0 0 0 0 = -1 := by
      unfold fmftOverlapUnconj wignerD
      simp [m1, d1, rI, T1]
    refine ⟨hconj1, heq8_1, hunconj1, ?_, hconjI, hunconjI, ?_⟩
    · rw [hunconj1, heq8_1]
      intro h
      have := congrArg Complex.im h
      norm_num at this
    · rw [hunconjI, hconjI]; norm_num

/-! ### Private Helpers for Suite 4: Basis Counts & Legendre vs. Laguerre Orthogonality -/

private lemma sphericalShellCount_eq (n : ℕ) : sphericalShellCount n = n ^ 2 := by
  induction n with
  | zero => simp [sphericalShellCount]
  | succ k ih =>
    unfold sphericalShellCount at ih ⊢
    rw [Finset.sum_range_succ, ih]
    ring

private lemma basisCount_formula (N : ℕ) : 6 * basisCount N = N * (N + 1) * (2 * N + 1) := by
  induction N with
  | zero => simp [basisCount]
  | succ k ih =>
    unfold basisCount at ih ⊢
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, sphericalShellCount_eq]
    linarith

private lemma integral_poly_on_neg1_one (f F : ℝ → ℝ)
    (hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (f x) x)
    (hcont : Continuous f) :
    ∫ x in (-1 : ℝ)..1, f x = F 1 - F (-1) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)

private lemma hasDerivAt_poly_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * x ^ (n - 1)) x :=
  hasDerivAt_pow n x

/-- **Theorem 4 (Spherical Polar Basis Counts, Legendre vs. Laguerre Orthogonality & Published Erratum 2)**:
    (1) Exact shell count `n^2` and total radial-spherical basis cardinality `6 * basisCount N = N(N+1)(2N+1)`,
        strictly exceeding `N` for all `N >= 2` (`2870` for `N=20`, `9455` for `N=30`, refuting line 194's
        claim that `N` is the number of basis functions);
    (2) Exact pairwise orthogonality and squared norms `2 / (2l + 1)` of Legendre polynomials `P_0..P_3`
        on `[-1, 1]`, plus Legendre's Sturm-Liouville ODE `((1 - x^2) P_l')' + l(l+1) P_l = 0`;
    (3) **Published Erratum 2a** (line 194): Laguerre polynomials `L_0, L_1, L_2` are NOT orthogonal on
        `[-1, 1]` (`int L_0 L_1 = 2 != 0`, `int L_0 L_2 = 7/3 != 0`, `int L_1 L_2 = 11/3 != 0`), whereas
        they satisfy the radial Laguerre ODE `r L_n'' + (1 - r) L_n' + n L_n = 0`;
    (4) **Published Erratum 2b** (Methods line 306): verbatim `-l <= m <= +m` leaves `m` unbounded above
        (accepting `m = l + 1` for every `l`), whereas repaired `-l <= m <= +l` has exact cardinality `2l + 1`. -/
theorem solution_spherical_basis_and_erratum2 :
    (∀ n : ℕ, sphericalShellCount n = n ^ 2) ∧
    (∀ N : ℕ, 6 * basisCount N = N * (N + 1) * (2 * N + 1)) ∧
    (∀ N : ℕ, 2 ≤ N → N < basisCount N) ∧
    (basisCount 20 = 2870 ∧ basisCount 30 = 9455) ∧
    ((∫ x in (-1 : ℝ)..1, legendreP0 x * legendreP1 x) = 0 ∧
     (∫ x in (-1 : ℝ)..1, legendreP0 x * legendreP2 x) = 0 ∧
     (∫ x in (-1 : ℝ)..1, legendreP0 x * legendreP3 x) = 0 ∧
     (∫ x in (-1 : ℝ)..1, legendreP1 x * legendreP2 x) = 0 ∧
     (∫ x in (-1 : ℝ)..1, legendreP1 x * legendreP3 x) = 0 ∧
     (∫ x in (-1 : ℝ)..1, legendreP2 x * legendreP3 x) = 0 ∧
     (∫ x in (-1 : ℝ)..1, legendreP0 x ^ 2) = 2 ∧
     (∫ x in (-1 : ℝ)..1, legendreP1 x ^ 2) = 2 / 3 ∧
     (∫ x in (-1 : ℝ)..1, legendreP2 x ^ 2) = 2 / 5 ∧
     (∫ x in (-1 : ℝ)..1, legendreP3 x ^ 2) = 2 / 7) ∧
    (∀ x : ℝ,
      deriv (fun t => (1 - t ^ 2) * deriv legendreP0 t) x + 0 * 1 * legendreP0 x = 0 ∧
      deriv (fun t => (1 - t ^ 2) * deriv legendreP1 t) x + 1 * 2 * legendreP1 x = 0 ∧
      deriv (fun t => (1 - t ^ 2) * deriv legendreP2 t) x + 2 * 3 * legendreP2 x = 0 ∧
      deriv (fun t => (1 - t ^ 2) * deriv legendreP3 t) x + 3 * 4 * legendreP3 x = 0) ∧
    ((∫ x in (-1 : ℝ)..1, laguerreL0 x * laguerreL1 x) = 2 ∧
     (∫ x in (-1 : ℝ)..1, laguerreL0 x * laguerreL2 x) = 7 / 3 ∧
     (∫ x in (-1 : ℝ)..1, laguerreL1 x * laguerreL2 x) = 11 / 3 ∧
     (∫ x in (-1 : ℝ)..1, laguerreL0 x * laguerreL1 x) ≠ 0 ∧
     (∫ x in (-1 : ℝ)..1, laguerreL0 x * laguerreL2 x) ≠ 0 ∧
     (∫ x in (-1 : ℝ)..1, laguerreL1 x * laguerreL2 x) ≠ 0) ∧
    (∀ r : ℝ,
      r * deriv (deriv laguerreL0) r + (1 - r) * deriv laguerreL0 r + 0 * laguerreL0 r = 0 ∧
      r * deriv (deriv laguerreL1) r + (1 - r) * deriv laguerreL1 r + 1 * laguerreL1 r = 0 ∧
      r * deriv (deriv laguerreL2) r + (1 - r) * deriv laguerreL2 r + 2 * laguerreL2 r = 0) ∧
    ((∀ l : ℕ, ∀ m : ℤ, verbatimAzimuthalRange l m ↔ -(l : ℤ) ≤ m) ∧
     (∀ l : ℕ, verbatimAzimuthalRange l ((l : ℤ) + 1) ∧ ¬ validAzimuthalRange l ((l : ℤ) + 1)) ∧
     (∀ l : ℕ, (Finset.Icc (-(l : ℤ)) (l : ℤ)).card = 2 * l + 1)) := by
  refine ⟨sphericalShellCount_eq, basisCount_formula, ?_, ⟨by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN
    have hf := basisCount_formula N
    have h15 : 15 ≤ (N + 1) * (2 * N + 1) := by nlinarith
    have hgt : 6 * N < N * ((N + 1) * (2 * N + 1)) := by nlinarith
    have heq : N * (N + 1) * (2 * N + 1) = N * ((N + 1) * (2 * N + 1)) := by ring
    omega
  · -- All 10 Legendre integrals on [-1, 1] via exact polynomial antiderivatives
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [integral_poly_on_neg1_one _ (fun x => x ^ 2 / 2)
        (fun x _ => by
          unfold legendreP0 legendreP1
          exact ((hasDerivAt_poly_pow 2 x).div_const 2).congr_deriv (by norm_num))
        (by unfold legendreP0 legendreP1; fun_prop)]
      norm_num
    · rw [integral_poly_on_neg1_one _ (fun x => (x ^ 3 - x) / 2)
        (fun x _ => by
          unfold legendreP0 legendreP2
          exact (((hasDerivAt_poly_pow 3 x).sub (hasDerivAt_id' x)).div_const 2).congr_deriv (by norm_num))
        (by unfold legendreP0 legendreP2; fun_prop)]
      norm_num
    · rw [integral_poly_on_neg1_one _ (fun x => (5 * x ^ 4 - 6 * x ^ 2) / 8)
        (fun x _ => by
          unfold legendreP0 legendreP3
          exact ((((hasDerivAt_poly_pow 4 x).const_mul 5).sub ((hasDerivAt_poly_pow 2 x).const_mul 6)).div_const 8).congr_deriv
            (by norm_num; ring))
        (by unfold legendreP0 legendreP3; fun_prop)]
      norm_num
    · rw [integral_poly_on_neg1_one _ (fun x => (3 * x ^ 4 - 2 * x ^ 2) / 8)
        (fun x _ => by
          unfold legendreP1 legendreP2
          exact ((((hasDerivAt_poly_pow 4 x).const_mul 3).sub ((hasDerivAt_poly_pow 2 x).const_mul 2)).div_const 8).congr_deriv
            (by norm_num; ring))
        (by unfold legendreP1 legendreP2; fun_prop)]
      norm_num
    · rw [integral_poly_on_neg1_one _ (fun x => (x ^ 5 - x ^ 3) / 2)
        (fun x _ => by
          unfold legendreP1 legendreP3
          exact (((hasDerivAt_poly_pow 5 x).sub (hasDerivAt_poly_pow 3 x)).div_const 2).congr_deriv
            (by norm_num; ring))
        (by unfold legendreP1 legendreP3; fun_prop)]
      norm_num
    · rw [integral_poly_on_neg1_one _ (fun x => (15 * x ^ 6 - 21 * x ^ 4 + 9 * x ^ 2) / 24)
        (fun x _ => by
          unfold legendreP2 legendreP3
          exact (((((hasDerivAt_poly_pow 6 x).const_mul 15).sub ((hasDerivAt_poly_pow 4 x).const_mul 21)).add
            ((hasDerivAt_poly_pow 2 x).const_mul 9)).div_const 24).congr_deriv (by norm_num; ring))
        (by unfold legendreP2 legendreP3; fun_prop)]
      norm_num
    · rw [integral_poly_on_neg1_one _ (fun x => x)
        (fun x _ => by
          unfold legendreP0
          exact (hasDerivAt_id' x).congr_deriv (by norm_num))
        (by unfold legendreP0; fun_prop)]
      norm_num
    · rw [integral_poly_on_neg1_one _ (fun x => x ^ 3 / 3)
        (fun x _ => by
          unfold legendreP1
          exact ((hasDerivAt_poly_pow 3 x).div_const 3).congr_deriv (by norm_num))
        (by unfold legendreP1; fun_prop)]
      norm_num
    · rw [integral_poly_on_neg1_one _ (fun x => (9 * x ^ 5 / 5 - 2 * x ^ 3 + x) / 4)
        (fun x _ => by
          unfold legendreP2
          exact ((((((hasDerivAt_poly_pow 5 x).const_mul 9).div_const 5).sub
            ((hasDerivAt_poly_pow 3 x).const_mul 2)).add (hasDerivAt_id' x)).div_const 4).congr_deriv
            (by norm_num; ring))
        (by unfold legendreP2; fun_prop)]
      norm_num
    · rw [integral_poly_on_neg1_one _ (fun x => (25 * x ^ 7 / 7 - 6 * x ^ 5 + 3 * x ^ 3) / 4)
        (fun x _ => by
          unfold legendreP3
          exact ((((((hasDerivAt_poly_pow 7 x).const_mul 25).div_const 7).sub
            ((hasDerivAt_poly_pow 5 x).const_mul 6)).add ((hasDerivAt_poly_pow 3 x).const_mul 3)).div_const 4).congr_deriv
            (by norm_num; ring))
        (by unfold legendreP3; fun_prop)]
      norm_num
  · -- Legendre Sturm-Liouville ODEs for l = 0, 1, 2, 3
    intro x
    have hdP0 : deriv legendreP0 = fun _ => 0 := by
      ext t; unfold legendreP0; exact (hasDerivAt_const t (1 : ℝ)).deriv
    have hdP1 : deriv legendreP1 = fun _ => 1 := by
      ext t; unfold legendreP1; exact (hasDerivAt_id' t).deriv
    have hdP2 : deriv legendreP2 = fun t => 3 * t := by
      ext t; unfold legendreP2
      exact (((((hasDerivAt_poly_pow 2 t).const_mul 3).sub_const 1).div_const 2).congr_deriv (by norm_num; ring)).deriv
    have hdP3 : deriv legendreP3 = fun t => (15 * t ^ 2 - 3) / 2 := by
      ext t; unfold legendreP3
      exact (((((hasDerivAt_poly_pow 3 t).const_mul 5).sub ((hasDerivAt_id' t).const_mul 3)).div_const 2).congr_deriv
        (by norm_num; ring)).deriv
    have hd1mx2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_poly_pow 2 x)).congr_deriv (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdP0]; simp [legendreP0]
    · rw [hdP1]
      have h : HasDerivAt (fun t : ℝ => (1 - t ^ 2) * (1 : ℝ)) (-2 * x) x :=
        (hd1mx2.mul_const (1 : ℝ)).congr_deriv (by ring)
      rw [h.deriv]; unfold legendreP1; ring
    · rw [hdP2]
      have h : HasDerivAt (fun t : ℝ => (1 - t ^ 2) * (3 * t)) (3 - 9 * x ^ 2) x :=
        (hd1mx2.mul ((hasDerivAt_id' x).const_mul 3)).congr_deriv (by ring)
      rw [h.deriv]; unfold legendreP2; ring
    · rw [hdP3]
      have h1 : HasDerivAt (fun t : ℝ => (15 * t ^ 2 - 3) / 2) (15 * x) x :=
        ((((hasDerivAt_poly_pow 2 x).const_mul 15).sub_const 3).div_const 2).congr_deriv (by norm_num; ring)
      have h : HasDerivAt (fun t : ℝ => (1 - t ^ 2) * ((15 * t ^ 2 - 3) / 2)) (-30 * x ^ 3 + 18 * x) x :=
        (hd1mx2.mul h1).congr_deriv (by ring)
      rw [h.deriv]; unfold legendreP3; ring
  · -- Published Erratum 2a: Laguerre polynomials fail orthogonality on [-1, 1]
    have h01 : (∫ x in (-1 : ℝ)..1, laguerreL0 x * laguerreL1 x) = 2 := by
      rw [integral_poly_on_neg1_one _ (fun x => x - x ^ 2 / 2)
        (fun x _ => by
          unfold laguerreL0 laguerreL1
          exact ((hasDerivAt_id' x).sub ((hasDerivAt_poly_pow 2 x).div_const 2)).congr_deriv (by norm_num))
        (by unfold laguerreL0 laguerreL1; fun_prop)]
      norm_num
    have h02 : (∫ x in (-1 : ℝ)..1, laguerreL0 x * laguerreL2 x) = 7 / 3 := by
      rw [integral_poly_on_neg1_one _ (fun x => (x ^ 3 / 3 - 2 * x ^ 2 + 2 * x) / 2)
        (fun x _ => by
          unfold laguerreL0 laguerreL2
          exact (((((hasDerivAt_poly_pow 3 x).div_const 3).sub ((hasDerivAt_poly_pow 2 x).const_mul 2)).add
            ((hasDerivAt_id' x).const_mul 2)).div_const 2).congr_deriv (by norm_num; ring))
        (by unfold laguerreL0 laguerreL2; fun_prop)]
      norm_num
    have h12 : (∫ x in (-1 : ℝ)..1, laguerreL1 x * laguerreL2 x) = 11 / 3 := by
      rw [integral_poly_on_neg1_one _ (fun x => (-x ^ 4 / 4 + 5 * x ^ 3 / 3 - 3 * x ^ 2 + 2 * x) / 2)
        (fun x _ => by
          unfold laguerreL1 laguerreL2
          exact (((((((hasDerivAt_poly_pow 4 x).neg).div_const 4).add
            (((hasDerivAt_poly_pow 3 x).const_mul 5).div_const 3)).sub
            ((hasDerivAt_poly_pow 2 x).const_mul 3)).add ((hasDerivAt_id' x).const_mul 2)).div_const 2).congr_deriv
            (by norm_num; ring))
        (by unfold laguerreL1 laguerreL2; fun_prop)]
      norm_num
    exact ⟨h01, h02, h12, by rw [h01]; norm_num, by rw [h02]; norm_num, by rw [h12]; norm_num⟩
  · -- Laguerre radial ODEs for n = 0, 1, 2
    intro r
    have hdL0 : deriv laguerreL0 = fun _ => 0 := by
      ext t; unfold laguerreL0; exact (hasDerivAt_const t (1 : ℝ)).deriv
    have hdL1 : deriv laguerreL1 = fun _ => -1 := by
      ext t; unfold laguerreL1
      exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)).deriv
    have hdL2 : deriv laguerreL2 = fun t => t - 2 := by
      ext t; unfold laguerreL2
      exact (((((hasDerivAt_poly_pow 2 t).sub ((hasDerivAt_id' t).const_mul 4)).add_const 2).div_const 2).congr_deriv
        (by norm_num; ring)).deriv
    have hddL0 : deriv (deriv laguerreL0) r = 0 := by rw [hdL0]; simp
    have hddL1 : deriv (deriv laguerreL1) r = 0 := by rw [hdL1]; simp
    have hddL2 : deriv (deriv laguerreL2) r = 1 := by
      rw [hdL2]
      have h := (hasDerivAt_id' r).sub_const 2
      exact h.deriv
    refine ⟨?_, ?_, ?_⟩
    · rw [hddL0, hdL0]; unfold laguerreL0; ring
    · rw [hddL1, hdL1]; unfold laguerreL1; ring
    · rw [hddL2, hdL2]; unfold laguerreL2; ring
  · -- Published Erratum 2b: `-l <= m <= +m` unbounded vs `-l <= m <= +l` cardinality 2l + 1
    refine ⟨?_, ?_, ?_⟩
    · intro l m
      unfold verbatimAzimuthalRange
      simp
    · intro l
      unfold verbatimAzimuthalRange validAzimuthalRange
      constructor <;> omega
    · intro l
      rw [Int.card_Icc]
      omega

/-! ### Private Helpers for Suite 5: Exact `O(N^5)` Translation-Matrix Cardinality -/

private lemma sum_Icc_linear (k : ℕ) : ∑ j ∈ Finset.Icc 1 k, j = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self m).two_dvd
    obtain ⟨t', ht'⟩ := (Nat.even_mul_succ_self (m + 1)).two_dvd
    rw [ht, ht', Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    have h2 : 2 * (m + 1 + t) = 2 * t' := by linarith
    omega

private lemma transMatCount_eq_sum_tri_sq (N : ℕ) :
    transMatCount N = ∑ k ∈ Finset.Icc 1 N, (k * (k + 1) / 2) ^ 2 := by
  unfold transMatCount
  have hmin : ∀ l l₁ : ℕ, l < N → l₁ < N →
      min l l₁ + 1 = ∑ m ∈ Finset.range N, if m ≤ l ∧ m ≤ l₁ then 1 else 0 := by
    intro l l₁ hl hl₁
    rw [Finset.sum_boole]
    have hfilt : (Finset.range N).filter (fun m => m ≤ l ∧ m ≤ l₁) = Finset.range (min l l₁ + 1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.card_range, Nat.cast_id]
  have hstep1 : ∑ l ∈ Finset.range N, ∑ l₁ ∈ Finset.range N, (N - l) * (N - l₁) * (min l l₁ + 1) =
      ∑ m ∈ Finset.range N,
        (∑ l ∈ Finset.range N, if m ≤ l then N - l else 0) *
        (∑ l₁ ∈ Finset.range N, if m ≤ l₁ then N - l₁ else 0) := by
    calc ∑ l ∈ Finset.range N, ∑ l₁ ∈ Finset.range N, (N - l) * (N - l₁) * (min l l₁ + 1)
        = ∑ l ∈ Finset.range N, ∑ l₁ ∈ Finset.range N,
            ∑ m ∈ Finset.range N, (if m ≤ l then N - l else 0) * (if m ≤ l₁ then N - l₁ else 0) := by
          refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun l₁ hl₁ => ?_
          rw [hmin l l₁ (Finset.mem_range.mp hl) (Finset.mem_range.mp hl₁), Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hml : m ≤ l <;> by_cases hml₁ : m ≤ l₁ <;> simp [hml, hml₁]
      _ = ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N, ∑ l₁ ∈ Finset.range N,
            (if m ≤ l then N - l else 0) * (if m ≤ l₁ then N - l₁ else 0) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range N, ∑ l₁ ∈ Finset.range N,
            (if m ≤ l then N - l else 0) * (if m ≤ l₁ then N - l₁ else 0) := Finset.sum_comm
      _ = ∑ m ∈ Finset.range N,
            (∑ l ∈ Finset.range N, if m ≤ l then N - l else 0) *
            (∑ l₁ ∈ Finset.range N, if m ≤ l₁ then N - l₁ else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hstep1]
  have htail : ∀ m ∈ Finset.range N,
      (∑ l ∈ Finset.range N, if m ≤ l then N - l else 0) = (N - m) * (N - m + 1) / 2 := by
    intro m hm
    have hmN : m < N := Finset.mem_range.mp hm
    rw [← sum_Icc_linear (N - m)]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun l _ => N - l) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_range] at hl
      simp only [Finset.mem_Icc]
      omega
    · intro l₁ hl₁ l₂ hl₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hl₁ hl₂
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨N - j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro l _; rfl
  have hsq : ∑ m ∈ Finset.range N,
      (∑ l ∈ Finset.range N, if m ≤ l then N - l else 0) *
      (∑ l₁ ∈ Finset.range N, if m ≤ l₁ then N - l₁ else 0) =
      ∑ m ∈ Finset.range N, ((N - m) * (N - m + 1) / 2) ^ 2 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [htail m hm, sq]
  rw [hsq]
  refine Finset.sum_bij (fun m _ => N - m) ?_ ?_ ?_ ?_
  · intro m hm
    have := Finset.mem_range.mp hm
    simp only [Finset.mem_Icc]; omega
  · intro m₁ hm₁ m₂ hm₂ heq
    have h1 := Finset.mem_range.mp hm₁
    have h2 := Finset.mem_range.mp hm₂
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨N - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro m _; rfl

private lemma transMatCount_closed_form (N : ℕ) :
    60 * transMatCount N = N * (N + 1) * (N + 2) * (3 * N ^ 2 + 6 * N + 1) := by
  rw [transMatCount_eq_sum_tri_sq]
  induction N with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    have heven : 2 ∣ (k + 1) * (k + 1 + 1) := (Nat.even_mul_succ_self (k + 1)).two_dvd
    obtain ⟨t, ht⟩ := heven
    have hdiv : (k + 1) * (k + 1 + 1) / 2 = t := by
      rw [ht, Nat.mul_div_cancel_left _ (by decide)]
    rw [hdiv]
    have h4 : 4 * t ^ 2 = ((k + 1) * (k + 2)) ^ 2 := by
      have : 2 * t = (k + 1) * (k + 2) := by linarith
      nlinarith
    have h60 : 60 * t ^ 2 = 15 * ((k + 1) * (k + 2)) ^ 2 := by linarith
    rw [h60]
    ring

/-- **Theorem 5 (Exact `O(N^5)` Translation-Matrix Cardinality, Complexity Dominance & `P`-Independence)**:
    (1) Exact identity `transMatCount N = sum_{k=1}^N (k(k+1)/2)^2` and degree-5 closed form
        `60 * transMatCount N = N(N+1)(N+2)(3N^2+6N+1)`, giving sharp `Theta(N^5)` bounds
        `3 N^5 < 60 * transMatCount N <= 60 N^5` for all `N >= 1` (`203,434` at `N=20`, `1,428,976` at `N=30`);
    (2) Separated 5D FMFT cost `2 N^6 + 3 N^6 < N^10` for all `N >= 2`, and 3D Cartesian FFT dominance
        `3 N^3 K < N^6` whenever `3 K < N^3`;
    (3) Exact `P`-scaling speedup monotonicity (strictly increasing in `P` when `c_coeff < c_5d`),
        exact crossover threshold `P > (c_5d - M_rot c_fft)/(M_rot c_fft - c_coeff)`, and asymptotic ceiling;
    (4) Exact rational audit of Padhorny et al.'s 51 enzyme-inhibitor timings (`15.08x` single-core,
        `7.56x` 16-core) and E2A-HPR restraint timings (`P = 8 -> 28`: PIPER `> 3.88x`, FMFT `< 1.25x`,
        speedup `> 7.8x -> > 24.4x`, marginal slope advantage `> 93x`). -/
theorem solution_complexity_n5_and_p_independence :
    (∀ N : ℕ, transMatCount N = ∑ k ∈ Finset.Icc 1 N, (k * (k + 1) / 2) ^ 2) ∧
    (∀ N : ℕ, 60 * transMatCount N = N * (N + 1) * (N + 2) * (3 * N ^ 2 + 6 * N + 1)) ∧
    (∀ N : ℕ, 1 ≤ N → 3 * N ^ 5 < 60 * transMatCount N ∧ 60 * transMatCount N ≤ 60 * N ^ 5) ∧
    (transMatCount 20 = 203434 ∧ transMatCount 30 = 1428976) ∧
    (∀ N : ℕ, 2 ≤ N → 2 * N ^ 6 + 3 * N ^ 5 * N < N ^ 10) ∧
    (∀ N K : ℕ, 0 < N → 3 * K < N ^ 3 → 3 * N ^ 3 * K < N ^ 6) ∧
    (∀ M_rot c_fft c_5d c_coeff P₁ P₂ : ℝ,
      0 < M_rot → 0 < c_fft → 0 < c_5d → 0 < c_coeff →
      c_coeff < c_5d → 0 ≤ P₁ → P₁ < P₂ →
      speedupRatio M_rot c_fft c_5d c_coeff P₁ < speedupRatio M_rot c_fft c_5d c_coeff P₂) ∧
    (∀ M_rot c_fft c_5d c_coeff P : ℝ,
      c_coeff < M_rot * c_fft →
      (fmftCost c_5d c_coeff P < cartCost M_rot c_fft P ↔
        (c_5d - M_rot * c_fft) / (M_rot * c_fft - c_coeff) < P)) ∧
    (∀ M_rot c_fft c_5d c_coeff P : ℝ,
      0 < M_rot → 0 < c_fft → 0 < c_coeff → c_coeff < c_5d → 0 ≤ P →
      speedupRatio M_rot c_fft c_5d c_coeff P < (M_rot * c_fft) / c_coeff) ∧
    (15 < witnessBenchmark51.piper1Core / witnessBenchmark51.fmft1Core ∧
     witnessBenchmark51.piper1Core / witnessBenchmark51.fmft1Core < 151 / 10 ∧
     75 / 10 < witnessBenchmark51.piper16Core / witnessBenchmark51.fmft16Core ∧
     witnessBenchmark51.piper16Core / witnessBenchmark51.fmft16Core < 76 / 10 ∧
     witnessE2AHPR.piperRestrained / witnessE2AHPR.piperUnrestrained > 388 / 100 ∧
     witnessE2AHPR.fmftRestrained / witnessE2AHPR.fmftUnrestrained < 125 / 100 ∧
     witnessE2AHPR.piperUnrestrained / witnessE2AHPR.fmftUnrestrained > 78 / 10 ∧
     witnessE2AHPR.piperRestrained / witnessE2AHPR.fmftRestrained > 244 / 10 ∧
     (witnessE2AHPR.piperRestrained - witnessE2AHPR.piperUnrestrained) /
       (witnessE2AHPR.fmftRestrained - witnessE2AHPR.fmftUnrestrained) > 93) := by
  refine ⟨transMatCount_eq_sum_tri_sq, transMatCount_closed_form, ?_, ⟨by decide, by decide⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN
    rw [transMatCount_closed_form]
    have h1 : N ^ 2 ≥ N := by nlinarith
    have h2 : N ^ 3 ≥ N ^ 2 := by nlinarith
    have h3 : N ^ 4 ≥ N ^ 3 := by nlinarith
    have h4 : N ^ 5 ≥ N ^ 4 := by nlinarith
    constructor <;> nlinarith
  · intro N hN
    have hN2 : 4 ≤ N ^ 2 := by nlinarith
    have hN4 : 16 ≤ N ^ 4 := by nlinarith
    have hN6 : 0 < N ^ 6 := by positivity
    calc 2 * N ^ 6 + 3 * N ^ 5 * N = 5 * N ^ 6 := by ring
      _ < 16 * N ^ 6 := by nlinarith
      _ ≤ N ^ 4 * N ^ 6 := Nat.mul_le_mul_right (N ^ 6) hN4
      _ = N ^ 10 := by ring
  · intro N K hN hK
    have hN3 : 0 < N ^ 3 := pow_pos hN 3
    calc 3 * N ^ 3 * K = N ^ 3 * (3 * K) := by ring
      _ < N ^ 3 * N ^ 3 := Nat.mul_lt_mul_of_pos_left hK hN3
      _ = N ^ 6 := by ring
  · intro M_rot c_fft c_5d c_coeff P₁ P₂ hM hfft h5d hco hlt hP1 hP12
    unfold speedupRatio cartCost fmftCost
    have hd1 : 0 < c_5d + P₁ * c_coeff := by nlinarith
    have hd2 : 0 < c_5d + P₂ * c_coeff := by nlinarith
    rw [div_lt_div_iff₀ hd1 hd2]
    have hpos : 0 < (M_rot * c_fft) * ((P₂ - P₁) * (c_5d - c_coeff)) :=
      mul_pos (mul_pos hM hfft) (mul_pos (sub_pos.mpr hP12) (sub_pos.mpr hlt))
    linarith
  · intro M_rot c_fft c_5d c_coeff P hlt
    unfold fmftCost cartCost
    have hpos : 0 < M_rot * c_fft - c_coeff := sub_pos.mpr hlt
    rw [div_lt_iff₀ hpos]
    constructor <;> intro h <;> linarith
  · intro M_rot c_fft c_5d c_coeff P hM hfft hco hlt hP
    unfold speedupRatio cartCost fmftCost
    have hd : 0 < c_5d + P * c_coeff := by nlinarith
    rw [div_lt_div_iff₀ hd hco]
    have hMc : 0 < M_rot * c_fft := mul_pos hM hfft
    nlinarith
  · unfold witnessBenchmark51 witnessE2AHPR
    norm_num

/-! ### Suite 6: Boltzmann Partition Function & Cluster-Population Ranking Stability -/

/-- **Theorem 6 (Boltzmann Partition Function, Cluster-Population Ranking & Truncation-Error Stability)**:
    Formalizes Padhorny et al.'s second core innovation (Introduction, lines 176-178; Application 3, line 272):
    (1) Positivity, `[0, 1]` simplex bounds, and disjoint additivity of cluster Boltzmann probabilities `P_k = Z_k / Z`;
    (2) Exact equal-energy proportionality `P_k = exp(-beta_T E_0) * (|C_k| / Z)` and exact ratio law `P_A / P_B = |C_A| / |C_B|`;
    (3) Sharp truncation-error sandwich bounds and cluster-rank preservation theorem: whenever energy truncation
        errors satisfy `|E_j - E_0| <= eps` across competing low-energy clusters `C_A, C_B`, the probability ratio
        is sandwiched in `[(|C_A|/|C_B|) exp(-2 beta_T eps), (|C_A|/|C_B|) exp(2 beta_T eps)]`, guaranteeing
        `P_A > P_B` whenever `|C_A| > |C_B| * exp(2 beta_T eps)`;
    (4) Concrete E2A-HPR restraint witness (`201 -> 410`): doubling the near-native cluster population strictly
        guarantees dominance over any cluster of size `<= 201` for every truncation error with `exp(2 beta_T eps) <= 2`. -/
theorem solution_boltzmann_cluster_ranking_stability :
    (∀ {ι : Type*} (Ω C : Finset ι) (β_T : ℝ) (E : ι → ℝ),
      Ω.Nonempty → C ⊆ Ω →
      0 < partitionFn Ω β_T E ∧
      0 ≤ clusterProb Ω C β_T E ∧ clusterProb Ω C β_T E ≤ 1) ∧
    (∀ {ι : Type*} [DecidableEq ι] (Ω C₁ C₂ : Finset ι) (β_T : ℝ) (E : ι → ℝ),
      Disjoint C₁ C₂ →
      clusterProb Ω (C₁ ∪ C₂) β_T E = clusterProb Ω C₁ β_T E + clusterProb Ω C₂ β_T E) ∧
    (∀ {ι : Type*} (Ω C : Finset ι) (β_T E₀ : ℝ) (E : ι → ℝ),
      (∀ j ∈ C, E j = E₀) →
      partitionFn C β_T E = (C.card : ℝ) * Real.exp (-β_T * E₀) ∧
      clusterProb Ω C β_T E = Real.exp (-β_T * E₀) * ((C.card : ℝ) / partitionFn Ω β_T E)) ∧
    (∀ {ι : Type*} [DecidableEq ι] (Ω C_A C_B : Finset ι) (β_T E₀ ε : ℝ) (E : ι → ℝ),
      0 < β_T → 0 ≤ ε → Ω.Nonempty → C_B.Nonempty →
      (∀ j ∈ C_A ∪ C_B, |E j - E₀| ≤ ε) →
      ((C_A.card : ℝ) * Real.exp (-β_T * (E₀ + ε)) ≤ partitionFn C_A β_T E ∧
       partitionFn C_A β_T E ≤ (C_A.card : ℝ) * Real.exp (-β_T * (E₀ - ε))) ∧
      (((C_A.card : ℝ) / (C_B.card : ℝ)) * Real.exp (-2 * β_T * ε) ≤
        clusterProb Ω C_A β_T E / clusterProb Ω C_B β_T E ∧
       clusterProb Ω C_A β_T E / clusterProb Ω C_B β_T E ≤
        ((C_A.card : ℝ) / (C_B.card : ℝ)) * Real.exp (2 * β_T * ε)) ∧
      ((C_B.card : ℝ) * Real.exp (2 * β_T * ε) < (C_A.card : ℝ) →
        clusterProb Ω C_B β_T E < clusterProb Ω C_A β_T E)) ∧
    (2 * witnessE2AHPR.clusterPopUnrestrained < witnessE2AHPR.clusterPopRestrained ∧
     ∀ β_T ε : ℝ, Real.exp (2 * β_T * ε) ≤ 2 →
       (witnessE2AHPR.clusterPopUnrestrained : ℝ) * Real.exp (2 * β_T * ε) <
         (witnessE2AHPR.clusterPopRestrained : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ι Ω C β_T E hΩ hsub
    have hZpos : 0 < partitionFn Ω β_T E :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) hΩ
    have hZCnn : 0 ≤ partitionFn C β_T E :=
      Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    have hZCle : partitionFn C β_T E ≤ partitionFn Ω β_T E :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (Real.exp_pos _).le)
    refine ⟨hZpos, div_nonneg hZCnn hZpos.le, (div_le_one hZpos).mpr hZCle⟩
  · intro ι _ Ω C₁ C₂ β_T E hdisj
    unfold clusterProb partitionFn
    rw [Finset.sum_union hdisj, add_div]
  · intro ι Ω C β_T E₀ E hconst
    have hZ : partitionFn C β_T E = (C.card : ℝ) * Real.exp (-β_T * E₀) := by
      unfold partitionFn boltzmannWeight
      calc ∑ j ∈ C, Real.exp (-β_T * E j)
          = ∑ _j ∈ C, Real.exp (-β_T * E₀) := Finset.sum_congr rfl fun j hj => by rw [hconst j hj]
        _ = (C.card : ℝ) * Real.exp (-β_T * E₀) := by simp
    refine ⟨hZ, ?_⟩
    unfold clusterProb
    rw [hZ]
    ring
  · intro ι _ Ω C_A C_B β_T E₀ ε E hβ hε hΩ hCB hband
    have hZΩ : 0 < partitionFn Ω β_T E := Finset.sum_pos (fun j _ => Real.exp_pos _) hΩ
    have hZB : 0 < partitionFn C_B β_T E := Finset.sum_pos (fun j _ => Real.exp_pos _) hCB
    have hCBpos : (0 : ℝ) < (C_B.card : ℝ) := Nat.cast_pos.mpr hCB.card_pos
    have hsand : ∀ S : Finset ι, (∀ j ∈ S, |E j - E₀| ≤ ε) →
        (S.card : ℝ) * Real.exp (-β_T * (E₀ + ε)) ≤ partitionFn S β_T E ∧
        partitionFn S β_T E ≤ (S.card : ℝ) * Real.exp (-β_T * (E₀ - ε)) := by
      intro S hS
      unfold partitionFn boltzmannWeight
      constructor
      · calc (S.card : ℝ) * Real.exp (-β_T * (E₀ + ε))
            = ∑ _j ∈ S, Real.exp (-β_T * (E₀ + ε)) := by simp
          _ ≤ ∑ j ∈ S, Real.exp (-β_T * E j) := by
              refine Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr ?_
              have habs := abs_le.mp (hS j hj)
              nlinarith
      · calc ∑ j ∈ S, Real.exp (-β_T * E j)
            ≤ ∑ _j ∈ S, Real.exp (-β_T * (E₀ - ε)) := by
              refine Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr ?_
              have habs := abs_le.mp (hS j hj)
              nlinarith
          _ = (S.card : ℝ) * Real.exp (-β_T * (E₀ - ε)) := by simp
    have hA := hsand C_A (fun j hj => hband j (Finset.mem_union_left C_B hj))
    have hB := hsand C_B (fun j hj => hband j (Finset.mem_union_right C_A hj))
    have hZA_nn : 0 ≤ partitionFn C_A β_T E :=
      Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    have hratio : clusterProb Ω C_A β_T E / clusterProb Ω C_B β_T E =
        partitionFn C_A β_T E / partitionFn C_B β_T E := by
      unfold clusterProb
      field_simp [ne_of_gt hZΩ, ne_of_gt hZB]
    have hexp_lo : Real.exp (-β_T * (E₀ + ε)) / Real.exp (-β_T * (E₀ - ε)) = Real.exp (-2 * β_T * ε) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hexp_hi : Real.exp (-β_T * (E₀ - ε)) / Real.exp (-β_T * (E₀ + ε)) = Real.exp (2 * β_T * ε) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hratio_lo : ((C_A.card : ℝ) / (C_B.card : ℝ)) * Real.exp (-2 * β_T * ε) ≤
        clusterProb Ω C_A β_T E / clusterProb Ω C_B β_T E := by
      rw [hratio, ← hexp_lo]
      have h1 : ((C_A.card : ℝ) * Real.exp (-β_T * (E₀ + ε))) /
          ((C_B.card : ℝ) * Real.exp (-β_T * (E₀ - ε))) ≤
          partitionFn C_A β_T E / partitionFn C_B β_T E := by
        have hd : 0 < (C_B.card : ℝ) * Real.exp (-β_T * (E₀ - ε)) := mul_pos hCBpos (Real.exp_pos _)
        rw [div_le_div_iff₀ hd hZB]
        exact mul_le_mul hA.1 hB.2 hZB.le hZA_nn
      calc ((C_A.card : ℝ) / (C_B.card : ℝ)) *
            (Real.exp (-β_T * (E₀ + ε)) / Real.exp (-β_T * (E₀ - ε)))
          = ((C_A.card : ℝ) * Real.exp (-β_T * (E₀ + ε))) /
            ((C_B.card : ℝ) * Real.exp (-β_T * (E₀ - ε))) := by ring
        _ ≤ partitionFn C_A β_T E / partitionFn C_B β_T E := h1
    have hratio_hi : clusterProb Ω C_A β_T E / clusterProb Ω C_B β_T E ≤
        ((C_A.card : ℝ) / (C_B.card : ℝ)) * Real.exp (2 * β_T * ε) := by
      rw [hratio, ← hexp_hi]
      have hd : 0 < (C_B.card : ℝ) * Real.exp (-β_T * (E₀ + ε)) := mul_pos hCBpos (Real.exp_pos _)
      have h1 : partitionFn C_A β_T E / partitionFn C_B β_T E ≤
          ((C_A.card : ℝ) * Real.exp (-β_T * (E₀ - ε))) /
          ((C_B.card : ℝ) * Real.exp (-β_T * (E₀ + ε))) := by
        rw [div_le_div_iff₀ hZB hd]
        exact mul_le_mul hA.2 hB.1 hd.le (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      calc partitionFn C_A β_T E / partitionFn C_B β_T E
          ≤ ((C_A.card : ℝ) * Real.exp (-β_T * (E₀ - ε))) /
            ((C_B.card : ℝ) * Real.exp (-β_T * (E₀ + ε))) := h1
        _ = ((C_A.card : ℝ) / (C_B.card : ℝ)) *
            (Real.exp (-β_T * (E₀ - ε)) / Real.exp (-β_T * (E₀ + ε))) := by ring
    refine ⟨hA, ⟨hratio_lo, hratio_hi⟩, ?_⟩
    intro hgap
    unfold clusterProb
    rw [div_lt_div_iff_of_pos_right hZΩ]
    have hmul : (C_B.card : ℝ) * Real.exp (-β_T * (E₀ - ε)) <
        (C_A.card : ℝ) * Real.exp (-β_T * (E₀ + ε)) := by
      have hpos := Real.exp_pos (-β_T * (E₀ + ε))
      have heq : Real.exp (-β_T * (E₀ - ε)) = Real.exp (2 * β_T * ε) * Real.exp (-β_T * (E₀ + ε)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      nlinarith
    linarith [hB.2, hA.1]
  · refine ⟨by unfold witnessE2AHPR; decide, ?_⟩
    intro β_T ε hle
    unfold witnessE2AHPR
    norm_num
    linarith

/-! ### Suite 7: 5D Euler Grid Sampling, Azimuthal Nyquist Aliasing & Haar Measure Audit -/

private lemma azimChar_eq_iff {K : ℕ} (hK : 0 < K) (m₁ m₂ j : ℤ) :
    azimChar K m₁ j = azimChar K m₂ j ↔ (K : ℤ) ∣ (m₁ - m₂) * j := by
  have h1 : azimChar K m₁ j = omegaPhase K (m₁ * j) := rfl
  have h2 : azimChar K m₂ j = omegaPhase K (m₂ * j) := rfl
  rw [h1, h2]
  have hdiv : omegaPhase K (m₁ * j) = omegaPhase K (m₂ * j) ↔
      omegaPhase K ((m₁ - m₂) * j) = 1 := by
    constructor
    · intro heq
      have hsub : (m₁ - m₂) * j = m₁ * j + -(m₂ * j) := by ring
      rw [hsub, omegaPhase_add, heq, ← omegaPhase_add, add_neg_cancel, omegaPhase_zero]
    · intro h1eq
      have hadd : m₁ * j = (m₁ - m₂) * j + m₂ * j := by ring
      rw [hadd, omegaPhase_add, h1eq, one_mul]
  rw [hdiv, omegaPhase_eq_one_iff hK]

/-- **Theorem 7 (5D Euler Grid Sampling, Azimuthal Nyquist Aliasing, Haar Non-Uniformity & Published Erratum 4b)**:
    Audits Methods (lines 306-316) of Padhorny et al. (2016):
    (1) Exact 5D Euler grid cardinalities (`184,841,100` for high-order `30x59x59x30x59`, `6,912,000` for
        low-order `16x30x30x16x30`, giving a `> 26.74x` stage-1 grid reduction);
    (2) Exact discrete azimuthal Nyquist theorem: a `K`-point equispaced grid resolves all `2N - 1` modes
        `-(N-1) <= m <= N-1` without aliasing if `K >= 2N - 1`, and strictly aliases distinct modes
        whenever `0 < K < 2N - 1`;
    (3) **Published Erratum 4b** (Methods lines 306-310): high-order `N = 30, K = 59` satisfies Nyquist
        with exact equality (`59 = 2*30 - 1`), whereas stated low-order `N = 20` on `K = 30 < 39` causes
        exact wrap-around aliasing of modes `m in {16, 17, 18, 19}` onto `{-14, -13, -12, -11}` at every
        grid point `j : Z` (matching `N = 16` instead of `N = 20`);
    (4) Exact `S^2 x SO(3)` Haar polar density normalization `int_0^pi (1/2) sin(beta) d beta = 1`,
        equatorial peak `1/2` at `beta = pi/2`, vanishing density `0` at the poles `0, pi`, and strict
        polar over-sampling ratio `haarPolarDensity beta < 1/2` for `beta in (0, pi/2)`;
    (5) Exact exclusion cutoff verification: `Delta = 6 deg < 360/59 deg in (6.10, 6.11)`. -/
theorem solution_5d_sampling_nyquist_and_haar_audit :
    (manifoldGridSize witnessHighOrder.nBeta witnessHighOrder.nAzim = 184841100 ∧
     manifoldGridSize witnessLowOrder.nBeta witnessLowOrder.nAzim = 6912000 ∧
     (manifoldGridSize witnessHighOrder.nBeta witnessHighOrder.nAzim : ℝ) /
       (manifoldGridSize witnessLowOrder.nBeta witnessLowOrder.nAzim : ℝ) > 2674 / 100) ∧
    (∀ N K : ℕ, 1 ≤ N → 2 * N - 1 ≤ K →
      ∀ m₁ m₂ : ℤ, -(N - 1 : ℤ) ≤ m₁ → m₁ ≤ (N - 1 : ℤ) →
        -(N - 1 : ℤ) ≤ m₂ → m₂ ≤ (N - 1 : ℤ) → m₁ ≠ m₂ →
        azimChar K m₁ 1 ≠ azimChar K m₂ 1) ∧
    (∀ N K : ℕ, 1 ≤ N → 0 < K → K < 2 * N - 1 →
      ∃ m₁ m₂ : ℤ, -(N - 1 : ℤ) ≤ m₁ ∧ m₁ ≤ (N - 1 : ℤ) ∧
        -(N - 1 : ℤ) ≤ m₂ ∧ m₂ ≤ (N - 1 : ℤ) ∧ m₁ ≠ m₂ ∧
        ∀ j : ℤ, azimChar K m₁ j = azimChar K m₂ j) ∧
    (witnessHighOrder.nAzim = 2 * witnessHighOrder.orderN - 1 ∧
     witnessLowOrder.nAzim < 2 * witnessLowOrder.orderN - 1 ∧
     (∀ j : ℤ, azimChar 30 16 j = azimChar 30 (-14) j) ∧
     (∀ j : ℤ, azimChar 30 19 j = azimChar 30 (-11) j)) ∧
    ((∫ β in (0 : ℝ)..Real.pi, haarPolarDensity β) = 1 ∧
     haarPolarDensity 0 = 0 ∧
     haarPolarDensity Real.pi = 0 ∧
     haarPolarDensity (Real.pi / 2) = 1 / 2 ∧
     (∀ β : ℝ, 0 < β → β < Real.pi / 2 →
       0 < haarPolarDensity β ∧ haarPolarDensity β < haarPolarDensity (Real.pi / 2))) ∧
    ((6 : ℝ) < 360 / 59 ∧ (610 / 100 : ℝ) < 360 / 59 ∧ (360 / 59 : ℝ) < 611 / 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, ?_⟩
    have hH : manifoldGridSize witnessHighOrder.nBeta witnessHighOrder.nAzim = 184841100 := by decide
    have hL : manifoldGridSize witnessLowOrder.nBeta witnessLowOrder.nAzim = 6912000 := by decide
    rw [hH, hL]
    norm_num
  · intro N K hN hK m₁ m₂ hm1lo hm1hi hm2lo hm2hi hne heq
    have hKpos : 0 < K := by omega
    have hKge : 2 * (N : ℤ) - 1 ≤ (K : ℤ) := by omega
    have hdvd := (azimChar_eq_iff hKpos m₁ m₂ 1).mp heq
    rw [mul_one] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q = 0 := by
      by_contra hqne
      rcases lt_or_gt_of_ne hqne with hlt | hgt
      · have : q ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ q := by omega
        nlinarith
    rw [hq0, mul_zero] at hq
    omega
  · intro N K hN hKpos hKlt
    refine ⟨(N - 1 : ℤ) - (K : ℤ), (N - 1 : ℤ), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · intro j
      rw [azimChar_eq_iff hKpos]
      refine ⟨-j, ?_⟩
      ring
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · intro j
      rw [azimChar_eq_iff (by decide : 0 < 30)]
      exact ⟨j, by ring⟩
    · intro j
      rw [azimChar_eq_iff (by decide : 0 < 30)]
      exact ⟨j, by ring⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hint : (∫ β in (0 : ℝ)..Real.pi, haarPolarDensity β) =
          (-(1 / 2 : ℝ) * Real.cos Real.pi) - (-(1 / 2 : ℝ) * Real.cos 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun β => -(1 / 2 : ℝ) * Real.cos β)
          (fun β _ => by
            unfold haarPolarDensity
            exact ((Real.hasDerivAt_cos β).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring))
          (by unfold haarPolarDensity; exact (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _)
      rw [hint, Real.cos_pi, Real.cos_zero]
      norm_num
    · unfold haarPolarDensity; simp
    · unfold haarPolarDensity; simp
    · unfold haarPolarDensity; simp
    · intro β hβ0 hβpi
      unfold haarPolarDensity
      rw [Real.sin_pi_div_two]
      have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith [Real.pi_pos])
      have hsin_lt : Real.sin β < 1 := by
        have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ β) (le_refl (Real.pi / 2)) hβpi
        rwa [Real.sin_pi_div_two] at hlt
      exact ⟨by linarith, by linarith⟩
  · norm_num

end

end BioProblems.RotationalManifoldProteinDocking
