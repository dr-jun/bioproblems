import BioProblems.Statements.ProteinLigandWassersteinDynamics

/-!
# Formal Proofs for Ligand-Induced Protein Dynamics Differences and Wasserstein-1 Binding Affinity

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites
and all 4 verbatim-verified published mathematical errata (audited directly against `apssamp.tex`)
for:

Ikki Yasuda, Katsuhiro Endo, Eiji Yamamoto, Yoshinori Hirano & Kenji Yasuoka (2021),
*Ligand-induced protein dynamics differences correlate with protein-ligand binding affinities:
An unsupervised deep learning approach*, arXiv:2109.01339 (q-bio.BM, physics.bio-ph),
published in *Communications Biology* 5, 481 (2022), DOI:10.1038/s42003-022-03416-7.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.ProteinLigandWassersteinDynamics

noncomputable section

open Matrix Finset

/-! ### Auxiliary Analytical Helpers -/

private lemma dualObj_eq_coupling_sum {K : ℕ} {μ ν : Fin K → ℝ} {γ : Fin K → Fin K → ℝ}
    (hγ : isCoupling μ ν γ) (f : Fin K → ℝ) :
    dualObj μ ν f = ∑ a : Fin K, ∑ b : Fin K, γ a b * (f a - f b) := by
  unfold dualObj expVal
  have h1 : ∑ a : Fin K, μ a * f a = ∑ a : Fin K, ∑ b : Fin K, γ a b * f a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hγ.2.1 a, Finset.sum_mul]
  have h2 : ∑ b : Fin K, ν b * f b = ∑ a : Fin K, ∑ b : Fin K, γ a b * f b := by
    calc
      ∑ b : Fin K, ν b * f b = ∑ b : Fin K, ∑ a : Fin K, γ a b * f b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hγ.2.2 b, Finset.sum_mul]
      _ = ∑ a : Fin K, ∑ b : Fin K, γ a b * f b := Finset.sum_comm
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma kr_weak_duality {K : ℕ} {d : Fin K → Fin K → ℝ}
    {μ ν : Fin K → ℝ} {γ : Fin K → Fin K → ℝ} {f : Fin K → ℝ}
    (hγ : isCoupling μ ν γ) (hf : isOneLip d f) :
    dualObj μ ν f ≤ transportCost d γ := by
  rw [dualObj_eq_coupling_sum hγ f]
  unfold transportCost
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have hdiff : f a - f b ≤ d a b := le_trans (le_abs_self _) (hf a b)
  exact mul_le_mul_of_nonneg_left hdiff (hγ.1 a b)

private lemma prodCoupling_isCoupling {K : ℕ} {μ ν : Fin K → ℝ}
    (hμ : isProbDist μ) (hν : isProbDist ν) :
    isCoupling μ ν (prodCoupling μ ν) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b; exact mul_nonneg (hμ.1 a) (hν.1 b)
  · intro a
    unfold prodCoupling
    rw [← Finset.mul_sum, hν.2, mul_one]
  · intro b
    unfold prodCoupling
    rw [← Finset.sum_mul, hμ.2, one_mul]

private lemma w1Dual_set_nonempty {K : ℕ} (M : FiniteMetric K) (μ ν : Fin K → ℝ) :
    ({ r : ℝ | ∃ f : Fin K → ℝ, isOneLip M.d f ∧ r = dualObj μ ν f }).Nonempty := by
  refine ⟨0, fun _ => 0, ?_, ?_⟩
  · intro a b; simp [M.d_nonneg a b]
  · simp [dualObj, expVal]

private lemma w1Dual_set_bddAbove {K : ℕ} (M : FiniteMetric K) {μ ν : Fin K → ℝ}
    (hμ : isProbDist μ) (hν : isProbDist ν) :
    BddAbove { r : ℝ | ∃ f : Fin K → ℝ, isOneLip M.d f ∧ r = dualObj μ ν f } := by
  refine ⟨transportCost M.d (prodCoupling μ ν), ?_⟩
  rintro r ⟨f, hf, rfl⟩
  exact kr_weak_duality (prodCoupling_isCoupling hμ hν) hf

private lemma dualObj_le_w1Dual {K : ℕ} (M : FiniteMetric K) {μ ν : Fin K → ℝ}
    (hμ : isProbDist μ) (hν : isProbDist ν) {f : Fin K → ℝ} (hf : isOneLip M.d f) :
    dualObj μ ν f ≤ w1Dual M μ ν :=
  le_csSup (w1Dual_set_bddAbove M hμ hν) ⟨f, hf, rfl⟩

private lemma w1Dual_le_transportCost {K : ℕ} (M : FiniteMetric K) {μ ν : Fin K → ℝ}
    {γ : Fin K → Fin K → ℝ} (hγ : isCoupling μ ν γ) :
    w1Dual M μ ν ≤ transportCost M.d γ := by
  unfold w1Dual
  refine csSup_le (w1Dual_set_nonempty M μ ν) ?_
  rintro r ⟨f, hf, rfl⟩
  exact kr_weak_duality hγ hf

private lemma diracDist_isProbDist {K : ℕ} (a0 : Fin K) :
    isProbDist (diracDist a0) := by
  constructor
  · intro a; unfold diracDist; split_ifs <;> norm_num
  · unfold diracDist; simp

private lemma diracCoupling_isCoupling {K : ℕ} (a0 b0 : Fin K) :
    isCoupling (diracDist a0) (diracDist b0) (diracCoupling a0 b0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b; unfold diracCoupling; split_ifs <;> norm_num
  · intro a
    unfold diracCoupling diracDist
    by_cases ha : a = a0
    · subst ha; simp
    · simp [ha]
  · intro b
    unfold diracCoupling diracDist
    by_cases hb : b = b0
    · subst hb; simp
    · simp [hb]

private lemma w1Dual_dirac_eq {K : ℕ} (M : FiniteMetric K) (a0 b0 : Fin K) :
    w1Dual M (diracDist a0) (diracDist b0) = M.d a0 b0 := by
  have hle : w1Dual M (diracDist a0) (diracDist b0) ≤ M.d a0 b0 := by
    have h1 := w1Dual_le_transportCost M (diracCoupling_isCoupling a0 b0)
    have hcost : transportCost M.d (diracCoupling a0 b0) = M.d a0 b0 := by
      unfold transportCost diracCoupling
      have hinner : ∀ a : Fin K,
          (∑ b : Fin K, (if a = a0 ∧ b = b0 then (1 : ℝ) else 0) * M.d a b) =
            if a = a0 then M.d a0 b0 else 0 := by
        intro a
        by_cases ha : a = a0
        · subst ha; simp
        · simp [ha]
      simp_rw [hinner]
      simp
    linarith
  have hge : M.d a0 b0 ≤ w1Dual M (diracDist a0) (diracDist b0) := by
    let f : Fin K → ℝ := fun x => M.d x b0
    have hf : isOneLip M.d f := by
      intro a b
      dsimp [f]
      rw [abs_sub_le_iff]
      constructor
      · linarith [M.d_triangle a b b0]
      · linarith [M.d_triangle b a b0, M.d_symm a b]
    have hval : dualObj (diracDist a0) (diracDist b0) f = M.d a0 b0 := by
      unfold dualObj expVal diracDist
      simp [f, M.d_self]
    rw [← hval]
    exact dualObj_le_w1Dual M (diracDist_isProbDist a0) (diracDist_isProbDist b0) hf
  exact le_antisymm hle hge

private lemma fin_telescope_upper {K : ℕ} (f : Fin (K + 1) → ℝ) (j : Fin (K + 1)) :
    (∑ k : Fin K, if j ≤ k.castSucc then f k.castSucc - f k.succ else 0) =
      f j - f (Fin.last K) := by
  induction K with
  | zero =>
    have hj : j = Fin.last 0 := by ext; omega
    subst hj; simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ ?_ j
    · have h0 : ∀ k : Fin K, ¬(Fin.last (K + 1) ≤ k.castSucc.castSucc) := fun k h => by
        have hk := k.isLt
        change K + 1 ≤ k.val at h
        omega
      have hlast : ¬(Fin.last (K + 1) ≤ (Fin.last K).castSucc) := fun h => by
        change K + 1 ≤ K at h
        omega
      simp [h0, hlast]
    · intro j0
      have hlast : j0.castSucc ≤ (Fin.last K).castSucc := by
        exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j0)
      have hsum :
          (∑ k : Fin K,
              if j0.castSucc ≤ k.castSucc.castSucc then
                f k.castSucc.castSucc - f k.castSucc.succ
              else 0) =
            f j0.castSucc - f (Fin.last K).castSucc := by
        have hstep := ih (fun x : Fin (K + 1) => f x.castSucc) j0
        refine Eq.trans ?_ hstep
        refine Finset.sum_congr rfl fun k _ => ?_
        have hiff : j0.castSucc ≤ k.castSucc.castSucc ↔ j0 ≤ k.castSucc :=
          Fin.castSucc_le_castSucc_iff
        have hsucc : k.castSucc.succ = k.succ.castSucc := rfl
        simp only [hiff, hsucc]
      rw [hsum, if_pos hlast]
      have hfl : (Fin.last K).succ = Fin.last (K + 1) := rfl
      rw [hfl]
      ring

private lemma fin_telescope_interval {K : ℕ} (z : Fin (K + 1) → ℝ) {a b : Fin (K + 1)} (hab : a ≤ b) :
    (∑ k : Fin K, if a ≤ k.castSucc ∧ k.castSucc < b then z k.succ - z k.castSucc else 0) =
      z b - z a := by
  have ha := fin_telescope_upper z a
  have hb := fin_telescope_upper z b
  have hsub :
      (∑ k : Fin K, if a ≤ k.castSucc ∧ k.castSucc < b then z k.succ - z k.castSucc else 0) =
        (∑ k : Fin K, if b ≤ k.castSucc then z k.castSucc - z k.succ else 0) -
          (∑ k : Fin K, if a ≤ k.castSucc then z k.castSucc - z k.succ else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : a ≤ k.castSucc
    · by_cases h2 : k.castSucc < b
      · have hnb : ¬(b ≤ k.castSucc) := not_le.mpr h2
        simp [h1, h2, hnb]
      · have hle : b ≤ k.castSucc := not_lt.mp h2
        simp [h1, h2, hle]
    · have hnb : ¬(b ≤ k.castSucc) := fun h => h1 (le_trans hab h)
      simp [h1, hnb]
  rw [hsub, hb, ha]
  ring

private lemma abel_summation_1d {K : ℕ} {μ ν : Fin (K + 1) → ℝ}
    (hμ : ∑ a : Fin (K + 1), μ a = 1) (hν : ∑ a : Fin (K + 1), ν a = 1)
    (f : Fin (K + 1) → ℝ) :
    dualObj μ ν f =
      ∑ k : Fin K, (empCDF μ k.castSucc - empCDF ν k.castSucc) * (f k.castSucc - f k.succ) := by
  have hcdf_sub : ∀ k : Fin K,
      empCDF μ k.castSucc - empCDF ν k.castSucc =
        ∑ j : Fin (K + 1), if j ≤ k.castSucc then μ j - ν j else 0 := by
    intro k
    unfold empCDF
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  symm
  calc
    ∑ k : Fin K, (empCDF μ k.castSucc - empCDF ν k.castSucc) * (f k.castSucc - f k.succ)
      = ∑ k : Fin K, (∑ j : Fin (K + 1), if j ≤ k.castSucc then μ j - ν j else 0) *
          (f k.castSucc - f k.succ) := by
        refine Finset.sum_congr rfl fun k _ => by rw [hcdf_sub k]
    _ = ∑ k : Fin K, ∑ j : Fin (K + 1),
          (μ j - ν j) * (if j ≤ k.castSucc then f k.castSucc - f k.succ else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    _ = ∑ j : Fin (K + 1), ∑ k : Fin K,
          (μ j - ν j) * (if j ≤ k.castSucc then f k.castSucc - f k.succ else 0) :=
        Finset.sum_comm
    _ = ∑ j : Fin (K + 1), (μ j - ν j) * (f j - f (Fin.last K)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, fin_telescope_upper f j]
    _ = (∑ j : Fin (K + 1), μ j * f j - ∑ j : Fin (K + 1), ν j * f j) -
          (∑ j : Fin (K + 1), μ j - ∑ j : Fin (K + 1), ν j) * f (Fin.last K) := by
        rw [sub_mul, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = dualObj μ ν f := by
        rw [hμ, hν]
        unfold dualObj expVal
        ring

private def optCritic1D {K : ℕ} (z μ ν : Fin (K + 1) → ℝ) : Fin (K + 1) → ℝ :=
  fun j =>
    -∑ k : Fin K,
      if k.castSucc < j then
        (if 0 ≤ empCDF μ k.castSucc - empCDF ν k.castSucc then (1 : ℝ) else -1) *
          (z k.succ - z k.castSucc)
      else 0

private lemma optCritic1D_step {K : ℕ} (z μ ν : Fin (K + 1) → ℝ) (k : Fin K) :
    optCritic1D z μ ν k.castSucc - optCritic1D z μ ν k.succ =
      (if 0 ≤ empCDF μ k.castSucc - empCDF ν k.castSucc then (1 : ℝ) else -1) *
        (z k.succ - z k.castSucc) := by
  unfold optCritic1D
  have hsub :
      (∑ r : Fin K,
          if r.castSucc < k.succ then
            (if 0 ≤ empCDF μ r.castSucc - empCDF ν r.castSucc then (1 : ℝ) else -1) *
              (z r.succ - z r.castSucc)
          else 0) -
        (∑ r : Fin K,
          if r.castSucc < k.castSucc then
            (if 0 ≤ empCDF μ r.castSucc - empCDF ν r.castSucc then (1 : ℝ) else -1) *
              (z r.succ - z r.castSucc)
          else 0) =
      ∑ r : Fin K,
        if r = k then
          (if 0 ≤ empCDF μ r.castSucc - empCDF ν r.castSucc then (1 : ℝ) else -1) *
            (z r.succ - z r.castSucc)
        else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hlt1 : r.castSucc < k.succ ↔ r ≤ k := by
      change r.val < k.val + 1 ↔ r.val ≤ k.val; omega
    have hlt2 : r.castSucc < k.castSucc ↔ r < k := Fin.castSucc_lt_castSucc_iff
    simp only [hlt1, hlt2]
    by_cases hrk : r = k
    · subst hrk; simp
    · by_cases hle : r ≤ k
      · have hlt : r < k := lt_of_le_of_ne hle hrk
        simp [hle, hlt, hrk]
      · have hnlt : ¬(r < k) := fun h => hle (le_of_lt h)
        simp [hle, hnlt, hrk]
  have hsum_single :
      (∑ r : Fin K,
          if r = k then
            (if 0 ≤ empCDF μ r.castSucc - empCDF ν r.castSucc then (1 : ℝ) else -1) *
              (z r.succ - z r.castSucc)
          else 0) =
        (if 0 ≤ empCDF μ k.castSucc - empCDF ν k.castSucc then (1 : ℝ) else -1) *
          (z k.succ - z k.castSucc) := by
    simp
  linarith

private lemma optCritic1D_isOneLip {K : ℕ} {z : Fin (K + 1) → ℝ} (hz : StrictMono z)
    (μ ν : Fin (K + 1) → ℝ) :
    isOneLip (lineMetric z hz).d (optCritic1D z μ ν) := by
  have hle_case : ∀ a b : Fin (K + 1), a ≤ b →
      |optCritic1D z μ ν a - optCritic1D z μ ν b| ≤ z b - z a := by
    intro a b hab
    have hdiff :
        optCritic1D z μ ν a - optCritic1D z μ ν b =
          ∑ k : Fin K,
            if a ≤ k.castSucc ∧ k.castSucc < b then
              (if 0 ≤ empCDF μ k.castSucc - empCDF ν k.castSucc then (1 : ℝ) else -1) *
                (z k.succ - z k.castSucc)
            else 0 := by
      unfold optCritic1D
      have h1 :
          -(∑ k : Fin K,
              if k.castSucc < a then
                (if 0 ≤ empCDF μ k.castSucc - empCDF ν k.castSucc then (1 : ℝ) else -1) *
                  (z k.succ - z k.castSucc)
              else 0) -
            -(∑ k : Fin K,
              if k.castSucc < b then
                (if 0 ≤ empCDF μ k.castSucc - empCDF ν k.castSucc then (1 : ℝ) else -1) *
                  (z k.succ - z k.castSucc)
              else 0) =
            (∑ k : Fin K,
              if k.castSucc < b then
                (if 0 ≤ empCDF μ k.castSucc - empCDF ν k.castSucc then (1 : ℝ) else -1) *
                  (z k.succ - z k.castSucc)
              else 0) -
            (∑ k : Fin K,
              if k.castSucc < a then
                (if 0 ≤ empCDF μ k.castSucc - empCDF ν k.castSucc then (1 : ℝ) else -1) *
                  (z k.succ - z k.castSucc)
              else 0) := by ring
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkb : k.castSucc < b
      · by_cases hka : k.castSucc < a
        · have hna : ¬(a ≤ k.castSucc) := not_le.mpr hka
          simp [hkb, hka, hna]
        · have ha_le : a ≤ k.castSucc := not_lt.mp hka
          simp [hkb, hka, ha_le]
      · have hna : ¬(k.castSucc < a) := fun h => hkb (lt_of_lt_of_le h hab)
        simp [hkb, hna]
    rw [hdiff]
    calc
      |∑ k : Fin K,
          if a ≤ k.castSucc ∧ k.castSucc < b then
            (if 0 ≤ empCDF μ k.castSucc - empCDF ν k.castSucc then (1 : ℝ) else -1) *
              (z k.succ - z k.castSucc)
          else 0|
        ≤ ∑ k : Fin K,
            |if a ≤ k.castSucc ∧ k.castSucc < b then
              (if 0 ≤ empCDF μ k.castSucc - empCDF ν k.castSucc then (1 : ℝ) else -1) *
                (z k.succ - z k.castSucc)
            else 0| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin K, if a ≤ k.castSucc ∧ k.castSucc < b then z k.succ - z k.castSucc else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with hcond hsign
          · have hpos : 0 ≤ z k.succ - z k.castSucc :=
              sub_nonneg.mpr (le_of_lt (hz Fin.castSucc_lt_succ))
            simp [abs_of_nonneg hpos]
          · have hpos : 0 ≤ z k.succ - z k.castSucc :=
              sub_nonneg.mpr (le_of_lt (hz Fin.castSucc_lt_succ))
            rw [neg_one_mul, abs_neg, abs_of_nonneg hpos]
          · simp
      _ = z b - z a := fin_telescope_interval z hab
  intro a b
  dsimp [lineMetric]
  rcases le_total a b with hab | hba
  · have hpos : 0 ≤ z b - z a := sub_nonneg.mpr (hz.monotone hab)
    rw [abs_sub_comm (z a), abs_of_nonneg hpos]
    exact hle_case a b hab
  · have hpos : 0 ≤ z a - z b := sub_nonneg.mpr (hz.monotone hba)
    rw [abs_sub_comm (optCritic1D z μ ν a), abs_of_nonneg hpos]
    exact hle_case b a hba

private lemma w1Dual_lineMetric_eq_cdfL1 {K : ℕ} {z : Fin (K + 1) → ℝ} (hz : StrictMono z)
    {μ ν : Fin (K + 1) → ℝ} (hμ : isProbDist μ) (hν : isProbDist ν) :
    w1Dual (lineMetric z hz) μ ν = cdfL1Dist z μ ν := by
  have hle : w1Dual (lineMetric z hz) μ ν ≤ cdfL1Dist z μ ν := by
    unfold w1Dual
    refine csSup_le (w1Dual_set_nonempty (lineMetric z hz) μ ν) ?_
    rintro r ⟨f, hf, rfl⟩
    rw [abel_summation_1d hμ.2 hν.2 f]
    unfold cdfL1Dist
    refine Finset.sum_le_sum fun k _ => ?_
    have hstep_pos : 0 ≤ z k.succ - z k.castSucc :=
      sub_nonneg.mpr (le_of_lt (hz Fin.castSucc_lt_succ))
    have hflip : |f k.castSucc - f k.succ| ≤ z k.succ - z k.castSucc := by
      have h1 := hf k.castSucc k.succ
      dsimp [lineMetric] at h1
      rwa [abs_sub_comm (z k.castSucc), abs_of_nonneg hstep_pos] at h1
    calc
      (empCDF μ k.castSucc - empCDF ν k.castSucc) * (f k.castSucc - f k.succ)
        ≤ |(empCDF μ k.castSucc - empCDF ν k.castSucc) * (f k.castSucc - f k.succ)| :=
          le_abs_self _
      _ = |empCDF μ k.castSucc - empCDF ν k.castSucc| * |f k.castSucc - f k.succ| := abs_mul _ _
      _ ≤ |empCDF μ k.castSucc - empCDF ν k.castSucc| * (z k.succ - z k.castSucc) :=
          mul_le_mul_of_nonneg_left hflip (abs_nonneg _)
  have hge : cdfL1Dist z μ ν ≤ w1Dual (lineMetric z hz) μ ν := by
    have hval : dualObj μ ν (optCritic1D z μ ν) = cdfL1Dist z μ ν := by
      rw [abel_summation_1d hμ.2 hν.2 (optCritic1D z μ ν)]
      unfold cdfL1Dist
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [optCritic1D_step]
      set Δ := empCDF μ k.castSucc - empCDF ν k.castSucc
      by_cases hΔ : 0 ≤ Δ
      · rw [if_pos hΔ, abs_of_nonneg hΔ]; ring
      · rw [if_neg hΔ, abs_of_neg (lt_of_not_ge hΔ)]; ring
    rw [← hval]
    exact dualObj_le_w1Dual (lineMetric z hz) hμ hν (optCritic1D_isOneLip hz μ ν)
  exact le_antisymm hle hge

private lemma empDist_isProbDist {K m : ℕ} (hm : 0 < m) (idx : Fin m → Fin K) :
    isProbDist (empDist idx) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  constructor
  · intro a; unfold empDist; positivity
  · unfold empDist
    rw [← Finset.sum_div]
    have hcard :
        (∑ a : Fin K, ((Finset.univ.filter (fun k : Fin m => idx k = a)).card : ℝ)) = (m : ℝ) := by
      have hnat :
          (∑ a : Fin K, (Finset.univ.filter (fun k : Fin m => idx k = a)).card) = m := by
        have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin m)))
          (t := (Finset.univ : Finset (Fin K))) (g := idx)
        simpa using h
      exact_mod_cast hnat
    rw [hcard, div_self hm_ne]

private lemma empCDF_empDist {K m : ℕ} (idx : Fin m → Fin K) (b : Fin K) :
    empCDF (empDist idx) b =
      ((Finset.univ.filter (fun i : Fin m => idx i ≤ b)).card : ℝ) / (m : ℝ) := by
  unfold empCDF empDist
  have hnat :
      (∑ j : Fin K, if j ≤ b then (Finset.univ.filter (fun i : Fin m => idx i = j)).card else 0) =
        (Finset.univ.filter (fun i : Fin m => idx i ≤ b)).card := by
    rw [← Finset.sum_filter]
    have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin m)))
      (t := Finset.univ.filter (fun j : Fin K => j ≤ b)) (g := idx)
    simpa using h
  have hcast :
      (∑ j : Fin K,
          if j ≤ b then ((Finset.univ.filter (fun i : Fin m => idx i = j)).card : ℝ) / (m : ℝ)
          else 0) =
        ((∑ j : Fin K,
            if j ≤ b then (Finset.univ.filter (fun i : Fin m => idx i = j)).card else 0 : ℕ) :
          ℝ) / (m : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hcast, hnat]

private lemma permCoupling_isCoupling {K m : ℕ} (ix iy : Fin m → Fin K)
    (σ : Equiv.Perm (Fin m)) :
    isCoupling (empDist ix) (empDist iy) (permCoupling ix iy σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b; unfold permCoupling; positivity
  · intro a
    unfold permCoupling empDist
    rw [← Finset.sum_div]
    congr 1
    have hnat :
        (∑ b : Fin K, (Finset.univ.filter (fun k : Fin m => ix k = a ∧ iy (σ k) = b)).card) =
          (Finset.univ.filter (fun k : Fin m => ix k = a)).card := by
      have h := Finset.sum_card_fiberwise_eq_card_filter
        (s := Finset.univ.filter (fun k : Fin m => ix k = a))
        (t := (Finset.univ : Finset (Fin K))) (g := fun k => iy (σ k))
      have hcongr : ∀ b : Fin K,
          (Finset.univ.filter (fun k : Fin m => ix k = a ∧ iy (σ k) = b)).card =
            ((Finset.univ.filter (fun k : Fin m => ix k = a)).filter
              (fun k => iy (σ k) = b)).card := by
        intro b; congr 1; ext k; simp
      simp_rw [hcongr]
      simpa using h
    exact_mod_cast hnat
  · intro b
    unfold permCoupling empDist
    rw [← Finset.sum_div]
    congr 1
    have hnat1 :
        (∑ a : Fin K, (Finset.univ.filter (fun k : Fin m => ix k = a ∧ iy (σ k) = b)).card) =
          (Finset.univ.filter (fun k : Fin m => iy (σ k) = b)).card := by
      have h := Finset.sum_card_fiberwise_eq_card_filter
        (s := Finset.univ.filter (fun k : Fin m => iy (σ k) = b))
        (t := (Finset.univ : Finset (Fin K))) (g := ix)
      have hcongr : ∀ a : Fin K,
          (Finset.univ.filter (fun k : Fin m => ix k = a ∧ iy (σ k) = b)).card =
            ((Finset.univ.filter (fun k : Fin m => iy (σ k) = b)).filter
              (fun k => ix k = a)).card := by
        intro a; congr 1; ext k; simp [and_comm]
      simp_rw [hcongr]
      simpa using h
    have hnat2 :
        (Finset.univ.filter (fun k : Fin m => iy (σ k) = b)).card =
          (Finset.univ.filter (fun k : Fin m => iy k = b)).card := by
      refine Finset.card_bij (fun k _ => σ k) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
      · intro k1 _ k2 _ h; exact σ.injective h
      · intro l hl
        refine ⟨σ.symm l, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        simpa using hl
    exact_mod_cast hnat1.trans hnat2

private lemma transportCost_permCoupling {K m : ℕ} (d : Fin K → Fin K → ℝ)
    (ix iy : Fin m → Fin K) (σ : Equiv.Perm (Fin m)) :
    transportCost d (permCoupling ix iy σ) =
      (m : ℝ)⁻¹ * ∑ k : Fin m, d (ix k) (iy (σ k)) := by
  unfold transportCost permCoupling
  have hstep : ∀ a b : Fin K,
      ((Finset.univ.filter (fun k : Fin m => ix k = a ∧ iy (σ k) = b)).card : ℝ) / (m : ℝ) *
          d a b =
        (m : ℝ)⁻¹ *
          ∑ k : Fin m, if ix k = a ∧ iy (σ k) = b then d (ix k) (iy (σ k)) else 0 := by
    intro a b
    have hsum :
        (∑ k : Fin m, if ix k = a ∧ iy (σ k) = b then d (ix k) (iy (σ k)) else 0) =
          ((Finset.univ.filter (fun k : Fin m => ix k = a ∧ iy (σ k) = b)).card : ℝ) * d a b := by
      rw [← Finset.sum_filter]
      calc
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => ix k = a ∧ iy (σ k) = b),
            d (ix k) (iy (σ k))
          = ∑ _k ∈ Finset.univ.filter (fun k : Fin m => ix k = a ∧ iy (σ k) = b), d a b := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rcases (Finset.mem_filter.mp hk).2 with ⟨ha, hb⟩
            rw [ha, hb]
        _ = ((Finset.univ.filter (fun k : Fin m => ix k = a ∧ iy (σ k) = b)).card : ℝ) *
              d a b := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum, div_eq_mul_inv]
    ring
  simp_rw [hstep, ← Finset.mul_sum]
  congr 1
  calc
    ∑ a : Fin K, ∑ b : Fin K,
        ∑ k : Fin m, (if ix k = a ∧ iy (σ k) = b then d (ix k) (iy (σ k)) else 0)
      = ∑ a : Fin K, ∑ k : Fin m,
          ∑ b : Fin K, (if ix k = a ∧ iy (σ k) = b then d (ix k) (iy (σ k)) else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k : Fin m, ∑ a : Fin K,
          ∑ b : Fin K, (if ix k = a ∧ iy (σ k) = b then d (ix k) (iy (σ k)) else 0) :=
        Finset.sum_comm
    _ = ∑ k : Fin m, d (ix k) (iy (σ k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hinner : ∀ a : Fin K,
            (∑ b : Fin K, (if ix k = a ∧ iy (σ k) = b then d (ix k) (iy (σ k)) else 0)) =
              if ix k = a then d (ix k) (iy (σ k)) else 0 := by
          intro a
          by_cases ha : ix k = a
          · simp [ha]
          · simp [ha]
        simp_rw [hinner]
        simp

private lemma cdfL1_empDist_sorted {K m : ℕ} {z : Fin (K + 1) → ℝ} (hz : StrictMono z)
    {ix iy : Fin m → Fin (K + 1)} (hix : Monotone ix) (hiy : Monotone iy) :
    cdfL1Dist z (empDist ix) (empDist iy) = sortedL1Dist z ix iy := by
  unfold cdfL1Dist sortedL1Dist
  have hterm : ∀ k : Fin K,
      |empCDF (empDist ix) k.castSucc - empCDF (empDist iy) k.castSucc| =
        (m : ℝ)⁻¹ *
          ∑ i : Fin m,
            if (ix i ≤ k.castSucc ∧ k.castSucc < iy i) ∨
                (iy i ≤ k.castSucc ∧ k.castSucc < ix i) then (1 : ℝ) else 0 := by
    intro k
    rw [empCDF_empDist, empCDF_empDist, ← sub_div, abs_div,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)), div_eq_mul_inv, mul_comm]
    congr 1
    set A := Finset.univ.filter (fun i : Fin m => ix i ≤ k.castSucc)
    set B := Finset.univ.filter (fun i : Fin m => iy i ≤ k.castSucc)
    have hcomp : A ⊆ B ∨ B ⊆ A := by
      by_cases hAB : A ⊆ B
      · exact Or.inl hAB
      · right
        rw [Finset.subset_iff] at hAB
        push Not at hAB
        obtain ⟨i0, hi0A, hi0B⟩ := hAB
        have hix0 : ix i0 ≤ k.castSucc := (Finset.mem_filter.mp hi0A).2
        have hiy0 : k.castSucc < iy i0 := lt_of_not_ge (by simpa [B] using hi0B)
        intro j hjB
        have hiyj : iy j ≤ k.castSucc := (Finset.mem_filter.mp hjB).2
        have hji0 : j ≤ i0 := by
          by_contra hlt
          have hi0j : i0 ≤ j := le_of_lt (lt_of_not_ge hlt)
          have := hiy hi0j
          exact not_le_of_gt hiy0 (le_trans this hiyj)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_trans (hix hji0) hix0⟩
    rcases hcomp with hAB | hBA
    · have hle : A.card ≤ B.card := Finset.card_le_card hAB
      have hcast_le : (A.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr hle
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcast_le), ← Nat.cast_sub hle,
        ← Finset.card_sdiff_of_subset hAB]
      have hset :
          B \ A = Finset.univ.filter (fun i : Fin m =>
            (ix i ≤ k.castSucc ∧ k.castSucc < iy i) ∨
              (iy i ≤ k.castSucc ∧ k.castSucc < ix i)) := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, A, B, not_le]
        constructor
        · intro h; exact Or.inr h
        · rintro (⟨h1, h2⟩ | h)
          · have hiB : i ∈ B := hAB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
            have : iy i ≤ k.castSucc := (Finset.mem_filter.mp hiB).2
            exact absurd h2 (not_lt.mpr this)
          · exact h
      rw [hset]
      simp [Finset.sum_boole]
    · have hle : B.card ≤ A.card := Finset.card_le_card hBA
      have hcast_le : (B.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr hle
      rw [abs_of_nonneg (sub_nonneg.mpr hcast_le), ← Nat.cast_sub hle,
        ← Finset.card_sdiff_of_subset hBA]
      have hset :
          A \ B = Finset.univ.filter (fun i : Fin m =>
            (ix i ≤ k.castSucc ∧ k.castSucc < iy i) ∨
              (iy i ≤ k.castSucc ∧ k.castSucc < ix i)) := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, A, B, not_le]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨h1, h2⟩)
          · exact h
          · have hiA : i ∈ A := hBA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
            have : ix i ≤ k.castSucc := (Finset.mem_filter.mp hiA).2
            exact absurd h2 (not_lt.mpr this)
      rw [hset]
      simp [Finset.sum_boole]
  calc
    ∑ k : Fin K, |empCDF (empDist ix) k.castSucc - empCDF (empDist iy) k.castSucc| *
        (z k.succ - z k.castSucc)
      = ∑ k : Fin K, (m : ℝ)⁻¹ *
          (∑ i : Fin m,
            if (ix i ≤ k.castSucc ∧ k.castSucc < iy i) ∨
                (iy i ≤ k.castSucc ∧ k.castSucc < ix i) then z k.succ - z k.castSucc else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hterm k, mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    _ = (m : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin m,
          if (ix i ≤ k.castSucc ∧ k.castSucc < iy i) ∨
              (iy i ≤ k.castSucc ∧ k.castSucc < ix i) then z k.succ - z k.castSucc else 0 := by
        rw [← Finset.mul_sum]
    _ = (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k : Fin K,
          if (ix i ≤ k.castSucc ∧ k.castSucc < iy i) ∨
              (iy i ≤ k.castSucc ∧ k.castSucc < ix i) then z k.succ - z k.castSucc else 0 := by
        rw [Finset.sum_comm]
    _ = (m : ℝ)⁻¹ * ∑ i : Fin m, |z (ix i) - z (iy i)| := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases le_total (ix i) (iy i) with hxy | hyx
        · have hcond : ∀ k : Fin K,
              ((ix i ≤ k.castSucc ∧ k.castSucc < iy i) ∨
                (iy i ≤ k.castSucc ∧ k.castSucc < ix i)) ↔
                (ix i ≤ k.castSucc ∧ k.castSucc < iy i) := by
            intro k
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact h
              · exact absurd (le_trans hxy h1) (not_le.mpr h2)
            · exact Or.inl
          simp_rw [hcond]
          rw [fin_telescope_interval z hxy, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (hz.monotone hxy))]
        · have hcond : ∀ k : Fin K,
              ((ix i ≤ k.castSucc ∧ k.castSucc < iy i) ∨
                (iy i ≤ k.castSucc ∧ k.castSucc < ix i)) ↔
                (iy i ≤ k.castSucc ∧ k.castSucc < ix i) := by
            intro k
            constructor
            · rintro (⟨h1, h2⟩ | h)
              · exact absurd (le_trans hyx h1) (not_le.mpr h2)
              · exact h
            · exact Or.inr
          simp_rw [hcond]
          rw [fin_telescope_interval z hyx, abs_of_nonneg (sub_nonneg.mpr (hz.monotone hyx))]

private lemma euclidDistSq_nonneg {m : ℕ} (u v : Fin m → ℝ) :
    0 ≤ euclidDistSq u v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma euclidDist_nonneg {m : ℕ} (u v : Fin m → ℝ) :
    0 ≤ euclidDist u v :=
  Real.sqrt_nonneg _

private lemma euclidDist_sq {m : ℕ} (u v : Fin m → ℝ) :
    (euclidDist u v) ^ 2 = euclidDistSq u v :=
  Real.sq_sqrt (euclidDistSq_nonneg u v)

private lemma euclidDist_self {m : ℕ} (u : Fin m → ℝ) :
    euclidDist u u = 0 := by
  simp [euclidDist, euclidDistSq]

private lemma euclidDist_symm {m : ℕ} (u v : Fin m → ℝ) :
    euclidDist u v = euclidDist v u := by
  unfold euclidDist euclidDistSq
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

private lemma euclidDist_triangle {m : ℕ} (u v w : Fin m → ℝ) :
    euclidDist u w ≤ euclidDist u v + euclidDist v w := by
  have hsum_nonneg : 0 ≤ euclidDist u v + euclidDist v w :=
    add_nonneg (euclidDist_nonneg u v) (euclidDist_nonneg v w)
  rw [← Real.sqrt_sq hsum_nonneg]
  apply Real.sqrt_le_sqrt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun r => u r - v r) (fun r => v r - w r)
  have hprod :
      ∑ r : Fin m, (u r - v r) * (v r - w r) ≤ euclidDist u v * euclidDist v w := by
    have hprod_nn : 0 ≤ euclidDist u v * euclidDist v w :=
      mul_nonneg (euclidDist_nonneg u v) (euclidDist_nonneg v w)
    have hsq :
        (∑ r : Fin m, (u r - v r) * (v r - w r)) ^ 2 ≤ (euclidDist u v * euclidDist v w) ^ 2 := by
      rw [mul_pow, euclidDist_sq, euclidDist_sq]
      exact hcs
    exact le_of_sq_le_sq hsq hprod_nn
  have hexp :
      euclidDistSq u w =
        euclidDistSq u v + euclidDistSq v w + 2 * ∑ r : Fin m, (u r - v r) * (v r - w r) := by
    unfold euclidDistSq
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hexp, add_sq, euclidDist_sq, euclidDist_sq]
  linarith

private lemma sampleMean_affine {N : ℕ} (hN : 0 < N) (a b : ℝ) (x : Fin N → ℝ) :
    sampleMean (fun i => a * x i + b) = a * sampleMean x + b := by
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
  unfold sampleMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

private lemma sampleCov_affine {N : ℕ} (hN : 0 < N) (a b c d : ℝ) (x y : Fin N → ℝ) :
    sampleCov (fun i => a * x i + b) (fun i => c * y i + d) = a * c * sampleCov x y := by
  unfold sampleCov
  rw [sampleMean_affine hN a b x, sampleMean_affine hN c d y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma sampleCov_self_nonneg {N : ℕ} (x : Fin N → ℝ) :
    0 ≤ sampleCov x x := by
  unfold sampleCov
  refine Finset.sum_nonneg fun i _ => ?_
  have h : (x i - sampleMean x) * (x i - sampleMean x) = (x i - sampleMean x) ^ 2 := by ring
  rw [h]
  exact sq_nonneg _

/-! ### Theorem Suite 1: Kantorovich-Rubinstein Duality, Complementary Slackness & Erratum 1 -/

/-- **Suite 1 (`Eqs. 1-2`; `apssamp.tex` lines 144-150)**:
    Proves the discrete/empirical Kantorovich-Rubinstein optimal transport duality foundations:
    1. Universal weak duality `E_mu[f] - E_nu[f] <= sum_{a,b} gamma_{ab} d(a, b)` for all finite
       metric spaces, distributions `mu, nu`, couplings `gamma`, and 1-Lipschitz critics `f`.
    2. Exact complementary slackness characterization: `dualObj = transportCost` iff
       `f(a) - f(b) = d(a, b)` on every pair `(a, b)` with positive transported mass `gamma(a, b) > 0`,
       and any such primal-dual pair is simultaneously primal-optimal and dual-optimal.
    3. Universal nonemptiness of the coupling polytope via the product coupling `mu * nu`.
    4. Exact Dirac point-mass transport identity `W_1(delta_a, delta_b) = d(a, b)`.
    5. Diameter upper bound on both primal transport cost and dual `W_1`.
    6. **Verbatim Erratum 1 (`apssamp.tex` line 145)**: Eq. (1) prints `||f||_{L <= 1}` instead of
       `||f||_L <= 1`; removing the 1-Lipschitz constraint causes `sup_f (E_mu[f] - E_nu[f])` to
       diverge to `+infty` for every distinct pair `mu != nu`. -/
theorem solution_kantorovich_rubinstein_duality_and_erratum1 :
    (∀ {K : ℕ} (M : FiniteMetric K) (μ ν : Fin K → ℝ) (γ : Fin K → Fin K → ℝ) (f : Fin K → ℝ),
      isCoupling μ ν γ → isOneLip M.d f → dualObj μ ν f ≤ transportCost M.d γ) ∧
    (∀ {K : ℕ} (M : FiniteMetric K) (μ ν : Fin K → ℝ) (γ : Fin K → Fin K → ℝ) (f : Fin K → ℝ),
      isProbDist μ → isProbDist ν → isCoupling μ ν γ → isOneLip M.d f →
      (dualObj μ ν f = transportCost M.d γ ↔
        ∀ a b : Fin K, 0 < γ a b → f a - f b = M.d a b) ∧
      (dualObj μ ν f = transportCost M.d γ →
        w1Dual M μ ν = transportCost M.d γ ∧
        (∀ γ' : Fin K → Fin K → ℝ, isCoupling μ ν γ' →
          transportCost M.d γ ≤ transportCost M.d γ') ∧
        (∀ f' : Fin K → ℝ, isOneLip M.d f' → dualObj μ ν f' ≤ dualObj μ ν f))) ∧
    (∀ {K : ℕ} (μ ν : Fin K → ℝ), isProbDist μ → isProbDist ν →
      isCoupling μ ν (prodCoupling μ ν)) ∧
    (∀ {K : ℕ} (M : FiniteMetric K) (a0 b0 : Fin K),
      w1Dual M (diracDist a0) (diracDist b0) = M.d a0 b0) ∧
    (∀ {K : ℕ} (M : FiniteMetric K) (μ ν : Fin K → ℝ) (D : ℝ),
      isProbDist μ → isProbDist ν → (∀ a b : Fin K, M.d a b ≤ D) →
      w1Dual M μ ν ≤ D ∧
        ∀ γ : Fin K → Fin K → ℝ, isCoupling μ ν γ → transportCost M.d γ ≤ D) ∧
    (∀ {K : ℕ} (μ ν : Fin K → ℝ), μ ≠ ν →
      ∀ B : ℝ, ∃ f : Fin K → ℝ, B < dualObj μ ν f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K M μ ν γ f hγ hf
    exact kr_weak_duality hγ hf
  · intro K M μ ν γ f hμ hν hγ hf
    have hgap :
        transportCost M.d γ - dualObj μ ν f =
          ∑ a : Fin K, ∑ b : Fin K, γ a b * (M.d a b - (f a - f b)) := by
      rw [dualObj_eq_coupling_sum hγ f]
      unfold transportCost
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    have hnn : ∀ a b : Fin K, 0 ≤ γ a b * (M.d a b - (f a - f b)) := by
      intro a b
      have h1 : 0 ≤ M.d a b - (f a - f b) :=
        sub_nonneg.mpr (le_trans (le_abs_self _) (hf a b))
      exact mul_nonneg (hγ.1 a b) h1
    constructor
    · constructor
      · intro heq a b hpos
        have hzero :
            ∑ x : Fin K, ∑ y : Fin K, γ x y * (M.d x y - (f x - f y)) = 0 := by
          linarith [hgap]
        have hrow : ∑ y : Fin K, γ a y * (M.d a y - (f a - f y)) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
            Finset.sum_nonneg fun y _ => hnn x y).mp hzero a (Finset.mem_univ a)
        have hterm : γ a b * (M.d a b - (f a - f b)) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hnn a y).mp hrow b (Finset.mem_univ b)
        rcases mul_eq_zero.mp hterm with h0 | h1
        · linarith
        · linarith
      · intro hcs
        have hzero :
            ∑ a : Fin K, ∑ b : Fin K, γ a b * (M.d a b - (f a - f b)) = 0 := by
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          rcases eq_or_lt_of_le (hγ.1 a b) with h0 | hpos
          · rw [← h0, zero_mul]
          · rw [hcs a b hpos, sub_self, mul_zero]
        linarith [hgap]
    · intro heq
      have hw1 : w1Dual M μ ν = transportCost M.d γ :=
        le_antisymm (w1Dual_le_transportCost M hγ) (heq ▸ dualObj_le_w1Dual M hμ hν hf)
      refine ⟨hw1, ?_, ?_⟩
      · intro γ' hγ'
        rw [← heq]
        exact kr_weak_duality hγ' hf
      · intro f' hf'
        rw [heq]
        exact kr_weak_duality hγ hf'
  · intro K μ ν hμ hν
    exact prodCoupling_isCoupling hμ hν
  · intro K M a0 b0
    exact w1Dual_dirac_eq M a0 b0
  · intro K M μ ν D hμ hν hD
    have hcost_le : ∀ γ : Fin K → Fin K → ℝ, isCoupling μ ν γ → transportCost M.d γ ≤ D := by
      intro γ hγ
      unfold transportCost
      calc
        ∑ a : Fin K, ∑ b : Fin K, γ a b * M.d a b
          ≤ ∑ a : Fin K, ∑ b : Fin K, γ a b * D :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left (hD a b) (hγ.1 a b)
        _ = (∑ a : Fin K, ∑ b : Fin K, γ a b) * D := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
        _ = (∑ a : Fin K, μ a) * D := by
            congr 1
            refine Finset.sum_congr rfl fun a _ => hγ.2.1 a
        _ = D := by rw [hμ.2, one_mul]
    exact ⟨le_trans (w1Dual_le_transportCost M (prodCoupling_isCoupling hμ hν))
      (hcost_le _ (prodCoupling_isCoupling hμ hν)), hcost_le⟩
  · intro K μ ν hne B
    have hex : ∃ a0 : Fin K, μ a0 ≠ ν a0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨a0, ha0⟩ := hex
    set S : ℝ := ∑ a : Fin K, (μ a - ν a) ^ 2
    have hS_pos : 0 < S :=
      Finset.sum_pos' (fun a _ => sq_nonneg _)
        ⟨a0, Finset.mem_univ a0, sq_pos_of_ne_zero (sub_ne_zero.mpr ha0)⟩
    set lam : ℝ := (max B 0 + 1) / S
    refine ⟨fun a => lam * (μ a - ν a), ?_⟩
    have hval : dualObj μ ν (fun a => lam * (μ a - ν a)) = lam * S := by
      unfold dualObj expVal
      dsimp [S]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hval]
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    have hcancel : lam * S = max B 0 + 1 := by
      dsimp [lam]; field_simp [hS_ne]
    rw [hcancel]
    linarith [le_max_left B 0]

/-! ### Theorem Suite 2: Metric Axioms & 1D Closed-Form Wasserstein-1 Equivalence -/

/-- **Suite 2 (`Eq. 1`; `sec:result2`)**:
    Proves all four metric axioms of `w1Dual M` on empirical MD conformational distributions over
    any finite metric space `(Fin K, M.d)`, together with the exact 1D closed-form equivalences:
    1. Nonnegativity `0 <= W_1(mu, nu)`.
    2. Reflexivity and identity of indiscernibles `W_1(mu, nu) = 0 <-> mu = nu`.
    3. Symmetry `W_1(mu, nu) = W_1(nu, mu)`.
    4. Triangle inequality `W_1(mu, rho) <= W_1(mu, nu) + W_1(nu, rho)`.
    5. Exact 1D CDF `L^1` integral equality `W_1(mu, nu) = sum_k |F_mu(k) - F_nu(k)| (z_{k+1} - z_k)`
       for every strictly increasing grid `z : Fin (K + 1) -> R`.
    6. Exact 1D sorted-sample `L^1` equality `W_1(empDist ix, empDist iy) = (1/m) sum_k |z(ix k) - z(iy k)|`
       and optimality of monotone matching over every permutation `sigma : Equiv.Perm (Fin m)`.
    7. Exact first-order stochastic-dominance collapse `W_1(mu, nu) = E_mu[z] - E_nu[z]`. -/
theorem solution_wasserstein1_metric_axioms_and_1d_closed_form :
    (∀ {K : ℕ} (M : FiniteMetric K) (μ ν : Fin K → ℝ),
      isProbDist μ → isProbDist ν → 0 ≤ w1Dual M μ ν) ∧
    (∀ {K : ℕ} (M : FiniteMetric K) (μ ν : Fin K → ℝ),
      isProbDist μ → isProbDist ν → (w1Dual M μ ν = 0 ↔ μ = ν)) ∧
    (∀ {K : ℕ} (M : FiniteMetric K) (μ ν : Fin K → ℝ),
      w1Dual M μ ν = w1Dual M ν μ) ∧
    (∀ {K : ℕ} (M : FiniteMetric K) (μ ν ρ : Fin K → ℝ),
      isProbDist μ → isProbDist ν → isProbDist ρ →
      w1Dual M μ ρ ≤ w1Dual M μ ν + w1Dual M ν ρ) ∧
    (∀ {K : ℕ} (z : Fin (K + 1) → ℝ) (hz : StrictMono z) (μ ν : Fin (K + 1) → ℝ),
      isProbDist μ → isProbDist ν →
      w1Dual (lineMetric z hz) μ ν = cdfL1Dist z μ ν) ∧
    (∀ {K m : ℕ}, 0 < m → ∀ (z : Fin (K + 1) → ℝ) (hz : StrictMono z)
      (ix iy : Fin m → Fin (K + 1)), Monotone ix → Monotone iy →
      w1Dual (lineMetric z hz) (empDist ix) (empDist iy) = sortedL1Dist z ix iy ∧
      ∀ σ : Equiv.Perm (Fin m),
        sortedL1Dist z ix iy ≤ sortedL1Dist z ix (iy ∘ σ)) ∧
    (∀ {K : ℕ} (z : Fin (K + 1) → ℝ) (hz : StrictMono z) (μ ν : Fin (K + 1) → ℝ),
      isProbDist μ → isProbDist ν → (∀ k : Fin (K + 1), empCDF μ k ≤ empCDF ν k) →
      w1Dual (lineMetric z hz) μ ν = expVal μ z - expVal ν z) := by
  have hnonneg : ∀ {K : ℕ} (M : FiniteMetric K) (μ ν : Fin K → ℝ),
      isProbDist μ → isProbDist ν → 0 ≤ w1Dual M μ ν := by
    intro K M μ ν hμ hν
    have h0 : dualObj μ ν (fun _ => 0) = 0 := by simp [dualObj, expVal]
    have hlip : isOneLip M.d (fun _ => 0) := fun a b => by simp [M.d_nonneg a b]
    rw [← h0]
    exact dualObj_le_w1Dual M hμ hν hlip
  refine ⟨hnonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K M μ ν hμ hν
    constructor
    · intro hw0
      by_contra hne
      have hex : ∃ a0 : Fin K, μ a0 ≠ ν a0 := by
        by_contra h
        push Not at h
        exact hne (funext h)
      obtain ⟨a0, ha0⟩ := hex
      set T : Finset (Fin K) := Finset.univ.erase a0
      by_cases hT : T.Nonempty
      · set ε : ℝ := T.inf' hT (fun b => M.d a0 b)
        have hε_pos : 0 < ε := by
          rw [Finset.lt_inf'_iff]
          intro b hb
          have hba : b ≠ a0 := (Finset.mem_erase.mp hb).1
          have hne0 : M.d a0 b ≠ 0 := fun h => hba (M.d_eq_zero a0 b h).symm
          exact lt_of_le_of_ne (M.d_nonneg a0 b) hne0.symm
        have hε_le : ∀ b : Fin K, b ≠ a0 → ε ≤ M.d a0 b := fun b hb =>
          Finset.inf'_le (fun x => M.d a0 x) (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
        set sgn : ℝ := if ν a0 < μ a0 then 1 else -1
        let f : Fin K → ℝ := fun x => if x = a0 then sgn * ε else 0
        have hf : isOneLip M.d f := by
          intro a b
          dsimp [f]
          have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
          by_cases ha : a = a0
          · by_cases hb : b = a0
            · subst ha hb; simp [M.d_nonneg]
            · subst ha
              rw [if_pos rfl, if_neg hb, sub_zero, abs_mul, hsgn_abs, one_mul,
                abs_of_pos hε_pos]
              exact hε_le b hb
          · by_cases hb : b = a0
            · subst hb
              rw [if_neg ha, if_pos rfl, zero_sub, abs_neg, abs_mul, hsgn_abs, one_mul,
                abs_of_pos hε_pos, M.d_symm]
              exact hε_le a ha
            · simp [ha, hb, M.d_nonneg]
        have hval : dualObj μ ν f = ε * |μ a0 - ν a0| := by
          unfold dualObj expVal
          have h1 : ∑ a : Fin K, μ a * f a = μ a0 * (sgn * ε) := by
            have : ∀ a : Fin K, μ a * f a = if a = a0 then μ a0 * (sgn * ε) else 0 := by
              intro a; dsimp [f]; split_ifs with h <;> simp [h]
            simp [this]
          have h2 : ∑ a : Fin K, ν a * f a = ν a0 * (sgn * ε) := by
            have : ∀ a : Fin K, ν a * f a = if a = a0 then ν a0 * (sgn * ε) else 0 := by
              intro a; dsimp [f]; split_ifs with h <;> simp [h]
            simp [this]
          rw [h1, h2]
          dsimp [sgn]
          by_cases hlt : ν a0 < μ a0
          · rw [if_pos hlt, abs_of_pos (sub_pos.mpr hlt)]; ring
          · have hgt : μ a0 < ν a0 := lt_of_le_of_ne (not_lt.mp hlt) ha0
            rw [if_neg hlt, abs_of_neg (sub_neg.mpr hgt)]; ring
        have hpos : 0 < dualObj μ ν f := by
          rw [hval]
          exact mul_pos hε_pos (abs_pos.mpr (sub_ne_zero.mpr ha0))
        have hle := dualObj_le_w1Dual M hμ hν hf
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        have hall : ∀ a : Fin K, a = a0 := by
          intro a
          by_contra hne_a
          have hmem : a ∈ T := Finset.mem_erase.mpr ⟨hne_a, Finset.mem_univ a⟩
          rw [hT] at hmem
          exact Finset.notMem_empty a hmem
        have hμ1 : μ a0 = 1 := by
          have := hμ.2
          have hsum : ∑ a : Fin K, μ a = μ a0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0), show Finset.univ.erase a0 = ∅ from hT]
            simp
          linarith
        have hν1 : ν a0 = 1 := by
          have := hν.2
          have hsum : ∑ a : Fin K, ν a = ν a0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0), show Finset.univ.erase a0 = ∅ from hT]
            simp
          linarith
        exact ha0 (hμ1.trans hν1.symm)
    · rintro rfl
      refine le_antisymm ?_ (hnonneg M μ μ hμ hμ)
      unfold w1Dual
      refine csSup_le (w1Dual_set_nonempty M μ μ) ?_
      rintro r ⟨f, _, rfl⟩
      simp [dualObj]
  · intro K M μ ν
    unfold w1Dual
    congr 1
    ext r
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨fun x => -f x, ?_, ?_⟩
      · intro a b
        have h : |-f a - -f b| = |f a - f b| := by
          rw [show -f a - -f b = -(f a - f b) by ring, abs_neg]
        rw [h]; exact hf a b
      · unfold dualObj expVal
        simp only [mul_neg, Finset.sum_neg_distrib]
        ring
    · rintro ⟨f, hf, rfl⟩
      refine ⟨fun x => -f x, ?_, ?_⟩
      · intro a b
        have h : |-f a - -f b| = |f a - f b| := by
          rw [show -f a - -f b = -(f a - f b) by ring, abs_neg]
        rw [h]; exact hf a b
      · unfold dualObj expVal
        simp only [mul_neg, Finset.sum_neg_distrib]
        ring
  · intro K M μ ν ρ hμ hν hρ
    unfold w1Dual
    refine csSup_le (w1Dual_set_nonempty M μ ρ) ?_
    rintro r ⟨f, hf, rfl⟩
    have hsplit : dualObj μ ρ f = dualObj μ ν f + dualObj ν ρ f := by
      unfold dualObj; ring
    rw [hsplit]
    exact add_le_add (dualObj_le_w1Dual M hμ hν hf) (dualObj_le_w1Dual M hν hρ hf)
  · intro K z hz μ ν hμ hν
    exact w1Dual_lineMetric_eq_cdfL1 hz hμ hν
  · intro K m hm z hz ix iy hix hiy
    have hμ := empDist_isProbDist hm ix
    have hν := empDist_isProbDist hm iy
    have heq : w1Dual (lineMetric z hz) (empDist ix) (empDist iy) = sortedL1Dist z ix iy := by
      rw [w1Dual_lineMetric_eq_cdfL1 hz hμ hν, cdfL1_empDist_sorted hz hix hiy]
    refine ⟨heq, ?_⟩
    intro σ
    rw [← heq]
    have hle := w1Dual_le_transportCost (lineMetric z hz) (permCoupling_isCoupling ix iy σ)
    rw [transportCost_permCoupling] at hle
    exact hle
  · intro K z hz μ ν hμ hν hdom
    rw [w1Dual_lineMetric_eq_cdfL1 hz hμ hν]
    have habel := abel_summation_1d hμ.2 hν.2 z
    unfold dualObj at habel
    rw [habel]
    unfold cdfL1Dist
    refine Finset.sum_congr rfl fun k _ => ?_
    have hle : empCDF μ k.castSucc ≤ empCDF ν k.castSucc := hdom k.castSucc
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    ring

/-! ### Theorem Suite 3: Local Conformational Score `g(x_i)` & Verbatim Errata 3-4 -/

/-- **Suite 3 (`Eqs. 4-5`; `apssamp.tex` lines 164-175)**:
    Proves the algebraic structure of the local conformational difference score `g(x_i)` and
    proves **Verbatim Errata 3 & 4** directly against `apssamp.tex`:
    1. Exact simplification `localScore nu f x = f x - E_nu[f]`.
    2. Exact additive-shift invariance (`f |-> f + c`) of `localScore`, `dualObj`, and `isOneLip`.
    3. Exact linear scaling and antisymmetric system-swap identity.
    4. Exact repaired Eq. (5) decomposition `E_{x ~ mu}[g(x)] = E_mu[f] - E_nu[f]`.
    5. **Verbatim Erratum 3 (Eq. 5 `\label{w-gx}`)**: integrating `g` over the reference ensemble
       `nu` (`verbatimEq5Wrong`) equals `0` identically for EVERY `nu` and `f`, contradicting
       `W_1(mu, nu) > 0` whenever `mu != nu`; holding `x_i'` free (`verbatimEq5Free`) returns
       the single-point score `g(x_i')`; and even repaired Eq. (5) is NOT equivalent to Eq. (4).
    6. **Verbatim Erratum 4 (Eq. 4 & line 174)**: on the 4-state bimodal ensemble `erratum4Mu,
       erratum4Nu` (`W_1 = 1`), EVERY critic `erratum4Critic t` (`t in [-8, 8]`) is an exact
       1-Lipschitz Kantorovich-Rubinstein maximizer, yet `g_t(0) = 1 - t/2` and `g_t(2) = 1 + t/2`
       invert ranking from `(5, -3)` at `t = -8` to `(-3, 5)` at `t = +8`; furthermore, for
       nonlinear 1-Lipschitz `f(x) = |x|`, `f(E_nu[x']) = 0 != 1 = E_nu[f(x')]` (line 174 gap). -/
theorem solution_local_contribution_g_invariance_and_errata3_4 :
    (∀ {K : ℕ} (ν f : Fin K → ℝ), isProbDist ν →
      ∀ x : Fin K, localScore ν f x = f x - expVal ν f) ∧
    (∀ {K : ℕ} (d : Fin K → Fin K → ℝ) (μ ν f : Fin K → ℝ) (c : ℝ),
      isProbDist μ → isProbDist ν →
      (∀ x : Fin K, localScore ν (fun y => f y + c) x = localScore ν f x) ∧
      dualObj μ ν (fun y => f y + c) = dualObj μ ν f ∧
      (isOneLip d (fun y => f y + c) ↔ isOneLip d f)) ∧
    (∀ {K : ℕ} (μ ν f : Fin K → ℝ) (α : ℝ),
      isProbDist μ → isProbDist ν →
      (∀ x : Fin K, localScore ν (fun y => α * f y) x = α * localScore ν f x) ∧
      repairedEq5 μ ν f = dualObj μ ν f ∧
      repairedEq5 ν μ (fun y => -f y) = dualObj μ ν f) ∧
    (∀ {K : ℕ} (M : FiniteMetric K) (μ ν f : Fin K → ℝ),
      isProbDist μ → isProbDist ν →
      verbatimEq5Wrong ν f = 0 ∧
      (μ ≠ ν → verbatimEq5Wrong ν f < w1Dual M μ ν) ∧
      (∀ x : Fin K, verbatimEq5Free ν f x = localScore ν f x) ∧
      expVal μ (fun _ => dualObj μ ν f) = dualObj μ ν f) ∧
    (w1Dual (lineMetric erratum4Grid erratum4Grid_strictMono) erratum4Mu erratum4Nu = 1 ∧
      ∀ t : ℝ, -8 ≤ t → t ≤ 8 →
        isOneLip (lineMetric erratum4Grid erratum4Grid_strictMono).d (erratum4Critic t) ∧
        dualObj erratum4Mu erratum4Nu (erratum4Critic t) = 1 ∧
        repairedEq5 erratum4Mu erratum4Nu (erratum4Critic t) = 1 ∧
        localScore erratum4Nu (erratum4Critic t) 0 = 1 - t / 2 ∧
        localScore erratum4Nu (erratum4Critic t) 2 = 1 + t / 2) ∧
    (localScore erratum4Nu (erratum4Critic (-8)) 0 = 5 ∧
      localScore erratum4Nu (erratum4Critic (-8)) 2 = -3 ∧
      localScore erratum4Nu (erratum4Critic 0) 0 = 1 ∧
      localScore erratum4Nu (erratum4Critic 0) 2 = 1 ∧
      localScore erratum4Nu (erratum4Critic 8) 0 = -3 ∧
      localScore erratum4Nu (erratum4Critic 8) 2 = 5) ∧
    (|expVal erratum4Line174Nu erratum4Line174Pos| = 0 ∧
      expVal erratum4Line174Nu (fun k => |erratum4Line174Pos k|) = 1 ∧
      |expVal erratum4Line174Nu erratum4Line174Pos| ≠
        expVal erratum4Line174Nu (fun k => |erratum4Line174Pos k|)) := by
  have hloc : ∀ {K : ℕ} (ν f : Fin K → ℝ), isProbDist ν →
      ∀ x : Fin K, localScore ν f x = f x - expVal ν f := by
    intro K ν f hν x
    unfold localScore expVal
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hν.2, one_mul]
  have hrep : ∀ {K : ℕ} (μ ν f : Fin K → ℝ), isProbDist μ → isProbDist ν →
      repairedEq5 μ ν f = dualObj μ ν f := by
    intro K μ ν f hμ hν
    unfold repairedEq5 dualObj expVal
    simp_rw [hloc ν f hν, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.2, one_mul]
    rfl
  have he4_lip : ∀ t : ℝ, -8 ≤ t → t ≤ 8 →
      isOneLip (lineMetric erratum4Grid erratum4Grid_strictMono).d (erratum4Critic t) := by
    intro t ht1 ht2 a b
    dsimp [lineMetric]
    fin_cases a <;> fin_cases b <;>
      (simp [erratum4Grid, erratum4Critic]
       try norm_num
       try (rw [abs_le]; constructor <;> linarith))
  have he4_dual : ∀ t : ℝ, dualObj erratum4Mu erratum4Nu (erratum4Critic t) = 1 := by
    intro t
    unfold dualObj expVal
    simp [erratum4Mu, erratum4Nu, erratum4Critic, Fin.sum_univ_four]
    ring
  have he4_w1 : w1Dual (lineMetric erratum4Grid erratum4Grid_strictMono) erratum4Mu erratum4Nu = 1 := by
    have hμ := nonvacuous.1
    have hν := nonvacuous.2.1
    have hγ := nonvacuous.2.2.1
    have hcost : transportCost (lineMetric erratum4Grid erratum4Grid_strictMono).d erratum4Coupling = 1 := by
      unfold transportCost erratum4Coupling lineMetric
      simp [erratum4Grid, Fin.sum_univ_four]
      norm_num
    have hle : w1Dual (lineMetric erratum4Grid erratum4Grid_strictMono) erratum4Mu erratum4Nu ≤ 1 := by
      rw [← hcost]
      exact w1Dual_le_transportCost _ hγ
    have hge : 1 ≤ w1Dual (lineMetric erratum4Grid erratum4Grid_strictMono) erratum4Mu erratum4Nu := by
      rw [← he4_dual 0]
      exact dualObj_le_w1Dual _ hμ hν (he4_lip 0 (by norm_num) (by norm_num))
    exact le_antisymm hle hge
  refine ⟨hloc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K d μ ν f c hμ hν
    refine ⟨?_, ?_, ?_⟩
    · intro x
      unfold localScore expVal
      refine Finset.sum_congr rfl fun y _ => by ring
    · unfold dualObj expVal
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        hμ.2, hν.2]
      ring
    · unfold isOneLip
      refine ⟨fun h a b => ?_, fun h a b => ?_⟩
      · have := h a b; rwa [show (f a + c) - (f b + c) = f a - f b by ring] at this
      · rw [show (f a + c) - (f b + c) = f a - f b by ring]; exact h a b
  · intro K μ ν f α hμ hν
    refine ⟨?_, hrep μ ν f hμ hν, ?_⟩
    · intro x
      unfold localScore expVal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    · rw [hrep ν μ (fun y => -f y) hν hμ]
      unfold dualObj expVal
      simp only [mul_neg, Finset.sum_neg_distrib]
      ring
  · intro K M μ ν f hμ hν
    have hwrong : verbatimEq5Wrong ν f = 0 := by
      unfold verbatimEq5Wrong
      have h := hrep ν ν f hν hν
      unfold repairedEq5 dualObj at h
      linarith
    refine ⟨hwrong, ?_, ?_, ?_⟩
    · intro hne
      rw [hwrong]
      have hge := solution_wasserstein1_metric_axioms_and_1d_closed_form.1 M μ ν hμ hν
      have hne0 : w1Dual M μ ν ≠ 0 := fun h0 =>
        hne ((solution_wasserstein1_metric_axioms_and_1d_closed_form.2.1 M μ ν hμ hν).mp h0)
      exact lt_of_le_of_ne hge hne0.symm
    · intro x
      unfold verbatimEq5Free expVal
      rw [← Finset.sum_mul, hν.2, one_mul]
    · unfold expVal
      rw [← Finset.sum_mul, hμ.2, one_mul]
  · refine ⟨he4_w1, ?_⟩
    intro t ht1 ht2
    refine ⟨he4_lip t ht1 ht2, he4_dual t, ?_, ?_, ?_⟩
    · rw [hrep erratum4Mu erratum4Nu (erratum4Critic t) nonvacuous.1 nonvacuous.2.1, he4_dual t]
    · unfold localScore expVal
      simp [erratum4Nu, erratum4Critic, Fin.sum_univ_four]
      ring
    · unfold localScore expVal
      simp [erratum4Nu, erratum4Critic, Fin.sum_univ_four]
      ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (unfold localScore expVal; simp [erratum4Nu, erratum4Critic, Fin.sum_univ_four]; norm_num)
  · refine ⟨?_, ?_, ?_⟩
    · unfold expVal
      simp [erratum4Line174Nu, erratum4Line174Pos, Fin.sum_univ_two]
    · unfold expVal
      simp [erratum4Line174Nu, erratum4Line174Pos, Fin.sum_univ_two]
      norm_num
    · unfold expVal
      simp [erratum4Line174Nu, erratum4Line174Pos, Fin.sum_univ_two]
      norm_num

/-! ### Theorem Suite 4: MDS Stress, Schoenberg Classical MDS Gram & Verbatim Erratum 2 -/

/-- **Suite 4 (`Eq. 3`; `apssamp.tex` lines 156-163)**:
    Proves the exact geometry and spectral characterization of Yasuda et al.'s MDS embedding:
    1. Nonnegativity `0 <= mdsStress W P` and exact zero-stress isometric realizability
       `mdsStress W P = 0 <-> forall i j, W i j = euclidDist (P i) (P j)`.
    2. Metric necessity of zero stress (nonnegativity, zero diagonal, symmetry, triangle inequality)
       and factor-2 double-sum vs. upper-triangle identity for symmetric zero-diagonal `W`.
    3. Exact Euclidean rigid-motion `E(m)` invariance: translations `P_i + t`, reflections `-P_i`,
       and arbitrary orthogonal transformations `Q P_i` (`Q^T Q = I`) leave MDS stress unchanged.
    4. Exact two-way Schoenberg / Classical MDS Gram-matrix characterization:
       - Zero-stress realizability implies `schoenbergGram W = P_c P_c^T` and PSD `z^T G z >= 0`.
       - Conversely, any rank-`m` PSD factorization `schoenbergGram W = X X^T` for symmetric
         nonnegative zero-diagonal `W` yields an exact zero-stress embedding `mdsStress W X = 0`.
    5. Concrete 4-state conformational star-graph `K_{1,3}` non-Euclidean `W_1` counterexample:
       realized as exact `W_1` distances of Dirac ensembles, yet `schoenbergGram starWMat` has
       diagonal entry `-3/16`, eigenvector `(-3, 1, 1, 1)` with negative eigenvalue `-1/4`,
       quadratic form `-3 < 0`, and strictly positive MDS stress `0 < mdsStress starWMat P` in
       EVERY Euclidean dimension `m : N`.
    6. **Verbatim Erratum 2 (`apssamp.tex` lines 160-162)**: triple collision on symbol `n`
       (binding-site residue count `14`/`19`, top system index `p_0,...,p_n` giving `n+1`, and
       embedding dimension `3`, where `3 + 1 = 4 != 11` BRD4 systems and `4 != 14` PTP1B systems). -/
theorem solution_mds_stress_schoenberg_gram_and_erratum2 :
    (∀ {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (P : Fin N → (Fin m → ℝ)),
      0 ≤ mdsStress W P ∧
      (mdsStress W P = 0 ↔ ∀ i j : Fin N, W i j = euclidDist (P i) (P j))) ∧
    (∀ {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (P : Fin N → (Fin m → ℝ)),
      mdsStress W P = 0 →
      (∀ i j, 0 ≤ W i j) ∧ (∀ i, W i i = 0) ∧
      (∀ i j, W i j = W j i) ∧ (∀ i j k, W i k ≤ W i j + W j k)) ∧
    (∀ {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (P : Fin N → (Fin m → ℝ)),
      (∀ i j, W i j = W j i) → (∀ i, W i i = 0) →
      mdsStress W P = 2 * mdsStressUpper W P) ∧
    (∀ {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (P : Fin N → (Fin m → ℝ))
      (t : Fin m → ℝ) (Q : Matrix (Fin m) (Fin m) ℝ),
      Qᵀ * Q = 1 →
      mdsStress W (fun i r => P i r + t r) = mdsStress W P ∧
      mdsStress W (fun i r => -(P i r)) = mdsStress W P ∧
      mdsStress W (fun i => Q.mulVec (P i)) = mdsStress W P) ∧
    (∀ {N m : ℕ}, 0 < N → ∀ (W : Matrix (Fin N) (Fin N) ℝ) (P : Fin N → (Fin m → ℝ)),
      mdsStress W P = 0 →
      (∀ i j : Fin N,
        schoenbergGram W i j = ∑ r : Fin m, centeredCoords P i r * centeredCoords P j r) ∧
      (∀ z : Fin N → ℝ, 0 ≤ quadForm (schoenbergGram W) z)) ∧
    (∀ {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → (Fin m → ℝ)),
      (∀ i j, 0 ≤ W i j) → (∀ i, W i i = 0) → (∀ i j, W i j = W j i) →
      (∀ i j : Fin N, schoenbergGram W i j = ∑ r : Fin m, X i r * X j r) →
      mdsStress W X = 0) ∧
    ((∀ a b : Fin 4, w1Dual starMetric (diracDist a) (diracDist b) = starWMat a b) ∧
      schoenbergGram starWMat 0 0 = -((3 : ℝ) / 16) ∧
      (schoenbergGram starWMat).mulVec starNegEigvec = (-((1 : ℝ) / 4)) • starNegEigvec ∧
      quadForm (schoenbergGram starWMat) starNegEigvec = -3 ∧
      ∀ (m : ℕ) (P : Fin 4 → (Fin m → ℝ)), 0 < mdsStress starWMat P) ∧
    (witnessYasuda2021Stats.mdsEmbedDim + 1 ≠ witnessYasuda2021Stats.brd4TotalSystems ∧
      witnessYasuda2021Stats.mdsEmbedDim + 1 ≠ witnessYasuda2021Stats.ptp1bTotalSystems ∧
      witnessYasuda2021Stats.mdsEmbedDim ≠ witnessYasuda2021Stats.brd4Residues ∧
      witnessYasuda2021Stats.mdsEmbedDim ≠ witnessYasuda2021Stats.ptp1bResidues) := by
  have hstress_basic : ∀ {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (P : Fin N → (Fin m → ℝ)),
      0 ≤ mdsStress W P ∧
      (mdsStress W P = 0 ↔ ∀ i j : Fin N, W i j = euclidDist (P i) (P j)) := by
    intro N m W P
    refine ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
    unfold mdsStress
    constructor
    · intro h0 i j
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _).mp h0 i (Finset.mem_univ i)
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hrow j
        (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro h
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [h i j, sub_self, sq]
      ring
  have hschoen_fwd : ∀ {N m : ℕ}, 0 < N →
      ∀ (W : Matrix (Fin N) (Fin N) ℝ) (P : Fin N → (Fin m → ℝ)),
      mdsStress W P = 0 →
      (∀ i j : Fin N,
        schoenbergGram W i j = ∑ r : Fin m, centeredCoords P i r * centeredCoords P j r) ∧
      (∀ z : Fin N → ℝ, 0 ≤ quadForm (schoenbergGram W) z) := by
    intro N m hN W P h0
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
    have hiso : ∀ i j, W i j = euclidDist (P i) (P j) := (hstress_basic W P).2.mp h0
    let Q := centeredCoords P
    have hsumQ : ∀ r : Fin m, ∑ k : Fin N, Q k r = 0 := by
      intro r
      dsimp [Q, centeredCoords]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hN_ne]
      ring
    have hdiffQ : ∀ i j r, P i r - P j r = Q i r - Q j r := by
      intro i j r; dsimp [Q, centeredCoords]; ring
    have hWsq : ∀ i j, (W i j) ^ 2 =
        (∑ r : Fin m, (Q i r) ^ 2) + (∑ r : Fin m, (Q j r) ^ 2) -
          2 * ∑ r : Fin m, Q i r * Q j r := by
      intro i j
      rw [hiso i j, euclidDist_sq]
      unfold euclidDistSq
      simp_rw [hdiffQ i j]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    set s : Fin N → ℝ := fun i => ∑ r : Fin m, (Q i r) ^ 2
    set sbar : ℝ := (N : ℝ)⁻¹ * ∑ k : Fin N, s k
    have hrow_sum : ∀ i : Fin N, (N : ℝ)⁻¹ * ∑ k : Fin N, (W i k) ^ 2 = s i + sbar := by
      intro i
      have hcross : ∑ k : Fin N, ∑ r : Fin m, Q i r * Q k r = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [← Finset.mul_sum, hsumQ r, mul_zero]
      have hexp : ∑ k : Fin N, (W i k) ^ 2 = (N : ℝ) * s i + ∑ k : Fin N, s k := by
        simp_rw [hWsq i]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero,
          sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hexp]
      dsimp [sbar]
      field_simp [hN_ne]
    have hcol_sum : ∀ j : Fin N, (N : ℝ)⁻¹ * ∑ k : Fin N, (W k j) ^ 2 = sbar + s j := by
      intro j
      have hsym : ∀ k, (W k j) ^ 2 = (W j k) ^ 2 := by
        intro k; rw [hiso k j, hiso j k, euclidDist_symm]
      simp_rw [hsym]
      rw [hrow_sum j]
      ring
    have hgrand : ((N : ℝ)⁻¹) ^ 2 * ∑ k : Fin N, ∑ l : Fin N, (W k l) ^ 2 = 2 * sbar := by
      have h1 : ∑ k : Fin N, (N : ℝ)⁻¹ * ∑ l : Fin N, (W k l) ^ 2 = ∑ k : Fin N, (s k + sbar) :=
        Finset.sum_congr rfl fun k _ => hrow_sum k
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : ((N : ℝ)⁻¹) ^ 2 * ∑ k : Fin N, ∑ l : Fin N, (W k l) ^ 2 =
          (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ k : Fin N, ∑ l : Fin N, (W k l) ^ 2) := by ring
      rw [h2, h1]
      dsimp [sbar]
      field_simp [hN_ne]
      ring
    have hgram : ∀ i j : Fin N,
        schoenbergGram W i j = ∑ r : Fin m, Q i r * Q j r := by
      intro i j
      unfold schoenbergGram
      rw [hWsq i j, hrow_sum i, hcol_sum j, hgrand]
      dsimp [s]
      ring
    refine ⟨hgram, ?_⟩
    intro z
    unfold quadForm
    have hrew :
        ∑ i : Fin N, ∑ j : Fin N, z i * schoenbergGram W i j * z j =
          ∑ r : Fin m, (∑ i : Fin N, z i * Q i r) ^ 2 := by
      simp_rw [hgram]
      calc
        ∑ i : Fin N, ∑ j : Fin N, z i * (∑ r : Fin m, Q i r * Q j r) * z j
          = ∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin m, (z i * Q i r) * (z j * Q j r) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ i : Fin N, ∑ r : Fin m, ∑ j : Fin N, (z i * Q i r) * (z j * Q j r) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ r : Fin m, ∑ i : Fin N, ∑ j : Fin N, (z i * Q i r) * (z j * Q j r) :=
            Finset.sum_comm
        _ = ∑ r : Fin m, (∑ i : Fin N, z i * Q i r) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hrew]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hstress_basic, ?_, ?_, ?_, hschoen_fwd, ?_, ?_, ?_⟩
  · intro N m W P h0
    have hiso := (hstress_basic W P).2.mp h0
    refine ⟨fun i j => hiso i j ▸ euclidDist_nonneg _ _,
      fun i => hiso i i ▸ euclidDist_self _,
      fun i j => by rw [hiso i j, hiso j i, euclidDist_symm],
      fun i j k => by rw [hiso i k, hiso i j, hiso j k]; exact euclidDist_triangle _ _ _⟩
  · intro N m W P hsym hdiag
    unfold mdsStress mdsStressUpper
    have hsplit : ∀ i : Fin N,
        ∑ j : Fin N, (W i j - euclidDist (P i) (P j)) ^ 2 =
          (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            (W i j - euclidDist (P i) (P j)) ^ 2) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i),
            (W i j - euclidDist (P i) (P j)) ^ 2) := by
      intro i
      have hrew :
          ∀ j : Fin N, (W i j - euclidDist (P i) (P j)) ^ 2 =
            (if i < j then (W i j - euclidDist (P i) (P j)) ^ 2 else 0) +
            (if j < i then (W i j - euclidDist (P i) (P j)) ^ 2 else 0) := by
        intro j
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have hnot : ¬(j < i) := not_lt.mpr (le_of_lt hlt)
          simp [hlt, hnot]
        · simp [hdiag i, euclidDist_self]
        · have hnot : ¬(i < j) := not_lt.mpr (le_of_lt hgt)
          simp [hgt, hnot]
      calc
        ∑ j : Fin N, (W i j - euclidDist (P i) (P j)) ^ 2
          = ∑ j : Fin N,
              ((if i < j then (W i j - euclidDist (P i) (P j)) ^ 2 else 0) +
                (if j < i then (W i j - euclidDist (P i) (P j)) ^ 2 else 0)) :=
            Finset.sum_congr rfl fun j _ => hrew j
        _ = (∑ j : Fin N, if i < j then (W i j - euclidDist (P i) (P j)) ^ 2 else 0) +
            (∑ j : Fin N, if j < i then (W i j - euclidDist (P i) (P j)) ^ 2 else 0) :=
            Finset.sum_add_distrib
        _ = _ := by rw [Finset.sum_filter, Finset.sum_filter]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have hlower :
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i),
            (W i j - euclidDist (P i) (P j)) ^ 2) =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            (W i j - euclidDist (P i) (P j)) ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i, euclidDist_symm (P j) (P i)]
    rw [hlower]
    ring
  · intro N m W P t Q hQ
    have htrans : ∀ u v : Fin m → ℝ,
        euclidDist (fun r => u r + t r) (fun r => v r + t r) = euclidDist u v := by
      intro u v
      unfold euclidDist euclidDistSq
      congr 1
      refine Finset.sum_congr rfl fun r _ => by ring
    have hrefl : ∀ u v : Fin m → ℝ,
        euclidDist (fun r => -(u r)) (fun r => -(v r)) = euclidDist u v := by
      intro u v
      unfold euclidDist euclidDistSq
      congr 1
      refine Finset.sum_congr rfl fun r _ => by ring
    have horth : ∀ u v : Fin m → ℝ,
        euclidDist (Q.mulVec u) (Q.mulVec v) = euclidDist u v := by
      intro u v
      unfold euclidDist euclidDistSq
      congr 1
      let w : Fin m → ℝ := fun r => u r - v r
      have hmv : ∀ r : Fin m, Q.mulVec u r - Q.mulVec v r = ∑ a : Fin m, Q r a * w a := by
        intro r
        simp only [Matrix.mulVec, dotProduct, w, mul_sub, Finset.sum_sub_distrib]
      calc
        ∑ r : Fin m, (Q.mulVec u r - Q.mulVec v r) ^ 2
          = ∑ r : Fin m, (∑ a : Fin m, Q r a * w a) * (∑ b : Fin m, Q r b * w b) := by
            refine Finset.sum_congr rfl fun r _ => by rw [hmv r, sq]
        _ = ∑ r : Fin m, ∑ a : Fin m, ∑ b : Fin m, (Qᵀ a r * Q r b) * (w a * w b) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [Matrix.transpose_apply]
            ring
        _ = ∑ a : Fin m, ∑ r : Fin m, ∑ b : Fin m, (Qᵀ a r * Q r b) * (w a * w b) :=
            Finset.sum_comm
        _ = ∑ a : Fin m, ∑ b : Fin m, (∑ r : Fin m, Qᵀ a r * Q r b) * (w a * w b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ a : Fin m, ∑ b : Fin m, ((Qᵀ * Q) a b) * (w a * w b) := rfl
        _ = ∑ a : Fin m, ∑ b : Fin m, ((1 : Matrix (Fin m) (Fin m) ℝ) a b) * (w a * w b) := by
            rw [hQ]
        _ = ∑ a : Fin m, (u a - v a) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [Matrix.one_apply, w, sq]
    refine ⟨?_, ?_, ?_⟩
    · unfold mdsStress
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [htrans]
    · unfold mdsStress
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hrefl]
    · unfold mdsStress
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [horth]
  · intro N m W X hnn hdiag hsym hgram
    rw [(hstress_basic W X).2]
    intro i j
    have hsq : euclidDistSq (X i) (X j) = (W i j) ^ 2 := by
      have hexp :
          euclidDistSq (X i) (X j) =
            schoenbergGram W i i + schoenbergGram W j j - 2 * schoenbergGram W i j := by
        rw [hgram i i, hgram j j, hgram i j]
        unfold euclidDistSq
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hexp]
      unfold schoenbergGram
      have hsym_col : ∀ k : Fin N, (W k j) ^ 2 = (W j k) ^ 2 := fun k => by rw [hsym k j]
      have hsym_col_i : ∀ k : Fin N, (W k i) ^ 2 = (W i k) ^ 2 := fun k => by rw [hsym k i]
      simp_rw [hdiag i, hdiag j, hsym_col, hsym_col_i]
      ring
    unfold euclidDist
    rw [hsq, Real.sqrt_sq (hnn i j)]
  · have hG00 : schoenbergGram starWMat 0 0 = -((3 : ℝ) / 16) := by
      unfold schoenbergGram starWMat starDist
      simp [Fin.sum_univ_four]
      norm_num
    have heig : (schoenbergGram starWMat).mulVec starNegEigvec =
        (-((1 : ℝ) / 4)) • starNegEigvec := by
      ext i
      fin_cases i <;>
        (unfold schoenbergGram starWMat starDist starNegEigvec
         simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
         norm_num)
    have hquad : quadForm (schoenbergGram starWMat) starNegEigvec = -3 := by
      have hmv : quadForm (schoenbergGram starWMat) starNegEigvec =
          ∑ i : Fin 4, starNegEigvec i * ((schoenbergGram starWMat).mulVec starNegEigvec i) := by
        unfold quadForm
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmv, heig]
      simp [starNegEigvec, Fin.sum_univ_four]
      norm_num
    refine ⟨fun a b => w1Dual_dirac_eq starMetric a b, hG00, heig, hquad, ?_⟩
    intro m P
    have hge := (hstress_basic starWMat P).1
    refine lt_of_le_of_ne hge ?_
    intro h0
    have hpsd := (hschoen_fwd (by norm_num : 0 < 4) starWMat P h0.symm).2 starNegEigvec
    linarith [hquad]
  · unfold witnessYasuda2021Stats
    decide

/-! ### Theorem Suite 5: Pearson Correlation Invariance, MDS Reflection & Thermodynamics -/

/-- **Suite 5 (`sec:result3`, Figs. 3(c), 4(c))**:
    Proves the exact statistical and thermodynamic invariances underlying Yasuda et al.'s
    binding-affinity correlation analysis:
    1. Exact Cauchy-Schwarz bound `-1 <= pearsonCorr x y <= 1` for all non-degenerate vectors.
    2. Exact positive affine invariance in BOTH arguments (invariant under unit changes such as
       nm to Angstrom or kcal/mol to kJ/mol, and under positive affine MDS rescaling).
    3. Exact sign-flip antisymmetry under negative scaling in either argument, establishing that
       the MDS reflection symmetry `P |-> -P` negates PC1 and flips `r(PC1, Delta G)` to `-r`.
    4. Exact Gibbs free-energy linearity `Delta G_bind = R T ln K_i = -(R T ln 10) pK_i`,
       proving `r(feat, Delta G_bind) = -r(feat, pK_i)` and magnitude invariance
       `|r(feat, Delta G_bind)| = |r(feat, pK_i)|`.
    5. Exact 1D collinear / stochastic-dominance MDS recovery: when `W_{ij} = |s_i - s_j|` with
       `s_0 <= s_i`, embedding `P_i = (s_i, 0, 0)` achieves zero MDS stress and apo distance
       `W_{0i} = s_i - s_0` has identical Pearson correlation to `s_i`. -/
theorem solution_mds_pc1_pearson_invariance_and_thermodynamics :
    (∀ {N : ℕ} (x y : Fin N → ℝ),
      0 < sampleCov x x → 0 < sampleCov y y →
      -1 ≤ pearsonCorr x y ∧ pearsonCorr x y ≤ 1) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (a b c d : ℝ), 0 < a → 0 < c → ∀ (x y : Fin N → ℝ),
      pearsonCorr (fun i => a * x i + b) (fun i => c * y i + d) = pearsonCorr x y) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (a b : ℝ), a < 0 → ∀ (x y : Fin N → ℝ),
      pearsonCorr (fun i => a * x i + b) y = -pearsonCorr x y ∧
      pearsonCorr x (fun i => a * y i + b) = -pearsonCorr x y) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (x y : Fin N → ℝ),
      pearsonCorr (fun i => -(x i)) y = -pearsonCorr x y) ∧
    (∀ (R T Ki : ℝ), 0 < Ki →
      deltaGBind R T Ki = -(R * T * Real.log 10) * pKiOfKi Ki) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (R T : ℝ), 0 < R → 0 < T →
      ∀ (feat Ki : Fin N → ℝ), (∀ i, 0 < Ki i) →
      pearsonCorr feat (fun i => deltaGBind R T (Ki i)) =
        -pearsonCorr feat (fun i => pKiOfKi (Ki i)) ∧
      |pearsonCorr feat (fun i => deltaGBind R T (Ki i))| =
        |pearsonCorr feat (fun i => pKiOfKi (Ki i))|) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (s y : Fin N → ℝ) (i0 : Fin N), (∀ i, s i0 ≤ s i) →
      mdsStress (fun i j => |s i - s j|) (fun i => ![s i, 0, 0]) = 0 ∧
      pearsonCorr (fun i => |s i0 - s i|) y = pearsonCorr s y) := by
  have hpos_aff : ∀ {N : ℕ}, 0 < N → ∀ (a b c d : ℝ), 0 < a → 0 < c → ∀ (x y : Fin N → ℝ),
      pearsonCorr (fun i => a * x i + b) (fun i => c * y i + d) = pearsonCorr x y := by
    intro N hN a b c d ha hc x y
    unfold pearsonCorr
    rw [sampleCov_affine hN a b c d x y, sampleCov_affine hN a b a b x x,
      sampleCov_affine hN c d c d y y]
    have hprod :
        a * a * sampleCov x x * (c * c * sampleCov y y) =
          (a * c) ^ 2 * (sampleCov x x * sampleCov y y) := by ring
    rw [hprod, Real.sqrt_mul (sq_nonneg (a * c)), Real.sqrt_sq (le_of_lt (mul_pos ha hc))]
    have hac_ne : a * c ≠ 0 := ne_of_gt (mul_pos ha hc)
    rw [mul_div_mul_left _ _ hac_ne]
  have hneg_left : ∀ {N : ℕ}, 0 < N → ∀ (a b : ℝ), a < 0 → ∀ (x y : Fin N → ℝ),
      pearsonCorr (fun i => a * x i + b) y = -pearsonCorr x y := by
    intro N hN a b ha x y
    unfold pearsonCorr
    have hcov1 : sampleCov (fun i => a * x i + b) y = a * sampleCov x y := by
      have h := sampleCov_affine hN a b 1 0 x y
      simpa using h
    have hcov2 : sampleCov (fun i => a * x i + b) (fun i => a * x i + b) =
        (-a) ^ 2 * sampleCov x x := by
      have h := sampleCov_affine hN a b a b x x
      linarith
    rw [hcov1, hcov2]
    have hprod :
        (-a) ^ 2 * sampleCov x x * sampleCov y y =
          (-a) ^ 2 * (sampleCov x x * sampleCov y y) := by ring
    rw [hprod, Real.sqrt_mul (sq_nonneg (-a)), Real.sqrt_sq (le_of_lt (neg_pos.mpr ha))]
    have hna_ne : -a ≠ 0 := ne_of_gt (neg_pos.mpr ha)
    have hrew : a * sampleCov x y = -((-a) * sampleCov x y) := by ring
    rw [hrew, neg_div, mul_div_mul_left _ _ hna_ne]
  have hneg_right : ∀ {N : ℕ}, 0 < N → ∀ (a b : ℝ), a < 0 → ∀ (x y : Fin N → ℝ),
      pearsonCorr x (fun i => a * y i + b) = -pearsonCorr x y := by
    intro N hN a b ha x y
    have hsym : ∀ u v : Fin N → ℝ, pearsonCorr u v = pearsonCorr v u := by
      intro u v
      unfold pearsonCorr sampleCov
      have hc : ∑ i : Fin N, (u i - sampleMean u) * (v i - sampleMean v) =
          ∑ i : Fin N, (v i - sampleMean v) * (u i - sampleMean u) :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hc, mul_comm (∑ i : Fin N, (u i - sampleMean u) * (u i - sampleMean u))]
    rw [hsym, hneg_left hN a b ha y x, hsym]
  have hthermo : ∀ (R T Ki : ℝ), 0 < Ki →
      deltaGBind R T Ki = -(R * T * Real.log 10) * pKiOfKi Ki := by
    intro R T Ki _hKi
    unfold deltaGBind pKiOfKi
    have hlog10 : Real.log 10 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp [hlog10]
  refine ⟨?_, hpos_aff, fun hN a b ha x y => ⟨hneg_left hN a b ha x y, hneg_right hN a b ha x y⟩,
    ?_, hthermo, ?_, ?_⟩
  · intro N x y hvx hvy
    unfold pearsonCorr
    have hden_pos : 0 < Real.sqrt (sampleCov x x * sampleCov y y) :=
      Real.sqrt_pos.mpr (mul_pos hvx hvy)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun i => x i - sampleMean x) (fun i => y i - sampleMean y)
    have hcs' : (sampleCov x y) ^ 2 ≤ (Real.sqrt (sampleCov x x * sampleCov y y)) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt (mul_pos hvx hvy))]
      unfold sampleCov
      simpa [sq] using hcs
    have habs : |sampleCov x y| ≤ Real.sqrt (sampleCov x x * sampleCov y y) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hden_pos)]
      exact Real.sqrt_le_sqrt hcs'
    have hle := (abs_le.mp habs)
    constructor
    · rw [le_div_iff₀ hden_pos]; linarith
    · rw [div_le_iff₀ hden_pos]; linarith
  · intro N hN x y
    have h := hneg_left hN (-1) 0 (by norm_num) x y
    simpa using h
  · intro N hN R T hR hT feat Ki hKi
    have hc_neg : -(R * T * Real.log 10) < 0 := by
      have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
      nlinarith [mul_pos hR hT]
    have hfun : (fun i => deltaGBind R T (Ki i)) =
        fun i => -(R * T * Real.log 10) * pKiOfKi (Ki i) + 0 := by
      ext i; rw [hthermo R T (Ki i) (hKi i), add_zero]
    rw [hfun, hneg_right hN _ 0 hc_neg feat (fun i => pKiOfKi (Ki i))]
    exact ⟨rfl, abs_neg _⟩
  · intro N hN s y i0 hs0
    constructor
    · have h0 := (solution_mds_stress_schoenberg_gram_and_erratum2.1
        (fun i j => |s i - s j|) (fun i => ![s i, 0, 0])).2
      rw [h0]
      intro i j
      unfold euclidDist euclidDistSq
      simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
    · have hfun : (fun i => |s i0 - s i|) = fun i => 1 * s i + (-s i0) := by
        ext i
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hs0 i))]
        ring
      rw [hfun]
      have h := hpos_aff hN 1 (-s i0) 1 0 (by norm_num) (by norm_num) s y
      simpa using h

/-! ### Theorem Suite 6: LDE Kinematics, Residue Decomposition & Activity Ratio -/

/-- **Suite 6 (`sec:result2`, `sec:result4`, Fig. 3(d), Methods)**:
    Proves the kinematic and metric-decomposition foundations of Yasuda et al.'s Local Dynamics
    Ensemble (LDE) workflow:
    1. Exact global translation cancellation of `Delta x_a(k) = x_a(k) - x_a(t_0)`.
    2. Exact residue-wise metric norm equivalence:
       `max_a d_a <= ldeL2Dist <= ldeL1Dist <= sqrt(nRes) * ldeL2Dist`.
    3. Single-residue 1-Lipschitz projection lower bound: any critic 1-Lipschitz in residue `r`
       alone is automatically 1-Lipschitz in the full binding-site LDE (`ldeL2Dist` and
       `ldeL1Dist`), bounding single-residue `W_1` below full binding-site `W_1`.
    4. Active-subset coupling upper bound: if a coupling leaves spectator residues (`r notin S`)
       invariant, full `ldeL1Dist` transport cost reduces exactly to the sum over active residues
       `r in S`.
    5. Fig. 3(d) high/mid/low (5%-90%-5%) trajectory-group mean bracketing and contact
       activity-ratio criterion (`N_contact / N_total > 1/2 <-> 2 N_contact > N_total`). -/
theorem solution_lde_kinematics_displacement_and_residue_decomposition :
    (∀ {nRes T : ℕ} (traj : Fin nRes → Fin T → Fin 3 → ℝ) (v : Fin 3 → ℝ) (t0 : Fin T),
      ldeDisplacement (fun a k c => traj a k c + v c) t0 = ldeDisplacement traj t0) ∧
    (∀ {nRes T : ℕ} (X Y : Fin nRes → Fin T → Fin 3 → ℝ),
      (∀ a : Fin nRes, resTrajDist (X a) (Y a) ≤ ldeL2Dist X Y) ∧
      ldeL2Dist X Y ≤ ldeL1Dist X Y ∧
      ldeL1Dist X Y ≤ Real.sqrt (nRes : ℝ) * ldeL2Dist X Y) ∧
    (∀ {K nRes T : ℕ} (traj : Fin K → Fin nRes → Fin T → Fin 3 → ℝ) (r : Fin nRes)
      (f : Fin K → ℝ),
      isOneLip (fun a b => resTrajDist (traj a r) (traj b r)) f →
      isOneLip (fun a b => ldeL2Dist (traj a) (traj b)) f ∧
      isOneLip (fun a b => ldeL1Dist (traj a) (traj b)) f) ∧
    (∀ {K nRes T : ℕ} (traj : Fin K → Fin nRes → Fin T → Fin 3 → ℝ)
      (γ : Fin K → Fin K → ℝ) (S : Finset (Fin nRes)),
      (∀ a b, 0 ≤ γ a b) →
      (∀ a b, 0 < γ a b → ∀ r : Fin nRes, r ∉ S → traj a r = traj b r) →
      transportCost (fun a b => ldeL1Dist (traj a) (traj b)) γ =
        ∑ r ∈ S, transportCost (fun a b => resTrajDist (traj a r) (traj b r)) γ) ∧
    (∀ (mL mM mH : ℝ), mL < mM → mM < mH →
      mL < groupWeightedMean ((1 : ℝ) / 20) ((9 : ℝ) / 10) ((1 : ℝ) / 20) mH mM mL ∧
      groupWeightedMean ((1 : ℝ) / 20) ((9 : ℝ) / 10) ((1 : ℝ) / 20) mH mM mL < mH ∧
      mH - mM < mH - mL ∧ mM - mL < mH - mL) ∧
    (∀ (nContact nTotal : ℝ), 0 < nTotal → 0 ≤ nContact → nContact ≤ nTotal →
      0 ≤ activityRatio nContact nTotal ∧
      activityRatio nContact nTotal ≤ 1 ∧
      ((1 : ℝ) / 2 < activityRatio nContact nTotal ↔ nTotal < 2 * nContact)) := by
  have hnorm_equiv : ∀ {nRes T : ℕ} (X Y : Fin nRes → Fin T → Fin 3 → ℝ),
      (∀ a : Fin nRes, resTrajDist (X a) (Y a) ≤ ldeL2Dist X Y) ∧
      ldeL2Dist X Y ≤ ldeL1Dist X Y ∧
      ldeL1Dist X Y ≤ Real.sqrt (nRes : ℝ) * ldeL2Dist X Y := by
    intro nRes T X Y
    have hd_nn : ∀ a : Fin nRes, 0 ≤ resTrajDist (X a) (Y a) := fun a => Real.sqrt_nonneg _
    refine ⟨?_, ?_, ?_⟩
    · intro a
      unfold ldeL2Dist
      rw [← Real.sqrt_sq (hd_nn a)]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun b => (resTrajDist (X b) (Y b)) ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ a))
    · unfold ldeL2Dist ldeL1Dist
      have hsum_nn : 0 ≤ ∑ a : Fin nRes, resTrajDist (X a) (Y a) :=
        Finset.sum_nonneg fun a _ => hd_nn a
      rw [← Real.sqrt_sq hsum_nn]
      apply Real.sqrt_le_sqrt
      have hsq : ∑ a : Fin nRes, (resTrajDist (X a) (Y a)) ^ 2 ≤
          (∑ a : Fin nRes, resTrajDist (X a) (Y a)) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        have hle : (resTrajDist (X a) (Y a)) ^ 2 =
            resTrajDist (X a) (Y a) * resTrajDist (X a) (Y a) := sq _
        rw [hle]
        exact Finset.single_le_sum (f := fun b => resTrajDist (X a) (Y a) * resTrajDist (X b) (Y b))
          (fun b _ => mul_nonneg (hd_nn a) (hd_nn b)) (Finset.mem_univ a)
      exact hsq
    · unfold ldeL1Dist ldeL2Dist
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin nRes))
        (fun _ => (1 : ℝ)) (fun a => resTrajDist (X a) (Y a))
      have h1 : ∑ _a : Fin nRes, (1 : ℝ) ^ 2 = (nRes : ℝ) := by simp
      have h2 : ∑ a : Fin nRes, (1 : ℝ) * resTrajDist (X a) (Y a) =
          ∑ a : Fin nRes, resTrajDist (X a) (Y a) := by simp
      rw [h1, h2] at hcs
      have hsum_nn : 0 ≤ ∑ a : Fin nRes, resTrajDist (X a) (Y a) :=
        Finset.sum_nonneg fun a _ => hd_nn a
      rw [← Real.sqrt_sq hsum_nn, ← Real.sqrt_mul (Nat.cast_nonneg nRes)]
      exact Real.sqrt_le_sqrt hcs
  refine ⟨?_, hnorm_equiv, ?_, ?_, ?_, ?_⟩
  · intro nRes T traj v t0
    ext a k c
    unfold ldeDisplacement
    ring
  · intro K nRes T traj r f hf
    refine ⟨fun a b => le_trans (hf a b) ((hnorm_equiv (traj a) (traj b)).1 r),
      fun a b => le_trans (hf a b)
        (le_trans ((hnorm_equiv (traj a) (traj b)).1 r) (hnorm_equiv (traj a) (traj b)).2.1)⟩
  · intro K nRes T traj γ S hγ_nn hspec
    unfold transportCost ldeL1Dist
    have hterm : ∀ a b : Fin K,
        γ a b * (∑ r : Fin nRes, resTrajDist (traj a r) (traj b r)) =
          ∑ r ∈ S, γ a b * resTrajDist (traj a r) (traj b r) := by
      intro a b
      rw [Finset.mul_sum]
      refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
      intro r _ hrS
      rcases eq_or_lt_of_le (hγ_nn a b) with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [hspec a b hpos r hrS]
        have hzero : resTrajDist (traj b r) (traj b r) = 0 := by
          unfold resTrajDist; simp
        rw [hzero, mul_zero]
    simp_rw [hterm]
    calc
      ∑ a : Fin K, ∑ b : Fin K, ∑ r ∈ S, γ a b * resTrajDist (traj a r) (traj b r)
        = ∑ a : Fin K, ∑ r ∈ S, ∑ b : Fin K, γ a b * resTrajDist (traj a r) (traj b r) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ r ∈ S, ∑ a : Fin K, ∑ b : Fin K, γ a b * resTrajDist (traj a r) (traj b r) :=
          Finset.sum_comm
  · intro mL mM mH h1 h2
    unfold groupWeightedMean
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · intro nContact nTotal htot hc0 hcle
    unfold activityRatio
    refine ⟨div_nonneg hc0 (le_of_lt htot), (div_le_one htot).mpr hcle, ?_⟩
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) htot]
    constructor <;> intro h <;> linarith

/-! ### Theorem Suite 7: Concrete BRD4 & PTP1B Witnesses, Published Benchmarks & Audit -/

/-- **Suite 7 (`apssamp.tex` lines 69, 91, 103, 114, 116, 131-140, 151)**:
    Verifies all published BRD4 (PDB:2OSS) and PTP1B (PDB:1OEM) quantitative benchmarks, the
    verbatim line 131 editorial discrepancy (`12` vs `10` holo-PTP1B complexes), and a complete
    4-system BRD4 conformational ensemble witness:
    1. BRD4 arithmetic: `10 + 1 = 11` systems, `11 * 3 * 200 = 6600 ns (6.6 us)`, `14` binding-site
       residues (`6` dynamics-detected loop + `3` direct crystal = `9 <= 14`), LDE tensor
       `14 * 64 * 3 = 2688`, `55` unordered pairs, `r = 0.82` (`r^2 = 1681/2500 > 2/3`).
    2. PTP1B arithmetic: `12 + 2 = 14` systems, `14 * 3 * (200 - 50) = 6300 ns (6.3 us)` analyzed,
       `19` residues, LDE tensor `19 * 64 * 3 = 3648`, `91` unordered pairs, `r = 0.72`
       (`r^2 = 324/625 > 1/2`), `r_BRD4 > r_PTP1B > 7/10`, plus line 131 discrepancy `12 - 10 = 2`.
    3. Concrete 4-system BRD4 conformational witness `(S_0, L_1, L_2, L_3)` on `{0, 1, 2}`:
       exact stochastic dominance gives exact `W_1` matrix `W_{ij} = |s_i - s_j|` for
       `s = (0, 0.5, 1.0, 1.4)`, exact zero-stress 3D MDS embedding, apo-vs-holo hierarchy
       `W_1(S_0, L_3) = 1.4 > W_1(L_1, L_3) = 0.9 > W_1(L_2, L_3) = 0.4`, exact `g(x)` scores
       `(-0.2, +0.8, +1.8)` summing to `1.4` under `S_0` vs `0` under verbatim Eq. (5), and
       exact Pearson correlation `r^2 = 243/244` (`r > 99/100`) with binding affinity `-Delta G`. -/
theorem solution_brd4_ptp1b_witnesses_and_editorial_audit :
    (witnessYasuda2021Stats.brd4Holo + witnessYasuda2021Stats.brd4Apo =
        witnessYasuda2021Stats.brd4TotalSystems ∧
      witnessYasuda2021Stats.brd4TotalSystems * witnessYasuda2021Stats.brd4RunsPerSystem *
        witnessYasuda2021Stats.brd4RunNs = witnessYasuda2021Stats.brd4TotalNs ∧
      witnessYasuda2021Stats.brd4Residues * witnessYasuda2021Stats.ldeNumSteps *
        witnessYasuda2021Stats.coordDim = 2688 ∧
      witnessYasuda2021Stats.brd4DetectedLoopRes + witnessYasuda2021Stats.brd4CrystalDirectRes ≤
        witnessYasuda2021Stats.brd4Residues ∧
      witnessYasuda2021Stats.brd4TotalSystems * (witnessYasuda2021Stats.brd4TotalSystems - 1) / 2 =
        55 ∧
      witnessYasuda2021Stats.brd4PearsonR ^ 2 = (1681 : ℝ) / 2500 ∧
      (2 : ℝ) / 3 < witnessYasuda2021Stats.brd4PearsonR ^ 2) ∧
    (witnessYasuda2021Stats.ptp1bHoloStated + witnessYasuda2021Stats.ptp1bApo =
        witnessYasuda2021Stats.ptp1bTotalSystems ∧
      witnessYasuda2021Stats.ptp1bTotalSystems * witnessYasuda2021Stats.ptp1bRunsPerSystem *
        (witnessYasuda2021Stats.ptp1bRunNs - witnessYasuda2021Stats.ptp1bDiscardNs) =
        witnessYasuda2021Stats.ptp1bAnalyzedNs ∧
      witnessYasuda2021Stats.ptp1bResidues * witnessYasuda2021Stats.ldeNumSteps *
        witnessYasuda2021Stats.coordDim = 3648 ∧
      witnessYasuda2021Stats.ptp1bTotalSystems *
        (witnessYasuda2021Stats.ptp1bTotalSystems - 1) / 2 = 91 ∧
      witnessYasuda2021Stats.ptp1bPearsonR ^ 2 = (324 : ℝ) / 625 ∧
      (1 : ℝ) / 2 < witnessYasuda2021Stats.ptp1bPearsonR ^ 2 ∧
      (7 : ℝ) / 10 < witnessYasuda2021Stats.ptp1bPearsonR ∧
      witnessYasuda2021Stats.ptp1bPearsonR < witnessYasuda2021Stats.brd4PearsonR ∧
      witnessYasuda2021Stats.ptp1bHoloStated ≠ witnessYasuda2021Stats.ptp1bHoloPrepared ∧
      witnessYasuda2021Stats.ptp1bHoloStated - witnessYasuda2021Stats.ptp1bHoloPrepared = 2) ∧
    (∀ i j : Fin 4,
      w1Dual (lineMetric witnessBRD4Grid witnessBRD4Grid_strictMono)
        (witnessBRD4Ensembles i) (witnessBRD4Ensembles j) =
      |witnessBRD4Coord i - witnessBRD4Coord j|) ∧
    mdsStress (fun i j : Fin 4 =>
      w1Dual (lineMetric witnessBRD4Grid witnessBRD4Grid_strictMono)
        (witnessBRD4Ensembles i) (witnessBRD4Ensembles j)) witnessBRD4MDS3D = 0 ∧
    (w1Dual (lineMetric witnessBRD4Grid witnessBRD4Grid_strictMono)
        (witnessBRD4Ensembles 2) (witnessBRD4Ensembles 3) <
      w1Dual (lineMetric witnessBRD4Grid witnessBRD4Grid_strictMono)
        (witnessBRD4Ensembles 1) (witnessBRD4Ensembles 3) ∧
      w1Dual (lineMetric witnessBRD4Grid witnessBRD4Grid_strictMono)
        (witnessBRD4Ensembles 1) (witnessBRD4Ensembles 3) <
      w1Dual (lineMetric witnessBRD4Grid witnessBRD4Grid_strictMono)
        (witnessBRD4Ensembles 0) (witnessBRD4Ensembles 3)) ∧
    (localScore (witnessBRD4Ensembles 3) witnessBRD4Grid 0 = -((2 : ℝ) / 10) ∧
      localScore (witnessBRD4Ensembles 3) witnessBRD4Grid 1 = (8 : ℝ) / 10 ∧
      localScore (witnessBRD4Ensembles 3) witnessBRD4Grid 2 = (18 : ℝ) / 10 ∧
      repairedEq5 (witnessBRD4Ensembles 0) (witnessBRD4Ensembles 3) witnessBRD4Grid =
        (14 : ℝ) / 10 ∧
      verbatimEq5Wrong (witnessBRD4Ensembles 3) witnessBRD4Grid = 0) ∧
    ((pearsonCorr witnessBRD4HoloPC1 witnessBRD4HoloAffinity) ^ 2 = (243 : ℝ) / 244 ∧
      (99 : ℝ) / 100 < pearsonCorr witnessBRD4HoloPC1 witnessBRD4HoloAffinity ∧
      pearsonCorr witnessBRD4HoloPC1 witnessBRD4HoloDeltaG =
        -pearsonCorr witnessBRD4HoloPC1 witnessBRD4HoloAffinity) := by
  have hw1_brd4 : ∀ i j : Fin 4,
      w1Dual (lineMetric witnessBRD4Grid witnessBRD4Grid_strictMono)
        (witnessBRD4Ensembles i) (witnessBRD4Ensembles j) =
      |witnessBRD4Coord i - witnessBRD4Coord j| := by
    intro i j
    rw [w1Dual_lineMetric_eq_cdfL1 witnessBRD4Grid_strictMono
      (nonvacuous.2.2.2.1 i) (nonvacuous.2.2.2.1 j)]
    fin_cases i <;> fin_cases j <;>
      (unfold cdfL1Dist empCDF witnessBRD4Ensembles witnessBRD4Grid witnessBRD4Coord
       simp [Fin.sum_univ_two, Fin.sum_univ_three]
       try norm_num)
  refine ⟨?_, ?_, hw1_brd4, ?_, ?_, ?_, ?_⟩
  · unfold witnessYasuda2021Stats
    norm_num
  · unfold witnessYasuda2021Stats
    norm_num
  · have hmat :
        (fun i j : Fin 4 =>
          w1Dual (lineMetric witnessBRD4Grid witnessBRD4Grid_strictMono)
            (witnessBRD4Ensembles i) (witnessBRD4Ensembles j)) =
          (fun i j : Fin 4 => |witnessBRD4Coord i - witnessBRD4Coord j|) := by
      ext i j; exact hw1_brd4 i j
    rw [hmat]
    exact (solution_mds_pc1_pearson_invariance_and_thermodynamics.2.2.2.2.2.2
      (by norm_num : 0 < 4) witnessBRD4Coord witnessBRD4Coord 0
      (fun i => by fin_cases i <;> simp [witnessBRD4Coord] <;> norm_num)).1
  · rw [hw1_brd4 2 3, hw1_brd4 1 3, hw1_brd4 0 3]
    simp [witnessBRD4Coord]
    norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [localScore, repairedEq5, verbatimEq5Wrong, expVal, witnessBRD4Ensembles,
        witnessBRD4Grid, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
       norm_num)
  · have hcov_xy : sampleCov witnessBRD4HoloPC1 witnessBRD4HoloAffinity = (27 : ℝ) / 10 := by
      unfold sampleCov sampleMean witnessBRD4HoloPC1 witnessBRD4HoloAffinity
      simp [Fin.sum_univ_three]
      norm_num
    have hcov_xx : sampleCov witnessBRD4HoloPC1 witnessBRD4HoloPC1 = (61 : ℝ) / 150 := by
      unfold sampleCov sampleMean witnessBRD4HoloPC1
      simp [Fin.sum_univ_three]
      norm_num
    have hcov_yy : sampleCov witnessBRD4HoloAffinity witnessBRD4HoloAffinity = 18 := by
      unfold sampleCov sampleMean witnessBRD4HoloAffinity
      simp [Fin.sum_univ_three]
      norm_num
    have hden_pos : 0 < Real.sqrt (((61 : ℝ) / 150) * 18) := by
      apply Real.sqrt_pos.mpr; norm_num
    have hr_pos : 0 < pearsonCorr witnessBRD4HoloPC1 witnessBRD4HoloAffinity := by
      unfold pearsonCorr
      rw [hcov_xy, hcov_xx, hcov_yy]
      exact div_pos (by norm_num) hden_pos
    have hr_sq : (pearsonCorr witnessBRD4HoloPC1 witnessBRD4HoloAffinity) ^ 2 = (243 : ℝ) / 244 := by
      unfold pearsonCorr
      rw [hcov_xy, hcov_xx, hcov_yy, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hr_gt : (99 : ℝ) / 100 < pearsonCorr witnessBRD4HoloPC1 witnessBRD4HoloAffinity := by
      have hsq_lt : ((99 : ℝ) / 100) ^ 2 <
          (pearsonCorr witnessBRD4HoloPC1 witnessBRD4HoloAffinity) ^ 2 := by
        rw [hr_sq]; norm_num
      nlinarith
    have hneg : pearsonCorr witnessBRD4HoloPC1 witnessBRD4HoloDeltaG =
        -pearsonCorr witnessBRD4HoloPC1 witnessBRD4HoloAffinity := by
      have hdg : witnessBRD4HoloDeltaG = fun i => (-1 : ℝ) * witnessBRD4HoloAffinity i + 0 := by
        ext i; fin_cases i <;> simp [witnessBRD4HoloDeltaG, witnessBRD4HoloAffinity]
      rw [hdg]
      exact (solution_mds_pc1_pearson_invariance_and_thermodynamics.2.2.1
        (by norm_num : 0 < 3) (-1) 0 (by norm_num)
        witnessBRD4HoloPC1 witnessBRD4HoloAffinity).2
    exact ⟨hr_sq, hr_gt, hneg⟩

end

end BioProblems.ProteinLigandWassersteinDynamics
