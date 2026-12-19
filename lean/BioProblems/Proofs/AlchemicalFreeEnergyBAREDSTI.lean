import BioProblems.Statements.AlchemicalFreeEnergyBAREDSTI

/-!
# Formal Proofs for Alchemical Free-Energy Methods in Structural Water Displacement

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
5 verbatim-verified published mathematical/statistical errata (audited directly against
`PMC6220940.xml` and the published PMC CDN graphics `JCC-39-2226-e010.jpg`,
`JCC-39-2226-e011.jpg`, and `JCC-39-2226-g002.jpg`) for:

Manuela Maurer, Niels Hansen, and Chris Oostenbrink (2018), *Comparison of free-energy methods
using a tripeptide-water model system*, *Journal of Computational Chemistry* 39(26), 2226-2242,
DOI:10.1002/jcc.25537, PMID:30280398, PMCID:PMC6220940.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.AlchemicalFreeEnergyBAREDSTI

noncomputable section

open Finset

/-! ### Auxiliary Lemmas for Canonical Statistical Mechanics, Calculus & Algebra -/

private lemma partitionZ_pos {M : ℕ} (hM : 0 < M) (β : ℝ) (H : Fin M → ℝ) :
    0 < partitionZ β H := by
  unfold partitionZ
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun x _ => Real.exp_pos _) hne

private lemma boltzmannWeight_pos {M : ℕ} (hM : 0 < M) (β : ℝ) (H : Fin M → ℝ) (x : Fin M) :
    0 < boltzmannWeight β H x := by
  unfold boltzmannWeight
  exact div_pos (Real.exp_pos _) (partitionZ_pos hM β H)

private lemma boltzmannWeight_sum_one {M : ℕ} (hM : 0 < M) (β : ℝ) (H : Fin M → ℝ) :
    ∑ x : Fin M, boltzmannWeight β H x = 1 := by
  unfold boltzmannWeight
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (partitionZ_pos hM β H))

private lemma ensembleAvg_const {M : ℕ} (hM : 0 < M) (β : ℝ) (H : Fin M → ℝ) (c : ℝ) :
    ensembleAvg β H (fun _ => c) = c := by
  unfold ensembleAvg
  rw [← Finset.sum_mul, boltzmannWeight_sum_one hM β H, one_mul]

private lemma ensembleAvg_eq_div {M : ℕ} (β : ℝ) (H O : Fin M → ℝ) :
    ensembleAvg β H O = (∑ x : Fin M, Real.exp (-β * H x) * O x) / partitionZ β H := by
  unfold ensembleAvg boltzmannWeight
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma ensembleVar_eq_sub_sq {M : ℕ} (hM : 0 < M) (β : ℝ) (H O : Fin M → ℝ) :
    ensembleVar β H O =
      ensembleAvg β H (fun x => O x ^ 2) - (ensembleAvg β H O) ^ 2 := by
  unfold ensembleVar ensembleAvg
  set μ := ∑ x : Fin M, boltzmannWeight β H x * O x
  have h1 :
      ∑ x : Fin M, boltzmannWeight β H x * (O x - μ) ^ 2 =
        (∑ x : Fin M, boltzmannWeight β H x * O x ^ 2) -
          2 * μ * (∑ x : Fin M, boltzmannWeight β H x * O x) +
          μ ^ 2 * (∑ x : Fin M, boltzmannWeight β H x) := by
    have hexp :
        ∑ x : Fin M, boltzmannWeight β H x * (O x - μ) ^ 2 =
          ∑ x : Fin M,
            (boltzmannWeight β H x * O x ^ 2 -
              2 * μ * (boltzmannWeight β H x * O x) +
              μ ^ 2 * boltzmannWeight β H x) := by
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [h1, boltzmannWeight_sum_one hM β H]
  ring

private lemma ensembleVar_nonneg {M : ℕ} (hM : 0 < M) (β : ℝ) (H O : Fin M → ℝ) :
    0 ≤ ensembleVar β H O := by
  unfold ensembleVar
  refine Finset.sum_nonneg fun x _ => ?_
  exact mul_nonneg (le_of_lt (boltzmannWeight_pos hM β H x)) (sq_nonneg _)

private lemma freeEnergy_add_const {M : ℕ} (hM : 0 < M) (β : ℝ) (hβ : 0 < β)
    (H : Fin M → ℝ) (c : ℝ) :
    freeEnergy β (fun x => H x + c) = freeEnergy β H + c := by
  unfold freeEnergy partitionZ
  have hZ : 0 < ∑ x : Fin M, Real.exp (-β * H x) := partitionZ_pos hM β H
  have hfac :
      ∑ x : Fin M, Real.exp (-β * (H x + c)) =
        Real.exp (-β * c) * ∑ x : Fin M, Real.exp (-β * H x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.exp_add]
    congr 1; ring
  rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ), Real.log_exp]
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  field_simp [hβ_ne]
  ring

private lemma hasDerivAt_freeEnergy_general {M : ℕ} (hM : 0 < M) (β : ℝ) (hβ : 0 < β)
    (H : ℝ → Fin M → ℝ) (dH : Fin M → ℝ) (lam : ℝ)
    (hderiv : ∀ x : Fin M, HasDerivAt (fun t => H t x) (dH x) lam) :
    HasDerivAt (fun t => freeEnergy β (H t)) (ensembleAvg β (H lam) dH) lam := by
  have hZ_deriv :
      HasDerivAt (fun t => partitionZ β (H t))
        (∑ x : Fin M, Real.exp (-β * H lam x) * (-β * dH x)) lam := by
    unfold partitionZ
    have hterm :
        ∀ x ∈ (Finset.univ : Finset (Fin M)),
          HasDerivAt (fun t => Real.exp (-β * H t x))
            (Real.exp (-β * H lam x) * (-β * dH x)) lam := by
      intro x _
      exact ((hderiv x).const_mul (-β)).exp
    simpa using HasDerivAt.fun_sum hterm
  have hZ_ne : partitionZ β (H lam) ≠ 0 := ne_of_gt (partitionZ_pos hM β (H lam))
  have hlog :
      HasDerivAt (fun t => Real.log (partitionZ β (H t)))
        ((∑ x : Fin M, Real.exp (-β * H lam x) * (-β * dH x)) / partitionZ β (H lam)) lam :=
    hZ_deriv.log hZ_ne
  have hG :
      HasDerivAt (fun t => freeEnergy β (H t))
        (-(1 / β) * ((∑ x : Fin M, Real.exp (-β * H lam x) * (-β * dH x)) /
          partitionZ β (H lam))) lam := by
    unfold freeEnergy
    exact hlog.const_mul (-(1 / β))
  refine hG.congr_deriv ?_
  rw [ensembleAvg_eq_div]
  have hsum :
      ∑ x : Fin M, Real.exp (-β * H lam x) * (-β * dH x) =
        (-β) * ∑ x : Fin M, Real.exp (-β * H lam x) * dH x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsum]
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  field_simp [hβ_ne, hZ_ne]

private lemma hasDerivAt_linearCoupling_avg {M : ℕ} (hM : 0 < M) (β : ℝ)
    (H_A H_B : Fin M → ℝ) (lam : ℝ) :
    HasDerivAt
      (fun t => ensembleAvg β (linearCouplingH H_A H_B t) (fun x => H_B x - H_A x))
      (-β * ensembleVar β (linearCouplingH H_A H_B lam) (fun x => H_B x - H_A x)) lam := by
  set Δ : Fin M → ℝ := fun x => H_B x - H_A x
  have hH_deriv : ∀ x : Fin M, HasDerivAt (fun t => linearCouplingH H_A H_B t x) (Δ x) lam := by
    intro x
    unfold linearCouplingH
    have h1 := ((hasDerivAt_const lam (1 : ℝ)).sub (hasDerivAt_id lam)).mul_const (H_A x)
    have h2 := (hasDerivAt_id lam).mul_const (H_B x)
    refine (h1.add h2).congr_deriv ?_
    simp only [Δ]; ring
  have hN_deriv :
      HasDerivAt (fun t => ∑ x : Fin M, Real.exp (-β * linearCouplingH H_A H_B t x) * Δ x)
        (∑ x : Fin M, (Real.exp (-β * linearCouplingH H_A H_B lam x) * (-β * Δ x)) * Δ x) lam := by
    have hterm :
        ∀ x ∈ (Finset.univ : Finset (Fin M)),
          HasDerivAt (fun t => Real.exp (-β * linearCouplingH H_A H_B t x) * Δ x)
            ((Real.exp (-β * linearCouplingH H_A H_B lam x) * (-β * Δ x)) * Δ x) lam := by
      intro x _
      exact (((hH_deriv x).const_mul (-β)).exp).mul_const (Δ x)
    simpa using HasDerivAt.fun_sum hterm
  have hZ_deriv :
      HasDerivAt (fun t => partitionZ β (linearCouplingH H_A H_B t))
        (∑ x : Fin M, Real.exp (-β * linearCouplingH H_A H_B lam x) * (-β * Δ x)) lam := by
    unfold partitionZ
    have hterm :
        ∀ x ∈ (Finset.univ : Finset (Fin M)),
          HasDerivAt (fun t => Real.exp (-β * linearCouplingH H_A H_B t x))
            (Real.exp (-β * linearCouplingH H_A H_B lam x) * (-β * Δ x)) lam := by
      intro x _
      exact ((hH_deriv x).const_mul (-β)).exp
    simpa using HasDerivAt.fun_sum hterm
  have hZ_ne : partitionZ β (linearCouplingH H_A H_B lam) ≠ 0 :=
    ne_of_gt (partitionZ_pos hM β (linearCouplingH H_A H_B lam))
  have hq := hN_deriv.div hZ_deriv hZ_ne
  have heq :
      (fun t => ensembleAvg β (linearCouplingH H_A H_B t) Δ) =
        fun t =>
          (∑ x : Fin M, Real.exp (-β * linearCouplingH H_A H_B t x) * Δ x) /
            partitionZ β (linearCouplingH H_A H_B t) := by
    funext t
    exact ensembleAvg_eq_div β (linearCouplingH H_A H_B t) Δ
  rw [heq]
  refine hq.congr_deriv ?_
  rw [ensembleVar_eq_sub_sq hM, ensembleAvg_eq_div, ensembleAvg_eq_div]
  have hN'_eq :
      ∑ x : Fin M, (Real.exp (-β * linearCouplingH H_A H_B lam x) * (-β * Δ x)) * Δ x =
        (-β) * ∑ x : Fin M, Real.exp (-β * linearCouplingH H_A H_B lam x) * Δ x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hZ'_eq :
      ∑ x : Fin M, Real.exp (-β * linearCouplingH H_A H_B lam x) * (-β * Δ x) =
        (-β) * ∑ x : Fin M, Real.exp (-β * linearCouplingH H_A H_B lam x) * Δ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hN'_eq, hZ'_eq]
  field_simp [hZ_ne]
  ring

private lemma xtiReweight_exact {M : ℕ} (hM : 0 < M) (β : ℝ) (H_S H_P O : Fin M → ℝ) :
    xtiReweight β H_S H_P O = ensembleAvg β H_P O := by
  unfold xtiReweight
  rw [ensembleAvg_eq_div, ensembleAvg_eq_div, ensembleAvg_eq_div]
  have hZS_ne : partitionZ β H_S ≠ 0 := ne_of_gt (partitionZ_pos hM β H_S)
  have hnum :
      ∑ x : Fin M, Real.exp (-β * H_S x) * (O x * Real.exp (-β * (H_P x - H_S x))) =
        ∑ x : Fin M, Real.exp (-β * H_P x) * O x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    calc
      Real.exp (-β * H_S x) * (O x * Real.exp (-β * (H_P x - H_S x))) =
          (Real.exp (-β * H_S x) * Real.exp (-β * (H_P x - H_S x))) * O x := by ring
      _ = Real.exp (-β * H_S x + -β * (H_P x - H_S x)) * O x := by rw [← Real.exp_add]
      _ = Real.exp (-β * H_P x) * O x := by congr 2; ring
  have hden :
      ∑ x : Fin M, Real.exp (-β * H_S x) * Real.exp (-β * (H_P x - H_S x)) =
        partitionZ β H_P := by
    unfold partitionZ
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.exp_add]
    congr 1; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hZS_ne]

private lemma fermi_pos (β x : ℝ) : 0 < fermi β x := by
  unfold fermi
  have he := Real.exp_pos (β * x)
  positivity

private lemma fermi_lt_one (β x : ℝ) : fermi β x < 1 := by
  unfold fermi
  have he := Real.exp_pos (β * x)
  rw [div_lt_one (by linarith)]
  linarith

private lemma fermi_add_neg (β x : ℝ) : fermi β x + fermi β (-x) = 1 := by
  unfold fermi
  rw [mul_neg]
  have h1 : 0 < 1 + Real.exp (β * x) := by linarith [Real.exp_pos (β * x)]
  have h2 : 0 < 1 + Real.exp (-(β * x)) := by linarith [Real.exp_pos (-(β * x))]
  have hprod : Real.exp (β * x) * Real.exp (-(β * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [ne_of_gt h1, ne_of_gt h2]
  nlinarith

private lemma fermi_detailed_balance (β x : ℝ) :
    fermi β x = Real.exp (-β * x) * fermi β (-x) := by
  unfold fermi
  rw [mul_neg, neg_mul]
  have h1 : 0 < 1 + Real.exp (β * x) := by linarith [Real.exp_pos (β * x)]
  have h2 : 0 < 1 + Real.exp (-(β * x)) := by linarith [Real.exp_pos (-(β * x))]
  have hprod : Real.exp (β * x) * Real.exp (-(β * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [ne_of_gt h1, ne_of_gt h2]
  linarith

private lemma hasDerivAt_fermi (β x : ℝ) :
    HasDerivAt (fermi β) (fermiDeriv β x) x := by
  have hd : HasDerivAt (fun t => 1 + Real.exp (β * t)) (0 + Real.exp (β * x) * β) x := by
    have h1 : HasDerivAt (fun t => β * t) β x := by
      simpa using (hasDerivAt_id x).const_mul β
    exact (hasDerivAt_const x (1 : ℝ)).add h1.exp
  have hpos : 0 < 1 + Real.exp (β * x) := by linarith [Real.exp_pos (β * x)]
  have hne : 1 + Real.exp (β * x) ≠ 0 := ne_of_gt hpos
  have hinv := (hasDerivAt_const x (1 : ℝ)).div hd hne
  change HasDerivAt (fun t => 1 / (1 + Real.exp (β * t))) (fermiDeriv β x) x
  refine hinv.congr_deriv ?_
  unfold fermiDeriv fermi
  field_simp [hne]
  ring

private lemma bar_ratio_identity {M : ℕ} (hM : 0 < M) (β : ℝ) (H0 H1 : Fin M → ℝ) (C : ℝ) :
    barNum β H0 H1 C / barDen β H0 H1 C =
      (partitionZ β H0 / partitionZ β H1) * Real.exp (-β * C) := by
  unfold barNum barDen
  rw [ensembleAvg_eq_div, ensembleAvg_eq_div]
  have hnum_eq :
      ∑ x : Fin M, Real.exp (-β * H1 x) * fermi β (H0 x - H1 x + C) =
        Real.exp (-β * C) *
          ∑ x : Fin M, Real.exp (-β * H0 x) * fermi β (H1 x - H0 x - C) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [fermi_detailed_balance β (H0 x - H1 x + C)]
    have hneg_arg : -(H0 x - H1 x + C) = H1 x - H0 x - C := by ring
    rw [hneg_arg]
    have hexp_eq :
        Real.exp (-β * H1 x) * Real.exp (-β * (H0 x - H1 x + C)) =
          Real.exp (-β * C) * Real.exp (-β * H0 x) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc
      Real.exp (-β * H1 x) * (Real.exp (-β * (H0 x - H1 x + C)) * fermi β (H1 x - H0 x - C)) =
          (Real.exp (-β * H1 x) * Real.exp (-β * (H0 x - H1 x + C))) * fermi β (H1 x - H0 x - C) := by
            ring
      _ = (Real.exp (-β * C) * Real.exp (-β * H0 x)) * fermi β (H1 x - H0 x - C) := by
            rw [hexp_eq]
      _ = Real.exp (-β * C) * (Real.exp (-β * H0 x) * fermi β (H1 x - H0 x - C)) := by ring
  have hZ0_ne : partitionZ β H0 ≠ 0 := ne_of_gt (partitionZ_pos hM β H0)
  have hZ1_ne : partitionZ β H1 ≠ 0 := ne_of_gt (partitionZ_pos hM β H1)
  have hS_pos : 0 < ∑ x : Fin M, Real.exp (-β * H0 x) * fermi β (H1 x - H0 x - C) := by
    have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun x _ => mul_pos (Real.exp_pos _) (fermi_pos β _)) hne
  have hS_ne : (∑ x : Fin M, Real.exp (-β * H0 x) * fermi β (H1 x - H0 x - C)) ≠ 0 :=
    ne_of_gt hS_pos
  rw [hnum_eq]
  set S := ∑ x : Fin M, Real.exp (-β * H0 x) * fermi β (H1 x - H0 x - C)
  field_simp [hZ0_ne, hZ1_ne, hS_ne]

private lemma edsZ_pos {N : ℕ} (hN : 0 < N) (β s : ℝ) (H E : Fin N → ℝ) :
    0 < ∑ i : Fin N, Real.exp (-s * β * (H i - E i)) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) hne

private lemma edsStateWeights_pos {N : ℕ} (hN : 0 < N) (β s : ℝ) (H E : Fin N → ℝ) (j : Fin N) :
    0 < edsStateWeights β s H E j := by
  unfold edsStateWeights
  exact div_pos (Real.exp_pos _) (edsZ_pos hN β s H E)

private lemma edsStateWeights_sum_one {N : ℕ} (hN : 0 < N) (β s : ℝ) (H E : Fin N → ℝ) :
    ∑ j : Fin N, edsStateWeights β s H E j = 1 := by
  unfold edsStateWeights
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (edsZ_pos hN β s H E))

private lemma edsStateWeights_lt_one {N : ℕ} (hN : 2 ≤ N) (β s : ℝ) (H E : Fin N → ℝ)
    (j : Fin N) : edsStateWeights β s H E j < 1 := by
  have hN0 : 0 < N := by omega
  unfold edsStateWeights
  rw [div_lt_one (edsZ_pos hN0 β s H E)]
  have hex : ∃ k : Fin N, k ≠ j := by
    by_cases hj : j.1 = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h; have := congrArg Fin.val h; simp at this; omega
    · refine ⟨⟨0, hN0⟩, ?_⟩
      intro h; have := congrArg Fin.val h; simp at this; omega
  rcases hex with ⟨k, hkj⟩
  have hsub : ({j, k} : Finset (Fin N)) ⊆ (Finset.univ : Finset (Fin N)) := Finset.subset_univ _
  have hle :
      ∑ i ∈ ({j, k} : Finset (Fin N)), Real.exp (-s * β * (H i - E i)) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin N)), Real.exp (-s * β * (H i - E i)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => le_of_lt (Real.exp_pos _))
  rw [Finset.sum_pair hkj.symm] at hle
  have hkpos : 0 < Real.exp (-s * β * (H k - E k)) := Real.exp_pos _
  linarith

private lemma hasDerivAt_edsH_s {N : ℕ} (hN : 0 < N) (β s : ℝ) (hβ : 0 < β) (hs : 0 < s)
    (H E : Fin N → ℝ) :
    HasDerivAt (fun s' => edsH β s' H E)
      ((1 / (β * s ^ 2)) * shannonEntropy (edsStateWeights β s H E)) s := by
  set Z : ℝ → ℝ := fun s' => ∑ i : Fin N, Real.exp (-s' * β * (H i - E i))
  have hZ_pos : 0 < Z s := edsZ_pos hN β s H E
  have hZ_ne : Z s ≠ 0 := ne_of_gt hZ_pos
  have hZ_deriv :
      HasDerivAt Z
        (∑ i : Fin N, Real.exp (-s * β * (H i - E i)) * (-β * (H i - E i))) s := by
    have hterm :
        ∀ i ∈ (Finset.univ : Finset (Fin N)),
          HasDerivAt (fun s' => Real.exp (-s' * β * (H i - E i)))
            (Real.exp (-s * β * (H i - E i)) * (-β * (H i - E i))) s := by
      intro i _
      have hl : HasDerivAt (fun s' => -s' * β * (H i - E i)) (-β * (H i - E i)) s := by
        have h1 := ((hasDerivAt_id s).neg.mul_const β).mul_const (H i - E i)
        refine h1.congr_deriv ?_; ring
      exact hl.exp
    simpa [Z] using HasDerivAt.fun_sum hterm
  have hlog : HasDerivAt (fun s' => Real.log (Z s'))
      ((∑ i : Fin N, Real.exp (-s * β * (H i - E i)) * (-β * (H i - E i))) / Z s) s :=
    hZ_deriv.log hZ_ne
  have hinv : HasDerivAt (fun s' => -(1 / (s' * β))) (1 / (β * s ^ 2)) s := by
    have hsb : HasDerivAt (fun s' => s' * β) β s := by
      simpa using (hasDerivAt_id s).mul_const β
    have hsb_ne : s * β ≠ 0 := ne_of_gt (mul_pos hs hβ)
    have hdiv := ((hasDerivAt_const s (1 : ℝ)).div hsb hsb_ne).neg
    refine hdiv.congr_deriv ?_
    field_simp [ne_of_gt hs, ne_of_gt hβ]
    ring
  have hprod := hinv.mul hlog
  have heq : (fun s' => edsH β s' H E) = fun s' => -(1 / (s' * β)) * Real.log (Z s') := rfl
  rw [heq]
  refine hprod.congr_deriv ?_
  -- Show shannonEntropy w = ln(Z) + (s * beta / Z) * sum_i exp(...) * (H_i - E_i)
  have hEnt :
      shannonEntropy (edsStateWeights β s H E) =
        Real.log (Z s) +
          (s * β / Z s) * ∑ i : Fin N, Real.exp (-s * β * (H i - E i)) * (H i - E i) := by
    unfold shannonEntropy edsStateWeights
    have hterm_log :
        ∑ i : Fin N,
            (Real.exp (-s * β * (H i - E i)) / Z s) *
              Real.log (Real.exp (-s * β * (H i - E i)) / Z s) =
          -(s * β / Z s) * (∑ i : Fin N, Real.exp (-s * β * (H i - E i)) * (H i - E i)) -
            Real.log (Z s) * (∑ i : Fin N, Real.exp (-s * β * (H i - E i)) / Z s) := by
      have hrew :
          ∑ i : Fin N,
              (Real.exp (-s * β * (H i - E i)) / Z s) *
                Real.log (Real.exp (-s * β * (H i - E i)) / Z s) =
            ∑ i : Fin N,
              (-(s * β / Z s) * (Real.exp (-s * β * (H i - E i)) * (H i - E i)) -
                Real.log (Z s) * (Real.exp (-s * β * (H i - E i)) / Z s)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_div (ne_of_gt (Real.exp_pos _)) hZ_ne, Real.log_exp]
        ring
      rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change -(∑ i : Fin N,
      (Real.exp (-s * β * (H i - E i)) / Z s) *
        Real.log (Real.exp (-s * β * (H i - E i)) / Z s)) = _
    rw [hterm_log]
    have hsum1 : ∑ i : Fin N, Real.exp (-s * β * (H i - E i)) / Z s = 1 := by
      rw [← Finset.sum_div]
      exact div_self hZ_ne
    rw [hsum1]
    ring
  rw [hEnt]
  have hsum_neg :
      ∑ i : Fin N, Real.exp (-s * β * (H i - E i)) * (-β * (H i - E i)) =
        (-β) * ∑ i : Fin N, Real.exp (-s * β * (H i - E i)) * (H i - E i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_neg]
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  field_simp [hs_ne, hβ_ne, hZ_ne]

/-! ### Theorem Suite 1: Alchemical Coupling, TI Fundamental Theorem, Concavity & X-TI (`Eqs. 1, 4, 5`) -/

/-- **Suite 1 (`Eqs. 1, 4, 5`)**:
    Proves exact endpoints and derivative of the soft-core alchemical Hamiltonian `H(lam)` (Eq. 1),
    canonical partition/free-energy identities, the exact Thermodynamic Integration (TI) derivative
    `G'(lam) = <dH/dlam>_lam` and `intervalIntegral` formula (Eq. 4), exact free-energy concavity
    `G''(lam) = -beta Var_lam <= 0` and Gibbs-Bogoliubov bounds for linear coupling, and exact
    Extended TI (X-TI) Zwanzig reweighting (Eq. 5). -/
theorem solution_alchemical_hamiltonian_ti_and_xti :
    (∀ H_A H_B dH_A dH_B : ℝ → ℝ, ∀ lam : ℝ,
      alchemicalH H_A H_B 0 = H_A 0 ∧
      alchemicalH H_A H_B 1 = H_B 0 ∧
      (HasDerivAt H_A (dH_A lam) lam → HasDerivAt H_B (dH_B (1 - lam)) (1 - lam) →
        HasDerivAt (alchemicalH H_A H_B) (alchemicalHDeriv H_A H_B dH_A dH_B lam) lam)) ∧
    (∀ {M : ℕ}, 0 < M → ∀ β : ℝ, 0 < β → ∀ H : Fin M → ℝ, ∀ c : ℝ,
      0 < partitionZ β H ∧
      (∑ x : Fin M, boltzmannWeight β H x = 1) ∧
      ensembleAvg β H (fun _ => c) = c ∧
      freeEnergy β (fun x => H x + c) = freeEnergy β H + c) ∧
    (∀ {M : ℕ}, 0 < M → ∀ β : ℝ, 0 < β → ∀ H : ℝ → Fin M → ℝ, ∀ dH : Fin M → ℝ, ∀ lam : ℝ,
      (∀ x : Fin M, HasDerivAt (fun t => H t x) (dH x) lam) →
      HasDerivAt (fun t => freeEnergy β (H t)) (ensembleAvg β (H lam) dH) lam) ∧
    (∀ {M : ℕ}, 0 < M → ∀ β : ℝ, 0 < β → ∀ H_A H_B : Fin M → ℝ,
      (∀ lam : ℝ,
        HasDerivAt (fun t => freeEnergy β (linearCouplingH H_A H_B t))
          (ensembleAvg β (linearCouplingH H_A H_B lam) (fun x => H_B x - H_A x)) lam ∧
        HasDerivAt
          (fun t => ensembleAvg β (linearCouplingH H_A H_B t) (fun x => H_B x - H_A x))
          (-β * ensembleVar β (linearCouplingH H_A H_B lam) (fun x => H_B x - H_A x)) lam ∧
        -β * ensembleVar β (linearCouplingH H_A H_B lam) (fun x => H_B x - H_A x) ≤ 0) ∧
      (∫ lam in (0 : ℝ)..1,
        ensembleAvg β (linearCouplingH H_A H_B lam) (fun x => H_B x - H_A x)) =
        freeEnergy β H_B - freeEnergy β H_A ∧
      ensembleAvg β H_B (fun x => H_B x - H_A x) ≤ freeEnergy β H_B - freeEnergy β H_A ∧
      freeEnergy β H_B - freeEnergy β H_A ≤ ensembleAvg β H_A (fun x => H_B x - H_A x)) ∧
    (∀ {M : ℕ}, 0 < M → ∀ β : ℝ, 0 < β → ∀ H_S H_P O : Fin M → ℝ,
      xtiReweight β H_S H_P O = ensembleAvg β H_P O ∧
      ensembleAvg β H_S (fun x => Real.exp (-β * (H_P x - H_S x))) =
        Real.exp (-β * (freeEnergy β H_P - freeEnergy β H_S)) ∧
      xtiReweight β H_S H_S O = ensembleAvg β H_S O) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H_A H_B dH_A dH_B lam
    refine ⟨?_, ?_, ?_⟩
    · unfold alchemicalH; simp
    · unfold alchemicalH; simp
    · intro hdA hdB
      unfold alchemicalH alchemicalHDeriv
      have h1ml : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) lam :=
        (hasDerivAt_const lam (1 : ℝ)).sub (hasDerivAt_id lam)
      have hBcomp : HasDerivAt (fun t : ℝ => H_B (1 - t)) (dH_B (1 - lam) * (0 - 1)) lam :=
        hdB.comp lam h1ml
      have ht1 := h1ml.mul hdA
      have ht2 := (hasDerivAt_id lam).mul hBcomp
      refine (ht1.add ht2).congr_deriv ?_
      simp only [id_eq]
      ring
  · intro M hM β hβ H c
    exact ⟨partitionZ_pos hM β H, boltzmannWeight_sum_one hM β H,
      ensembleAvg_const hM β H c, freeEnergy_add_const hM β hβ H c⟩
  · intro M hM β hβ H dH lam hd
    exact hasDerivAt_freeEnergy_general hM β hβ H dH lam hd
  · intro M hM β hβ H_A H_B
    set Δ : Fin M → ℝ := fun x => H_B x - H_A x
    set G : ℝ → ℝ := fun t => freeEnergy β (linearCouplingH H_A H_B t)
    set g : ℝ → ℝ := fun t => ensembleAvg β (linearCouplingH H_A H_B t) Δ
    have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := by
      intro t
      refine hasDerivAt_freeEnergy_general hM β hβ (linearCouplingH H_A H_B) Δ t fun x => ?_
      unfold linearCouplingH
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (H_A x)
      have h2 := (hasDerivAt_id t).mul_const (H_B x)
      refine (h1.add h2).congr_deriv ?_
      simp only [Δ]; ring
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (-β * ensembleVar β (linearCouplingH H_A H_B t) Δ) t :=
      fun t => hasDerivAt_linearCoupling_avg hM β H_A H_B t
    have hlin0 : linearCouplingH H_A H_B 0 = H_A := by
      funext x; unfold linearCouplingH; ring
    have hlin1 : linearCouplingH H_A H_B 1 = H_B := by
      funext x; unfold linearCouplingH; ring
    have hG0 : G 0 = freeEnergy β H_A := by simp only [G, hlin0]
    have hG1 : G 1 = freeEnergy β H_B := by simp only [G, hlin1]
    have hg0 : g 0 = ensembleAvg β H_A Δ := by simp only [g, hlin0]
    have hg1 : g 1 = ensembleAvg β H_B Δ := by simp only [g, hlin1]
    have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt
    have hg_anti : Antitone g := by
      refine antitone_of_deriv_nonpos (fun t => (hg_deriv t).differentiableAt) fun t => ?_
      rw [(hg_deriv t).deriv]
      have hv := ensembleVar_nonneg hM β (linearCouplingH H_A H_B t) Δ
      nlinarith
    have hint : (∫ lam in (0 : ℝ)..1, g lam) = G 1 - G 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG_deriv x)
        (hg_cont.intervalIntegrable 0 1)
    have hmvt : ∃ c ∈ Set.Ioo (0 : ℝ) 1, g c = (G 1 - G 0) / (1 - 0) := by
      have h := exists_hasDerivAt_eq_slope G g (by norm_num : (0 : ℝ) < 1)
        (fun x _ => (hG_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => hG_deriv x)
      exact h
    rcases hmvt with ⟨c, ⟨hc0, hc1⟩, hgc⟩
    have hgc' : g c = G 1 - G 0 := by linarith
    refine ⟨fun lam => ⟨hG_deriv lam, hg_deriv lam, ?_⟩, ?_, ?_, ?_⟩
    · have hv := ensembleVar_nonneg hM β (linearCouplingH H_A H_B lam) Δ
      nlinarith
    · rw [← hG0, ← hG1]; exact hint
    · rw [← hG0, ← hG1, ← hg1, ← hgc']
      exact hg_anti (le_of_lt hc1)
    · rw [← hG0, ← hG1, ← hg0, ← hgc']
      exact hg_anti (le_of_lt hc0)
  · intro M hM β hβ H_S H_P O
    refine ⟨xtiReweight_exact hM β H_S H_P O, ?_, xtiReweight_exact hM β H_S H_S O⟩
    rw [ensembleAvg_eq_div]
    have hnum :
        ∑ x : Fin M, Real.exp (-β * H_S x) * Real.exp (-β * (H_P x - H_S x)) =
          partitionZ β H_P := by
      unfold partitionZ
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Real.exp_add]
      congr 1; ring
    rw [hnum]
    unfold freeEnergy
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    have harg :
        -β * (-(1 / β) * Real.log (partitionZ β H_P) - -(1 / β) * Real.log (partitionZ β H_S)) =
          Real.log (partitionZ β H_P) - Real.log (partitionZ β H_S) := by
      field_simp [hβ_ne]
      ring
    rw [harg, Real.exp_sub,
      Real.exp_log (partitionZ_pos hM β H_P),
      Real.exp_log (partitionZ_pos hM β H_S)]

/-! ### Theorem Suite 2: Bennett Acceptance Ratio (BAR), Detailed Balance & Unique Fixed Point -/

/-- **Suite 2 (`Eqs. 2, 3`)**:
    Proves all analytic identities of the BAR Fermi function `f(x) = 1 / (1 + exp(beta x))`,
    exact detailed balance `f(x) / f(-x) = exp(-beta x)`, complete shift invariance of Eq. (2)
    (`barEstimate beta H0 H1 C = G(H1) - G(H0)` for arbitrary `C`), uniqueness and sign
    monotonicity of the BAR self-consistent root `C* = DeltaG` where `barNum = barDen`, and
    exact telescoping summation across multi-window `lam`-ladders. -/
theorem solution_bar_fermi_exactness_and_fixed_point :
    (∀ β x : ℝ, 0 < β →
      0 < fermi β x ∧ fermi β x < 1 ∧
      fermi β 0 = (1 : ℝ) / 2 ∧
      fermi β x + fermi β (-x) = 1 ∧
      fermi β x / fermi β (-x) = Real.exp (-β * x) ∧
      HasDerivAt (fermi β) (fermiDeriv β x) x ∧
      fermiDeriv β x < 0) ∧
    (∀ β x y : ℝ, 0 < β → x < y → fermi β y < fermi β x) ∧
    (∀ {M : ℕ}, 0 < M → ∀ β : ℝ, 0 < β → ∀ H0 H1 : Fin M → ℝ, ∀ C : ℝ,
      0 < barNum β H0 H1 C ∧
      0 < barDen β H0 H1 C ∧
      barEstimate β H0 H1 C = freeEnergy β H1 - freeEnergy β H0) ∧
    (∀ {M : ℕ}, 0 < M → ∀ β : ℝ, 0 < β → ∀ H0 H1 : Fin M → ℝ, ∀ C : ℝ,
      (barNum β H0 H1 C = barDen β H0 H1 C ↔ C = freeEnergy β H1 - freeEnergy β H0) ∧
      (C < freeEnergy β H1 - freeEnergy β H0 → barDen β H0 H1 C < barNum β H0 H1 C) ∧
      (freeEnergy β H1 - freeEnergy β H0 < C → barNum β H0 H1 C < barDen β H0 H1 C)) ∧
    (∀ {M K : ℕ}, 0 < M → ∀ β : ℝ, 0 < β →
      ∀ Hs : Fin (K + 1) → Fin M → ℝ, ∀ Cs : Fin K → ℝ,
        ∑ k : Fin K, barEstimate β (Hs k.castSucc) (Hs k.succ) (Cs k) =
          freeEnergy β (Hs (Fin.last K)) - freeEnergy β (Hs 0)) := by
  have hbar_exact :
      ∀ {M : ℕ}, 0 < M → ∀ β : ℝ, 0 < β → ∀ H0 H1 : Fin M → ℝ, ∀ C : ℝ,
        barEstimate β H0 H1 C = freeEnergy β H1 - freeEnergy β H0 := by
    intro M hM β hβ H0 H1 C
    unfold barEstimate
    rw [bar_ratio_identity hM β H0 H1 C]
    have hZ0 := partitionZ_pos hM β H0
    have hZ1 := partitionZ_pos hM β H1
    rw [Real.log_mul (ne_of_gt (div_pos hZ0 hZ1)) (ne_of_gt (Real.exp_pos _)),
      Real.log_div (ne_of_gt hZ0) (ne_of_gt hZ1), Real.log_exp]
    unfold freeEnergy
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    field_simp [hβ_ne]
    ring
  have hbar_pos :
      ∀ {M : ℕ}, 0 < M → ∀ β : ℝ, ∀ H0 H1 : Fin M → ℝ, ∀ C : ℝ,
        0 < barNum β H0 H1 C ∧ 0 < barDen β H0 H1 C := by
    intro M hM β H0 H1 C
    have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    constructor
    · unfold barNum ensembleAvg
      exact Finset.sum_pos
        (fun x _ => mul_pos (boltzmannWeight_pos hM β H1 x) (fermi_pos β _)) hne
    · unfold barDen ensembleAvg
      exact Finset.sum_pos
        (fun x _ => mul_pos (boltzmannWeight_pos hM β H0 x) (fermi_pos β _)) hne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro β x hβ
    refine ⟨fermi_pos β x, fermi_lt_one β x, ?_, fermi_add_neg β x, ?_,
      hasDerivAt_fermi β x, ?_⟩
    · unfold fermi; norm_num
    · rw [fermi_detailed_balance β x]
      have hf_ne : fermi β (-x) ≠ 0 := ne_of_gt (fermi_pos β (-x))
      field_simp [hf_ne]
    · unfold fermiDeriv
      have hfp := fermi_pos β x
      have hfl := fermi_lt_one β x
      have h1 : 0 < β * fermi β x := mul_pos hβ hfp
      have h2 : 0 < 1 - fermi β x := sub_pos.mpr hfl
      nlinarith
  · intro β x y hβ hxy
    unfold fermi
    have hexp : Real.exp (β * x) < Real.exp (β * y) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hβ)
    have hpos : 0 < 1 + Real.exp (β * x) := by linarith [Real.exp_pos (β * x)]
    exact one_div_lt_one_div_of_lt hpos (by linarith)
  · intro M hM β hβ H0 H1 C
    exact ⟨(hbar_pos hM β H0 H1 C).1, (hbar_pos hM β H0 H1 C).2, hbar_exact hM β hβ H0 H1 C⟩
  · intro M hM β hβ H0 H1 C
    have hN_pos := (hbar_pos hM β H0 H1 C).1
    have hD_pos := (hbar_pos hM β H0 H1 C).2
    have hlog_eq :
        Real.log (barNum β H0 H1 C / barDen β H0 H1 C) =
          β * (freeEnergy β H1 - freeEnergy β H0 - C) := by
      have he := hbar_exact hM β hβ H0 H1 C
      unfold barEstimate at he
      have hβ_ne : β ≠ 0 := ne_of_gt hβ
      have h1 : (1 / β) * Real.log (barNum β H0 H1 C / barDen β H0 H1 C) =
          freeEnergy β H1 - freeEnergy β H0 - C := by linarith
      calc
        Real.log (barNum β H0 H1 C / barDen β H0 H1 C) =
            β * ((1 / β) * Real.log (barNum β H0 H1 C / barDen β H0 H1 C)) := by
              field_simp [hβ_ne]
        _ = β * (freeEnergy β H1 - freeEnergy β H0 - C) := by rw [h1]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro heq
        rw [heq, div_self (ne_of_gt hD_pos), Real.log_one] at hlog_eq
        have hβ_ne : β ≠ 0 := ne_of_gt hβ
        have h0 : freeEnergy β H1 - freeEnergy β H0 - C = 0 :=
          (mul_eq_zero.mp hlog_eq.symm).resolve_left hβ_ne
        linarith
      · intro hC
        subst hC
        rw [sub_self, mul_zero] at hlog_eq
        have hdiv : barNum β H0 H1 (freeEnergy β H1 - freeEnergy β H0) /
            barDen β H0 H1 (freeEnergy β H1 - freeEnergy β H0) = 1 := by
          have := congrArg Real.exp hlog_eq
          rw [Real.exp_log (div_pos hN_pos hD_pos), Real.exp_zero] at this
          exact this
        exact (div_eq_one_iff_eq (ne_of_gt hD_pos)).mp hdiv
    · intro hlt
      have hpos_log : 0 < Real.log (barNum β H0 H1 C / barDen β H0 H1 C) := by
        rw [hlog_eq]
        exact mul_pos hβ (sub_pos.mpr hlt)
      have hgt1 : 1 < barNum β H0 H1 C / barDen β H0 H1 C := by
        have := Real.exp_lt_exp.mpr hpos_log
        rwa [Real.exp_zero, Real.exp_log (div_pos hN_pos hD_pos)] at this
      exact (one_lt_div hD_pos).mp hgt1
    · intro hgt
      have hneg_log : Real.log (barNum β H0 H1 C / barDen β H0 H1 C) < 0 := by
        rw [hlog_eq]
        exact mul_neg_of_pos_of_neg hβ (sub_neg.mpr hgt)
      have hlt1 : barNum β H0 H1 C / barDen β H0 H1 C < 1 := by
        have := Real.exp_lt_exp.mpr hneg_log
        rwa [Real.exp_zero, Real.exp_log (div_pos hN_pos hD_pos)] at this
      exact (div_lt_one hD_pos).mp hlt1
  · intro M K hM β hβ Hs Cs
    have hrew :
        ∑ k : Fin K, barEstimate β (Hs k.castSucc) (Hs k.succ) (Cs k) =
          ∑ k : Fin K, (freeEnergy β (Hs k.succ) - freeEnergy β (Hs k.castSucc)) := by
      refine Finset.sum_congr rfl fun k _ => hbar_exact hM β hβ _ _ (Cs k)
    rw [hrew]
    set g : ℕ → ℝ := fun k => if hk : k < K + 1 then freeEnergy β (Hs ⟨k, hk⟩) else 0
    have hrange :
        ∑ k : Fin K, (freeEnergy β (Hs k.succ) - freeEnergy β (Hs k.castSucc)) =
          ∑ k ∈ Finset.range K, (g (k + 1) - g k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [g, dif_pos (by omega : k.1 + 1 < K + 1), dif_pos (by omega : k.1 < K + 1)]
      rfl
    rw [hrange, Finset.sum_range_sub g]
    simp only [g, dif_pos (Nat.lt_succ_self K), dif_pos (Nat.zero_lt_succ K)]
    rfl

/-! ### Theorem Suite 3: 2D-TI Parameter Mixing, Soft-Core & Verbatim Errata 1-2 (`Eqs. 6-11`) -/

/-- **Suite 3 (`Eqs. 6-11`, `JCC-39-2226-e010.jpg`, `JCC-39-2226-e011.jpg`)**:
    Proves parameter mixing properties (Eqs. 6-8), exact partition of unity, all four physical
    corners, boundary reduction to Eq. (1), unsoftened equivalence with Eqs. (6)-(8), and
    interior soft-core finiteness at `r = 0` for the repaired 2D-TI pair Hamiltonian; plus
    **Verbatim Erratum 1** (Eq. 9 prints `+lam(kap - 1)`, yielding weight sum `1 - 2 lam(1 - kap)`,
    corner sign inversion `H_verbatim(1, 0) = -H^{BA}(0, 0)`, and broken reduction to Eq. 1 at
    `kap = 0`) and **Verbatim Erratum 2** (Eq. 10 prints `q_i^X q_j^X` instead of `q_i^X q_j^Y`,
    leaving decoupled dummy water atoms spuriously charged at corner `AB`). -/
theorem solution_two_d_ti_softcore_and_errata1_2 :
    (∀ a b lam : ℝ,
      linearMix a b 0 = a ∧
      linearMix a b 1 = b ∧
      (0 ≤ a → 0 ≤ b → 0 ≤ lam → lam ≤ 1 → 0 ≤ linearMix a b lam)) ∧
    (∀ HAA HAB HBA HBB : ℝ → ℝ → ℝ, ∀ lam kap : ℝ,
      (1 - lam) * (1 - kap) + (1 - lam) * kap + lam * (1 - kap) + lam * kap = 1 ∧
      bilinearHRepaired HAA HAB HBA HBB 0 0 = HAA 0 0 ∧
      bilinearHRepaired HAA HAB HBA HBB 0 1 = HAB 0 0 ∧
      bilinearHRepaired HAA HAB HBA HBB 1 0 = HBA 0 0 ∧
      bilinearHRepaired HAA HAB HBA HBB 1 1 = HBB 0 0 ∧
      bilinearHRepaired HAA HAB HBA HBB lam 0 =
        alchemicalH (fun t => HAA t 0) (fun t => HBA t 0) lam ∧
      bilinearHRepaired HAA HAB HBA HBB lam 1 =
        alchemicalH (fun t => HAB t 0) (fun t => HBB t 0) lam) ∧
    (∀ uA uB vA vB lam kap : ℝ,
      bilinearHRepaired
        (fun _ _ => uA * vA) (fun _ _ => uA * vB)
        (fun _ _ => uB * vA) (fun _ _ => uB * vB) lam kap =
      linearMix uA uB lam * linearMix vA vB kap) ∧
    (∀ αLJ αCRF c126 lam kap : ℝ,
      0 < αLJ → 0 < αCRF → 0 < c126 → 0 < lam → lam < 1 → 0 < kap → kap < 1 →
      0 < αLJ * (lam + kap) ^ 2 * c126 + (0 : ℝ) ^ 6 ∧
      0 < αLJ * (lam + (1 - kap)) ^ 2 * c126 + (0 : ℝ) ^ 6 ∧
      0 < αLJ * ((1 - lam) + kap) ^ 2 * c126 + (0 : ℝ) ^ 6 ∧
      0 < αLJ * ((1 - lam) + (1 - kap)) ^ 2 * c126 + (0 : ℝ) ^ 6 ∧
      0 < αCRF * (lam + kap) ^ 2 + (0 : ℝ) ^ 2 ∧
      0 < αCRF * (lam + (1 - kap)) ^ 2 + (0 : ℝ) ^ 2 ∧
      0 < αCRF * ((1 - lam) + kap) ^ 2 + (0 : ℝ) ^ 2 ∧
      0 < αCRF * ((1 - lam) + (1 - kap)) ^ 2 + (0 : ℝ) ^ 2) ∧
    (∀ HAA HAB HBA HBB : ℝ → ℝ → ℝ, ∀ lam kap : ℝ,
      (1 - lam) * (1 - kap) + (1 - lam) * kap + lam * (kap - 1) + lam * kap =
        1 - 2 * lam * (1 - kap) ∧
      bilinearHVerbatim HAA HAB HBA HBB lam kap -
        bilinearHRepaired HAA HAB HBA HBB lam kap =
        -2 * lam * (1 - kap) * HBA (1 - lam) kap ∧
      bilinearHVerbatim HAA HAB HBA HBB 1 0 = -HBA 0 0 ∧
      (0 < HBA 0 0 →
        bilinearHVerbatim HAA HAB HBA HBB 1 0 < bilinearHRepaired HAA HAB HBA HBB 1 0) ∧
      bilinearHVerbatim HAA HAB HBA HBB lam 0 -
        alchemicalH (fun t => HAA t 0) (fun t => HBA t 0) lam =
        -2 * lam * HBA (1 - lam) 0) ∧
    (∀ kElec αCRF r q_iX q_jX q_jY lam kap : ℝ,
      softCoreCoulombVerbatim kElec αCRF r q_iX q_jX lam kap -
        softCoreCoulombRepaired kElec αCRF r q_iX q_jY lam kap =
        kElec * q_iX * (q_jX - q_jY) / Real.sqrt (αCRF * (lam + kap) ^ 2 + r ^ 2)) ∧
    (∀ kElec αCRF r q_iA q_jA : ℝ,
      0 < kElec → 0 ≤ αCRF → 0 < r → q_iA ≠ 0 → q_jA ≠ 0 →
      softCoreCoulombRepaired kElec αCRF r q_iA 0 0 0 = 0 ∧
      softCoreCoulombVerbatim kElec αCRF r q_iA q_jA 0 0 ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b lam
    refine ⟨by unfold linearMix; ring, by unfold linearMix; ring, ?_⟩
    intro ha hb hl0 hl1
    unfold linearMix
    nlinarith
  · intro HAA HAB HBA HBB lam kap
    refine ⟨by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold bilinearHRepaired; simp
    · unfold bilinearHRepaired; simp
    · unfold bilinearHRepaired; simp
    · unfold bilinearHRepaired; simp
    · unfold bilinearHRepaired alchemicalH; simp
    · unfold bilinearHRepaired alchemicalH; simp
  · intro uA uB vA vB lam kap
    unfold bilinearHRepaired linearMix
    ring
  · intro αLJ αCRF c126 lam kap hLJ hCRF hc hl0 hl1 hk0 hk1
    have h1 : 0 < lam + kap := by linarith
    have h2 : 0 < lam + (1 - kap) := by linarith
    have h3 : 0 < (1 - lam) + kap := by linarith
    have h4 : 0 < (1 - lam) + (1 - kap) := by linarith
    refine ⟨by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity, by positivity, by positivity⟩
  · intro HAA HAB HBA HBB lam kap
    refine ⟨by ring, ?_, ?_, ?_, ?_⟩
    · unfold bilinearHVerbatim bilinearHRepaired; ring
    · unfold bilinearHVerbatim; simp
    · intro hpos
      unfold bilinearHVerbatim bilinearHRepaired
      norm_num
      linarith
    · unfold bilinearHVerbatim alchemicalH; ring
  · intro kElec αCRF r q_iX q_jX q_jY lam kap
    unfold softCoreCoulombVerbatim softCoreCoulombRepaired
    ring
  · intro kElec αCRF r q_iA q_jA hk hα hr hqi hqj
    constructor
    · unfold softCoreCoulombRepaired; simp
    · unfold softCoreCoulombVerbatim
      have hnum : kElec * (q_iA * q_jA) ≠ 0 := mul_ne_zero (ne_of_gt hk) (mul_ne_zero hqi hqj)
      have hrad : 0 < αCRF * (0 + 0) ^ 2 + r ^ 2 := by positivity
      have hden : Real.sqrt (αCRF * (0 + 0) ^ 2 + r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad)
      exact div_ne_zero hnum hden

/-! ### Theorem Suite 4: 2D-TI Landscape Reconstruction & Verbatim Erratum 4 (`Eqs. 12-15`) -/

/-- **Suite 4 (`Eqs. 12-15`)**:
    Proves exact shift equivariance, idempotence, and tight sandwich bounds
    `min <= expAvg3 <= min + (1/beta) ln 3` for Eq. (15), **Verbatim Erratum 4** (strict
    negative Jensen bias `expAvg3 < (g1 + g2 + g3)/3` whenever estimates are not all equal,
    causing unbiased zero-mean errors to produce a strictly negatively biased surface), and
    exact bilinear-surface forward-Euler asymmetry where diagonal `G_1` (Eq. 12) underestimates
    `a lam + b kap + c lam kap` by `-c dLam dKap` while `G_2, G_3` (Eqs. 13-14) are exact,
    making Eq. (15) strictly worse than even the arithmetic mean. -/
theorem solution_two_d_ti_surface_and_erratum4 :
    (∀ β g1 g2 g3 c : ℝ, 0 < β →
      expAvg3 β (g1 + c) (g2 + c) (g3 + c) = expAvg3 β g1 g2 g3 + c ∧
      expAvg3 β g1 g1 g1 = g1) ∧
    (∀ β g1 g2 g3 : ℝ, 0 < β →
      min g1 (min g2 g3) ≤ expAvg3 β g1 g2 g3 ∧
      expAvg3 β g1 g2 g3 ≤ min g1 (min g2 g3) + (1 / β) * Real.log 3 ∧
      expAvg3 β g1 g2 g3 ≤ (g1 + g2 + g3) / 3 ∧
      ((g1 ≠ g2 ∨ g2 ≠ g3) → expAvg3 β g1 g2 g3 < (g1 + g2 + g3) / 3)) ∧
    (∀ β gStar e1 e2 e3 : ℝ, 0 < β → e1 + e2 + e3 = 0 → (e1 ≠ 0 ∨ e2 ≠ 0 ∨ e3 ≠ 0) →
      expAvg3 β (gStar + e1) (gStar + e2) (gStar + e3) < gStar) ∧
    (∀ β a b c dLam dKap : ℝ, 0 < β → 0 < c → 0 < dLam → 0 < dKap →
      let G1 := twoDtiG1 (bilinearSurface a b c 0 0) a b dLam dKap
      let G2 := twoDtiG2 (bilinearSurface a b c 0 dKap) (a + c * dKap) dLam
      let G3 := twoDtiG3 (bilinearSurface a b c dLam 0) (b + c * dLam) dKap
      G1 = bilinearSurface a b c dLam dKap - c * dLam * dKap ∧
      G2 = bilinearSurface a b c dLam dKap ∧
      G3 = bilinearSurface a b c dLam dKap ∧
      expAvg3 β G1 G2 G3 < (G1 + G2 + G3) / 3 ∧
      (G1 + G2 + G3) / 3 < bilinearSurface a b c dLam dKap) := by
  have hstrict_jensen :
      ∀ β g1 g2 g3 : ℝ, 0 < β → (g1 ≠ g2 ∨ g2 ≠ g3) →
        expAvg3 β g1 g2 g3 < (g1 + g2 + g3) / 3 := by
    intro β g1 g2 g3 hβ hne
    set m := (g1 + g2 + g3) / 3
    set d1 := g1 - m
    set d2 := g2 - m
    set d3 := g3 - m
    have hdsum : d1 + d2 + d3 = 0 := by simp only [d1, d2, d3, m]; ring
    have hle1 : 1 - β * d1 ≤ Real.exp (-β * d1) := by
      have h := Real.add_one_le_exp (-β * d1); linarith
    have hle2 : 1 - β * d2 ≤ Real.exp (-β * d2) := by
      have h := Real.add_one_le_exp (-β * d2); linarith
    have hle3 : 1 - β * d3 ≤ Real.exp (-β * d3) := by
      have h := Real.add_one_le_exp (-β * d3); linarith
    have hnz : d1 ≠ 0 ∨ d2 ≠ 0 ∨ d3 ≠ 0 := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨h1, h2, h3⟩
      rcases hne with h12 | h23
      · apply h12; simp only [d1, d2] at h1 h2; linarith
      · apply h23; simp only [d2, d3] at h2 h3; linarith
    have hsum_gt3 : 3 < Real.exp (-β * d1) + Real.exp (-β * d2) + Real.exp (-β * d3) := by
      have hlin : (1 - β * d1) + (1 - β * d2) + (1 - β * d3) = 3 := by
        calc
          (1 - β * d1) + (1 - β * d2) + (1 - β * d3) = 3 - β * (d1 + d2 + d3) := by ring
          _ = 3 := by rw [hdsum]; ring
      rcases hnz with hd1 | hd2 | hd3
      · have hlt1 : 1 - β * d1 < Real.exp (-β * d1) := by
          have h := Real.add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hβ)) hd1)
          linarith
        linarith
      · have hlt2 : 1 - β * d2 < Real.exp (-β * d2) := by
          have h := Real.add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hβ)) hd2)
          linarith
        linarith
      · have hlt3 : 1 - β * d3 < Real.exp (-β * d3) := by
          have h := Real.add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hβ)) hd3)
          linarith
        linarith
    have hshift :
        ((1 : ℝ) / 3) * (Real.exp (-β * g1) + Real.exp (-β * g2) + Real.exp (-β * g3)) =
          Real.exp (-β * m) *
            (((1 : ℝ) / 3) * (Real.exp (-β * d1) + Real.exp (-β * d2) + Real.exp (-β * d3))) := by
      have h1 : Real.exp (-β * g1) = Real.exp (-β * m) * Real.exp (-β * d1) := by
        rw [← Real.exp_add]; congr 1; simp only [d1]; ring
      have h2 : Real.exp (-β * g2) = Real.exp (-β * m) * Real.exp (-β * d2) := by
        rw [← Real.exp_add]; congr 1; simp only [d2]; ring
      have h3 : Real.exp (-β * g3) = Real.exp (-β * m) * Real.exp (-β * d3) := by
        rw [← Real.exp_add]; congr 1; simp only [d3]; ring
      rw [h1, h2, h3]; ring
    unfold expAvg3
    rw [hshift]
    have havg_gt1 : 1 < ((1 : ℝ) / 3) * (Real.exp (-β * d1) + Real.exp (-β * d2) + Real.exp (-β * d3)) := by
      linarith
    have hlog_pos : 0 < Real.log (((1 : ℝ) / 3) * (Real.exp (-β * d1) + Real.exp (-β * d2) + Real.exp (-β * d3))) :=
      Real.log_pos havg_gt1
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (by linarith)), Real.log_exp]
    have hinv_pos : 0 < 1 / β := one_div_pos.mpr hβ
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    have hterm : -(1 / β) * (-β * m) = m := by field_simp [hβ_ne]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β g1 g2 g3 c hβ
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    constructor
    · unfold expAvg3
      have hfac :
          ((1 : ℝ) / 3) *
              (Real.exp (-β * (g1 + c)) + Real.exp (-β * (g2 + c)) + Real.exp (-β * (g3 + c))) =
            Real.exp (-β * c) *
              (((1 : ℝ) / 3) * (Real.exp (-β * g1) + Real.exp (-β * g2) + Real.exp (-β * g3))) := by
        have h1 : Real.exp (-β * (g1 + c)) = Real.exp (-β * c) * Real.exp (-β * g1) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-β * (g2 + c)) = Real.exp (-β * c) * Real.exp (-β * g2) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 : Real.exp (-β * (g3 + c)) = Real.exp (-β * c) * Real.exp (-β * g3) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h1, h2, h3]; ring
      have hpos : 0 < ((1 : ℝ) / 3) * (Real.exp (-β * g1) + Real.exp (-β * g2) + Real.exp (-β * g3)) := by
        have := Real.exp_pos (-β * g1)
        have := Real.exp_pos (-β * g2)
        have := Real.exp_pos (-β * g3)
        linarith
      rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hpos), Real.log_exp]
      field_simp [hβ_ne]
      ring
    · unfold expAvg3
      have h3 : ((1 : ℝ) / 3) * (Real.exp (-β * g1) + Real.exp (-β * g1) + Real.exp (-β * g1)) =
          Real.exp (-β * g1) := by ring
      rw [h3, Real.log_exp]
      field_simp [hβ_ne]
  · intro β g1 g2 g3 hβ
    set mn := min g1 (min g2 g3)
    have hmn1 : mn ≤ g1 := min_le_left _ _
    have hmn2 : mn ≤ g2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hmn3 : mn ≤ g3 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hS_pos : 0 < ((1 : ℝ) / 3) * (Real.exp (-β * g1) + Real.exp (-β * g2) + Real.exp (-β * g3)) := by
      have := Real.exp_pos (-β * g1); have := Real.exp_pos (-β * g2); have := Real.exp_pos (-β * g3)
      linarith
    have hS_le : ((1 : ℝ) / 3) * (Real.exp (-β * g1) + Real.exp (-β * g2) + Real.exp (-β * g3)) ≤
        Real.exp (-β * mn) := by
      have e1 : Real.exp (-β * g1) ≤ Real.exp (-β * mn) := Real.exp_le_exp.mpr (by nlinarith)
      have e2 : Real.exp (-β * g2) ≤ Real.exp (-β * mn) := Real.exp_le_exp.mpr (by nlinarith)
      have e3 : Real.exp (-β * g3) ≤ Real.exp (-β * mn) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
    have hS_ge : ((1 : ℝ) / 3) * Real.exp (-β * mn) ≤
        ((1 : ℝ) / 3) * (Real.exp (-β * g1) + Real.exp (-β * g2) + Real.exp (-β * g3)) := by
      have he1 := Real.exp_pos (-β * g1)
      have he2 := Real.exp_pos (-β * g2)
      have he3 := Real.exp_pos (-β * g3)
      have hcases : mn = g1 ∨ mn = g2 ∨ mn = g3 := by
        rcases min_choice g1 (min g2 g3) with h1 | h23
        · exact Or.inl h1
        · rcases min_choice g2 g3 with h2 | h3
          · exact Or.inr (Or.inl (h23.trans h2))
          · exact Or.inr (Or.inr (h23.trans h3))
      rcases hcases with h1 | h2 | h3
      · rw [h1]; linarith
      · rw [h2]; linarith
      · rw [h3]; linarith
    have hinv_pos : 0 < 1 / β := one_div_pos.mpr hβ
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    refine ⟨?_, ?_, ?_, hstrict_jensen β g1 g2 g3 hβ⟩
    · unfold expAvg3
      have hlog := Real.log_le_log hS_pos hS_le
      rw [Real.log_exp] at hlog
      have h1 : -(1 / β) * (-β * mn) = mn := by field_simp [hβ_ne]
      nlinarith
    · unfold expAvg3
      have hlog := Real.log_le_log (by positivity) hS_ge
      rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
        Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hlog
      have h1 : -(1 / β) * (-Real.log 3 + -β * mn) = mn + (1 / β) * Real.log 3 := by
        field_simp [hβ_ne]; ring
      nlinarith
    · by_cases heq : g1 = g2 ∧ g2 = g3
      · rcases heq with ⟨h12, h23⟩
        subst h12; subst h23
        unfold expAvg3
        have h3 : ((1 : ℝ) / 3) * (Real.exp (-β * g1) + Real.exp (-β * g1) + Real.exp (-β * g1)) =
            Real.exp (-β * g1) := by ring
        rw [h3, Real.log_exp]
        have hlhs : -(1 / β) * (-β * g1) = g1 := by field_simp [hβ_ne]
        linarith
      · have hne : g1 ≠ g2 ∨ g2 ≠ g3 := by tauto
        exact le_of_lt (hstrict_jensen β g1 g2 g3 hβ hne)
  · intro β gStar e1 e2 e3 hβ hsum hnz
    have hne : gStar + e1 ≠ gStar + e2 ∨ gStar + e2 ≠ gStar + e3 := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨h12, h23⟩
      rcases hnz with h1 | h2 | h3
      · exact h1 (by linarith)
      · exact h2 (by linarith)
      · exact h3 (by linarith)
    have hlt := hstrict_jensen β (gStar + e1) (gStar + e2) (gStar + e3) hβ hne
    have havg : (gStar + e1 + (gStar + e2) + (gStar + e3)) / 3 = gStar := by linarith
    linarith
  · intro β a b c dLam dKap hβ hc hdL hdK
    dsimp only
    have hG1 : twoDtiG1 (bilinearSurface a b c 0 0) a b dLam dKap =
        bilinearSurface a b c dLam dKap - c * dLam * dKap := by
      unfold twoDtiG1 bilinearSurface; ring
    have hG2 : twoDtiG2 (bilinearSurface a b c 0 dKap) (a + c * dKap) dLam =
        bilinearSurface a b c dLam dKap := by
      unfold twoDtiG2 bilinearSurface; ring
    have hG3 : twoDtiG3 (bilinearSurface a b c dLam 0) (b + c * dLam) dKap =
        bilinearSurface a b c dLam dKap := by
      unfold twoDtiG3 bilinearSurface; ring
    have hcd : 0 < c * dLam * dKap := by positivity
    have hne : twoDtiG1 (bilinearSurface a b c 0 0) a b dLam dKap ≠
        twoDtiG2 (bilinearSurface a b c 0 dKap) (a + c * dKap) dLam := by
      rw [hG1, hG2]; linarith
    refine ⟨hG1, hG2, hG3, hstrict_jensen β _ _ _ hβ (Or.inl hne), ?_⟩
    rw [hG1, hG2, hG3]
    linarith

/-! ### Theorem Suite 5: EDS Reference State, Barrier Lowering & Verbatim Erratum 3 (`Eqs. 16-18`) -/

/-- **Suite 5 (`Eqs. 16-18`, `jcc25537-disp-0018`)**:
    Proves soft-minimum sandwich bounds and shift equivariance for `H_EDS` (Eq. 16), exact
    barrier-lowering derivative `dH_EDS / ds = (1 / (beta s^2)) H_Shannon(w) > 0` proving strict
    monotonicity in `s > 0` (and symmetric two-state barrier reduction `V - (1 / (s beta)) ln 2`),
    exact Eq. (17) EDS free-energy identity independent of `s` and `E`, the exact `s = 1`
    equal-sampling offset criterion `E_B - E_A = G_B - G_A`, exactness and gauge invariance of
    repaired Eq. (18), and **Verbatim Erratum 3** (verbatim Eq. 18 with `E_EDS` in the
    denominator fails constant-observable normalization and scales spuriously by `exp(beta Delta)`
    under a constant shift `H_EDS -> H_EDS + Delta`). -/
theorem solution_eds_reference_barrier_and_erratum3 :
    (∀ {N : ℕ}, 0 < N → ∀ β s : ℝ, 0 < β → 0 < s → ∀ H E : Fin N → ℝ, ∀ c : ℝ,
      (∀ j : Fin N, edsH β s H E ≤ H j - E j) ∧
      (2 ≤ N → ∀ j : Fin N, edsH β s H E < H j - E j) ∧
      (∀ m : ℝ, (∀ i : Fin N, m ≤ H i - E i) →
        m - (1 / (s * β)) * Real.log (N : ℝ) ≤ edsH β s H E) ∧
      edsH β s (fun i => H i + c) E = edsH β s H E + c ∧
      edsH β s H (fun i => E i + c) = edsH β s H E - c) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ β : ℝ, 0 < β → ∀ H E : Fin N → ℝ,
      (∀ s : ℝ, 0 < s →
        HasDerivAt (fun s' => edsH β s' H E)
          ((1 / (β * s ^ 2)) * shannonEntropy (edsStateWeights β s H E)) s ∧
        0 < shannonEntropy (edsStateWeights β s H E)) ∧
      (∀ s1 s2 : ℝ, 0 < s1 → s1 < s2 → edsH β s1 H E < edsH β s2 H E)) ∧
    (∀ β s V : ℝ, 0 < β → 0 < s →
      edsH β s (fun _ : Fin 2 => V) (fun _ : Fin 2 => 0) = V - (1 / (s * β)) * Real.log 2) ∧
    (∀ {M : ℕ}, 0 < M → ∀ β : ℝ, 0 < β → ∀ H_EDS H_A H_B : Fin M → ℝ,
      edsDeltaG β H_EDS H_A H_B = freeEnergy β H_B - freeEnergy β H_A) ∧
    (∀ {M : ℕ}, 0 < M → ∀ β : ℝ, 0 < β → ∀ H_A H_B : Fin M → ℝ, ∀ E_A E_B : ℝ,
      partitionZ β (fun x => edsH β 1 (fun i : Fin 2 => if i = 0 then H_A x else H_B x)
          (fun i : Fin 2 => if i = 0 then E_A else E_B)) =
        Real.exp (β * E_A) * partitionZ β H_A + Real.exp (β * E_B) * partitionZ β H_B ∧
      (Real.exp (β * E_A) * partitionZ β H_A = Real.exp (β * E_B) * partitionZ β H_B ↔
        E_B - E_A = freeEnergy β H_B - freeEnergy β H_A)) ∧
    (∀ {M : ℕ}, 0 < M → ∀ β : ℝ, ∀ H_EDS H_w O : Fin M → ℝ, ∀ Δ : ℝ,
      edsTiReweightRepaired β H_EDS H_w O = ensembleAvg β H_w O ∧
      edsTiReweightRepaired β (fun x => H_EDS x + Δ) H_w O =
        edsTiReweightRepaired β H_EDS H_w O) ∧
    (∀ {M : ℕ}, 0 < M → ∀ β : ℝ, 0 < β → ∀ H_EDS H_w O : Fin M → ℝ, ∀ E_EDS h0 c Δ : ℝ,
      edsTiReweightVerbatim β (fun _ => h0) E_EDS H_w (fun _ => c) =
        c * Real.exp (β * (h0 - E_EDS)) ∧
      (c ≠ 0 → h0 ≠ E_EDS →
        edsTiReweightVerbatim β (fun _ => h0) E_EDS H_w (fun _ => c) ≠ c) ∧
      edsTiReweightVerbatim β (fun x => H_EDS x + Δ) E_EDS H_w O =
        Real.exp (β * Δ) * edsTiReweightVerbatim β H_EDS E_EDS H_w O) := by
  have hEnt_pos :
      ∀ {N : ℕ}, 2 ≤ N → ∀ β s : ℝ, ∀ H E : Fin N → ℝ,
        0 < shannonEntropy (edsStateWeights β s H E) := by
    intro N hN β s H E
    have hN0 : 0 < N := by omega
    unfold shannonEntropy
    have hneg :
        ∑ i : Fin N, edsStateWeights β s H E i * Real.log (edsStateWeights β s H E i) < 0 := by
      have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN0⟩, Finset.mem_univ _⟩
      have hneg_term :
          ∀ i ∈ (Finset.univ : Finset (Fin N)),
            edsStateWeights β s H E i * Real.log (edsStateWeights β s H E i) < 0 := by
        intro i _
        have hw_pos := edsStateWeights_pos hN0 β s H E i
        have hw_lt1 := edsStateWeights_lt_one hN β s H E i
        exact mul_neg_of_pos_of_neg hw_pos (Real.log_neg hw_pos hw_lt1)
      have hpos_neg :
          0 < ∑ i : Fin N, -(edsStateWeights β s H E i * Real.log (edsStateWeights β s H E i)) :=
        Finset.sum_pos (fun i hi => neg_pos.mpr (hneg_term i hi)) hne
      rw [Finset.sum_neg_distrib] at hpos_neg
      linarith
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN β s hβ hs H E c
    have hsb : 0 < s * β := mul_pos hs hβ
    have hsb_ne : s * β ≠ 0 := ne_of_gt hsb
    have hinv_pos : 0 < 1 / (s * β) := one_div_pos.mpr hsb
    have hZ_pos : 0 < ∑ i : Fin N, Real.exp (-s * β * (H i - E i)) := edsZ_pos hN β s H E
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      unfold edsH
      have hle : Real.exp (-s * β * (H j - E j)) ≤
          ∑ i : Fin N, Real.exp (-s * β * (H i - E i)) :=
        Finset.single_le_sum (f := fun i : Fin N => Real.exp (-s * β * (H i - E i)))
          (fun i _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ j)
      have hlog := Real.log_le_log (Real.exp_pos _) hle
      rw [Real.log_exp] at hlog
      have h1 : -(1 / (s * β)) * (-s * β * (H j - E j)) = H j - E j := by
        field_simp [hsb_ne]
      nlinarith
    · intro hN2 j
      unfold edsH
      have hlt : Real.exp (-s * β * (H j - E j)) <
          ∑ i : Fin N, Real.exp (-s * β * (H i - E i)) := by
        have hw := edsStateWeights_lt_one hN2 β s H E j
        unfold edsStateWeights at hw
        exact (div_lt_one hZ_pos).mp hw
      have hlog := Real.log_lt_log (Real.exp_pos _) hlt
      rw [Real.log_exp] at hlog
      have h1 : -(1 / (s * β)) * (-s * β * (H j - E j)) = H j - E j := by
        field_simp [hsb_ne]
      nlinarith
    · intro m hm
      unfold edsH
      have hle : ∑ i : Fin N, Real.exp (-s * β * (H i - E i)) ≤
          (N : ℝ) * Real.exp (-s * β * m) := by
        have hsum : ∑ i : Fin N, Real.exp (-s * β * (H i - E i)) ≤
            ∑ _i : Fin N, Real.exp (-s * β * m) := by
          refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ?_
          have hi := hm i
          nlinarith
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hlog := Real.log_le_log hZ_pos hle
      rw [Real.log_mul (ne_of_gt hN_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
      have h1 : -(1 / (s * β)) * (Real.log (N : ℝ) + -s * β * m) =
          m - (1 / (s * β)) * Real.log (N : ℝ) := by
        field_simp [hsb_ne]; ring
      nlinarith
    · unfold edsH
      have hfac :
          ∑ i : Fin N, Real.exp (-s * β * (H i + c - E i)) =
            Real.exp (-s * β * c) * ∑ i : Fin N, Real.exp (-s * β * (H i - E i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Real.exp_add]; congr 1; ring
      rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ_pos), Real.log_exp]
      field_simp [hsb_ne]
      ring
    · unfold edsH
      have hfac :
          ∑ i : Fin N, Real.exp (-s * β * (H i - (E i + c))) =
            Real.exp (s * β * c) * ∑ i : Fin N, Real.exp (-s * β * (H i - E i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Real.exp_add]; congr 1; ring
      rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ_pos), Real.log_exp]
      field_simp [hsb_ne]
      ring
  · intro N hN β hβ H E
    have hN0 : 0 < N := by omega
    refine ⟨fun s hs => ⟨hasDerivAt_edsH_s hN0 β s hβ hs H E, hEnt_pos hN β s H E⟩, ?_⟩
    intro s1 s2 hs1 h12
    have hmono : StrictMonoOn (fun s' => edsH β s' H E) (Set.Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
      · intro s hs
        exact (hasDerivAt_edsH_s hN0 β s hβ hs H E).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ioi] at hs
        have hs_pos : 0 < s := hs
        rw [(hasDerivAt_edsH_s hN0 β s hβ hs_pos H E).deriv]
        have hEnt := hEnt_pos hN β s H E
        positivity
    exact hmono hs1 (lt_trans hs1 h12) h12
  · intro β s V hβ hs
    unfold edsH
    have hsb_ne : s * β ≠ 0 := ne_of_gt (mul_pos hs hβ)
    rw [Fin.sum_univ_two]
    have h2 : Real.exp (-s * β * (V - 0)) + Real.exp (-s * β * (V - 0)) =
        2 * Real.exp (-s * β * V) := by simp only [sub_zero]; ring
    rw [h2, Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    field_simp [hsb_ne]
    ring
  · intro M hM β hβ H_EDS H_A H_B
    unfold edsDeltaG
    rw [ensembleAvg_eq_div, ensembleAvg_eq_div]
    have hZ_EDS_ne : partitionZ β H_EDS ≠ 0 := ne_of_gt (partitionZ_pos hM β H_EDS)
    have hnumB :
        ∑ x : Fin M, Real.exp (-β * H_EDS x) * Real.exp (-β * (H_B x - H_EDS x)) =
          partitionZ β H_B := by
      unfold partitionZ
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    have hnumA :
        ∑ x : Fin M, Real.exp (-β * H_EDS x) * Real.exp (-β * (H_A x - H_EDS x)) =
          partitionZ β H_A := by
      unfold partitionZ
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [hnumB, hnumA, div_div_div_cancel_right₀ hZ_EDS_ne]
    rw [Real.log_div (ne_of_gt (partitionZ_pos hM β H_B)) (ne_of_gt (partitionZ_pos hM β H_A))]
    unfold freeEnergy
    ring
  · intro M hM β hβ H_A H_B E_A E_B
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    constructor
    · unfold partitionZ edsH
      have hterm :
          ∀ x : Fin M,
            Real.exp (-β * (-(1 / (1 * β)) *
              Real.log (∑ i : Fin 2, Real.exp (-1 * β *
                ((if i = 0 then H_A x else H_B x) - (if i = 0 then E_A else E_B)))))) =
              Real.exp (β * E_A) * Real.exp (-β * H_A x) +
                Real.exp (β * E_B) * Real.exp (-β * H_B x) := by
        intro x
        have hsum_pos :
            0 < ∑ i : Fin 2, Real.exp (-1 * β *
              ((if i = 0 then H_A x else H_B x) - (if i = 0 then E_A else E_B))) := by
          rw [Fin.sum_univ_two]
          exact add_pos (Real.exp_pos _) (Real.exp_pos _)
        have harg :
            -β * (-(1 / (1 * β)) * Real.log (∑ i : Fin 2, Real.exp (-1 * β *
              ((if i = 0 then H_A x else H_B x) - (if i = 0 then E_A else E_B))))) =
            Real.log (∑ i : Fin 2, Real.exp (-1 * β *
              ((if i = 0 then H_A x else H_B x) - (if i = 0 then E_A else E_B)))) := by
          field_simp [hβ_ne]
        rw [harg, Real.exp_log hsum_pos, Fin.sum_univ_two]
        simp only [ite_true, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one, ite_false]
        have ha : Real.exp (-1 * β * (H_A x - E_A)) = Real.exp (β * E_A) * Real.exp (-β * H_A x) := by
          rw [← Real.exp_add]; congr 1; ring
        have hb : Real.exp (-1 * β * (H_B x - E_B)) = Real.exp (β * E_B) * Real.exp (-β * H_B x) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [ha, hb]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    · have hZA := partitionZ_pos hM β H_A
      have hZB := partitionZ_pos hM β H_B
      constructor
      · intro heq
        have hlog := congrArg Real.log heq
        rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZA),
          Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZB),
          Real.log_exp, Real.log_exp] at hlog
        unfold freeEnergy
        have h1 : β * (E_B - E_A) = Real.log (partitionZ β H_A) - Real.log (partitionZ β H_B) := by
          linarith
        calc
          E_B - E_A = (β * (E_B - E_A)) / β := by field_simp [hβ_ne]
          _ = (Real.log (partitionZ β H_A) - Real.log (partitionZ β H_B)) / β := by rw [h1]
          _ = -(1 / β) * Real.log (partitionZ β H_B) - -(1 / β) * Real.log (partitionZ β H_A) := by
                field_simp [hβ_ne]; ring
      · intro heq
        unfold freeEnergy at heq
        have hlog :
            β * E_A + Real.log (partitionZ β H_A) = β * E_B + Real.log (partitionZ β H_B) := by
          have hmul := congrArg (fun t => β * t) heq
          have h1 : β * (-(1 / β) * Real.log (partitionZ β H_B) -
              -(1 / β) * Real.log (partitionZ β H_A)) =
            Real.log (partitionZ β H_A) - Real.log (partitionZ β H_B) := by
            field_simp [hβ_ne]; ring
          linarith
        have hexp := congrArg Real.exp hlog
        rw [Real.exp_add, Real.exp_add, Real.exp_log hZA, Real.exp_log hZB] at hexp
        exact hexp
  · intro M hM β H_EDS H_w O Δ
    have h1 : edsTiReweightRepaired β H_EDS H_w O = ensembleAvg β H_w O :=
      xtiReweight_exact hM β H_EDS H_w O
    have h2 : edsTiReweightRepaired β (fun x => H_EDS x + Δ) H_w O = ensembleAvg β H_w O :=
      xtiReweight_exact hM β (fun x => H_EDS x + Δ) H_w O
    exact ⟨h1, h2.trans h1.symm⟩
  · intro M hM β hβ H_EDS H_w O E_EDS h0 c Δ
    have hconst :
        edsTiReweightVerbatim β (fun _ => h0) E_EDS H_w (fun _ => c) =
          c * Real.exp (β * (h0 - E_EDS)) := by
      unfold edsTiReweightVerbatim
      rw [ensembleAvg_eq_div, ensembleAvg_eq_div]
      have hZ0_ne : partitionZ β (fun _ : Fin M => h0) ≠ 0 :=
        ne_of_gt (partitionZ_pos hM β (fun _ : Fin M => h0))
      rw [div_div_div_cancel_right₀ hZ0_ne]
      have hnum :
          ∑ x : Fin M, Real.exp (-β * h0) * (c * Real.exp (-β * (H_w x - h0))) =
            c * partitionZ β H_w := by
        unfold partitionZ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        calc
          Real.exp (-β * h0) * (c * Real.exp (-β * (H_w x - h0))) =
              c * (Real.exp (-β * h0) * Real.exp (-β * (H_w x - h0))) := by ring
          _ = c * Real.exp (-β * h0 + -β * (H_w x - h0)) := by rw [← Real.exp_add]
          _ = c * Real.exp (-β * H_w x) := by congr 2; ring
      have hden :
          ∑ x : Fin M, Real.exp (-β * h0) * Real.exp (-β * (H_w x - E_EDS)) =
            Real.exp (-β * (h0 - E_EDS)) * partitionZ β H_w := by
        unfold partitionZ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hnum, hden]
      have hZw_ne : partitionZ β H_w ≠ 0 := ne_of_gt (partitionZ_pos hM β H_w)
      have hexp_inv : (Real.exp (-β * (h0 - E_EDS)))⁻¹ = Real.exp (β * (h0 - E_EDS)) := by
        rw [← Real.exp_neg]; congr 1; ring
      calc
        c * partitionZ β H_w / (Real.exp (-β * (h0 - E_EDS)) * partitionZ β H_w) =
            c * (Real.exp (-β * (h0 - E_EDS)))⁻¹ := by
              field_simp [hZw_ne, ne_of_gt (Real.exp_pos _)]
        _ = c * Real.exp (β * (h0 - E_EDS)) := by rw [hexp_inv]
    refine ⟨hconst, ?_, ?_⟩
    · intro hc hne
      rw [hconst]
      intro heq
      have h1 : Real.exp (β * (h0 - E_EDS)) = 1 := by
        have hmul : c * Real.exp (β * (h0 - E_EDS)) = c * 1 := by linarith
        exact mul_left_cancel₀ hc hmul
      have h0arg : β * (h0 - E_EDS) = 0 := by
        have := congrArg Real.log h1
        rwa [Real.log_exp, Real.log_one] at this
      have hdiff : h0 - E_EDS = 0 := (mul_eq_zero.mp h0arg).resolve_left (ne_of_gt hβ)
      exact hne (sub_eq_zero.mp hdiff)
    · unfold edsTiReweightVerbatim
      rw [ensembleAvg_eq_div, ensembleAvg_eq_div, ensembleAvg_eq_div, ensembleAvg_eq_div]
      have hZ1_ne : partitionZ β (fun x => H_EDS x + Δ) ≠ 0 :=
        ne_of_gt (partitionZ_pos hM β (fun x => H_EDS x + Δ))
      have hZ0_ne : partitionZ β H_EDS ≠ 0 := ne_of_gt (partitionZ_pos hM β H_EDS)
      rw [div_div_div_cancel_right₀ hZ1_ne, div_div_div_cancel_right₀ hZ0_ne]
      have hnum_eq :
          ∑ x : Fin M,
              Real.exp (-β * (H_EDS x + Δ)) * (O x * Real.exp (-β * (H_w x - (H_EDS x + Δ)))) =
            ∑ x : Fin M,
              Real.exp (-β * H_EDS x) * (O x * Real.exp (-β * (H_w x - H_EDS x))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        calc
          Real.exp (-β * (H_EDS x + Δ)) * (O x * Real.exp (-β * (H_w x - (H_EDS x + Δ)))) =
              (Real.exp (-β * (H_EDS x + Δ)) * Real.exp (-β * (H_w x - (H_EDS x + Δ)))) * O x := by
                ring
          _ = Real.exp (-β * (H_EDS x + Δ) + -β * (H_w x - (H_EDS x + Δ))) * O x := by
                rw [← Real.exp_add]
          _ = Real.exp (-β * H_EDS x + -β * (H_w x - H_EDS x)) * O x := by congr 2; ring
          _ = (Real.exp (-β * H_EDS x) * Real.exp (-β * (H_w x - H_EDS x))) * O x := by
                rw [Real.exp_add]
          _ = Real.exp (-β * H_EDS x) * (O x * Real.exp (-β * (H_w x - H_EDS x))) := by ring
      have hden_eq :
          ∑ x : Fin M, Real.exp (-β * (H_EDS x + Δ)) * Real.exp (-β * (H_w x - E_EDS)) =
            Real.exp (-β * Δ) *
              ∑ x : Fin M, Real.exp (-β * H_EDS x) * Real.exp (-β * (H_w x - E_EDS)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hnum_eq, hden_eq]
      have hexp_inv : (Real.exp (-β * Δ))⁻¹ = Real.exp (β * Δ) := by
        rw [← Real.exp_neg]; congr 1; ring
      have hexp_ne : Real.exp (-β * Δ) ≠ 0 := ne_of_gt (Real.exp_pos _)
      set A := ∑ x : Fin M, Real.exp (-β * H_EDS x) * (O x * Real.exp (-β * (H_w x - H_EDS x)))
      set B := ∑ x : Fin M, Real.exp (-β * H_EDS x) * Real.exp (-β * (H_w x - E_EDS))
      calc
        A / (Real.exp (-β * Δ) * B) = (Real.exp (-β * Δ))⁻¹ * (A / B) := by
          rw [div_mul_eq_div_div, div_eq_inv_mul]
          ring
        _ = Real.exp (β * Δ) * (A / B) := by rw [hexp_inv]

/-! ### Theorem Suite 6: Four-State `K_4` Cycle Algebra, Harmonic Restraint & Verbatim Erratum 5a -/

/-- **Suite 6 (`Eqs. 19-21`, `Tables 1, 2, 5`)**:
    Proves exact `K_4` cycle closure and `DeltaDeltaG` path independence for state functions, exact
    Betti-number `beta_1(K_4) = 3` linear dependencies among the 5 cycles for arbitrary noisy
    measurements, exact EDS-TI diagonal bridge identities (Eqs. 19-20) and shared-bridge
    cancellations (`c_{GH-GD-AD} + c_{AH-AD-GD} = 0` and `c_{GH-GD-AH} + c_{AH-AD-GH} = 0`),
    exact 3D isotropic harmonic distance-restraint Gaussian partition integral (from Mathlib
    `integral_gaussian`), force-constant shift law `(3 / (2 beta)) ln(k_2 / k_1)` and dummy-state
    restraint cancellation, plus **Verbatim Erratum 5a** (proving both independent quadrature
    `sigma_Omega^quad <= (1/15) sigma_Sigma` and even 100%-correlated Cauchy-Schwarz
    `sigma_Omega^lin <= (sqrt(73)/60) sigma_Sigma < (1/4) sigma_Sigma`, refuting the inflated
    `sigma_Omega = sigma_Sigma / 4` published across all 10 rows of Tables 2 and 5). -/
theorem solution_thermodynamic_cycles_restraint_and_erratum5 :
    (∀ G_GH G_AH G_GD G_AD : ℝ,
      let e := edgesFromPotentials G_GH G_AH G_GD G_AD
      cyc4Circle e = 0 ∧ cycGH_GD_AH e = 0 ∧ cycGH_GD_AD e = 0 ∧
      cycAH_AD_GD e = 0 ∧ cycAH_AD_GH e = 0 ∧
      cycleSigma e = 0 ∧ cycleOmega e = 0 ∧
      e.dG_GH_AH - e.dG_GD_AD = e.dG_GH_GD - e.dG_AH_AD) ∧
    (∀ e : FourStateEdges,
      cycAH_AD_GD e - cycGH_GD_AH e = cyc4Circle e ∧
      cycAH_AD_GH e - cycGH_GD_AD e = cyc4Circle e) ∧
    (∀ G_RG G_RA G_GH G_GD G_AH G_AD : ℝ,
      edsTiDiagGH_AD (G_GH - G_RG) (G_RA - G_RG) (G_AD - G_RA) = G_AD - G_GH ∧
      edsTiDiagGD_AH (G_GD - G_RG) (G_RA - G_RG) (G_AH - G_RA) = G_AH - G_GD) ∧
    (∀ dG_GH_AH dG_GD_AD dG_RG_GH dG_RG_GD dG_RG_RA dG_RA_AH dG_RA_AD : ℝ,
      let e : FourStateEdges := {
        dG_GH_AH := dG_GH_AH
        dG_GD_AD := dG_GD_AD
        dG_GH_GD := dG_RG_GD - dG_RG_GH
        dG_AH_AD := dG_RA_AD - dG_RA_AH
        dG_GH_AD := edsTiDiagGH_AD dG_RG_GH dG_RG_RA dG_RA_AD
        dG_GD_AH := edsTiDiagGD_AH dG_RG_GD dG_RG_RA dG_RA_AH
      }
      cycGH_GD_AD e + cycAH_AD_GD e = 0 ∧
      cycGH_GD_AH e + cycAH_AD_GH e = 0) ∧
    (∀ β kr : ℝ, 0 < β → 0 < kr →
      (∫ x : ℝ, Real.exp (-(β * kr / 2) * x ^ 2)) ^ 3 = restraintZ3D β kr) ∧
    (∀ β k1 k2 V0 G_KGK G_KAK : ℝ, 0 < β → 0 < k1 → k1 < k2 → 0 < V0 →
      restraintFreeEnergy β k2 V0 - restraintFreeEnergy β k1 V0 =
        (3 / (2 * β)) * Real.log (k2 / k1) ∧
      0 < restraintFreeEnergy β k2 V0 - restraintFreeEnergy β k1 V0 ∧
      (G_KAK + restraintFreeEnergy β k2 V0) - (G_KGK + restraintFreeEnergy β k2 V0) =
        G_KAK - G_KGK) ∧
    (∀ s0 s1 s2 s3 s4 : ℝ, 0 ≤ s0 → 0 ≤ s1 → 0 ≤ s2 → 0 ≤ s3 → 0 ≤ s4 →
      0 < sigmaErrQuad s0 s1 s2 s3 s4 →
      omegaErrQuad s0 s1 s2 s3 s4 ≤ ((1 : ℝ) / 15) * sigmaErrQuad s0 s1 s2 s3 s4 ∧
      omegaErrQuad s0 s1 s2 s3 s4 ≤ omegaErrLinear s0 s1 s2 s3 s4 ∧
      omegaErrLinear s0 s1 s2 s3 s4 ≤
        (Real.sqrt 73 / 60) * sigmaErrQuad s0 s1 s2 s3 s4 ∧
      omegaErrLinear s0 s1 s2 s3 s4 <
        ((1 : ℝ) / 4) * sigmaErrQuad s0 s1 s2 s3 s4) ∧
    (omegaErrQuad ((14 : ℝ) / 10) ((21 : ℝ) / 10) ((14 : ℝ) / 10) ((20 : ℝ) / 10) ((15 : ℝ) / 10) <
        omegaErrLinear ((14 : ℝ) / 10) ((21 : ℝ) / 10) ((14 : ℝ) / 10) ((20 : ℝ) / 10) ((15 : ℝ) / 10) ∧
      omegaErrLinear ((14 : ℝ) / 10) ((21 : ℝ) / 10) ((14 : ℝ) / 10) ((20 : ℝ) / 10) ((15 : ℝ) / 10) <
        (1 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G_GH G_AH G_GD G_AD
    dsimp only
    unfold edgesFromPotentials cyc4Circle cycGH_GD_AH cycGH_GD_AD cycAH_AD_GD cycAH_AD_GH
      cycleSigma cycleOmega
    refine ⟨by ring, by ring, by ring, by ring, by ring, ?_, ?_, by ring⟩
    · unfold cyc4Circle cycGH_GD_AH cycGH_GD_AD cycAH_AD_GD cycAH_AD_GH
      dsimp only
      rw [show G_AH - G_GH + (G_AD - G_AH) - (G_AD - G_GD) - (G_GD - G_GH) = 0 by ring,
        show G_GD - G_GH + (G_AH - G_GD) - (G_AH - G_GH) = 0 by ring,
        show G_GD - G_GH + (G_AD - G_GD) - (G_AD - G_GH) = 0 by ring,
        show G_AD - G_AH - (G_AD - G_GD) + (G_AH - G_GD) = 0 by ring,
        show G_AD - G_AH - (G_AD - G_GH) + (G_AH - G_GH) = 0 by ring]
      norm_num
    · unfold cyc4Circle cycGH_GD_AH cycGH_GD_AD cycAH_AD_GD cycAH_AD_GH
      dsimp only
      rw [show G_AH - G_GH + (G_AD - G_AH) - (G_AD - G_GD) - (G_GD - G_GH) = 0 by ring,
        show G_GD - G_GH + (G_AH - G_GD) - (G_AH - G_GH) = 0 by ring,
        show G_GD - G_GH + (G_AD - G_GD) - (G_AD - G_GH) = 0 by ring,
        show G_AD - G_AH - (G_AD - G_GD) + (G_AH - G_GD) = 0 by ring,
        show G_AD - G_AH - (G_AD - G_GH) + (G_AH - G_GH) = 0 by ring]
      norm_num
  · intro e
    unfold cycAH_AD_GD cycGH_GD_AH cycAH_AD_GH cycGH_GD_AD cyc4Circle
    constructor <;> ring
  · intro G_RG G_RA G_GH G_GD G_AH G_AD
    unfold edsTiDiagGH_AD edsTiDiagGD_AH
    constructor <;> ring
  · intro dG_GH_AH dG_GD_AD dG_RG_GH dG_RG_GD dG_RG_RA dG_RA_AH dG_RA_AD
    dsimp only
    unfold cycGH_GD_AD cycAH_AD_GD cycGH_GD_AH cycAH_AD_GH edsTiDiagGH_AD edsTiDiagGD_AH
    constructor <;> ring
  · intro β kr hβ hkr
    unfold restraintZ3D
    have hg := integral_gaussian (β * kr / 2)
    have hdiv : Real.pi / (β * kr / 2) = 2 * Real.pi / (β * kr) := by
      have hne : β * kr ≠ 0 := ne_of_gt (mul_pos hβ hkr)
      field_simp [hne]
    rw [hg, hdiv]
  · intro β k1 k2 V0 G_KGK G_KAK hβ hk1 h12 hV0
    have hk2 : 0 < k2 := lt_trans hk1 h12
    have hZ1 : 0 < restraintZ3D β k1 := by
      unfold restraintZ3D
      have hpi := Real.pi_pos
      positivity
    have hZ2 : 0 < restraintZ3D β k2 := by
      unfold restraintZ3D
      have hpi := Real.pi_pos
      positivity
    have hdiff :
        restraintFreeEnergy β k2 V0 - restraintFreeEnergy β k1 V0 =
          (3 / (2 * β)) * Real.log (k2 / k1) := by
      unfold restraintFreeEnergy
      rw [Real.log_div (ne_of_gt hZ2) (ne_of_gt hV0),
        Real.log_div (ne_of_gt hZ1) (ne_of_gt hV0)]
      unfold restraintZ3D
      rw [Real.log_pow, Real.log_pow, Real.log_sqrt (by have := Real.pi_pos; positivity),
        Real.log_sqrt (by have := Real.pi_pos; positivity)]
      have hpi2 : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
      rw [Real.log_div (ne_of_gt hpi2) (ne_of_gt (mul_pos hβ hk2)),
        Real.log_div (ne_of_gt hpi2) (ne_of_gt (mul_pos hβ hk1)),
        Real.log_mul (ne_of_gt hβ) (ne_of_gt hk2),
        Real.log_mul (ne_of_gt hβ) (ne_of_gt hk1),
        Real.log_div (ne_of_gt hk2) (ne_of_gt hk1)]
      push_cast
      ring
    refine ⟨hdiff, ?_, by ring⟩
    rw [hdiff]
    have hgt1 : 1 < k2 / k1 := (one_lt_div hk1).mpr h12
    have hlog_pos : 0 < Real.log (k2 / k1) := Real.log_pos hgt1
    positivity
  · intro s0 s1 s2 s3 s4 h0 h1 h2 h3 h4 hS_pos
    unfold sigmaErrQuad at hS_pos
    unfold omegaErrQuad omegaErrLinear sigmaErrQuad
    set Q := s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2 + s4 ^ 2
    have hQ_pos : 0 < Q := by
      by_contra hle
      push Not at hle
      have h0' : Real.sqrt Q = 0 := Real.sqrt_eq_zero_of_nonpos hle
      linarith
    have hquad_le :
        ((1 : ℝ) / 5) *
            Real.sqrt ((s0 / 4) ^ 2 + (s1 / 3) ^ 2 + (s2 / 3) ^ 2 + (s3 / 3) ^ 2 + (s4 / 3) ^ 2) ≤
          ((1 : ℝ) / 15) * Real.sqrt Q := by
      have hinner :
          (s0 / 4) ^ 2 + (s1 / 3) ^ 2 + (s2 / 3) ^ 2 + (s3 / 3) ^ 2 + (s4 / 3) ^ 2 ≤
            ((1 : ℝ) / 3) ^ 2 * Q := by
        simp only [Q]
        nlinarith [sq_nonneg s0]
      have hsq := Real.sqrt_le_sqrt hinner
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ ((1 : ℝ) / 3) ^ 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)] at hsq
      linarith
    have hq_le_l :
        ((1 : ℝ) / 5) *
            Real.sqrt ((s0 / 4) ^ 2 + (s1 / 3) ^ 2 + (s2 / 3) ^ 2 + (s3 / 3) ^ 2 + (s4 / 3) ^ 2) ≤
          ((1 : ℝ) / 5) * (s0 / 4 + s1 / 3 + s2 / 3 + s3 / 3 + s4 / 3) := by
      have hsum_nn : 0 ≤ s0 / 4 + s1 / 3 + s2 / 3 + s3 / 3 + s4 / 3 := by linarith
      have hsq_le :
          (s0 / 4) ^ 2 + (s1 / 3) ^ 2 + (s2 / 3) ^ 2 + (s3 / 3) ^ 2 + (s4 / 3) ^ 2 ≤
            (s0 / 4 + s1 / 3 + s2 / 3 + s3 / 3 + s4 / 3) ^ 2 := by
        nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3, mul_nonneg h0 h4,
          mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h2 h3,
          mul_nonneg h2 h4, mul_nonneg h3 h4]
      have hrt := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq hsum_nn] at hrt
      linarith
    have hcs :
        ((1 : ℝ) / 5) * (s0 / 4 + s1 / 3 + s2 / 3 + s3 / 3 + s4 / 3) ≤
          (Real.sqrt 73 / 60) * Real.sqrt Q := by
      -- Exact Cauchy-Schwarz via Lagrange's identity:
      -- (73/144) * Q - (s0/4 + s1/3 + s2/3 + s3/3 + s4/3)^2 = sum_{i<j} (w_i s_j - w_j s_i)^2 >= 0
      have hlag :
          (s0 / 4 + s1 / 3 + s2 / 3 + s3 / 3 + s4 / 3) ^ 2 ≤ ((73 : ℝ) / 144) * Q := by
        simp only [Q]
        have hdiff :
            ((73 : ℝ) / 144) * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2 + s4 ^ 2) -
              (s0 / 4 + s1 / 3 + s2 / 3 + s3 / 3 + s4 / 3) ^ 2 =
            (s0 / 3 - s1 / 4) ^ 2 + (s0 / 3 - s2 / 4) ^ 2 + (s0 / 3 - s3 / 4) ^ 2 +
              (s0 / 3 - s4 / 4) ^ 2 + (s1 / 3 - s2 / 3) ^ 2 + (s1 / 3 - s3 / 3) ^ 2 +
              (s1 / 3 - s4 / 3) ^ 2 + (s2 / 3 - s3 / 3) ^ 2 + (s2 / 3 - s4 / 3) ^ 2 +
              (s3 / 3 - s4 / 3) ^ 2 := by ring
        have hnn :
            0 ≤ (s0 / 3 - s1 / 4) ^ 2 + (s0 / 3 - s2 / 4) ^ 2 + (s0 / 3 - s3 / 4) ^ 2 +
              (s0 / 3 - s4 / 4) ^ 2 + (s1 / 3 - s2 / 3) ^ 2 + (s1 / 3 - s3 / 3) ^ 2 +
              (s1 / 3 - s4 / 3) ^ 2 + (s2 / 3 - s3 / 3) ^ 2 + (s2 / 3 - s4 / 3) ^ 2 +
              (s3 / 3 - s4 / 3) ^ 2 := by positivity
        linarith
      have hsum_nn : 0 ≤ s0 / 4 + s1 / 3 + s2 / 3 + s3 / 3 + s4 / 3 := by linarith
      have hrt := Real.sqrt_le_sqrt hlag
      rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 73 / 144),
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 73),
        show Real.sqrt 144 = 12 by
          rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hrt
      linarith
    have h73_lt : Real.sqrt 73 / 60 < (1 : ℝ) / 4 := by
      have hlt : Real.sqrt 73 < 15 := by
        rw [show (15 : ℝ) = Real.sqrt 225 by
          rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    refine ⟨hquad_le, hq_le_l, hcs, ?_⟩
    exact lt_of_le_of_lt hcs (mul_lt_mul_of_pos_right h73_lt hS_pos)
  · constructor
    · unfold omegaErrQuad omegaErrLinear
      have hlt :
          Real.sqrt ((((14 : ℝ) / 10) / 4) ^ 2 + (((21 : ℝ) / 10) / 3) ^ 2 +
              (((14 : ℝ) / 10) / 3) ^ 2 + (((20 : ℝ) / 10) / 3) ^ 2 +
              (((15 : ℝ) / 10) / 3) ^ 2) <
            ((14 : ℝ) / 10) / 4 + ((21 : ℝ) / 10) / 3 + ((14 : ℝ) / 10) / 3 +
              ((20 : ℝ) / 10) / 3 + ((15 : ℝ) / 10) / 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
    · unfold omegaErrLinear
      norm_num

/-! ### Theorem Suite 7: Prolongation Criteria, Multistate Scaling, OppA Benchmarks & Erratum 5b -/

/-- **Suite 7 (`Eqs. 22-25`, `Tables 1-5`)**:
    Proves exact unit sum of composite trapezoidal weights on arbitrary grids `0 = lam_0 < ... < lam_{N-1} = 1`,
    exact prolongation accuracy triangle bound (Eqs. 22-23) and `sqrt(M)`-stricter quadrature
    precision bound (Eqs. 24-25), exact multistate vs. pairwise scaling `N_H(N_H - 1)/2 > N_H`
    for `N_H >= 4`, concrete Table 1-3 OppA structural-water displacement benchmarks
    (`DeltaDeltaG ~ 13.5 kJ/mol`, EDS-TI exact diagonal cancellations, 2D-TI downward shift), and
    **Verbatim Erratum 5b** (refuting the Predictive Analysis prose swap between `GH-AD` and
    `GD-AH` at `20 ns` against Tables 1 and 4). -/
theorem solution_convergence_criteria_scaling_and_benchmarks :
    (∀ {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℝ),
      lam ⟨0, by omega⟩ = 0 → lam ⟨N - 1, by omega⟩ = 1 →
      ∑ i : Fin N, trapWeight hN lam i = 1) ∧
    (∀ {M : ℕ}, 0 < M → ∀ eps : ℝ, 0 < eps → ∀ e : Fin M → ℝ,
      (∀ i : Fin M, |e i| ≤ eps / (M : ℝ)) →
      |∑ i : Fin M, e i| ≤ eps) ∧
    (∀ {M : ℕ}, 2 ≤ M → ∀ eps : ℝ, 0 < eps → ∀ s : Fin M → ℝ,
      (∀ i : Fin M, 0 ≤ s i ∧ s i ≤ eps / (M : ℝ)) →
      Real.sqrt (∑ i : Fin M, (s i) ^ 2) ≤ eps / Real.sqrt (M : ℝ) ∧
      Real.sqrt (∑ i : Fin M, (s i) ^ 2) < eps) ∧
    (pairwiseCount 4 = 6 ∧
      (∀ n : ℕ, 2 * pairwiseCount n = n * (n - 1)) ∧
      (∀ n : ℕ, 4 ≤ n → n < pairwiseCount n)) ∧
    (witnessTable1BAR.dG_GH_AH - witnessTable1BAR.dG_GD_AD = (134 : ℝ) / 10 ∧
      witnessTable1BAR.dG_GH_GD - witnessTable1BAR.dG_AH_AD = (136 : ℝ) / 10 ∧
      cycleSigma witnessTable1BAR = (14 : ℝ) / 10 ∧
      cycleOmega witnessTable1BAR = (9 : ℝ) / 100 ∧
      cycleSigma witnessTable1EDS = (99 : ℝ) / 10 ∧
      cycleOmega witnessTable1EDS = (373 : ℝ) / 600 ∧
      cyc4Circle witnessTable1EDSTI = -(19 : ℝ) / 10 ∧
      cycGH_GD_AD witnessTable1EDSTI + cycAH_AD_GD witnessTable1EDSTI = 0 ∧
      cycGH_GD_AH witnessTable1EDSTI + cycAH_AD_GH witnessTable1EDSTI = 0 ∧
      witnessTable1TwoDTI.dG_GH_AH < witnessTable1BAR.dG_GH_AH ∧
      witnessTable1TwoDTI.dG_GD_AD < witnessTable1BAR.dG_GD_AD ∧
      witnessTable1TwoDTI.dG_AH_AD < witnessTable1BAR.dG_AH_AD ∧
      witnessTable1TwoDTI.dG_GH_AD < witnessTable1BAR.dG_GH_AD ∧
      witnessTable1TwoDTI.dG_GD_AH < witnessTable1BAR.dG_GD_AH) ∧
    (|witnessTable4EDS.dG_GH_AD - witnessTable1EDS.dG_GH_AD| = (7 : ℝ) / 10 ∧
      |witnessTable4EDS.dG_GH_AD - witnessTable1EDS.dG_GH_AD| <
        witnessMaurer2018Params.halfKBT_kJmol ∧
      |witnessTable4EDS.dG_GD_AH - witnessTable1EDS.dG_GD_AH| = (19 : ℝ) / 10 ∧
      witnessMaurer2018Params.halfKBT_kJmol <
        |witnessTable4EDS.dG_GD_AH - witnessTable1EDS.dG_GD_AH|) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Composite trapezoidal weight sum telescopes to lam(N-1) - lam(0) = 1
    intro N hN lam h0 hlast
    set f : ℕ → ℝ := fun k => if hk : k < N then lam ⟨k, hk⟩ else 0
    have hf0 : f 0 = 0 := by simp only [f, dif_pos (by omega : 0 < N), h0]
    have hflast : f (N - 1) = 1 := by simp only [f, dif_pos (by omega : N - 1 < N), hlast]
    set t : ℕ → ℝ := fun k =>
      if k = 0 then ((1 : ℝ) / 2) * (f 1 - f 0)
      else if k = N - 1 then ((1 : ℝ) / 2) * (f (N - 1) - f (N - 2))
      else ((1 : ℝ) / 2) * ((f (k + 1) - f k) + (f k - f (k - 1)))
    have hrew_all : ∑ i : Fin N, trapWeight hN lam i = ∑ k ∈ Finset.range N, t k := by
      rw [← Fin.sum_univ_eq_sum_range t]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold trapWeight
      simp only [t]
      by_cases hk0 : i.1 = 0
      · simp only [hk0, ↓reduceDIte, ↓reduceIte, f, dif_pos (by omega : 1 < N),
          dif_pos (by omega : 0 < N)]
      · by_cases hkl : i.1 = N - 1
        · rw [dif_neg hk0, if_neg hk0, dif_pos hkl, if_pos hkl]
          simp only [f, dif_pos (by omega : N - 1 < N), dif_pos (by omega : N - 2 < N)]
        · rw [dif_neg hk0, if_neg hk0, dif_neg hkl, if_neg hkl]
          simp only [f, dif_pos (by omega : i.1 + 1 < N), dif_pos i.2,
            dif_pos (by omega : i.1 - 1 < N)]
          ring
    rw [hrew_all]
    have hN_eq : N = (N - 2) + 1 + 1 := by omega
    have hsum_split :
        ∑ k ∈ Finset.range N, t k =
          (∑ k ∈ Finset.range (N - 2), t (k + 1)) + t 0 + t (N - 1) := by
      have h1 : Finset.range N = Finset.range ((N - 2) + 1 + 1) := congrArg Finset.range hN_eq
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ']
      have hlast_idx : (N - 2) + 1 = N - 1 := by omega
      rw [hlast_idx]
    rw [hsum_split]
    have ht0 : t 0 = ((1 : ℝ) / 2) * (f 1 - f 0) := by simp only [t, ↓reduceIte]
    have htlast : t (N - 1) = ((1 : ℝ) / 2) * (f (N - 1) - f (N - 2)) := by
      have hne0 : N - 1 ≠ 0 := by omega
      simp only [t, hne0, ↓reduceIte]
    have hmid :
        ∑ k ∈ Finset.range (N - 2), t (k + 1) =
          ((1 : ℝ) / 2) * (∑ k ∈ Finset.range (N - 2), (f (k + 2) - f (k + 1))) +
            ((1 : ℝ) / 2) * (∑ k ∈ Finset.range (N - 2), (f (k + 1) - f k)) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      have h1 : k + 1 ≠ 0 := by omega
      have h2 : k + 1 ≠ N - 1 := by omega
      simp only [t, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
    rw [ht0, htlast, hmid, Finset.sum_range_sub (fun k => f (k + 1)), Finset.sum_range_sub f]
    have hlast_idx : (N - 2) + 1 = N - 1 := by omega
    rw [hlast_idx, hf0, hflast]
    ring
  · intro M hM eps heps e he
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    calc
      |∑ i : Fin M, e i| ≤ ∑ i : Fin M, |e i| := Finset.abs_sum_le_sum_abs e Finset.univ
      _ ≤ ∑ _i : Fin M, (eps / (M : ℝ)) := Finset.sum_le_sum fun i _ => he i
      _ = (M : ℝ) * (eps / (M : ℝ)) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = eps := mul_div_cancel₀ eps (ne_of_gt hM_pos)
  · intro M hM eps heps s hs
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hsum_le : ∑ i : Fin M, (s i) ^ 2 ≤ eps ^ 2 / (M : ℝ) := by
      have h1 : ∑ i : Fin M, (s i) ^ 2 ≤ ∑ _i : Fin M, (eps / (M : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hsi := hs i
        nlinarith [hsi.1, hsi.2]
      have h2 : ∑ _i : Fin M, (eps / (M : ℝ)) ^ 2 = (M : ℝ) * (eps / (M : ℝ)) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 : (M : ℝ) * (eps / (M : ℝ)) ^ 2 = eps ^ 2 / (M : ℝ) := by
        field_simp [ne_of_gt hM_pos]
      linarith
    have hrt : Real.sqrt (∑ i : Fin M, (s i) ^ 2) ≤ eps / Real.sqrt (M : ℝ) := by
      have h := Real.sqrt_le_sqrt hsum_le
      rw [Real.sqrt_div (sq_nonneg eps), Real.sqrt_sq (le_of_lt heps)] at h
      exact h
    have hsqrt_gt1 : 1 < Real.sqrt (M : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    refine ⟨hrt, lt_of_le_of_lt hrt ?_⟩
    exact div_lt_self heps hsqrt_gt1
  · refine ⟨by unfold pairwiseCount; norm_num, ?_, ?_⟩
    · intro n
      unfold pairwiseCount
      have heven : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine ⟨k * (n - 1), ?_⟩
          rw [hk]; ring
        · refine ⟨n * k, ?_⟩
          have hsub : n - 1 = 2 * k := by omega
          rw [hsub]; ring
      exact Nat.mul_div_cancel' heven
    · intro n hn
      unfold pairwiseCount
      have hmul : 2 * (n + 1) ≤ n * (n - 1) := by
        have h3 : 3 ≤ n - 1 := by omega
        nlinarith
      omega
  · unfold witnessTable1BAR witnessTable1EDS witnessTable1EDSTI witnessTable1TwoDTI
      cycleSigma cycleOmega cyc4Circle cycGH_GD_AH cycGH_GD_AD cycAH_AD_GD cycAH_AD_GH
    norm_num
  · unfold witnessTable4EDS witnessTable1EDS witnessMaurer2018Params
    norm_num

end

end BioProblems.AlchemicalFreeEnergyBAREDSTI
