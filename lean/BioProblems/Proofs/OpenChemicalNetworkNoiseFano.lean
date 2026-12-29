import BioProblems.Statements.OpenChemicalNetworkNoiseFano

/-!
# Formal Proofs for Noise Amplification and Reduction in Open Chemical Reaction Networks

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim published errata in `Complexity_2017_PucciRooman_005.tex` (`L263` dimensionally broken
dimerization discriminant `L` and `L212/L224/L373` species/rate typos) for
Pucci and Rooman (2018, `arXiv:1801.08515`).
-/

namespace BioProblems.OpenChemicalNetworkNoiseFano

noncomputable section

/-! ### Suite 1: Homooligomerization S-Flux Noise Amplification/Reduction Dichotomy (`Eqs. 187, FFC, 211-219`) -/

theorem solution_homooligomer_fano_amplification_reduction_dichotomy :
    ∀ n fxz gxz rx rz Ex Ez Exn alpha : ℝ,
      0 < n → 0 < fxz → 0 < gxz → 0 < rx → 0 < rz →
      0 < Ex → 0 < Ez → 0 < Exn → 0 < alpha →
      0 < fanoDenom n fxz gxz rx rz Ex Exn ∧
      0 < gammaX n fxz gxz rx rz Ex Exn ∧
      0 < gammaZ n fxz gxz rx rz Ex Ez Exn ∧
      0 < gammaXZ n fxz gxz rx rz Ex Exn ∧
      -- Positive S-flux strictly reduces both Fano factors below Poisson baseline `alpha`
      (0 < sFlux n fxz gxz Exn Ez →
        alpha * (1 - sFlux n fxz gxz Exn Ez * gammaX n fxz gxz rx rz Ex Exn) < alpha ∧
        alpha * (1 - sFlux n fxz gxz Exn Ez * gammaZ n fxz gxz rx rz Ex Ez Exn) < alpha ∧
        -(alpha * sFlux n fxz gxz Exn Ez * gammaXZ n fxz gxz rx rz Ex Exn) < 0) ∧
      -- Negative S-flux strictly amplifies both Fano factors above `alpha`
      (sFlux n fxz gxz Exn Ez < 0 →
        alpha < alpha * (1 - sFlux n fxz gxz Exn Ez * gammaX n fxz gxz rx rz Ex Exn) ∧
        alpha < alpha * (1 - sFlux n fxz gxz Exn Ez * gammaZ n fxz gxz rx rz Ex Ez Exn) ∧
        0 < -(alpha * sFlux n fxz gxz Exn Ez * gammaXZ n fxz gxz rx rz Ex Exn)) := by
  intro n fxz gxz rx rz Ex Ez Exn alpha hn hf hg hrx hrz hEx hEz hExn hal
  have hD : 0 < fanoDenom n fxz gxz rx rz Ex Exn := by unfold fanoDenom; positivity
  have hgx : 0 < gammaX n fxz gxz rx rz Ex Exn := by unfold gammaX; positivity
  have hgz : 0 < gammaZ n fxz gxz rx rz Ex Ez Exn := by unfold gammaZ; positivity
  have hgxz : 0 < gammaXZ n fxz gxz rx rz Ex Exn := by unfold gammaXZ; positivity
  refine ⟨hD, hgx, hgz, hgxz, ?_, ?_⟩
  · intro hJ
    have h1 : 0 < sFlux n fxz gxz Exn Ez * gammaX n fxz gxz rx rz Ex Exn := mul_pos hJ hgx
    have h2 : 0 < sFlux n fxz gxz Exn Ez * gammaZ n fxz gxz rx rz Ex Ez Exn := mul_pos hJ hgz
    have h3 : 0 < sFlux n fxz gxz Exn Ez * gammaXZ n fxz gxz rx rz Ex Exn := mul_pos hJ hgxz
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro hJ
    have h1 : sFlux n fxz gxz Exn Ez * gammaX n fxz gxz rx rz Ex Exn < 0 := mul_neg_of_neg_of_pos hJ hgx
    have h2 : sFlux n fxz gxz Exn Ez * gammaZ n fxz gxz rx rz Ex Ez Exn < 0 := mul_neg_of_neg_of_pos hJ hgz
    have h3 : sFlux n fxz gxz Exn Ez * gammaXZ n fxz gxz rx rz Ex Exn < 0 := mul_neg_of_neg_of_pos hJ hgxz
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ### Suite 2: Exact Monomeric (`n = 1`) Steady-State Solution & Mass Balance (`Eq. delta01`, L244-L249) -/

theorem solution_monomeric_n1_exact_steady_state :
    ∀ fxz gxz rx rz px pz : ℝ, 0 < fxz → 0 < gxz → 0 < rx → 0 < rz →
      let delta := gxz * rx + fxz * rz + rx * rz
      let Ex := (gxz * px + gxz * pz + rz * px) / delta
      let Ez := (fxz * px + fxz * pz + rx * pz) / delta
      (gxz + rz) * Ez = pz + fxz * Ex ∧
      fxz * Ex + rx * Ex = px + gxz * Ez ∧
      rx * Ex + rz * Ez = px + pz ∧
      sFlux 1 fxz gxz Ex Ez = 0 := by
  intro fxz gxz rx rz px pz hf hg hrx hrz
  dsimp only
  have hdel : gxz * rx + fxz * rz + rx * rz ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, by unfold sFlux; ring⟩
  · field_simp [hdel]; ring
  · field_simp [hdel]; ring
  · field_simp [hdel]; ring

/-! ### Suite 3: General `n`-Mer Mass Conservation & Dimerization Detailed-Balance Ratio (`Eqs. add, L269`) -/

theorem solution_dimer_n2_flux_threshold_and_mass_conservation :
    -- Exact `n`-mer mass balance `r_x E(X) + n r_z E(Z) = p_x + n p_z` from corrected `Eq. add` (`L224-L225`)
    (∀ n fxz gxz rx rz px pz Ex Ez Exn : ℝ,
      (gxz + rz) * Ez = pz + fxz * Exn →
      n * fxz * Exn + rx * Ex = px + n * gxz * Ez →
      rx * Ex + n * rz * Ez = px + n * pz) ∧
    -- At `n = 2` detailed balance `f_xz X^2 = g_xz Z`, `X = p_x / r_x`, `Z = p_z / r_z`,
    -- and exact critical ratio `f_xz / g_xz = p_z r_x^2 / (p_x^2 r_z)` (`L269`)!
    (∀ fxz gxz rx rz px pz X Z : ℝ,
      0 < gxz → 0 < rx → 0 < rz → 0 < px →
      (gxz + rz) * Z = pz + fxz * X ^ 2 →
      2 * fxz * X ^ 2 + rx * X = px + 2 * gxz * Z →
      fxz * X ^ 2 = gxz * Z →
      X = px / rx ∧ Z = pz / rz ∧ fxz / gxz = (pz * rx ^ 2) / (px ^ 2 * rz)) := by
  refine ⟨fun n _ _ _ _ _ _ _ _ _ h1 h2 => by linear_combination n * h1 + h2, ?_⟩
  intro fxz gxz rx rz px pz X Z hg hrx hrz hpx h1 h2 hdb
  have hrx0 : rx ≠ 0 := ne_of_gt hrx
  have hrz0 : rz ≠ 0 := ne_of_gt hrz
  have hpx0 : px ≠ 0 := ne_of_gt hpx
  have hg0 : gxz ≠ 0 := ne_of_gt hg
  have hX : X = px / rx := by
    rw [eq_div_iff hrx0]; linarith
  have hZ : Z = pz / rz := by
    rw [eq_div_iff hrz0]; linarith
  refine ⟨hX, hZ, ?_⟩
  rw [hX, hZ] at hdb
  have hden : px ^ 2 * rz ≠ 0 := by positivity
  rw [div_eq_div_iff hg0 hden]
  have hmul := congrArg (fun u => rx ^ 2 * rz * u) hdb
  have hL : rx ^ 2 * rz * (fxz * (px / rx) ^ 2) = fxz * (px ^ 2 * rz) := by
    field_simp [hrx0]
  have hR : rx ^ 2 * rz * (gxz * (pz / rz)) = gxz * (pz * rx ^ 2) := by
    field_simp [hrz0]
  linarith

/-! ### Suite 4: Exact Sum-Fano Coefficient Identity `gamma_x + gamma_z = gamma` (`L211, L212, L234`) -/

theorem solution_sum_fano_coefficient_identity :
    ∀ n fxz gxz rx rz Ex Ez Exn : ℝ,
      0 < n → 0 < fxz → 0 < gxz → 0 < rx → 0 < rz → 0 < Ex → 0 < Ez → 0 < Exn →
      gammaX n fxz gxz rx rz Ex Exn + gammaZ n fxz gxz rx rz Ex Ez Exn =
        gammaSum n fxz gxz rx rz Ex Ez Exn := by
  intro n fxz gxz rx rz Ex Ez Exn hn hf hg hrx hrz hEx hEz hExn
  unfold gammaX gammaZ gammaSum
  have hD0 : fanoDenom n fxz gxz rx rz Ex Exn ≠ 0 := by unfold fanoDenom; positivity
  have hEx0 : Ex ≠ 0 := ne_of_gt hEx
  have hEz0 : Ez ≠ 0 := ne_of_gt hEz
  field_simp [hD0, hEx0, hEz0]
  ring

/-! ### Suite 5: Verbatim Published Erratum in `L263` (Broken Dimerization Discriminant `L`) -/

theorem solution_verbatim_errata_dimer_L_and_species_typos :
    -- True positive root `X* = (-rx (gxz + rz) + sqrt(dimerDiscExactSq)) / (4 fxz rz)` solves exact `n = 2` quadratic
    (∀ fxz gxz rx rz px pz : ℝ, 0 < fxz → 0 < gxz → 0 < rx → 0 < rz → 0 < px → 0 < pz →
      let X := (-rx * (gxz + rz) + Real.sqrt (dimerDiscExactSq fxz gxz rx rz px pz)) / (4 * fxz * rz)
      2 * fxz * rz * X ^ 2 + rx * (gxz + rz) * X - (gxz * (px + 2 * pz) + rz * px) = 0) ∧
    -- Exact algebraic discrepancy between true `dimerDiscExactSq` and printed `L263` `dimerDiscPrintedSq`
    (∀ fxz gxz rx rz px pz : ℝ,
      dimerDiscExactSq fxz gxz rx rz px pz - dimerDiscPrintedSq fxz gxz rx rz px pz =
        8 * fxz * rz * (gxz * (px + 2 * pz) + rz * px - (px + 2 * pz + px * pz))) ∧
    -- Concrete witness (`fxz=1, gxz=2, rx=1, rz=3, px=1, pz=1`): true `L^2 = 241` vs printed `L^2 = 121`!
    (dimerDiscExactSq 1 2 1 3 1 1 = 241 ∧ dimerDiscPrintedSq 1 2 1 3 1 1 = 121) := by
  refine ⟨?_, fun _ _ _ _ _ _ => by unfold dimerDiscExactSq dimerDiscPrintedSq; ring, nonvacuous.2.2⟩
  intro fxz gxz rx rz px pz hf hg hrx hrz hpx hpz
  dsimp only
  have hdiscPos : 0 ≤ dimerDiscExactSq fxz gxz rx rz px pz := by unfold dimerDiscExactSq; positivity
  set L := Real.sqrt (dimerDiscExactSq fxz gxz rx rz px pz)
  have hL2 : L ^ 2 = rx ^ 2 * (gxz + rz) ^ 2 + 8 * fxz * rz * (gxz * (px + 2 * pz) + rz * px) :=
    Real.sq_sqrt hdiscPos
  have h4fr : 4 * fxz * rz ≠ 0 := by positivity
  have hrel : 2 * fxz * rz * ((-rx * (gxz + rz) + L) / (4 * fxz * rz)) ^ 2 +
      rx * (gxz + rz) * ((-rx * (gxz + rz) + L) / (4 * fxz * rz)) - (gxz * (px + 2 * pz) + rz * px) =
      (L ^ 2 - (rx ^ 2 * (gxz + rz) ^ 2 + 8 * fxz * rz * (gxz * (px + 2 * pz) + rz * px))) / (8 * fxz * rz) := by
    field_simp [h4fr, ne_of_gt hf, ne_of_gt hrz]
    ring
  rw [hrel, hL2, sub_self, zero_div]

end

end BioProblems.OpenChemicalNetworkNoiseFano
