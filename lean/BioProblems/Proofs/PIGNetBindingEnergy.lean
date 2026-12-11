import BioProblems.Statements.PIGNetBindingEnergy

/-!
# Verified Proofs for PIGNet Physics-Informed Protein–Ligand Binding Free Energy

Machine-checked Lean 4 proofs for Moon, Zhung, Yang, Lim & Kim (2020/2022), *Chem. Sci.*:
1. Lennard-Jones 12–6 equilibrium well, clash wall, zero force & harmonic curvature
   (`solution_lj_well_and_harmonic_stiffness`).
2. Piecewise-linear noncovalent interaction bounds, continuity & monotonicity
   (`solution_piecewise_noncovalent_bounds`).
3. Rotor-entropy penalty contraction & exact `SE(3)` invariance
   (`solution_rotor_contraction_and_se3_invariance`).
-/

namespace BioProblems.Proofs.PIGNetBindingEnergy

open BioProblems.Statements.PIGNetBindingEnergy

theorem solution_lj_well_and_harmonic_stiffness : TargetLJWellAndHarmonicStiffness := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c d' d hc hd' hd
    have hcomp : eVdw c d' d = c * (((d' / d) ^ 6 - 1) ^ 2 - 1) := by
      unfold eVdw
      ring
    constructor
    · rw [hcomp]
      have hsq : 0 ≤ ((d' / d) ^ 6 - 1) ^ 2 := sq_nonneg _
      nlinarith
    · constructor
      · intro heq
        rw [hcomp] at heq
        have hsq : ((d' / d) ^ 6 - 1) ^ 2 = 0 := by nlinarith
        have hsub : (d' / d) ^ 6 - 1 = 0 := sq_eq_zero_iff.mp hsq
        have hpow : (d' / d) ^ 6 = 1 := by linarith
        have hrat_pos : 0 < d' / d := div_pos hd' hd
        have hrat_eq : d' / d = 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (d' / d) ^ 6 < 1 ^ 6 := pow_lt_pow_left₀ hlt (le_of_lt hrat_pos) (by norm_num)
            norm_num at this
            linarith
          · have : (1 : ℝ) ^ 6 < (d' / d) ^ 6 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
            norm_num at this
            linarith
        have hd_ne : d ≠ 0 := ne_of_gt hd
        rw [div_eq_one_iff_eq hd_ne] at hrat_eq
        exact hrat_eq.symm
      · intro hdd'
        rw [hcomp, hdd', div_self (ne_of_gt hd')]
        ring
  · intro c d' d hc hd' hd
    have hd6 : 0 < d ^ 6 := pow_pos hd 6
    have hd12 : 0 < d ^ 12 := pow_pos hd 12
    have hfac : eVdw c d' d = c * d' ^ 6 * (d' ^ 6 - 2 * d ^ 6) / d ^ 12 := by
      unfold eVdw
      have hd_ne : d ≠ 0 := ne_of_gt hd
      field_simp [hd_ne]
    rw [hfac]
    have hpref : 0 < c * d' ^ 6 := mul_pos hc (pow_pos hd' 6)
    constructor
    · intro hpos
      have hnum : 0 < c * d' ^ 6 * (d' ^ 6 - 2 * d ^ 6) :=
        (div_pos_iff_of_pos_right hd12).mp hpos
      nlinarith
    · intro hlt
      exact div_pos (mul_pos hpref (by linarith)) hd12
  · intro c d' d hd
    have hrew1 : (fun x : ℝ => eVdw c d' x) =
        (fun x : ℝ => c * (d' ^ 12 / x ^ 12 - 2 * (d' ^ 6 / x ^ 6))) := by
      funext x
      unfold eVdw
      rw [div_pow, div_pow]
    constructor
    · rw [hrew1]
      have h12 : HasDerivAt (fun x : ℝ => d' ^ 12 / x ^ 12)
          ((0 * d ^ 12 - d' ^ 12 * ((12 : ℕ) * d ^ 11)) / (d ^ 12) ^ 2) d :=
        (hasDerivAt_const d (d' ^ 12)).div (hasDerivAt_pow 12 d) (pow_ne_zero 12 hd)
      have h6 : HasDerivAt (fun x : ℝ => d' ^ 6 / x ^ 6)
          ((0 * d ^ 6 - d' ^ 6 * ((6 : ℕ) * d ^ 5)) / (d ^ 6) ^ 2) d :=
        (hasDerivAt_const d (d' ^ 6)).div (hasDerivAt_pow 6 d) (pow_ne_zero 6 hd)
      have hall := (h12.sub (h6.const_mul 2)).const_mul c
      have hval :
          c * ((0 * d ^ 12 - d' ^ 12 * ((12 : ℕ) * d ^ 11)) / (d ^ 12) ^ 2 -
            2 * ((0 * d ^ 6 - d' ^ 6 * ((6 : ℕ) * d ^ 5)) / (d ^ 6) ^ 2)) =
          eVdwDeriv c d' d := by
        unfold eVdwDeriv
        push_cast
        field_simp [hd]
        ring
      rw [hval] at hall
      exact hall
    · have h7 : HasDerivAt (fun x : ℝ => d' ^ 6 / x ^ 7)
          ((0 * d ^ 7 - d' ^ 6 * ((7 : ℕ) * d ^ 6)) / (d ^ 7) ^ 2) d :=
        (hasDerivAt_const d (d' ^ 6)).div (hasDerivAt_pow 7 d) (pow_ne_zero 7 hd)
      have h13 : HasDerivAt (fun x : ℝ => d' ^ 12 / x ^ 13)
          ((0 * d ^ 13 - d' ^ 12 * ((13 : ℕ) * d ^ 12)) / (d ^ 13) ^ 2) d :=
        (hasDerivAt_const d (d' ^ 12)).div (hasDerivAt_pow 13 d) (pow_ne_zero 13 hd)
      have hall := (h7.sub h13).const_mul (12 * c)
      have hval :
          12 * c * ((0 * d ^ 7 - d' ^ 6 * ((7 : ℕ) * d ^ 6)) / (d ^ 7) ^ 2 -
            (0 * d ^ 13 - d' ^ 12 * ((13 : ℕ) * d ^ 12)) / (d ^ 13) ^ 2) =
          eVdwSecondDeriv c d' d := by
        unfold eVdwSecondDeriv
        push_cast
        field_simp [hd]
        ring
      rw [hval] at hall
      exact hall
  · intro c d' hc hd'
    have hd'_ne : d' ≠ 0 := ne_of_gt hd'
    refine ⟨?_, ?_, ?_⟩
    · unfold eVdwDeriv
      field_simp [hd'_ne]
      ring
    · unfold eVdwSecondDeriv
      field_simp [hd'_ne]
      ring
    · unfold eVdwSecondDeriv
      have heq : 12 * c * (13 * d' ^ 12 / d' ^ 14 - 7 * d' ^ 6 / d' ^ 8) = 72 * c / d' ^ 2 := by
        field_simp [hd'_ne]
        ring
      rw [heq]
      exact div_pos (by linarith) (sq_pos_of_pos hd')

theorem solution_piecewise_noncovalent_bounds : TargetPiecewiseNoncovalentBounds := by
  intro w c1 c2 d' hw hlt
  have hdiff_neg : c1 - c2 < 0 := by linarith
  have hdiff_ne : c1 - c2 ≠ 0 := ne_of_lt hdiff_neg
  have hpos : 0 < c2 - c1 := by linarith
  have hpos_ne : c2 - c1 ≠ 0 := ne_of_gt hpos
  have hfrac_rew : ∀ x : ℝ, (x - d' - c2) / (c1 - c2) = (c2 - (x - d')) / (c2 - c1) := by
    intro x
    field_simp [hdiff_ne, hpos_ne]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    unfold ePiecewise
    split_ifs with h1 h2
    · exact ⟨le_refl w, le_of_lt hw⟩
    · rw [hfrac_rew]
      have hge : c1 ≤ d - d' := le_of_not_gt h1
      have hfrac_nonneg : 0 ≤ (c2 - (d - d')) / (c2 - c1) :=
        div_nonneg (by linarith) (le_of_lt hpos)
      have hfrac_le1 : (c2 - (d - d')) / (c2 - c1) ≤ 1 :=
        (div_le_one hpos).mpr (by linarith)
      constructor
      · nlinarith
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hw) hfrac_nonneg
    · exact ⟨le_of_lt hw, le_refl 0⟩
  · unfold ePiecewise
    have h1 : ¬ (d' + c1 - d' < c1) := by linarith
    have h2 : d' + c1 - d' < c2 := by linarith
    rw [if_neg h1, if_pos h2]
    have hnum : d' + c1 - d' - c2 = c1 - c2 := by ring
    rw [hnum, div_self hdiff_ne, mul_one]
  · unfold ePiecewise
    have h1 : ¬ (d' + c2 - d' < c1) := by linarith
    have h2 : ¬ (d' + c2 - d' < c2) := by linarith
    rw [if_neg h1, if_neg h2]
  · intro d1 d2 h12
    unfold ePiecewise
    split_ifs with ha1 ha2 hb1 hb2 hc1 hc2
    · exact le_refl w
    · rw [hfrac_rew]
      have hge2 : c1 ≤ d2 - d' := le_of_not_gt ha2
      have hfrac_le1 : (c2 - (d2 - d')) / (c2 - c1) ≤ 1 :=
        (div_le_one hpos).mpr (by linarith)
      nlinarith
    · exact le_of_lt hw
    · linarith
    · rw [hfrac_rew d1, hfrac_rew d2]
      have hsub : (c2 - (d2 - d')) / (c2 - c1) ≤ (c2 - (d1 - d')) / (c2 - c1) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
      nlinarith
    · rw [hfrac_rew d1]
      have hfrac_nonneg : 0 ≤ (c2 - (d1 - d')) / (c2 - c1) :=
        div_nonneg (by linarith) (le_of_lt hpos)
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hw) hfrac_nonneg
    · linarith
    · linarith
    · exact le_refl 0

theorem solution_rotor_contraction_and_se3_invariance : TargetRotorContractionAndSE3Invariance := by
  refine ⟨?_, ?_, ?_⟩
  · intro eVdwSum eHbond eMetal eHydro cRot nRot hc hn
    have ht_ge1 : 1 ≤ tRotor cRot nRot := by
      unfold tRotor
      nlinarith
    have ht_pos : 0 < tRotor cRot nRot := by linarith
    constructor
    · exact ht_ge1
    · unfold eTotal
      rw [abs_div, abs_of_pos ht_pos]
      exact div_le_self (abs_nonneg _) ht_ge1
  · intro eVdwSum eHbond eMetal eHydro cRot n1 n2 hc hn1 hlt hneg
    unfold eTotal tRotor
    have h1_pos : 0 < 1 + cRot * n1 := by nlinarith
    have hden_lt : 1 + cRot * n1 < 1 + cRot * n2 := by nlinarith
    have hpos_sum : 0 < -(eVdwSum + eHbond + eMetal + eHydro) := by linarith
    have hdiv := div_lt_div_of_pos_left hpos_sum h1_pos hden_lt
    have hl : -(eVdwSum + eHbond + eMetal + eHydro) / (1 + cRot * n2) =
        -((eVdwSum + eHbond + eMetal + eHydro) / (1 + cRot * n2)) := by ring
    have hr : -(eVdwSum + eHbond + eMetal + eHydro) / (1 + cRot * n1) =
        -((eVdwSum + eHbond + eMetal + eHydro) / (1 + cRot * n1)) := by ring
    linarith
  · intro R t x y c d' w c1 c2
    have hdist : dist (R x + t) (R y + t) = dist x y := by
      rw [dist_add_right, R.isometry.dist_eq]
    rw [hdist]
    exact ⟨rfl, rfl⟩

end BioProblems.Proofs.PIGNetBindingEnergy
