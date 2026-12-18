import BioProblems.Statements.AmyloidAntibodyDataDrivenKinetics
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for Data-Driven Modeling of Amyloid-Beta Targeted Antibodies

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites auditing and
completing Rabiei et al. (2025), *npj Systems Biology and Applications*, PMC12638957,
PMID:41271757, DOI:10.1038/s41540-025-00610-1:

1. `solution_stoichiometry_conservation_and_erratum`
2. `solution_equilibria_uniqueness_vs_spurious_multistability`
3. `solution_coarse_grained_positivity_errata_and_repair`
4. `solution_full_6ode_jacobian_unconditional_hurwitz_stability`
5. `solution_anti_abeta_efficacy_and_aducanumab_paradox`
6. `solution_pontryagin_optimal_control_and_algorithm1_erratum`
7. `solution_identifiability_regularization_and_uq_erratum`
-/

namespace BioProblems.AmyloidAntibodyDataDrivenKinetics

noncomputable section

open Finset

/-! ### Helper lemmas for mass-action equilibrium reduction -/

private lemma eqDenom_pos (p : MDTParams) {M : ℝ} (hM : 0 ≤ M) : 0 < eqDenom p M := by
  unfold eqDenom
  have h1 : 0 ≤ M * p.k23 * (p.eps1 + p.mu3) := by
    have hk := p.hk23.le
    have he := p.heps1.le
    have hm := p.hmu3.le
    positivity
  have h2 : 0 < (p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3) := by
    have h21 := p.hk21
    have hm2 := p.hmu2
    have he1 := p.heps1
    have he2 := p.heps2
    have hm3 := p.hmu3
    positivity
  linarith

private lemma eqD_pos (p : MDTParams) {M : ℝ} (hM : 0 < M) : 0 < eqD p M := by
  unfold eqD
  have hden := eqDenom_pos p hM.le
  have hnum : 0 < M ^ 2 * (M * p.eps2 * p.k13 + p.k12 * (p.eps1 + p.eps2 + p.mu3)) := by
    have hk12 := p.hk12
    have hk13 := p.hk13
    have he1 := p.heps1
    have he2 := p.heps2
    have hm3 := p.hmu3
    positivity
  exact div_pos hnum hden

private lemma eqT_pos (p : MDTParams) {M : ℝ} (hM : 0 < M) : 0 < eqT p M := by
  unfold eqT
  have hden := eqDenom_pos p hM.le
  have hnum : 0 < M ^ 3 * (M * p.k13 * p.k23 + p.k12 * p.k23 + p.k13 * (p.k21 + p.mu2)) := by
    have hk12 := p.hk12
    have hk21 := p.hk21
    have hk13 := p.hk13
    have hk23 := p.hk23
    have hm2 := p.hmu2
    positivity
  exact div_pos hnum hden

private lemma eqDT_iff (p : MDTParams) {M D T : ℝ} (hM : 0 ≤ M) :
    (fD p.k12 p.k21 p.k23 p.eps2 p.mu2 M D T = 0 ∧
     fT p.k13 p.eps1 p.k23 p.eps2 p.mu3 M D T = 0) ↔
    (D = eqD p M ∧ T = eqT p M) := by
  have hden : eqDenom p M ≠ 0 := (eqDenom_pos p hM).ne'
  constructor
  · rintro ⟨hD, hT⟩
    unfold fD at hD
    unfold fT at hT
    have hD_eq : eqDenom p M * D =
        M ^ 2 * (M * p.eps2 * p.k13 + p.k12 * (p.eps1 + p.eps2 + p.mu3)) := by
      unfold eqDenom
      linear_combination -(p.eps1 + p.eps2 + p.mu3) * hD - p.eps2 * hT
    have hT_eq : eqDenom p M * T =
        M ^ 3 * (M * p.k13 * p.k23 + p.k12 * p.k23 + p.k13 * (p.k21 + p.mu2)) := by
      unfold eqDenom
      linear_combination -(M * p.k23) * hD - (p.k21 + M * p.k23 + p.mu2) * hT
    constructor
    · unfold eqD
      exact (eq_div_iff hden).2 (by linarith)
    · unfold eqT
      exact (eq_div_iff hden).2 (by linarith)
  · rintro ⟨rfl, rfl⟩
    constructor
    · unfold fD eqD eqT
      field_simp [hden]
      unfold eqDenom
      ring
    · unfold fT eqD eqT
      field_simp [hden]
      unfold eqDenom
      ring

private lemma eqD_strictMonoOn (p : MDTParams) : StrictMonoOn (eqD p) (Set.Ici 0) := by
  intro M1 hM1 M2 hM2 hlt
  have hM1' : 0 ≤ M1 := hM1
  have hM2' : 0 < M2 := lt_of_le_of_lt hM1' hlt
  have hd1 := eqDenom_pos p hM1'
  have hd2 := eqDenom_pos p hM2'.le
  unfold eqD
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdiff :
      M2 ^ 2 * (M2 * p.eps2 * p.k13 + p.k12 * (p.eps1 + p.eps2 + p.mu3)) * eqDenom p M1 -
      M1 ^ 2 * (M1 * p.eps2 * p.k13 + p.k12 * (p.eps1 + p.eps2 + p.mu3)) * eqDenom p M2 =
      (M2 - M1) * (
        M1 * M2 * (M1 + M2) * (p.k23 * (p.eps1 + p.mu3)) * (p.eps2 * p.k13) +
        (M1 ^ 2 + M1 * M2 + M2 ^ 2) * ((p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) *
          (p.eps2 * p.k13) +
        M1 * M2 * (p.k23 * (p.eps1 + p.mu3)) * (p.k12 * (p.eps1 + p.eps2 + p.mu3)) +
        (M1 + M2) * ((p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) *
          (p.k12 * (p.eps1 + p.eps2 + p.mu3))) := by
    unfold eqDenom; ring
  have hpos :
      0 < (M2 - M1) * (
        M1 * M2 * (M1 + M2) * (p.k23 * (p.eps1 + p.mu3)) * (p.eps2 * p.k13) +
        (M1 ^ 2 + M1 * M2 + M2 ^ 2) * ((p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) *
          (p.eps2 * p.k13) +
        M1 * M2 * (p.k23 * (p.eps1 + p.mu3)) * (p.k12 * (p.eps1 + p.eps2 + p.mu3)) +
        (M1 + M2) * ((p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) *
          (p.k12 * (p.eps1 + p.eps2 + p.mu3))) := by
    have hsub : 0 < M2 - M1 := sub_pos.mpr hlt
    have hk12 := p.hk12
    have hk21 := p.hk21
    have hk13 := p.hk13
    have he1 := p.heps1
    have hk23 := p.hk23
    have he2 := p.heps2
    have hm2 := p.hmu2
    have hm3 := p.hmu3
    have ht4 : 0 < (M1 + M2) * ((p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) *
        (p.k12 * (p.eps1 + p.eps2 + p.mu3)) := by positivity
    have ht1 : 0 ≤ M1 * M2 * (M1 + M2) * (p.k23 * (p.eps1 + p.mu3)) * (p.eps2 * p.k13) := by
      positivity
    have ht2 : 0 ≤ (M1 ^ 2 + M1 * M2 + M2 ^ 2) * ((p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) *
        (p.eps2 * p.k13) := by positivity
    have ht3 : 0 ≤ M1 * M2 * (p.k23 * (p.eps1 + p.mu3)) *
        (p.k12 * (p.eps1 + p.eps2 + p.mu3)) := by positivity
    exact mul_pos hsub (by linarith)
  linarith

private lemma eqT_strictMonoOn (p : MDTParams) : StrictMonoOn (eqT p) (Set.Ici 0) := by
  intro M1 hM1 M2 hM2 hlt
  have hM1' : 0 ≤ M1 := hM1
  have hM2' : 0 < M2 := lt_of_le_of_lt hM1' hlt
  have hd1 := eqDenom_pos p hM1'
  have hd2 := eqDenom_pos p hM2'.le
  unfold eqT
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdiff :
      M2 ^ 3 * (M2 * p.k13 * p.k23 + p.k12 * p.k23 + p.k13 * (p.k21 + p.mu2)) * eqDenom p M1 -
      M1 ^ 3 * (M1 * p.k13 * p.k23 + p.k12 * p.k23 + p.k13 * (p.k21 + p.mu2)) * eqDenom p M2 =
      (M2 - M1) * (
        M1 * M2 * (M1 ^ 2 + M1 * M2 + M2 ^ 2) * (p.k23 * (p.eps1 + p.mu3)) * (p.k13 * p.k23) +
        (M1 ^ 3 + M1 ^ 2 * M2 + M1 * M2 ^ 2 + M2 ^ 3) *
          ((p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) * (p.k13 * p.k23) +
        M1 * M2 * (M1 + M2) * (p.k23 * (p.eps1 + p.mu3)) *
          (p.k12 * p.k23 + p.k13 * (p.k21 + p.mu2)) +
        (M1 ^ 2 + M1 * M2 + M2 ^ 2) * ((p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) *
          (p.k12 * p.k23 + p.k13 * (p.k21 + p.mu2))) := by
    unfold eqDenom; ring
  have hpos :
      0 < (M2 - M1) * (
        M1 * M2 * (M1 ^ 2 + M1 * M2 + M2 ^ 2) * (p.k23 * (p.eps1 + p.mu3)) * (p.k13 * p.k23) +
        (M1 ^ 3 + M1 ^ 2 * M2 + M1 * M2 ^ 2 + M2 ^ 3) *
          ((p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) * (p.k13 * p.k23) +
        M1 * M2 * (M1 + M2) * (p.k23 * (p.eps1 + p.mu3)) *
          (p.k12 * p.k23 + p.k13 * (p.k21 + p.mu2)) +
        (M1 ^ 2 + M1 * M2 + M2 ^ 2) * ((p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) *
          (p.k12 * p.k23 + p.k13 * (p.k21 + p.mu2))) := by
    have hsub : 0 < M2 - M1 := sub_pos.mpr hlt
    have hk12 := p.hk12
    have hk21 := p.hk21
    have hk13 := p.hk13
    have he1 := p.heps1
    have hk23 := p.hk23
    have he2 := p.heps2
    have hm2 := p.hmu2
    have hm3 := p.hmu3
    have ht4 : 0 < (M1 ^ 2 + M1 * M2 + M2 ^ 2) * ((p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) *
        (p.k12 * p.k23 + p.k13 * (p.k21 + p.mu2)) := by positivity
    have ht1 : 0 ≤ M1 * M2 * (M1 ^ 2 + M1 * M2 + M2 ^ 2) * (p.k23 * (p.eps1 + p.mu3)) *
        (p.k13 * p.k23) := by positivity
    have ht2 : 0 ≤ (M1 ^ 3 + M1 ^ 2 * M2 + M1 * M2 ^ 2 + M2 ^ 3) *
        ((p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) * (p.k13 * p.k23) := by positivity
    have ht3 : 0 ≤ M1 * M2 * (M1 + M2) * (p.k23 * (p.eps1 + p.mu3)) *
        (p.k12 * p.k23 + p.k13 * (p.k21 + p.mu2)) := by positivity
    exact mul_pos hsub (by linarith)
  linarith

private lemma clearanceFluxRep_strictMonoOn (p : MDTParams) :
    StrictMonoOn (clearanceFluxRep p) (Set.Ici 0) := by
  intro M1 hM1 M2 hM2 hlt
  unfold clearanceFluxRep
  have h1 : p.mu1 * M1 < p.mu1 * M2 := mul_lt_mul_of_pos_left hlt p.hmu1
  have h2 : 2 * p.mu2 * eqD p M1 < 2 * p.mu2 * eqD p M2 :=
    mul_lt_mul_of_pos_left (eqD_strictMonoOn p hM1 hM2 hlt) (by linarith [p.hmu2])
  have h3 : 3 * p.mu3 * eqT p M1 < 3 * p.mu3 * eqT p M2 :=
    mul_lt_mul_of_pos_left (eqT_strictMonoOn p hM1 hM2 hlt) (by linarith [p.hmu3])
  linarith

private lemma clearanceFluxRep_continuousOn (p : MDTParams) :
    ContinuousOn (clearanceFluxRep p) (Set.Ici 0) := by
  have hden_cont : ContinuousOn (eqDenom p) (Set.Ici 0) := by
    unfold eqDenom; fun_prop
  have hden_ne : ∀ x ∈ Set.Ici (0 : ℝ), eqDenom p x ≠ 0 := fun x hx => (eqDenom_pos p hx).ne'
  have hD_cont : ContinuousOn (eqD p) (Set.Ici 0) := by
    unfold eqD
    exact ContinuousOn.div (by fun_prop) hden_cont hden_ne
  have hT_cont : ContinuousOn (eqT p) (Set.Ici 0) := by
    unfold eqT
    exact ContinuousOn.div (by fun_prop) hden_cont hden_ne
  unfold clearanceFluxRep
  exact ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hD_cont)).add
    (continuousOn_const.mul hT_cont)

private lemma steadyQuarticPub_eq (p : MDTParams) {M : ℝ} (hM : 0 ≤ M) :
    steadyQuarticPub p M =
      eqDenom p M * fMPub p.k12 p.k21 p.k13 p.eps1 p.k23 p.eps2 p.mu1Hat p.mu1 M
        (eqD p M) (eqT p M) := by
  have hden : eqDenom p M ≠ 0 := (eqDenom_pos p hM).ne'
  unfold steadyQuarticPub fMPub eqD eqT
  field_simp [hden]
  unfold eqDenom
  ring

private def multistabWitness : MDTParams where
  k12 := 1
  k21 := 10
  k13 := 10
  eps1 := 1
  k23 := 1
  eps2 := 10
  mu1Hat := 1
  mu1 := 20
  mu2 := 1
  mu3 := 1
  hk12 := by norm_num
  hk21 := by norm_num
  hk13 := by norm_num
  heps1 := by norm_num
  hk23 := by norm_num
  heps2 := by norm_num
  hmu1Hat := by norm_num
  hmu1 := by norm_num
  hmu2 := by norm_num
  hmu3 := by norm_num

/-! ### Theorem 1: Stoichiometry, Mass Conservation & Published Erratum 1 (Eqs. 1–4) -/

/-- **Theorem 1 (Mass-Action Stoichiometry & Conservation Audit, Eqs. 1–4)**:
1. Published Eqs. (2)–(4) omit the stoichiometric factors 2 and 3 on `2M <-> D` and
   `3M <-> T`, violating closed-system monomer-mass conservation by the exact spurious
   source `(k12 M^2 - k21 D) + 2(k13 M^3 - eps1 T)` (strictly positive on pure monomers).
2. The published stoichiometry matrix `stoichMatPub` has determinant `-1 != 0`, so the
   published closed reaction network admits **no nontrivial linear conservation law**.
3. The stoichiometrically repaired network has `stoichMatRep.det = 0`, exact closed-system
   conservation `d/dt(M + 2D + 3T) = 0`, and open-system dissipation
   `d/dt(M + 2D + 3T) = mu1Hat - mu1 M - 2 mu2 D - 3 mu3 T <= mu1Hat - min(mu1, mu2, mu3) W`.
4. Wegscheider detailed balance for Eq. (1): simultaneous equilibrium of all three
   reversible reactions at `(M, D, T) > 0` forces `k12 k23 eps1 = k21 eps2 k13`. -/
theorem solution_stoichiometry_conservation_and_erratum :
    (∀ k12 k21 k13 eps1 k23 eps2 M D T : ℝ,
      fMPub k12 k21 k13 eps1 k23 eps2 0 0 M D T +
        2 * fD k12 k21 k23 eps2 0 M D T +
        3 * fT k13 eps1 k23 eps2 0 M D T =
        (k12 * M ^ 2 - k21 * D) + 2 * (k13 * M ^ 3 - eps1 * T)) ∧
    (∀ k12 k21 k13 eps1 k23 eps2 M : ℝ, 0 < k12 → 0 < k13 → 0 < M →
      0 < fMPub k12 k21 k13 eps1 k23 eps2 0 0 M 0 0 +
          2 * fD k12 k21 k23 eps2 0 M 0 0 +
          3 * fT k13 eps1 k23 eps2 0 M 0 0) ∧
    stoichMatPub.det = -1 ∧
    (∀ a b c : ℝ, -a + b = 0 → -a + c = 0 → -a - b + c = 0 → a = 0 ∧ b = 0 ∧ c = 0) ∧
    stoichMatRep.det = 0 ∧
    (∀ k12 k21 k13 eps1 k23 eps2 M D T : ℝ,
      fMRep k12 k21 k13 eps1 k23 eps2 0 0 M D T +
        2 * fD k12 k21 k23 eps2 0 M D T +
        3 * fT k13 eps1 k23 eps2 0 M D T = 0) ∧
    (∀ (p : MDTParams) (M D T : ℝ), 0 ≤ M → 0 ≤ D → 0 ≤ T →
      fMRep p.k12 p.k21 p.k13 p.eps1 p.k23 p.eps2 p.mu1Hat p.mu1 M D T +
        2 * fD p.k12 p.k21 p.k23 p.eps2 p.mu2 M D T +
        3 * fT p.k13 p.eps1 p.k23 p.eps2 p.mu3 M D T =
        p.mu1Hat - p.mu1 * M - 2 * p.mu2 * D - 3 * p.mu3 * T ∧
      fMRep p.k12 p.k21 p.k13 p.eps1 p.k23 p.eps2 p.mu1Hat p.mu1 M D T +
        2 * fD p.k12 p.k21 p.k23 p.eps2 p.mu2 M D T +
        3 * fT p.k13 p.eps1 p.k23 p.eps2 p.mu3 M D T ≤
        p.mu1Hat - min p.mu1 (min p.mu2 p.mu3) * monomerMass M D T) ∧
    (∀ k12 k21 k13 eps1 k23 eps2 M D T : ℝ,
      0 < M → 0 < D → 0 < T →
      k12 * M ^ 2 = k21 * D → k13 * M ^ 3 = eps1 * T → k23 * M * D = eps2 * T →
      k12 * k23 * eps1 = k21 * eps2 * k13) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k12 k21 k13 eps1 k23 eps2 M D T
    unfold fMPub fD fT; ring
  · intro k12 k21 k13 eps1 k23 eps2 M hk12 hk13 hM
    unfold fMPub fD fT
    have : (0 - k12 * M ^ 2 + k21 * 0 - k13 * M ^ 3 + eps1 * 0 - k23 * M * 0 + eps2 * 0 - 0 * M) +
        2 * (k12 * M ^ 2 - k21 * 0 - k23 * M * 0 + eps2 * 0 - 0 * 0) +
        3 * (k13 * M ^ 3 - eps1 * 0 + k23 * M * 0 - eps2 * 0 - 0 * 0) =
        k12 * M ^ 2 + 2 * k13 * M ^ 3 := by ring
    rw [this]; positivity
  · unfold stoichMatPub
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.isValue]
    norm_num
  · intro a b c h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · unfold stoichMatRep
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.isValue]
    norm_num
  · intro k12 k21 k13 eps1 k23 eps2 M D T
    unfold fMRep fD fT; ring
  · intro p M D T hM hD hT
    have hid :
        fMRep p.k12 p.k21 p.k13 p.eps1 p.k23 p.eps2 p.mu1Hat p.mu1 M D T +
          2 * fD p.k12 p.k21 p.k23 p.eps2 p.mu2 M D T +
          3 * fT p.k13 p.eps1 p.k23 p.eps2 p.mu3 M D T =
          p.mu1Hat - p.mu1 * M - 2 * p.mu2 * D - 3 * p.mu3 * T := by
      unfold fMRep fD fT; ring
    refine ⟨hid, ?_⟩
    rw [hid]
    unfold monomerMass
    have hm1 : min p.mu1 (min p.mu2 p.mu3) ≤ p.mu1 := min_le_left _ _
    have hm2 : min p.mu1 (min p.mu2 p.mu3) ≤ p.mu2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm3 : min p.mu1 (min p.mu2 p.mu3) ≤ p.mu3 := le_trans (min_le_right _ _) (min_le_right _ _)
    nlinarith
  · intro k12 k21 k13 eps1 k23 eps2 M D T hM hD hT h1 h2 h3
    have hmul : (k12 * k23 * eps1) * (M ^ 3 * D * T) = (k21 * eps2 * k13) * (M ^ 3 * D * T) := by
      calc (k12 * k23 * eps1) * (M ^ 3 * D * T)
          = (k12 * M ^ 2) * (k23 * M * D) * (eps1 * T) := by ring
        _ = (k21 * D) * (eps2 * T) * (k13 * M ^ 3) := by rw [h1, h3, ← h2]
        _ = (k21 * eps2 * k13) * (M ^ 3 * D * T) := by ring
    have hpos : M ^ 3 * D * T ≠ 0 := by positivity
    exact mul_right_cancel₀ hpos hmul

/-! ### Theorem 2: Global Equilibrium Uniqueness vs. Spurious Multistability & Calibration Audit -/

/-- **Theorem 2 (Global Equilibrium Uniqueness in Repaired System vs. Spurious 3-Equilibrium
    Multistability & Steady-State Estimation Inconsistency in Published Eqs. 2–4)**:
1. For EVERY strictly positive parameter tuple `p : MDTParams`, the stoichiometrically
   repaired subsystem admits a **unique** positive equilibrium `(M*, D*, T*)` with
   `0 < M* < p.mu1Hat / p.mu1` and exact clearance balance `mu1 M* + 2 mu2 D* + 3 mu3 T* = mu1Hat`.
2. In stark contrast, there exist positive parameters (`multistabWitness`) at which the
   published Eqs. (2)–(4) admit **three strictly distinct positive equilibria**
   `0 < M1 < M2 < M3` (spurious multistability caused by the missing stoichiometric factors).
3. **Published Steady-State Estimation Inconsistency (Erratum 2)**: Imposing the paper's
   Eq. (2) relation `k21 = k12 (M^inf)^2 / D^inf` and Eq. (4) relation
   `mu3 = k23 M^inf D^inf / T^inf` forces Eq. (3)'s dimer velocity to equal
   `fD(M^inf, D^inf, T^inf) = -((mu3 - eps2) T^inf + mu2 D^inf) < 0` whenever `eps2 < mu3`
   (as holds throughout Tables 1 and 5). -/
theorem solution_equilibria_uniqueness_vs_spurious_multistability :
    (∀ p : MDTParams,
      ∃! x : ℝ × ℝ × ℝ,
        0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
        fMRep p.k12 p.k21 p.k13 p.eps1 p.k23 p.eps2 p.mu1Hat p.mu1 x.1 x.2.1 x.2.2 = 0 ∧
        fD p.k12 p.k21 p.k23 p.eps2 p.mu2 x.1 x.2.1 x.2.2 = 0 ∧
        fT p.k13 p.eps1 p.k23 p.eps2 p.mu3 x.1 x.2.1 x.2.2 = 0) ∧
    (∃ p : MDTParams, ∃ M1 M2 M3 : ℝ,
      0 < M1 ∧ M1 < M2 ∧ M2 < M3 ∧
      fMPub p.k12 p.k21 p.k13 p.eps1 p.k23 p.eps2 p.mu1Hat p.mu1 M1 (eqD p M1) (eqT p M1) = 0 ∧
      fD p.k12 p.k21 p.k23 p.eps2 p.mu2 M1 (eqD p M1) (eqT p M1) = 0 ∧
      fT p.k13 p.eps1 p.k23 p.eps2 p.mu3 M1 (eqD p M1) (eqT p M1) = 0 ∧
      fMPub p.k12 p.k21 p.k13 p.eps1 p.k23 p.eps2 p.mu1Hat p.mu1 M2 (eqD p M2) (eqT p M2) = 0 ∧
      fD p.k12 p.k21 p.k23 p.eps2 p.mu2 M2 (eqD p M2) (eqT p M2) = 0 ∧
      fT p.k13 p.eps1 p.k23 p.eps2 p.mu3 M2 (eqD p M2) (eqT p M2) = 0 ∧
      fMPub p.k12 p.k21 p.k13 p.eps1 p.k23 p.eps2 p.mu1Hat p.mu1 M3 (eqD p M3) (eqT p M3) = 0 ∧
      fD p.k12 p.k21 p.k23 p.eps2 p.mu2 M3 (eqD p M3) (eqT p M3) = 0 ∧
      fT p.k13 p.eps1 p.k23 p.eps2 p.mu3 M3 (eqD p M3) (eqT p M3) = 0) ∧
    (∀ k12 k21 k23 eps2 mu2 mu3 Minf Dinf Tinf : ℝ,
      0 < Dinf → 0 < Tinf → 0 < mu2 → eps2 < mu3 →
      k21 = k12 * Minf ^ 2 / Dinf →
      mu3 = k23 * Minf * Dinf / Tinf →
      fD k12 k21 k23 eps2 mu2 Minf Dinf Tinf = -((mu3 - eps2) * Tinf + mu2 * Dinf) ∧
      fD k12 k21 k23 eps2 mu2 Minf Dinf Tinf < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    set b : ℝ := p.mu1Hat / p.mu1
    have hb_pos : 0 < b := div_pos p.hmu1Hat p.hmu1
    have hg0 : clearanceFluxRep p 0 = 0 := by
      unfold clearanceFluxRep eqD eqT; norm_num
    have hgb : p.mu1Hat < clearanceFluxRep p b := by
      unfold clearanceFluxRep
      have h1 : p.mu1 * b = p.mu1Hat := mul_div_cancel₀ p.mu1Hat p.hmu1.ne'
      have h2 : 0 < 2 * p.mu2 * eqD p b := mul_pos (by linarith [p.hmu2]) (eqD_pos p hb_pos)
      have h3 : 0 < 3 * p.mu3 * eqT p b := mul_pos (by linarith [p.hmu3]) (eqT_pos p hb_pos)
      linarith
    have hcont : ContinuousOn (clearanceFluxRep p) (Set.Icc 0 b) :=
      (clearanceFluxRep_continuousOn p).mono (fun x hx => hx.1)
    have hmem : p.mu1Hat ∈ Set.Icc (clearanceFluxRep p 0) (clearanceFluxRep p b) := by
      rw [hg0]; exact ⟨p.hmu1Hat.le, hgb.le⟩
    obtain ⟨Ms, hMs_icc, hMs_eq⟩ := intermediate_value_Icc hb_pos.le hcont hmem
    have hMs_pos : 0 < Ms := by
      rcases eq_or_lt_of_le hMs_icc.1 with rfl | hlt
      · linarith [p.hmu1Hat, hg0, hMs_eq]
      · exact hlt
    have hDT := (eqDT_iff p hMs_pos.le).2 ⟨rfl, rfl⟩
    have hM_zero :
        fMRep p.k12 p.k21 p.k13 p.eps1 p.k23 p.eps2 p.mu1Hat p.mu1 Ms
          (eqD p Ms) (eqT p Ms) = 0 := by
      have hbal :
          fMRep p.k12 p.k21 p.k13 p.eps1 p.k23 p.eps2 p.mu1Hat p.mu1 Ms (eqD p Ms) (eqT p Ms) +
          2 * fD p.k12 p.k21 p.k23 p.eps2 p.mu2 Ms (eqD p Ms) (eqT p Ms) +
          3 * fT p.k13 p.eps1 p.k23 p.eps2 p.mu3 Ms (eqD p Ms) (eqT p Ms) =
          p.mu1Hat - clearanceFluxRep p Ms := by
        unfold fMRep fD fT clearanceFluxRep; ring
      rw [hDT.1, hDT.2] at hbal
      linarith
    refine ⟨(Ms, eqD p Ms, eqT p Ms),
      ⟨hMs_pos, eqD_pos p hMs_pos, eqT_pos p hMs_pos, hM_zero, hDT.1, hDT.2⟩, ?_⟩
    rintro ⟨M, D, T⟩ ⟨hM, _, _, hfM, hfD, hfT⟩
    dsimp only at hM hfM hfD hfT
    obtain ⟨rfl, rfl⟩ := (eqDT_iff p hM.le).1 ⟨hfD, hfT⟩
    have hgM : clearanceFluxRep p M = p.mu1Hat := by
      have hbal :
          fMRep p.k12 p.k21 p.k13 p.eps1 p.k23 p.eps2 p.mu1Hat p.mu1 M (eqD p M) (eqT p M) +
          2 * fD p.k12 p.k21 p.k23 p.eps2 p.mu2 M (eqD p M) (eqT p M) +
          3 * fT p.k13 p.eps1 p.k23 p.eps2 p.mu3 M (eqD p M) (eqT p M) =
          p.mu1Hat - clearanceFluxRep p M := by
        unfold fMRep fD fT clearanceFluxRep; ring
      rw [hfM, hfD, hfT] at hbal
      linarith
    have hM_eq : M = Ms :=
      (clearanceFluxRep_strictMonoOn p).injOn hM.le hMs_pos.le (hgM.trans hMs_eq.symm)
    subst hM_eq
    rfl
  · refine ⟨multistabWitness, ?_⟩
    have hcont : Continuous (steadyQuarticPub multistabWitness) := by
      unfold steadyQuarticPub; fun_prop
    have hQ0 : steadyQuarticPub multistabWitness 0 = 132 := by
      unfold steadyQuarticPub multistabWitness; norm_num
    have hQ1 : steadyQuarticPub multistabWitness 1 = -1681 := by
      unfold steadyQuarticPub multistabWitness; norm_num
    have hQ2 : steadyQuarticPub multistabWitness 2 = 1584 := by
      unfold steadyQuarticPub multistabWitness; norm_num
    have hQ100 : steadyQuarticPub multistabWitness 100 = -113783668 := by
      unfold steadyQuarticPub multistabWitness; norm_num
    obtain ⟨M1, hM1_icc, hM1_zero⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
      hcont.continuousOn (by rw [hQ0, hQ1]; norm_num : (0 : ℝ) ∈ Set.Icc _ _)
    obtain ⟨M2, hM2_icc, hM2_zero⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
      hcont.continuousOn (by rw [hQ1, hQ2]; norm_num : (0 : ℝ) ∈ Set.Icc _ _)
    obtain ⟨M3, hM3_icc, hM3_zero⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 100)
      hcont.continuousOn (by rw [hQ2, hQ100]; norm_num : (0 : ℝ) ∈ Set.Icc _ _)
    have hM1_pos : 0 < M1 := by
      rcases eq_or_lt_of_le hM1_icc.1 with rfl | hlt
      · linarith [hQ0, hM1_zero]
      · exact hlt
    have hM1_lt1 : M1 < 1 := by
      rcases eq_or_lt_of_le hM1_icc.2 with rfl | hlt
      · linarith [hQ1, hM1_zero]
      · exact hlt
    have h1_ltM2 : 1 < M2 := by
      rcases eq_or_lt_of_le hM2_icc.1 with rfl | hlt
      · linarith [hQ1, hM2_zero]
      · exact hlt
    have hM2_lt2 : M2 < 2 := by
      rcases eq_or_lt_of_le hM2_icc.2 with rfl | hlt
      · linarith [hQ2, hM2_zero]
      · exact hlt
    have h2_ltM3 : 2 < M3 := by
      rcases eq_or_lt_of_le hM3_icc.1 with rfl | hlt
      · linarith [hQ2, hM3_zero]
      · exact hlt
    have hM2_pos : 0 < M2 := by linarith
    have hM3_pos : 0 < M3 := by linarith
    have hf1 : fMPub multistabWitness.k12 multistabWitness.k21 multistabWitness.k13
        multistabWitness.eps1 multistabWitness.k23 multistabWitness.eps2
        multistabWitness.mu1Hat multistabWitness.mu1 M1
        (eqD multistabWitness M1) (eqT multistabWitness M1) = 0 := by
      have hq := steadyQuarticPub_eq multistabWitness hM1_pos.le
      rw [hM1_zero] at hq
      exact (mul_eq_zero.mp hq.symm).resolve_left (eqDenom_pos multistabWitness hM1_pos.le).ne'
    have hf2 : fMPub multistabWitness.k12 multistabWitness.k21 multistabWitness.k13
        multistabWitness.eps1 multistabWitness.k23 multistabWitness.eps2
        multistabWitness.mu1Hat multistabWitness.mu1 M2
        (eqD multistabWitness M2) (eqT multistabWitness M2) = 0 := by
      have hq := steadyQuarticPub_eq multistabWitness hM2_pos.le
      rw [hM2_zero] at hq
      exact (mul_eq_zero.mp hq.symm).resolve_left (eqDenom_pos multistabWitness hM2_pos.le).ne'
    have hf3 : fMPub multistabWitness.k12 multistabWitness.k21 multistabWitness.k13
        multistabWitness.eps1 multistabWitness.k23 multistabWitness.eps2
        multistabWitness.mu1Hat multistabWitness.mu1 M3
        (eqD multistabWitness M3) (eqT multistabWitness M3) = 0 := by
      have hq := steadyQuarticPub_eq multistabWitness hM3_pos.le
      rw [hM3_zero] at hq
      exact (mul_eq_zero.mp hq.symm).resolve_left (eqDenom_pos multistabWitness hM3_pos.le).ne'
    have hDT1 := (eqDT_iff multistabWitness hM1_pos.le).2 ⟨rfl, rfl⟩
    have hDT2 := (eqDT_iff multistabWitness hM2_pos.le).2 ⟨rfl, rfl⟩
    have hDT3 := (eqDT_iff multistabWitness hM3_pos.le).2 ⟨rfl, rfl⟩
    exact ⟨M1, M2, M3, hM1_pos, by linarith, by linarith,
      hf1, hDT1.1, hDT1.2, hf2, hDT2.1, hDT2.2, hf3, hDT3.1, hDT3.2⟩
  · intro k12 k21 k23 eps2 mu2 mu3 Minf Dinf Tinf hD hT hmu2 heps hk21 hmu3
    have hid : fD k12 k21 k23 eps2 mu2 Minf Dinf Tinf =
        -((mu3 - eps2) * Tinf + mu2 * Dinf) := by
      unfold fD
      rw [hk21, hmu3]
      field_simp [hD.ne', hT.ne']
      ring
    refine ⟨hid, ?_⟩
    rw [hid]
    have h1 : 0 < (mu3 - eps2) * Tinf := mul_pos (sub_pos.mpr heps) hT
    have h2 : 0 < mu2 * Dinf := mul_pos hmu2 hD
    linarith

/-! ### Theorem 3: Coarse-Grained Positivity Violation, Eq. (7) & Eq. (8) Errata, and Repair -/

/-- **Theorem 3 (Coarse-Grained Positivity, Eq. 7 Quadratic Bound & Eq. 8 Factor-of-2 Audit)**:
1. **Positivity Violation & Singularity (Erratum 3)**: Whenever `D > K1` (or `T > K2`),
   Eqs. (6)–(7) have strictly negative boundary velocities `fP(P = 0) < 0` (`fN(N = 0) < 0`)
   and strictly negative steady states; moreover, whenever `lam2 T (T - K2) = (mu5 + uA) K3`,
   the Eq. (8) denominator `1 + N* / K3` vanishes identically (singularity).
2. **Impossible Quadratic Bound in Methods Eq. 7 (Erratum 4)**: By `T(K - T) <= K^2 / 4`,
   every `K2 <= 4e-6` forces `T(K2 - T) <= 4e-12 < 1e-11` for all `T`, and every `K2 < 2e-6`
   forces `T(K2 - T) < 1e-12` for all `T`, refuting the paper's claimed inequality
   `1e-12 <= [T^inf](K2 - [T^inf]) <= 1e-11` and estimate `~ 1e-11`.
3. **Eq. (8) Factor-of-2 Arithmetic Erratum (Erratum 5)**: At `N = K3`, Eq. (8) gives
   `(1/2) lam3 P - mu6 F = 0`, solving to `lam3 = 2 mu6 F / P`; at the paper's stated
   `P = 1e-4, F = 1, mu6 in [5e-5, 1e-4]`, this yields `lam3 in [1, 2]` (strictly `> 1` for
   all `mu6 > 5e-5`), contradicting the paper's claimed range `[0, 1]`.
4. **Repaired Positive-Invariant Cascade**: Under `fPRep, fNRep` (or `0 <= D <= K1, 0 <= T <= K2`),
   boundary velocities are nonnegative and steady states satisfy sharp universal upper bounds. -/
theorem solution_coarse_grained_positivity_errata_and_repair :
    (∀ (c : CoarseParams) (uL uA D : ℝ), 0 ≤ uL → 0 ≤ uA → c.K1 < D →
      fPPub c uL uA D 0 < 0 ∧
      steadyP (c.lam1 * D * (c.K1 - D)) c.mu4 uL uA < 0) ∧
    (∀ (c : CoarseParams) (uA T : ℝ), 0 ≤ uA → c.K2 < T →
      fNPub c uA T 0 < 0 ∧
      steadyN (c.lam2 * T * (c.K2 - T)) c.mu5 uA < 0 ∧
      (c.lam2 * T * (T - c.K2) = (c.mu5 + uA) * c.K3 →
        1 + steadyN (c.lam2 * T * (c.K2 - T)) c.mu5 uA / c.K3 = 0)) ∧
    (∀ K T : ℝ, T * (K - T) = K ^ 2 / 4 - (T - K / 2) ^ 2 ∧ T * (K - T) ≤ K ^ 2 / 4) ∧
    (∀ K2 T : ℝ, 0 < K2 → K2 ≤ 4e-6 → T * (K2 - T) ≤ 4e-12 ∧ T * (K2 - T) < 1e-11) ∧
    (∀ K2 T : ℝ, 0 < K2 → K2 < 2e-6 → T * (K2 - T) < 1e-12) ∧
    (∀ (c : CoarseParams) (P F : ℝ), 0 < P → 0 < F →
      (fF c 0 0 0 P c.K3 F = 0 ↔ c.lam3 = 2 * c.mu6 * F / P)) ∧
    (∀ mu6 : ℝ, 5e-5 ≤ mu6 → mu6 ≤ 1e-4 →
      1 ≤ 2 * mu6 * 1 / 1e-4 ∧ 2 * mu6 * 1 / 1e-4 ≤ 2 ∧
      (5e-5 < mu6 → 1 < 2 * mu6 * 1 / 1e-4)) ∧
    (∀ (c : CoarseParams) (uD uL uA D T P N : ℝ),
      0 ≤ uD → 0 ≤ uL → 0 ≤ uA → 0 ≤ D → 0 ≤ T → 0 ≤ P → 0 ≤ N →
      0 ≤ fPRep c uL uA D 0 ∧ 0 ≤ fNRep c uA T 0 ∧ 0 ≤ fF c uD uL uA P N 0) ∧
    (∀ (c : CoarseParams) (uD uL uA D T : ℝ),
      0 ≤ uD → 0 ≤ uL → 0 ≤ uA → 0 ≤ D → D ≤ c.K1 → 0 ≤ T → T ≤ c.K2 →
      let SP := c.lam1 * D * (c.K1 - D)
      let SN := c.lam2 * T * (c.K2 - T)
      0 ≤ steadyP SP c.mu4 uL uA ∧
      steadyP SP c.mu4 uL uA ≤ c.lam1 * c.K1 ^ 2 / (4 * (c.mu4 + uL + uA)) ∧
      0 ≤ steadyN SN c.mu5 uA ∧
      steadyN SN c.mu5 uA ≤ c.lam2 * c.K2 ^ 2 / (4 * (c.mu5 + uA)) ∧
      0 ≤ steadyF c.lam3 c.K3 c.mu4 c.mu5 c.mu6 SP SN uD uL uA ∧
      steadyF c.lam3 c.K3 c.mu4 c.mu5 c.mu6 SP SN uD uL uA ≤
        c.lam3 * c.lam1 * c.K1 ^ 2 /
          (4 * (c.mu4 + uL + uA) * (c.mu6 + uD + uL + uA))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c uL uA D huL huA hD
    have hD_pos : 0 < D := lt_trans c.hK1 hD
    have hneg : c.lam1 * D * (c.K1 - D) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos c.hlam1 hD_pos) (sub_neg.mpr hD)
    have hden : 0 < c.mu4 + uL + uA := by linarith [c.hmu4]
    refine ⟨?_, ?_⟩
    · unfold fPPub; linarith
    · unfold steadyP; exact div_neg_of_neg_of_pos hneg hden
  · intro c uA T huA hT
    have hT_pos : 0 < T := lt_trans c.hK2 hT
    have hneg : c.lam2 * T * (c.K2 - T) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos c.hlam2 hT_pos) (sub_neg.mpr hT)
    have hden : 0 < c.mu5 + uA := by linarith [c.hmu5]
    refine ⟨?_, ?_, ?_⟩
    · unfold fNPub; linarith
    · unfold steadyN; exact div_neg_of_neg_of_pos hneg hden
    · intro hsing
      unfold steadyN
      have hnum : c.lam2 * T * (c.K2 - T) = -((c.mu5 + uA) * c.K3) := by linarith
      rw [hnum]
      field_simp [hden.ne', c.hK3.ne']
      ring
  · intro K T
    refine ⟨by ring, ?_⟩
    have hsq : 0 ≤ (T - K / 2) ^ 2 := sq_nonneg _
    nlinarith
  · intro K2 T hK2pos hK2le
    have hq : T * (K2 - T) ≤ K2 ^ 2 / 4 := by nlinarith [sq_nonneg (T - K2 / 2)]
    have hsq : K2 ^ 2 ≤ (4e-6 : ℝ) ^ 2 := by nlinarith
    constructor <;> linarith [show (4e-6 : ℝ) ^ 2 / 4 = 4e-12 by norm_num]
  · intro K2 T hK2pos hK2lt
    have hq : T * (K2 - T) ≤ K2 ^ 2 / 4 := by nlinarith [sq_nonneg (T - K2 / 2)]
    have hsq : K2 ^ 2 < (2e-6 : ℝ) ^ 2 := by nlinarith
    linarith [show (2e-6 : ℝ) ^ 2 / 4 = 1e-12 by norm_num]
  · intro c P F hP hF
    unfold fF
    have hK3 : c.K3 ≠ 0 := c.hK3.ne'
    have h1 : 1 + c.K3 / c.K3 = 2 := by rw [div_self hK3]; norm_num
    rw [h1]
    simp only [add_zero]
    constructor
    · intro h0
      have h2 : c.lam3 * (P / 2) = c.mu6 * F := by linarith
      exact (eq_div_iff hP.ne').2 (by linarith)
    · intro hl
      rw [hl]
      field_simp [hP.ne']
      ring
  · intro mu6 hlo hhi
    have hval : 2 * mu6 * 1 / (1e-4 : ℝ) = 20000 * mu6 := by norm_num; ring
    have h1 : (5e-5 : ℝ) = 1 / 20000 := by norm_num
    have h2 : (1e-4 : ℝ) = 1 / 10000 := by norm_num
    rw [hval]
    exact ⟨by linarith, by linarith, fun hlt => by linarith⟩
  · intro c uD uL uA D T P N huD huL huA hD hT hP hN
    refine ⟨?_, ?_, ?_⟩
    · unfold fPRep
      have h1 : 0 ≤ max 0 (c.K1 - D) := le_max_left _ _
      have h2 : 0 ≤ c.lam1 * D * max 0 (c.K1 - D) := by
        have := c.hlam1.le; positivity
      linarith
    · unfold fNRep
      have h1 : 0 ≤ max 0 (c.K2 - T) := le_max_left _ _
      have h2 : 0 ≤ c.lam2 * T * max 0 (c.K2 - T) := by
        have := c.hlam2.le; positivity
      linarith
    · unfold fF
      have hden : 0 < 1 + N / c.K3 := by
        have : 0 ≤ N / c.K3 := div_nonneg hN c.hK3.le
        linarith
      have h1 : 0 ≤ c.lam3 * (P / (1 + N / c.K3)) :=
        mul_nonneg c.hlam3.le (div_nonneg hP hden.le)
      linarith
  · intro c uD uL uA D T huD huL huA hD hDK1 hT hTK2
    dsimp only
    set SP := c.lam1 * D * (c.K1 - D)
    set SN := c.lam2 * T * (c.K2 - T)
    have hSP_nn : 0 ≤ SP := mul_nonneg (mul_nonneg c.hlam1.le hD) (sub_nonneg.mpr hDK1)
    have hSN_nn : 0 ≤ SN := mul_nonneg (mul_nonneg c.hlam2.le hT) (sub_nonneg.mpr hTK2)
    have hSP_ub : SP ≤ c.lam1 * c.K1 ^ 2 / 4 := by
      have hq : D * (c.K1 - D) ≤ c.K1 ^ 2 / 4 := by nlinarith [sq_nonneg (D - c.K1 / 2)]
      have hmul : c.lam1 * (D * (c.K1 - D)) ≤ c.lam1 * (c.K1 ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hq c.hlam1.le
      calc SP = c.lam1 * (D * (c.K1 - D)) := by ring
        _ ≤ c.lam1 * (c.K1 ^ 2 / 4) := hmul
        _ = c.lam1 * c.K1 ^ 2 / 4 := by ring
    have hSN_ub : SN ≤ c.lam2 * c.K2 ^ 2 / 4 := by
      have hq : T * (c.K2 - T) ≤ c.K2 ^ 2 / 4 := by nlinarith [sq_nonneg (T - c.K2 / 2)]
      have hmul : c.lam2 * (T * (c.K2 - T)) ≤ c.lam2 * (c.K2 ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hq c.hlam2.le
      calc SN = c.lam2 * (T * (c.K2 - T)) := by ring
        _ ≤ c.lam2 * (c.K2 ^ 2 / 4) := hmul
        _ = c.lam2 * c.K2 ^ 2 / 4 := by ring
    have hd4 : 0 < c.mu4 + uL + uA := by linarith [c.hmu4]
    have hd5 : 0 < c.mu5 + uA := by linarith [c.hmu5]
    have hd6 : 0 < c.mu6 + uD + uL + uA := by linarith [c.hmu6]
    have hP_nn : 0 ≤ steadyP SP c.mu4 uL uA := div_nonneg hSP_nn hd4.le
    have hP_ub : steadyP SP c.mu4 uL uA ≤ c.lam1 * c.K1 ^ 2 / (4 * (c.mu4 + uL + uA)) := by
      unfold steadyP
      rw [div_le_div_iff₀ hd4 (by positivity)]
      nlinarith
    have hN_nn : 0 ≤ steadyN SN c.mu5 uA := div_nonneg hSN_nn hd5.le
    have hN_ub : steadyN SN c.mu5 uA ≤ c.lam2 * c.K2 ^ 2 / (4 * (c.mu5 + uA)) := by
      unfold steadyN
      rw [div_le_div_iff₀ hd5 (by positivity)]
      nlinarith
    have h1N : 1 ≤ 1 + steadyN SN c.mu5 uA / c.K3 := by
      have : 0 ≤ steadyN SN c.mu5 uA / c.K3 := div_nonneg hN_nn c.hK3.le
      linarith
    refine ⟨hP_nn, hP_ub, hN_nn, hN_ub, ?_, ?_⟩
    · unfold steadyF
      exact div_nonneg (mul_nonneg c.hlam3.le hP_nn) (mul_nonneg hd6.le (by linarith))
    · unfold steadyF
      have hden_le : c.mu6 + uD + uL + uA ≤
          (c.mu6 + uD + uL + uA) * (1 + steadyN SN c.mu5 uA / c.K3) :=
        le_mul_of_one_le_right hd6.le h1N
      have hstep1 : c.lam3 * steadyP SP c.mu4 uL uA /
          ((c.mu6 + uD + uL + uA) * (1 + steadyN SN c.mu5 uA / c.K3)) ≤
          c.lam3 * steadyP SP c.mu4 uL uA / (c.mu6 + uD + uL + uA) :=
        div_le_div_of_nonneg_left (mul_nonneg c.hlam3.le hP_nn) hd6 hden_le
      have hstep2 : c.lam3 * steadyP SP c.mu4 uL uA / (c.mu6 + uD + uL + uA) ≤
          c.lam3 * (c.lam1 * c.K1 ^ 2 / (4 * (c.mu4 + uL + uA))) / (c.mu6 + uD + uL + uA) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP_ub c.hlam3.le) hd6.le
      have hstep3 :
          c.lam3 * (c.lam1 * c.K1 ^ 2 / (4 * (c.mu4 + uL + uA))) / (c.mu6 + uD + uL + uA) =
          c.lam3 * c.lam1 * c.K1 ^ 2 /
            (4 * (c.mu4 + uL + uA) * (c.mu6 + uD + uL + uA)) := by
        field_simp [hd4.ne', hd6.ne']
      linarith

/-! ### Theorem 4: Full 6x6 Jacobian Cascade Factorization & Unconditional Hurwitz Stability -/

private lemma cubic_routh_hurwitz {c1 c2 c3 : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hrh : c3 < c1 * c2)
    {z : ℂ} (hz : z ^ 3 + (c1 : ℂ) * z ^ 2 + (c2 : ℂ) * z + (c3 : ℂ) = 0) :
    z.re < 0 := by
  by_contra hge
  push Not at hge
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im,
    pow_succ, pow_zero, one_mul, zero_mul, sub_zero, add_zero] at hre him
  set x : ℝ := z.re
  set y : ℝ := z.im
  by_cases hy : y = 0
  · rw [hy] at hre
    have hval : x ^ 3 + c1 * x ^ 2 + c2 * x + c3 = 0 := by linarith
    have hpos : 0 < x ^ 3 + c1 * x ^ 2 + c2 * x + c3 := by nlinarith [sq_nonneg x]
    linarith
  · have him_fac : y * (3 * x ^ 2 - y ^ 2 + 2 * c1 * x + c2) = 0 := by linarith
    have hy2 : y ^ 2 = 3 * x ^ 2 + 2 * c1 * x + c2 := by
      have h0 := (mul_eq_zero.mp him_fac).resolve_left hy
      linarith
    have hre_sub : 8 * x ^ 3 + 8 * c1 * x ^ 2 + 2 * (c1 ^ 2 + c2) * x + (c1 * c2 - c3) = 0 := by
      nlinarith [hre, hy2]
    have hpos : 0 < 8 * x ^ 3 + 8 * c1 * x ^ 2 + 2 * (c1 ^ 2 + c2) * x + (c1 * c2 - c3) := by
      nlinarith [sq_nonneg x, sq_nonneg c1]
    linarith

private lemma rh_unconditional_pos (p : MDTParams) {M : ℝ} (hM : 0 < M) :
    let D := eqD p M
    0 < rhC1 p M D ∧ 0 < rhC2 p M D ∧ 0 < rhC3 p M D ∧
    rhC3 p M D < rhC1 p M D * rhC2 p M D := by
  dsimp only
  set D := eqD p M
  have hD : 0 < D := eqD_pos p hM
  have hden := eqDenom_pos p hM.le
  set X : ℝ := 2 * M ^ 2 * p.eps2 * p.k13 +
      2 * M * p.k12 * (p.eps1 + p.eps2 + p.mu3) - 2 * D * p.eps1 * p.k23
  have hX_pos : 0 < X := by
    have hX_eq : X * eqDenom p M =
        2 * M * (M * p.eps2 * p.k13 + p.k12 * (p.eps1 + p.eps2 + p.mu3)) *
          (M * p.k23 * p.mu3 + (p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) := by
      dsimp only [X, D]
      unfold eqD
      field_simp [hden.ne']
      unfold eqDenom
      ring
    have hrhs : 0 < 2 * M * (M * p.eps2 * p.k13 + p.k12 * (p.eps1 + p.eps2 + p.mu3)) *
        (M * p.k23 * p.mu3 + (p.k21 + p.mu2) * (p.eps1 + p.eps2 + p.mu3)) := by
      have hk12 := p.hk12
      have hk21 := p.hk21
      have hk13 := p.hk13
      have he1 := p.heps1
      have hk23 := p.hk23
      have he2 := p.heps2
      have hm2 := p.hmu2
      have hm3 := p.hmu3
      positivity
    nlinarith
  set A1 : ℝ := M * p.eps1 * p.k23 + M * p.k23 * p.mu3 + p.eps1 * p.k21 + p.eps1 * p.mu2 +
      p.eps2 * p.k21 + p.eps2 * p.mu2 + p.k21 * p.mu3 + p.mu2 * p.mu3
  set A2 : ℝ := D * p.k23 * p.mu3 + 4 * M ^ 2 * p.eps2 * p.k13 + 9 * M ^ 2 * p.k13 * p.mu3 +
      2 * M * p.eps1 * p.k12 + 2 * M * p.eps2 * p.k12 + 2 * M * p.k12 * p.mu3
  set A3 : ℝ := 3 * D * p.k21 * p.k23 + 9 * M ^ 3 * p.k13 * p.k23 +
      6 * M ^ 2 * p.k12 * p.k23 + 9 * M ^ 2 * p.k13 * p.k21
  set R : ℝ := D * p.k23 * p.mu2 + 9 * M ^ 2 * p.k13 * p.mu2 + 4 * M * p.k12 * p.mu2 +
      M * p.k23 * p.mu1 + p.eps1 * p.mu1 + p.eps2 * p.mu1 + p.k21 * p.mu1 +
      p.mu1 * p.mu2 + p.mu1 * p.mu3
  set c1r : ℝ := D * p.k23 + 9 * M ^ 2 * p.k13 + 4 * M * p.k12 + M * p.k23 +
      p.eps1 + p.eps2 + p.k21
  have hk12 := p.hk12
  have hk21 := p.hk21
  have hk13 := p.hk13
  have he1 := p.heps1
  have hk23 := p.hk23
  have he2 := p.heps2
  have hm1 := p.hmu1
  have hm2 := p.hmu2
  have hm3 := p.hmu3
  have hA1 : 0 < A1 := by dsimp only [A1]; positivity
  have hA2 : 0 < A2 := by dsimp only [A2]; positivity
  have hA3 : 0 < A3 := by dsimp only [A3]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hc1r : 0 < c1r := by dsimp only [c1r]; positivity
  have hc1_eq : rhC1 p M D = p.mu1 + p.mu2 + p.mu3 + c1r := by
    unfold rhC1; dsimp only [c1r]; ring
  have hc2_eq : rhC2 p M D = X + A1 + A2 + A3 + R := by
    unfold rhC2; dsimp only [X, A1, A2, A3, R]; ring
  have hc3_eq : rhC3 p M D = p.mu2 * X + p.mu1 * A1 + p.mu2 * A2 + p.mu3 * A3 := by
    unfold rhC3; dsimp only [X, A1, A2, A3]; ring
  have hrh_eq : rhC1 p M D * rhC2 p M D - rhC3 p M D =
      (p.mu1 + p.mu3 + c1r) * X + (p.mu2 + p.mu3 + c1r) * A1 +
      (p.mu1 + p.mu3 + c1r) * A2 + (p.mu1 + p.mu2 + c1r) * A3 +
      (p.mu1 + p.mu2 + p.mu3 + c1r) * R := by
    rw [hc1_eq, hc2_eq, hc3_eq]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc1_eq]; positivity
  · rw [hc2_eq]; positivity
  · rw [hc3_eq]; positivity
  · have : 0 < rhC1 p M D * rhC2 p M D - rhC3 p M D := by
      rw [hrh_eq]; positivity
    linarith

private lemma det_jacMDTRep_charpoly (p : MDTParams) (M D : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (jacMDTRep p M D).map Complex.ofReal).det =
      z ^ 3 + (rhC1 p M D : ℂ) * z ^ 2 + (rhC2 p M D : ℂ) * z + (rhC3 p M D : ℂ) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    jacMDTRep, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, smul_eq_mul, Fin.isValue]
  norm_num [Fin.ext_iff]
  unfold rhC1 rhC2 rhC3
  push_cast
  ring

private lemma det_jacPNF_charpoly (c : CoarseParams) (uD uL uA P N : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (jacPNF c uD uL uA P N).map Complex.ofReal).det =
      (z + (c.mu4 + uL + uA : ℂ)) * (z + (c.mu5 + uA : ℂ)) *
        (z + (c.mu6 + uD + uL + uA : ℂ)) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    jacPNF, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, smul_eq_mul, Fin.isValue]
  norm_num [Fin.ext_iff]
  ring

/-- **Theorem 4 (Full 6x6 Jacobian Cascade Factorization & Unconditional Local Asymptotic
    Stability of the Stoichiometrically Repaired Model)**:
For EVERY strictly positive `(p : MDTParams, c : CoarseParams)`, EVERY nonnegative constant
antibody dosing `(uD, uL, uA) >= 0`, EVERY equilibrium state `(M > 0, D = eqD p M, T, P, N)`,
and EVERY complex eigenvalue `z : ℂ` of the full 6x6 Jacobian `jacFullRep`:
1. The characteristic polynomial factors exactly into the 3x3 mass-action cubic times the
   three explicit negative coarse-grained clearance factors.
2. Every complex eigenvalue satisfies `z.re < 0` unconditionally (ruling out Hopf and
   saddle-node bifurcations throughout the entire positive parameter orthant). -/
theorem solution_full_6ode_jacobian_unconditional_hurwitz_stability
    (p : MDTParams) (c : CoarseParams) (uD uL uA M T P N : ℝ)
    (huD : 0 ≤ uD) (huL : 0 ≤ uL) (huA : 0 ≤ uA) (hM : 0 < M) :
    (∀ z : ℂ,
      (z • (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) -
        (jacFullRep p c uD uL uA M (eqD p M) T P N).map Complex.ofReal).det =
      (z ^ 3 + (rhC1 p M (eqD p M) : ℂ) * z ^ 2 + (rhC2 p M (eqD p M) : ℂ) * z +
        (rhC3 p M (eqD p M) : ℂ)) *
      ((z + (c.mu4 + uL + uA : ℂ)) * (z + (c.mu5 + uA : ℂ)) *
        (z + (c.mu6 + uD + uL + uA : ℂ)))) ∧
    (∀ z : ℂ,
      (z • (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) -
        (jacFullRep p c uD uL uA M (eqD p M) T P N).map Complex.ofReal).det = 0 →
      z.re < 0) := by
  have hfac : ∀ z : ℂ,
      (z • (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) -
        (jacFullRep p c uD uL uA M (eqD p M) T P N).map Complex.ofReal).det =
      (z ^ 3 + (rhC1 p M (eqD p M) : ℂ) * z ^ 2 + (rhC2 p M (eqD p M) : ℂ) * z +
        (rhC3 p M (eqD p M) : ℂ)) *
      ((z + (c.mu4 + uL + uA : ℂ)) * (z + (c.mu5 + uA : ℂ)) *
        (z + (c.mu6 + uD + uL + uA : ℂ))) := by
    intro z
    have hblk :
        z • (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) -
          (jacFullRep p c uD uL uA M (eqD p M) T P N).map Complex.ofReal =
        Matrix.fromBlocks
          (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (jacMDTRep p M (eqD p M)).map Complex.ofReal)
          0
          (-((jacCouplingBlock c (eqD p M) T).map Complex.ofReal))
          (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (jacPNF c uD uL uA P N).map Complex.ofReal) := by
      unfold jacFullRep
      ext i j
      cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, det_jacMDTRep_charpoly, det_jacPNF_charpoly]
  refine ⟨hfac, ?_⟩
  intro z hz
  rw [hfac z] at hz
  rcases mul_eq_zero.mp hz with hcub | hlin
  · obtain ⟨hc1, hc2, hc3, hrh⟩ := rh_unconditional_pos p hM
    exact cubic_routh_hurwitz hc1 hc2 hc3 hrh hcub
  · rcases mul_eq_zero.mp hlin with h45 | h6
    · rcases mul_eq_zero.mp h45 with h4 | h5
      · have hre := congrArg Complex.re h4
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
        linarith [c.hmu4]
      · have hre := congrArg Complex.re h5
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
        linarith [c.hmu5]
    · have hre := congrArg Complex.re h6
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith [c.hmu6]

/-! ### Theorem 5: Anti-Abeta Efficacy, Aducanumab Paradox & Eq. (17) SUVR Calibration -/

/-- **Theorem 5 (Anti-Abeta Antibody Efficacy, Combination Dominance, Exact Aducanumab
    Paradox Threshold & Eq. 17 SUVR Baseline-Offset Attenuation)**:
1. Donanemab achieves exact steady-state fibril reduction `uD / (mu6 + uD)`, yielding
   exactly `43 / 50 = 86%` at `uD = (43 / 7) mu6` regardless of `M(0)` or `mu6`;
   Lecanemab strictly outperforms single-target fibril clearance via dual `(P, F)` action;
   and `D + L` combination strictly dominates both monotherapies.
2. Because Eq. (8)'s production rate `lam3 P / (1 + N/K3)` is strictly decreasing in `N`
   (contradicting `P + N -> F` in Eq. 5), Aducanumab strictly reduces steady-state fibrils
   for all `uA > 0` **if and only if** `mu5 (1 + rN) (mu4 + mu6) >= mu4 mu6 rN` (always
   guaranteed when `mu5 >= mu4 mu6 / (mu4 + mu6)`). Otherwise, low-dose Aducanumab
   paradoxically **elevates** fibrils (concrete witness: ratio `128 / 125 > 1`).
3. From Eq. (17), exact Donanemab clearance from `102.4 -> 14.4` Centiloids is `(55/9) mu6`
   (vs. paper's rounded `(43/7) mu6`, difference `(2/63) mu6`), and applying Eq. (17) to an
   unshifted nonzero-baseline biomarker `Y = c0 + kappa Abeta` (`c0 > 0`, e.g. PET SUVR with
   `c0 = 1`) attenuates `U_max` by the exact factor `(Y_F - c0)/Y_F < 1` (an exact `133 / 8`
   = `16.625`-fold underestimation for Lecanemab 10 mg/kg biweekly `1.37 -> 1.064`). -/
theorem solution_anti_abeta_efficacy_and_aducanumab_paradox :
    (∀ lam3 K3 mu4 mu5 mu6 SP SN uD : ℝ,
      0 < lam3 → 0 < K3 → 0 < mu4 → 0 < mu5 → 0 < mu6 → 0 < SP → 0 < SN → 0 ≤ uD →
      1 - steadyF lam3 K3 mu4 mu5 mu6 SP SN uD 0 0 /
          steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 0 = uD / (mu6 + uD) ∧
      1 - steadyF lam3 K3 mu4 mu5 mu6 SP SN ((43 / 7 : ℝ) * mu6) 0 0 /
          steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 0 = 43 / 50) ∧
    (∀ lam3 K3 mu4 mu5 mu6 SP SN uD uL : ℝ,
      0 < lam3 → 0 < K3 → 0 < mu4 → 0 < mu5 → 0 < mu6 → 0 < SP → 0 < SN →
      0 < uD → 0 < uL →
      steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 uL 0 /
        steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 0 =
        (mu4 / (mu4 + uL)) * (mu6 / (mu6 + uL)) ∧
      steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 uL 0 /
        steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 0 < mu6 / (mu6 + uL) ∧
      steadyF lam3 K3 mu4 mu5 mu6 SP SN uD uL 0 <
        steadyF lam3 K3 mu4 mu5 mu6 SP SN uD 0 0 ∧
      steadyF lam3 K3 mu4 mu5 mu6 SP SN uD uL 0 <
        steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 uL 0) ∧
    (∀ lam3 K3 P N1 N2 : ℝ, 0 < lam3 → 0 < K3 → 0 < P → 0 ≤ N1 → N1 < N2 →
      lam3 * (P / (1 + N2 / K3)) < lam3 * (P / (1 + N1 / K3))) ∧
    (∀ lam3 K3 mu4 mu5 mu6 SP SN : ℝ,
      0 < lam3 → 0 < K3 → 0 < mu4 → 0 < mu5 → 0 < mu6 → 0 < SP → 0 < SN →
      let rN := SN / (K3 * mu5)
      ((∀ uA : ℝ, 0 < uA →
          steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 uA <
            steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 0) ↔
        mu4 * mu6 * rN ≤ mu5 * (1 + rN) * (mu4 + mu6)) ∧
      (mu4 * mu6 / (mu4 + mu6) ≤ mu5 →
        ∀ uA : ℝ, 0 < uA →
          steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 uA <
            steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 0)) ∧
    (steadyF 1 1 1 (1 / 4) 1 1 (3 / 4) 0 0 (1 / 4) /
      steadyF 1 1 1 (1 / 4) 1 1 (3 / 4) 0 0 0 = 128 / 125 ∧
     steadyF 1 1 1 (1 / 4) 1 1 (3 / 4) 0 0 0 <
      steadyF 1 1 1 (1 / 4) 1 1 (3 / 4) 0 0 (1 / 4)) ∧
    (∀ mu6 : ℝ, 0 < mu6 →
      clinicalUmax mu6 (1024 / 10) (144 / 10) = (55 / 9 : ℝ) * mu6 ∧
      (43 / 7 : ℝ) * mu6 - clinicalUmax mu6 (1024 / 10) (144 / 10) = (2 / 63 : ℝ) * mu6) ∧
    (∀ mu c0 YI YF : ℝ, 0 < mu → 0 < c0 → c0 < YF → YF < YI →
      clinicalUmax mu YI YF = ((YF - c0) / YF) * clinicalUmax mu (YI - c0) (YF - c0) ∧
      clinicalUmax mu YI YF < clinicalUmax mu (YI - c0) (YF - c0)) ∧
    (∀ mu6 : ℝ, 0 < mu6 →
      clinicalUmax mu6 (137 / 100) (1064 / 1000) = (153 / 532 : ℝ) * mu6 ∧
      clinicalUmax mu6 (37 / 100) (64 / 1000) = (153 / 32 : ℝ) * mu6 ∧
      clinicalUmax mu6 (37 / 100) (64 / 1000) /
        clinicalUmax mu6 (137 / 100) (1064 / 1000) = 133 / 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam3 K3 mu4 mu5 mu6 SP SN uD hl3 hK3 hm4 hm5 hm6 hSP hSN huD
    have hd6 : 0 < mu6 + uD := by linarith
    have h1N : 0 < 1 + SN / mu5 / K3 := by positivity
    have hrat :
        1 - steadyF lam3 K3 mu4 mu5 mu6 SP SN uD 0 0 /
            steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 0 = uD / (mu6 + uD) := by
      unfold steadyF steadyP steadyN
      field_simp [hl3.ne', hK3.ne', hm4.ne', hm5.ne', hm6.ne', hSP.ne', hd6.ne', h1N.ne']
      ring
    refine ⟨hrat, ?_⟩
    have h43 : 0 ≤ (43 / 7 : ℝ) * mu6 := by positivity
    have hd43 : 0 < mu6 + (43 / 7 : ℝ) * mu6 := by linarith
    have hspec :
        1 - steadyF lam3 K3 mu4 mu5 mu6 SP SN ((43 / 7 : ℝ) * mu6) 0 0 /
            steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 0 =
        ((43 / 7 : ℝ) * mu6) / (mu6 + (43 / 7 : ℝ) * mu6) := by
      unfold steadyF steadyP steadyN
      field_simp [hl3.ne', hK3.ne', hm4.ne', hm5.ne', hm6.ne', hSP.ne', hd43.ne', h1N.ne']
      ring
    rw [hspec]
    field_simp [hm6.ne', hd43.ne']
    ring
  · intro lam3 K3 mu4 mu5 mu6 SP SN uD uL hl3 hK3 hm4 hm5 hm6 hSP hSN huD huL
    have hd4 : 0 < mu4 + uL := by linarith
    have hd6L : 0 < mu6 + uL := by linarith
    have hd6D : 0 < mu6 + uD := by linarith
    have hd6DL : 0 < mu6 + uD + uL := by linarith
    have h1N : 0 < 1 + SN / mu5 / K3 := by positivity
    have hratL :
        steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 uL 0 /
          steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 0 =
        (mu4 / (mu4 + uL)) * (mu6 / (mu6 + uL)) := by
      unfold steadyF steadyP steadyN
      field_simp [hl3.ne', hK3.ne', hm4.ne', hm5.ne', hm6.ne', hSP.ne', hd4.ne', hd6L.ne', h1N.ne']
      ring
    refine ⟨hratL, ?_, ?_, ?_⟩
    · rw [hratL]
      have hlt1 : mu4 / (mu4 + uL) < 1 := (div_lt_one hd4).2 (by linarith)
      have hpos : 0 < mu6 / (mu6 + uL) := div_pos hm6 hd6L
      nlinarith
    · unfold steadyF steadyP steadyN
      simp only [add_zero]
      have hP_lt : SP / (mu4 + uL) < SP / mu4 :=
        div_lt_div_of_pos_left hSP hm4 (by linarith)
      have hnum_lt : lam3 * (SP / (mu4 + uL)) < lam3 * (SP / mu4) :=
        mul_lt_mul_of_pos_left hP_lt hl3
      have hden_lt : (mu6 + uD) * (1 + SN / mu5 / K3) <
          (mu6 + uD + uL) * (1 + SN / mu5 / K3) :=
        mul_lt_mul_of_pos_right (by linarith) h1N
      have hnum_pos : 0 < lam3 * (SP / (mu4 + uL)) := mul_pos hl3 (div_pos hSP hd4)
      have hden_pos : 0 < (mu6 + uD) * (1 + SN / mu5 / K3) := mul_pos hd6D h1N
      calc lam3 * (SP / (mu4 + uL)) / ((mu6 + uD + uL) * (1 + SN / mu5 / K3))
          < lam3 * (SP / (mu4 + uL)) / ((mu6 + uD) * (1 + SN / mu5 / K3)) :=
            div_lt_div_of_pos_left hnum_pos hden_pos hden_lt
        _ < lam3 * (SP / mu4) / ((mu6 + uD) * (1 + SN / mu5 / K3)) :=
            div_lt_div_of_pos_right hnum_lt hden_pos
    · unfold steadyF steadyP steadyN
      simp only [add_zero]
      have hnum_pos : 0 < lam3 * (SP / (mu4 + uL)) := mul_pos hl3 (div_pos hSP hd4)
      have hden_pos : 0 < (mu6 + uL) * (1 + SN / mu5 / K3) := mul_pos hd6L h1N
      have hden_lt : (mu6 + uL) * (1 + SN / mu5 / K3) <
          (mu6 + uD + uL) * (1 + SN / mu5 / K3) :=
        mul_lt_mul_of_pos_right (by linarith) h1N
      exact div_lt_div_of_pos_left hnum_pos hden_pos hden_lt
  · intro lam3 K3 P N1 N2 hl3 hK3 hP hN1 hlt
    have h1 : 0 < 1 + N1 / K3 := by
      have : 0 ≤ N1 / K3 := div_nonneg hN1 hK3.le
      linarith
    have h2 : 1 + N1 / K3 < 1 + N2 / K3 := by
      linarith [div_lt_div_of_pos_right hlt hK3]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hP h1 h2) hl3
  · intro lam3 K3 mu4 mu5 mu6 SP SN hl3 hK3 hm4 hm5 hm6 hSP hSN
    dsimp only
    set rN := SN / (K3 * mu5)
    have hrN_pos : 0 < rN := div_pos hSN (mul_pos hK3 hm5)
    have hkey : ∀ uA : ℝ, 0 < uA →
        (steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 uA <
          steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 0 ↔
         0 < uA ^ 2 + (mu4 + mu6 + mu5 * (1 + rN)) * uA +
            (mu5 * (1 + rN) * (mu4 + mu6) - mu4 * mu6 * rN)) := by
      intro uA huA
      have hd4 : 0 < mu4 + uA := by linarith
      have hd5 : 0 < mu5 + uA := by linarith
      have hd6 : 0 < mu6 + uA := by linarith
      have h10 : 0 < 1 + SN / mu5 / K3 := by positivity
      have h1A : 0 < 1 + SN / (mu5 + uA) / K3 := by positivity
      have hnum_pos : 0 < lam3 * SP := mul_pos hl3 hSP
      have heqA : steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 uA =
          lam3 * SP * (mu5 + uA) / ((mu4 + uA) * (mu6 + uA) * (mu5 + uA + mu5 * rN)) := by
        unfold steadyF steadyP steadyN
        dsimp only [rN]
        have hdenR : 0 < mu5 + uA + mu5 * (SN / (K3 * mu5)) := by positivity
        field_simp [hK3.ne', hm5.ne', hd4.ne', hd5.ne', hd6.ne', h1A.ne', hdenR.ne']
        ring
      have heq0 : steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 0 =
          lam3 * SP / (mu4 * mu6 * (1 + rN)) := by
        unfold steadyF steadyP steadyN
        dsimp only [rN]
        have h1r : 0 < 1 + SN / (K3 * mu5) := by positivity
        field_simp [hK3.ne', hm4.ne', hm5.ne', hm6.ne', h10.ne', h1r.ne']
        ring
      rw [heqA, heq0]
      have hD1 : 0 < (mu4 + uA) * (mu6 + uA) * (mu5 + uA + mu5 * rN) := by positivity
      have hD0 : 0 < mu4 * mu6 * (1 + rN) := by positivity
      rw [div_lt_div_iff₀ hD1 hD0]
      have hfac :
          lam3 * SP * ((mu4 + uA) * (mu6 + uA) * (mu5 + uA + mu5 * rN)) -
          lam3 * SP * (mu5 + uA) * (mu4 * mu6 * (1 + rN)) =
          lam3 * SP * uA *
            (uA ^ 2 + (mu4 + mu6 + mu5 * (1 + rN)) * uA +
              (mu5 * (1 + rN) * (mu4 + mu6) - mu4 * mu6 * rN)) := by ring
      constructor
      · intro hlt
        have hpos : 0 < lam3 * SP * uA *
            (uA ^ 2 + (mu4 + mu6 + mu5 * (1 + rN)) * uA +
              (mu5 * (1 + rN) * (mu4 + mu6) - mu4 * mu6 * rN)) := by linarith
        have hpref : 0 < lam3 * SP * uA := by positivity
        nlinarith
      · intro hpos
        have hpref : 0 < lam3 * SP * uA := by positivity
        nlinarith
    have hiff :
        (∀ uA : ℝ, 0 < uA →
          steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 uA <
            steadyF lam3 K3 mu4 mu5 mu6 SP SN 0 0 0) ↔
        mu4 * mu6 * rN ≤ mu5 * (1 + rN) * (mu4 + mu6) := by
      constructor
      · intro hall
        by_contra hlt
        push Not at hlt
        set delta := mu4 * mu6 * rN - mu5 * (1 + rN) * (mu4 + mu6)
        have hdelta : 0 < delta := sub_pos.mpr hlt
        set B := mu4 + mu6 + mu5 * (1 + rN) + 1
        have hB : 0 < B := by positivity
        set u0 := min 1 (delta / (2 * B))
        have hu0_pos : 0 < u0 := lt_min zero_lt_one (div_pos hdelta (by linarith))
        have hu0_le1 : u0 ≤ 1 := min_le_left _ _
        have hu0_leB : u0 ≤ delta / (2 * B) := min_le_right _ _
        have hquad := (hkey u0 hu0_pos).1 (hall u0 hu0_pos)
        have hu0_sq : u0 ^ 2 ≤ u0 := by nlinarith
        have hBu0 : B * u0 ≤ delta / 2 := by
          have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * B)).1 hu0_leB
          linarith
        dsimp only [B, delta] at hBu0
        linarith
      · intro hle uA huA
        rw [hkey uA huA]
        have h1 : 0 < uA ^ 2 + (mu4 + mu6 + mu5 * (1 + rN)) * uA := by positivity
        linarith
    refine ⟨hiff, ?_⟩
    intro hharm
    have hle : mu4 * mu6 * rN ≤ mu5 * (1 + rN) * (mu4 + mu6) := by
      have hm46 : 0 < mu4 + mu6 := by linarith
      have h1 : mu4 * mu6 ≤ mu5 * (mu4 + mu6) := (div_le_iff₀ hm46).1 hharm
      nlinarith
    exact hiff.2 hle
  · constructor
    · unfold steadyF steadyP steadyN; norm_num
    · unfold steadyF steadyP steadyN; norm_num
  · intro mu6 hm6
    unfold clinicalUmax
    constructor <;> ring
  · intro mu c0 YI YF hmu hc0 hc0lt hlt
    have hYF_pos : 0 < YF := lt_trans hc0 hc0lt
    have hYFc_pos : 0 < YF - c0 := sub_pos.mpr hc0lt
    have hid : clinicalUmax mu YI YF =
        ((YF - c0) / YF) * clinicalUmax mu (YI - c0) (YF - c0) := by
      unfold clinicalUmax
      field_simp [hYF_pos.ne', hYFc_pos.ne']
      ring
    refine ⟨hid, ?_⟩
    rw [hid]
    have hfac_lt1 : (YF - c0) / YF < 1 := (div_lt_one hYF_pos).2 (by linarith)
    have hu_pos : 0 < clinicalUmax mu (YI - c0) (YF - c0) := by
      unfold clinicalUmax
      exact div_pos (mul_pos hmu (by linarith)) hYFc_pos
    nlinarith
  · intro mu6 hm6
    unfold clinicalUmax
    refine ⟨by ring, by ring, ?_⟩
    field_simp [hm6.ne']
    norm_num

/-! ### Theorem 6: Pontryagin Optimal Control & Algorithm 1 Exponent Sign Erratum -/

private lemma quadratic_box_min {a b U u : ℝ} (ha : 0 < a) (hU : 0 < U)
    (hu0 : 0 ≤ u) (huU : u ≤ U) :
    let uStar := min U (max 0 (b / a))
    ((1 / 2 : ℝ) * a * u ^ 2 - b * u) - ((1 / 2 : ℝ) * a * uStar ^ 2 - b * uStar) ≥
      (1 / 2 : ℝ) * a * (u - uStar) ^ 2 := by
  dsimp only
  set uStar := min U (max 0 (b / a))
  have hid :
      ((1 / 2 : ℝ) * a * u ^ 2 - b * u) - ((1 / 2 : ℝ) * a * uStar ^ 2 - b * uStar) -
      (1 / 2 : ℝ) * a * (u - uStar) ^ 2 = (a * uStar - b) * (u - uStar) := by ring
  have hnonneg : 0 ≤ (a * uStar - b) * (u - uStar) := by
    by_cases h1 : b / a ≤ 0
    · have hmax : max 0 (b / a) = 0 := max_eq_left h1
      have hmin : uStar = 0 := by dsimp only [uStar]; rw [hmax]; exact min_eq_right hU.le
      rw [hmin]
      have hb : b ≤ 0 := by
        rcases div_nonpos_iff.mp h1 with ⟨_, ha'⟩ | ⟨hb', _⟩
        · linarith
        · exact hb'
      nlinarith
    · push Not at h1
      have hmax : max 0 (b / a) = b / a := max_eq_right h1.le
      by_cases h2 : b / a ≤ U
      · have hmin : uStar = b / a := by dsimp only [uStar]; rw [hmax]; exact min_eq_right h2
        rw [hmin]
        have hzero : a * (b / a) - b = 0 := by rw [mul_div_cancel₀ b ha.ne']; ring
        rw [hzero]; simp
      · push Not at h2
        have hmin : uStar = U := by dsimp only [uStar]; rw [hmax]; exact min_eq_left h2.le
        rw [hmin]
        have hba : a * U < b := (lt_div_iff₀ ha).1 h2 |> fun h => by linarith
        nlinarith
  linarith

/-- **Theorem 6 (Pontryagin Optimal Control Global Optimality, Thresholds & Algorithm 1
    Exponent Sign Erratum, Eqs. 15–16 & Algorithm 1)**:
1. For any state `(P, N, F)`, adjoints `(lP, lN, lF)`, time `t`, and admissible controls
   `(uD, uL, uA)` in `[0, UD] x [0, UL] x [0, UA]`, the box-projected triple
   `(uDOpt, uLOpt, uAOpt)` is the **unique global minimizer** of the combined Hamiltonian,
   with exact strong-convexity gap
   `H(u) - H(u*) >= (g(t)/2) * [((uD-uD*)/UD)^2 + ((uL-uL*)/UL)^2 + ((uA-uA*)/UA)^2]`.
2. For Donanemab with `F > 0`, exact activation (`uDOpt = 0`) occurs iff
   `lF <= cD * sD / UD`, and exact saturation (`uDOpt = UD`) occurs iff
   `g(t) <= UD * (lF - cD * sD / UD) * F`.
3. **Algorithm 1 Step 5 Exponent Sign Erratum (Erratum 6)**: Printing `exp(+beta t)` in
   the denominator instead of `exp(-beta t)` shrinks the unconstrained control by the exact
   factor `exp(2 beta t) > 1` for all `t > 0`, violating `dH/duD = 0` with exact negative
   residual `-(1 - exp(-2 beta t)) * (lF F - cD sD F / UD) < 0`. -/
theorem solution_pontryagin_optimal_control_and_algorithm1_erratum :
    (∀ (q : ControlParams) (t P N F lP lN lF uD uL uA : ℝ),
      0 ≤ uD → uD ≤ q.UD → 0 ≤ uL → uL ≤ q.UL → 0 ≤ uA → uA ≤ q.UA →
      let uDs := uDOpt q t F lF
      let uLs := uLOpt q t P F lP lF
      let uAs := uAOpt q t P N F lP lN lF
      (1 / 2 : ℝ) * regWeight q.alpha q.beta t *
        (((uD - uDs) / q.UD) ^ 2 + ((uL - uLs) / q.UL) ^ 2 + ((uA - uAs) / q.UA) ^ 2) ≤
      hamiltonianControlPart q t P N F lP lN lF uD uL uA -
      hamiltonianControlPart q t P N F lP lN lF uDs uLs uAs) ∧
    (∀ (q : ControlParams) (t F lF : ℝ), 0 < F →
      (uDOpt q t F lF = 0 ↔ lF ≤ q.cD * q.sD / q.UD) ∧
      (uDOpt q t F lF = q.UD ↔
        regWeight q.alpha q.beta t ≤ q.UD * (lF - q.cD * q.sD / q.UD) * F)) ∧
    (∀ (q : ControlParams) (t F lF : ℝ),
      0 < t → 0 < F → q.cD * q.sD / q.UD < lF →
      uDUnc q t F lF / uDAlg1Unc q t F lF = Real.exp (2 * q.beta * t) ∧
      1 < Real.exp (2 * q.beta * t) ∧
      dHduD q t F lF (uDUnc q t F lF) = 0 ∧
      dHduD q t F lF (uDAlg1Unc q t F lF) =
        -(1 - Real.exp (-(2 * q.beta * t))) * (lF * F - q.cD * q.sD * F / q.UD) ∧
      dHduD q t F lF (uDAlg1Unc q t F lF) < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q t P N F lP lN lF uD uL uA huD0 huDU huL0 huLU huA0 huAU
    dsimp only
    set g := regWeight q.alpha q.beta t
    have hg : 0 < g := mul_pos q.halpha (Real.exp_pos _)
    have haD : 0 < g / q.UD ^ 2 := div_pos hg (sq_pos_of_pos q.hUD)
    have haL : 0 < g / q.UL ^ 2 := div_pos hg (sq_pos_of_pos q.hUL)
    have haA : 0 < g / q.UA ^ 2 := div_pos hg (sq_pos_of_pos q.hUA)
    set bD := lF * F - q.cD * q.sD * F / q.UD
    set bL := lP * P + lF * F - q.cL * q.sL * F / q.UL
    set bA := lP * P + lN * N + lF * F - q.cA * q.sA * F / q.UA
    have hD_eq : bD / (g / q.UD ^ 2) = uDUnc q t F lF := by
      unfold uDUnc; dsimp only [bD, g]; field_simp [hg.ne', q.hUD.ne']
    have hL_eq : bL / (g / q.UL ^ 2) = uLUnc q t P F lP lF := by
      unfold uLUnc; dsimp only [bL, g]; field_simp [hg.ne', q.hUL.ne']
    have hA_eq : bA / (g / q.UA ^ 2) = uAUnc q t P N F lP lN lF := by
      unfold uAUnc; dsimp only [bA, g]; field_simp [hg.ne', q.hUA.ne']
    have hqD := quadratic_box_min haD q.hUD huD0 huDU (b := bD)
    have hqL := quadratic_box_min haL q.hUL huL0 huLU (b := bL)
    have hqA := quadratic_box_min haA q.hUA huA0 huAU (b := bA)
    rw [hD_eq] at hqD
    rw [hL_eq] at hqL
    rw [hA_eq] at hqA
    have hsep :
        hamiltonianControlPart q t P N F lP lN lF uD uL uA -
        hamiltonianControlPart q t P N F lP lN lF
          (uDOpt q t F lF) (uLOpt q t P F lP lF) (uAOpt q t P N F lP lN lF) =
        (((1 / 2 : ℝ) * (g / q.UD ^ 2) * uD ^ 2 - bD * uD) -
          ((1 / 2 : ℝ) * (g / q.UD ^ 2) * (uDOpt q t F lF) ^ 2 - bD * uDOpt q t F lF)) +
        (((1 / 2 : ℝ) * (g / q.UL ^ 2) * uL ^ 2 - bL * uL) -
          ((1 / 2 : ℝ) * (g / q.UL ^ 2) * (uLOpt q t P F lP lF) ^ 2 - bL * uLOpt q t P F lP lF)) +
        (((1 / 2 : ℝ) * (g / q.UA ^ 2) * uA ^ 2 - bA * uA) -
          ((1 / 2 : ℝ) * (g / q.UA ^ 2) * (uAOpt q t P N F lP lN lF) ^ 2 -
            bA * uAOpt q t P N F lP lN lF)) := by
      unfold hamiltonianControlPart
      dsimp only [g, bD, bL, bA]
      field_simp [q.hUD.ne', q.hUL.ne', q.hUA.ne']
      ring
    have hgap :
        (1 / 2 : ℝ) * g *
          (((uD - uDOpt q t F lF) / q.UD) ^ 2 + ((uL - uLOpt q t P F lP lF) / q.UL) ^ 2 +
            ((uA - uAOpt q t P N F lP lN lF) / q.UA) ^ 2) =
        (1 / 2 : ℝ) * (g / q.UD ^ 2) * (uD - uDOpt q t F lF) ^ 2 +
        (1 / 2 : ℝ) * (g / q.UL ^ 2) * (uL - uLOpt q t P F lP lF) ^ 2 +
        (1 / 2 : ℝ) * (g / q.UA ^ 2) * (uA - uAOpt q t P N F lP lN lF) ^ 2 := by
      ring
    rw [hsep, hgap]
    unfold uDOpt uLOpt uAOpt at *
    linarith
  · intro q t F lF hF
    set g := regWeight q.alpha q.beta t
    have hg : 0 < g := mul_pos q.halpha (Real.exp_pos _)
    have hDrive_iff : uDUnc q t F lF ≤ 0 ↔ lF ≤ q.cD * q.sD / q.UD := by
      unfold uDUnc
      change q.UD ^ 2 * (lF * F - q.cD * q.sD * F / q.UD) / g ≤ 0 ↔ _
      rw [div_nonpos_iff]
      have hpos_pref : 0 < q.UD ^ 2 := sq_pos_of_pos q.hUD
      have hfac : lF * F - q.cD * q.sD * F / q.UD = (lF - q.cD * q.sD / q.UD) * F := by ring
      rw [hfac]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · linarith
        · have hle : (lF - q.cD * q.sD / q.UD) * F ≤ 0 := by nlinarith
          nlinarith
      · intro hle
        right
        have hmul : q.UD ^ 2 * ((lF - q.cD * q.sD / q.UD) * F) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hpos_pref.le
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hF.le)
        exact ⟨hmul, hg.le⟩
    have hSat_iff : q.UD ≤ uDUnc q t F lF ↔ g ≤ q.UD * (lF - q.cD * q.sD / q.UD) * F := by
      unfold uDUnc
      change q.UD ≤ q.UD ^ 2 * (lF * F - q.cD * q.sD * F / q.UD) / g ↔ _
      rw [le_div_iff₀ hg]
      have hfac : q.UD ^ 2 * (lF * F - q.cD * q.sD * F / q.UD) =
          q.UD * (q.UD * (lF - q.cD * q.sD / q.UD) * F) := by ring
      rw [hfac]
      constructor <;> intro h <;> nlinarith [q.hUD]
    constructor
    · unfold uDOpt
      constructor
      · intro h0
        have hle : max 0 (uDUnc q t F lF) ≤ 0 := by
          by_contra hgt
          push Not at hgt
          have hpos : 0 < min q.UD (max 0 (uDUnc q t F lF)) := lt_min q.hUD hgt
          linarith
        exact hDrive_iff.1 (le_trans (le_max_right _ _) hle)
      · intro hle
        have hu : uDUnc q t F lF ≤ 0 := hDrive_iff.2 hle
        rw [max_eq_left hu, min_eq_right q.hUD.le]
    · unfold uDOpt
      constructor
      · intro hU
        have hge : q.UD ≤ max 0 (uDUnc q t F lF) := by
          have := min_le_right q.UD (max 0 (uDUnc q t F lF))
          linarith
        have hu : q.UD ≤ uDUnc q t F lF := by
          rcases le_max_iff.mp hge with h0 | h1
          · linarith [q.hUD]
          · exact h1
        exact hSat_iff.1 hu
      · intro hge
        have hu : q.UD ≤ uDUnc q t F lF := hSat_iff.2 hge
        rw [max_eq_right (le_trans q.hUD.le hu), min_eq_left hu]
  · intro q t F lF ht hF hdrive
    have hD_pos : 0 < lF * F - q.cD * q.sD * F / q.UD := by
      have : lF * F - q.cD * q.sD * F / q.UD = (lF - q.cD * q.sD / q.UD) * F := by ring
      rw [this]; exact mul_pos (sub_pos.mpr hdrive) hF
    have hexp_pos : 0 < Real.exp (q.beta * t) := Real.exp_pos _
    have hexp_neg : 0 < Real.exp (-(q.beta * t)) := Real.exp_pos _
    have hUD2 : 0 < q.UD ^ 2 := sq_pos_of_pos q.hUD
    have hrat : uDUnc q t F lF / uDAlg1Unc q t F lF = Real.exp (2 * q.beta * t) := by
      unfold uDUnc uDAlg1Unc regWeight
      set S := lF * F - q.cD * q.sD * F / q.UD
      have hS_ne : S ≠ 0 := hD_pos.ne'
      have hdiv : Real.exp (q.beta * t) / Real.exp (-q.beta * t) = Real.exp (2 * q.beta * t) := by
        rw [← Real.exp_sub]
        congr 1; ring
      calc (q.UD ^ 2 * S / (q.alpha * Real.exp (-q.beta * t))) /
            (q.UD ^ 2 * S / (q.alpha * Real.exp (q.beta * t)))
          = Real.exp (q.beta * t) / Real.exp (-q.beta * t) := by
            field_simp [q.hUD.ne', hUD2.ne', hS_ne, q.halpha.ne', hexp_pos.ne',
              (Real.exp_pos (-q.beta * t)).ne']
        _ = Real.exp (2 * q.beta * t) := hdiv
    have hgt1 : 1 < Real.exp (2 * q.beta * t) :=
      Real.one_lt_exp_iff.2 (by have := q.hbeta; positivity)
    have hopt0 : dHduD q t F lF (uDUnc q t F lF) = 0 := by
      unfold dHduD uDUnc regWeight
      field_simp [q.halpha.ne', (Real.exp_pos (-q.beta * t)).ne', q.hUD.ne']
      ring
    have halg_res : dHduD q t F lF (uDAlg1Unc q t F lF) =
        -(1 - Real.exp (-(2 * q.beta * t))) * (lF * F - q.cD * q.sD * F / q.UD) := by
      unfold dHduD uDAlg1Unc regWeight
      have hratio : Real.exp (-q.beta * t) / Real.exp (q.beta * t) =
          Real.exp (-(2 * q.beta * t)) := by
        rw [← Real.exp_sub]
        congr 1; ring
      have hcalc :
          q.cD * q.sD * F / q.UD +
            q.alpha * Real.exp (-q.beta * t) *
              (q.UD ^ 2 * (lF * F - q.cD * q.sD * F / q.UD) /
                (q.alpha * Real.exp (q.beta * t)) / q.UD ^ 2) - lF * F =
          (Real.exp (-q.beta * t) / Real.exp (q.beta * t) - 1) *
            (lF * F - q.cD * q.sD * F / q.UD) := by
        field_simp [q.halpha.ne', q.hUD.ne', hexp_pos.ne']
        ring
      rw [hcalc, hratio]
      ring
    have hlt1 : Real.exp (-(2 * q.beta * t)) < 1 :=
      Real.exp_lt_one_iff.2 (by have := q.hbeta; nlinarith [mul_pos q.hbeta ht])
    refine ⟨hrat, hgt1, hopt0, halg_res, ?_⟩
    rw [halg_res]
    nlinarith

/-! ### Theorem 7: Practical Identifiability Regularization & Eq. (14) UQ Subspace Leakage -/

/-- **Theorem 7 (Eq. 13 Spectral Regularization Positive-Definiteness & Eq. 14 UQ
    Multiplicative-Perturbation Subspace-Leakage Erratum)**:
1. In the eigenbasis `S^T S = U_1 Lambda_1 U_1^T` of Eqs. (11)–(12), Eq. (13)'s
   regularized Gauss-Newton quadratic form `v1^T Lambda_1 v1 + lamReg ||v2||^2` is
   strictly positive definite with exact spectral lower bound
   `min(lamMin, lamReg) * (||v1||^2 + ||v2||^2)` and leaves purely identifiable
   directions (`v2 = 0`) completely unpenalized.
2. **Eq. (14) UQ Subspace-Leakage Erratum (Erratum 7)**: While additive perturbation along
   `u2` preserves zero projection onto the identifiable subspace `u1`, published Eq. (14)'s
   multiplicative perturbation `theta_bar = theta_tilde * (1 + (U_2^T)^+ Xi)` has exact
   identifiable projection `((th1 - th2) / 2) * xi`, leaking strictly into `range(U_1)`
   whenever `th1 != th2` and `xi != 0` (at Table 1 `k13 = 1e9, eps1 = 1e-13, xi = 1`,
   leakage exceeds `4e8`).
3. For the squared-residual objective `L(theta) = lam1 * (th1 - th1s)^2`, the exact
   gradient with respect to `th1` is `2 * lam1 * (th1 - th1s)` (with zero component along
   the non-identifiable coordinate), auditing the missing factor `2` and left embedding
   factor `U_1` in the unnumbered gradient equation after Eq. (12). -/
theorem solution_identifiability_regularization_and_uq_erratum :
    (∀ {r m : ℕ} (evals : Fin r → ℝ) (lamMin lamReg : ℝ)
      (v1 : Fin r → ℝ) (v2 : Fin m → ℝ),
      0 < lamMin → 0 < lamReg → (∀ i, lamMin ≤ evals i) →
      min lamMin lamReg * ((∑ i : Fin r, (v1 i) ^ 2) + (∑ j : Fin m, (v2 j) ^ 2)) ≤
        regularizedQuadratic evals lamReg v1 v2 ∧
      (((∃ i, v1 i ≠ 0) ∨ (∃ j, v2 j ≠ 0)) →
        0 < regularizedQuadratic evals lamReg v1 v2)) ∧
    (∀ {r m : ℕ} (evals : Fin r → ℝ) (lamReg : ℝ) (v1 : Fin r → ℝ),
      regularizedQuadratic evals lamReg v1 (fun _ : Fin m => 0) =
        ∑ i : Fin r, evals i * (v1 i) ^ 2) ∧
    (∀ xi : ℝ, projIdent2D (xi / Real.sqrt 2) (-(xi / Real.sqrt 2)) = 0) ∧
    (∀ th1 th2 xi : ℝ,
      let p := uqPerturbPub2D th1 th2 xi
      projIdent2D (p.1 - th1) (p.2 - th2) = ((th1 - th2) / 2) * xi ∧
      (th1 ≠ th2 → xi ≠ 0 → projIdent2D (p.1 - th1) (p.2 - th2) ≠ 0)) ∧
    (let p := uqPerturbPub2D 1e9 1e-13 1
     4e8 < projIdent2D (p.1 - 1e9) (p.2 - 1e-13)) ∧
    (∀ lam1 th1s th1 : ℝ,
      HasDerivAt (fun x : ℝ => lam1 * (x - th1s) ^ 2) (2 * lam1 * (th1 - th1s)) th1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r m evals lamMin lamReg v1 v2 hlm hlr hevals
    set mu := min lamMin lamReg
    have hmu_pos : 0 < mu := lt_min hlm hlr
    have hmu1 : mu ≤ lamMin := min_le_left _ _
    have hmu2 : mu ≤ lamReg := min_le_right _ _
    have hsum1 : mu * (∑ i : Fin r, (v1 i) ^ 2) ≤ ∑ i : Fin r, evals i * (v1 i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (le_trans hmu1 (hevals i)) (sq_nonneg _)
    have hsum2 : mu * (∑ j : Fin m, (v2 j) ^ 2) ≤ lamReg * (∑ j : Fin m, (v2 j) ^ 2) :=
      mul_le_mul_of_nonneg_right hmu2 (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hlb : mu * ((∑ i : Fin r, (v1 i) ^ 2) + (∑ j : Fin m, (v2 j) ^ 2)) ≤
        regularizedQuadratic evals lamReg v1 v2 := by
      unfold regularizedQuadratic
      linarith
    refine ⟨hlb, ?_⟩
    intro hne
    have hss_pos : 0 < (∑ i : Fin r, (v1 i) ^ 2) + (∑ j : Fin m, (v2 j) ^ 2) := by
      have hs1 : 0 ≤ ∑ i : Fin r, (v1 i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hs2 : 0 ≤ ∑ j : Fin m, (v2 j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      rcases hne with ⟨i0, hi0⟩ | ⟨j0, hj0⟩
      · have hpos1 : 0 < ∑ i : Fin r, (v1 i) ^ 2 :=
          Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ i0, sq_pos_of_ne_zero hi0⟩
        linarith
      · have hpos2 : 0 < ∑ j : Fin m, (v2 j) ^ 2 :=
          Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero hj0⟩
        linarith
    exact lt_of_lt_of_le (mul_pos hmu_pos hss_pos) hlb
  · intro r m evals lamReg v1
    unfold regularizedQuadratic
    simp
  · intro xi
    unfold projIdent2D
    ring
  · intro th1 th2 xi
    dsimp only
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    have hid : projIdent2D ((uqPerturbPub2D th1 th2 xi).1 - th1)
        ((uqPerturbPub2D th1 th2 xi).2 - th2) = ((th1 - th2) / 2) * xi := by
      unfold projIdent2D uqPerturbPub2D
      dsimp only
      calc (th1 * (1 + xi / Real.sqrt 2) - th1 + (th2 * (1 - xi / Real.sqrt 2) - th2)) /
            Real.sqrt 2
          = ((th1 - th2) * xi) / (Real.sqrt 2 * Real.sqrt 2) := by
            field_simp [hne]; ring
        _ = ((th1 - th2) * xi) / 2 := by rw [hsq]
        _ = ((th1 - th2) / 2) * xi := by ring
    refine ⟨hid, ?_⟩
    intro hth hxi
    rw [hid]
    exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hth) (by norm_num)) hxi
  · dsimp only
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    have hid : projIdent2D ((uqPerturbPub2D 1e9 1e-13 1).1 - 1e9)
        ((uqPerturbPub2D 1e9 1e-13 1).2 - 1e-13) = ((1e9 - 1e-13 : ℝ) / 2) * 1 := by
      unfold projIdent2D uqPerturbPub2D
      dsimp only
      calc (1e9 * (1 + 1 / Real.sqrt 2) - 1e9 + (1e-13 * (1 - 1 / Real.sqrt 2) - 1e-13)) /
            Real.sqrt 2
          = ((1e9 - 1e-13 : ℝ) * 1) / (Real.sqrt 2 * Real.sqrt 2) := by
            field_simp [hne]; ring
        _ = ((1e9 - 1e-13 : ℝ) * 1) / 2 := by rw [hsq]
        _ = ((1e9 - 1e-13 : ℝ) / 2) * 1 := by ring
    rw [hid]
    norm_num
  · intro lam1 th1s th1
    have h1 : HasDerivAt (fun x : ℝ => x - th1s) 1 th1 := (hasDerivAt_id th1).sub_const th1s
    have h2 : HasDerivAt (fun x : ℝ => (x - th1s) ^ 2) (2 * (th1 - th1s)) th1 := by
      have hm := h1.mul h1
      have hfun : ((fun x : ℝ => x - th1s) * fun x : ℝ => x - th1s) =
          (fun x : ℝ => (x - th1s) ^ 2) := by
        ext x; simp [Pi.mul_apply, sq]
      rw [hfun, show 1 * (th1 - th1s) + (th1 - th1s) * 1 = 2 * (th1 - th1s) by ring] at hm
      exact hm
    have h3 : HasDerivAt (fun x : ℝ => lam1 * (x - th1s) ^ 2)
        (lam1 * (2 * (th1 - th1s))) th1 := h2.const_mul lam1
    rw [show 2 * lam1 * (th1 - th1s) = lam1 * (2 * (th1 - th1s)) by ring]
    exact h3

end

end BioProblems.AmyloidAntibodyDataDrivenKinetics
