import BioProblems.Statements.FitzHughNagumoStochasticSensitivity

/-!
# Verified Proofs: FitzHugh–Nagumo Stochastic Sensitivity & Published Audit

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.FitzHughNagumoStochasticSensitivity` for Yamakou & Jost (2018),
*Biological Cybernetics* (`PMC6153713`).
-/

namespace BioProblems.Proofs.FitzHughNagumoStochasticSensitivity

open BioProblems.Statements.FitzHughNagumoStochasticSensitivity

private lemma eigRad_sq (eps : ℝ) (heps : 1 / 40 < eps) :
    eigRad eps ^ 2 = 25 * eps ^ 2 + (54 / 10) * eps + 81 / 100 := by
  unfold eigRad
  exact Real.sq_sqrt (by nlinarith)

private lemma eigRad_pos (eps : ℝ) (heps : 1 / 40 < eps) :
    0 < eigRad eps := by
  unfold eigRad
  exact Real.sqrt_pos.mpr (by nlinarith)

private lemma om_pub_rewrites (eps : ℝ) (heps : 1 / 40 < eps) :
    let t := 40 * eps - 1
    om11Pub eps = (400 * eps + 90) / (9 * t) ∧
    om12Pub eps = (200 * eps) / (9 * t) ∧
    om22Pub eps = (100 * eps) / (9 * t) ∧
    lam1Pub eps = (500 * eps + 90 - 100 * eigRad eps) / (18 * t) ∧
    lam2Pub eps = (500 * eps + 90 + 100 * eigRad eps) / (18 * t) := by
  dsimp only
  set t := 40 * eps - 1 with ht_def
  have ht : t ≠ 0 := by linarith
  have h1 : (36 / 10 : ℝ) * eps - 9 / 100 = (9 / 100) * t := by rw [ht_def]; ring
  have h2 : (18 / 10 : ℝ) * eps - 45 / 1000 = (9 / 200) * t := by rw [ht_def]; ring
  have h3 : (72 / 10 : ℝ) * eps - 18 / 100 = (18 / 100) * t := by rw [ht_def]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold om11Pub; rw [h1]; field_simp [ht]; ring
  · unfold om12Pub; rw [h2]; field_simp [ht]
  · unfold om22Pub; rw [h1]; field_simp [ht]
  · unfold lam1Pub; rw [h3]; field_simp [ht]; ring
  · unfold lam2Pub; rw [h3]; field_simp [ht]; ring

theorem solution_stochastic_sensitivity_matrix_and_specialization :
    TargetStochasticSensitivityMatrixAndSpecialization := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c eps h1 h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold om11Gen om12Gen; field_simp [h1, h2]; ring
    · unfold om11Gen om12Gen om22Gen; field_simp [h1, h2]; ring
    · unfold om12Gen om22Gen; field_simp [h1, h2]; ring
    · unfold om11Gen om12Gen om22Gen; field_simp [h1, h2]; ring
  · intro a b c eps hb hc heps hacb
    constructor
    · rintro ⟨ho11, _hdet⟩
      have hden_ne : a + c * eps ≠ 0 := by
        intro h0
        unfold om11Gen at ho11
        rw [h0] at ho11
        simp at ho11
      have hnum_pos : 0 < a * c + b + c ^ 2 * eps := by nlinarith
      have hden_pos : 0 < 2 * (a + c * eps) * (a * c + b) := by
        unfold om11Gen at ho11
        exact (div_pos_iff_of_pos_left hnum_pos).mp ho11
      have hac_pos : 0 < a + c * eps := by nlinarith
      exact (div_lt_iff₀ hc).mpr (by linarith)
    · intro hlt
      have hac_pos : 0 < a + c * eps := by
        have := (div_lt_iff₀ hc).mp hlt
        linarith
      have h1 : a + c * eps ≠ 0 := ne_of_gt hac_pos
      have h2 : a * c + b ≠ 0 := ne_of_gt hacb
      constructor
      · unfold om11Gen
        exact div_pos (by nlinarith) (by nlinarith)
      · have hdet_eq : om11Gen a b c eps * om22Gen a b c eps - om12Gen a b c eps ^ 2 =
            b ^ 2 * eps / (4 * (a + c * eps) ^ 2 * (a * c + b)) := by
          unfold om11Gen om12Gen om22Gen; field_simp [h1, h2]; ring
        rw [hdet_eq]
        exact div_pos (mul_pos (sq_pos_of_pos hb) heps)
          (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hac_pos)) hacb)
  · intro eps heps
    set t := 40 * eps - 1 with ht_def
    have ht : t ≠ 0 := by linarith
    have heps_ne : eps ≠ 0 := by linarith
    have hsq := eigRad_sq eps heps
    obtain ⟨ho11, ho12, ho22, hl1, hl2⟩ := om_pub_rewrites eps heps
    have ho11' : om11Pub eps = (400 * eps + 90) / (9 * t) := ho11
    have ho12' : om12Pub eps = (200 * eps) / (9 * t) := ho12
    have ho22' : om22Pub eps = (100 * eps) / (9 * t) := ho22
    have hl1' : lam1Pub eps = (500 * eps + 90 - 100 * eigRad eps) / (18 * t) := hl1
    have hl2' : lam2Pub eps = (500 * eps + 90 + 100 * eigRad eps) / (18 * t) := hl2
    have hgen_den : 2 * (-1 / 20 + 2 * eps) * (-1 / 20 * 2 + 1) = (9 / 100) * t := by
      rw [ht_def]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ho11']; unfold om11Gen; rw [hgen_den]; field_simp [ht]; ring
    · rw [ho12']; unfold om12Gen; rw [hgen_den]; field_simp [ht]; ring
    · rw [ho22']; unfold om22Gen; rw [hgen_den]; field_simp [ht]
    · rw [hl1', hl2', ho11', ho22']; field_simp [ht]; ring
    · rw [hl1', hl2', ho11', ho12', ho22']; field_simp [ht]; nlinarith [hsq]
    · rw [ho11', ho12']; unfold omInv11Pub omInv12Pub; field_simp [ht]; rw [ht_def]; ring
    · rw [ho11', ho12']; unfold omInv12Pub omInv22Pub; field_simp [ht, heps_ne]; ring
    · rw [ho12', ho22']; unfold omInv11Pub omInv12Pub; field_simp [ht]; ring
    · rw [ho12', ho22']; unfold omInv12Pub omInv22Pub; field_simp [ht, heps_ne]; rw [ht_def]; ring

theorem solution_slow_fast_folds_and_hopf_elimination :
    TargetSlowFastFoldsAndHopfElimination := by
  refine ⟨?_, ?_⟩
  · intro a
    have hpos : 0 < a ^ 2 - a + 1 := by nlinarith [sq_nonneg (a - 1 / 2)]
    have hsq : Real.sqrt (a ^ 2 - a + 1) ^ 2 = a ^ 2 - a + 1 := Real.sq_sqrt (le_of_lt hpos)
    have hsr_pos : 0 < Real.sqrt (a ^ 2 - a + 1) := Real.sqrt_pos.mpr hpos
    refine ⟨hpos, ?_, ?_, ?_⟩
    · unfold vFoldMinus; nlinarith [hsq]
    · unfold vFoldPlus; nlinarith [hsq]
    · unfold vFoldMinus
      constructor
      · intro hlt
        have h1 : a + 1 < Real.sqrt (a ^ 2 - a + 1) := by linarith
        by_cases hsign : a + 1 ≤ 0
        · linarith
        · push Not at hsign
          have h2 : (a + 1) ^ 2 < Real.sqrt (a ^ 2 - a + 1) ^ 2 := by nlinarith
          nlinarith [hsq]
      · intro ha
        by_cases hsign : a + 1 ≤ 0
        · linarith
        · push Not at hsign
          have h2 : (a + 1) ^ 2 < Real.sqrt (a ^ 2 - a + 1) ^ 2 := by nlinarith [hsq]
          have h1 : a + 1 < Real.sqrt (a ^ 2 - a + 1) := by nlinarith
          linarith
  · intro a b c eps hc
    dsimp only
    set r := b / c with hr_def
    have hb : b = r * c := by rw [hr_def]; exact (div_mul_cancel₀ b hc).symm
    rw [hb]
    constructor <;> intro h <;> linarith

theorem solution_published_eigenvector_and_projector_audit :
    TargetPublishedEigenvectorAndProjectorAudit := by
  refine ⟨?_, ?_, ?_⟩
  · intro eps heps
    have hsq := eigRad_sq eps heps
    have hrad_pos := eigRad_pos eps heps
    set t := 40 * eps - 1 with ht_def
    have ht : t ≠ 0 := by linarith
    obtain ⟨ho11, ho12, ho22, hl1, hl2⟩ := om_pub_rewrites eps heps
    have ho11' : om11Pub eps = (400 * eps + 90) / (9 * t) := ho11
    have ho12' : om12Pub eps = (200 * eps) / (9 * t) := ho12
    have ho22' : om22Pub eps = (100 * eps) / (9 * t) := ho22
    have hl1' : lam1Pub eps = (500 * eps + 90 - 100 * eigRad eps) / (18 * t) := hl1
    have hl2' : lam2Pub eps = (500 * eps + 90 + 100 * eigRad eps) / (18 * t) := hl2
    set dm := -3 * eps - 9 / 10 - eigRad eps with hdm_def
    set dp := -3 * eps - 9 / 10 + eigRad eps with hdp_def
    have hdm : dm ≠ 0 := by rw [hdm_def]; linarith
    have hdp : dp ≠ 0 := by
      rw [hdp_def]
      intro h0
      have h1 : eigRad eps = 3 * eps + 9 / 10 := by linarith
      have h2 : eigRad eps ^ 2 = (3 * eps + 9 / 10) ^ 2 := by rw [h1]
      nlinarith [hsq]
    have hu1 : u1CorrFirst eps = ((2 / 10) * eps) / dm := rfl
    have hu2 : u2CorrFirst eps = ((2 / 10) * eps) / dp := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ho11', ho12', hl1', hu1]
      field_simp [ht, hdm]
      rw [hdm_def]
      nlinarith [hsq]
    · rw [ho12', ho22', hl1', hu1]
      field_simp [ht, hdm]
      rw [hdm_def]
      nlinarith [hsq]
    · rw [ho11', ho12', hl2', hu2]
      field_simp [ht, hdp]
      rw [hdp_def]
      nlinarith [hsq]
    · rw [ho12', ho22', hl2', hu2]
      field_simp [ht, hdp]
      rw [hdp_def]
      nlinarith [hsq]
  · have hrad : eigRad (1 / 5) = 17 / 10 := by
      unfold eigRad
      rw [show (25 : ℝ) * (1 / 5) ^ 2 + 54 / 10 * (1 / 5) + 81 / 100 = (17 / 10) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    refine ⟨hrad, ?_⟩
    unfold om11Pub om12Pub u1PubFirst lam1Pub
    rw [hrad]
    norm_num
  · intro f eg
    dsimp only
    intro hs
    set s := f ^ 2 + eg ^ 2 with hs_def
    have hs_ne : s ≠ 0 := ne_of_gt hs
    refine ⟨⟨by ring, by ring, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · by_contra hboth
      push Not at hboth
      rcases hboth with ⟨h1, h2⟩
      have hf : f = 0 := (mul_eq_zero.mp h1).resolve_left hs_ne
      have heg : eg = 0 := (mul_eq_zero.mp h2).resolve_left hs_ne
      rw [hs_def, hf, heg] at hs; norm_num at hs
    · field_simp [hs_ne]; rw [hs_def]; ring
    · field_simp [hs_ne]; rw [hs_def]; ring
    · field_simp [hs_ne]; rw [hs_def]; ring
    · field_simp [hs_ne]; ring
    · field_simp [hs_ne]; ring
    · field_simp [hs_ne]
    · field_simp [hs_ne]
    · field_simp [hs_ne]

end BioProblems.Proofs.FitzHughNagumoStochasticSensitivity
