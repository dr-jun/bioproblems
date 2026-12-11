import BioProblems.Statements.GlymphaticSixCompartment

/-!
# Verified Proofs for Six-Compartment Brain-to-Plasma Amyloid-β and Tau Glymphatic Exchange Model

Machine-checked Lean 4 proofs for Dagum et al. (2026), *Nature Communications*
(`PMC12847902`, DOI `10.1038/s41467-026-68374-8`):
1. Exact compartmental mass-balance law & global quadratic Lyapunov dissipation
   (`solution_mass_balance_and_lyapunov_dissipation`).
2. Metzler generator positivity, Nagumo inward boundary flow & global ODE trajectory non-negativity
   (`solution_metzler_positivity_and_nonnegativity`).
3. Closed-form steady state, uniqueness & exact sleep-vs-wake glymphatic sensitivity
   (`solution_steady_state_and_glymphatic_sensitivity`).
-/

namespace BioProblems.Proofs.GlymphaticSixCompartment

open BioProblems.Statements.GlymphaticSixCompartment

private lemma fin6_cases {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma vec6_0 (a b c d e f : ℝ) : ![a, b, c, d, e, f] 0 = a := rfl
private lemma vec6_1 (a b c d e f : ℝ) : ![a, b, c, d, e, f] 1 = b := rfl
private lemma vec6_2 (a b c d e f : ℝ) : ![a, b, c, d, e, f] 2 = c := rfl
private lemma vec6_3 (a b c d e f : ℝ) : ![a, b, c, d, e, f] 3 = d := rfl
private lemma vec6_4 (a b c d e f : ℝ) : ![a, b, c, d, e, f] 4 = e := rfl
private lemma vec6_5 (a b c d e f : ℝ) : ![a, b, c, d, e, f] 5 = f := rfl

private lemma rhs_0 (p : GlymphaticParams) (x : Fin 6 → ℝ) :
    rhs p x 0 = p.syn - p.k_rel * x 0 := rfl
private lemma rhs_1 (p : GlymphaticParams) (x : Fin 6 → ℝ) :
    rhs p x 1 = p.k_rel * x 0 - (p.k_out + p.k24 + p.k25 + p.k_on) * x 1 +
      p.k_in * x 2 + p.k_off * x 5 := rfl
private lemma rhs_2 (p : GlymphaticParams) (x : Fin 6 → ℝ) :
    rhs p x 2 = p.k_out * x 1 - (p.k_in + p.k34) * x 2 := rfl
private lemma rhs_3 (p : GlymphaticParams) (x : Fin 6 → ℝ) :
    rhs p x 3 = p.k24 * x 1 + p.k34 * x 2 - p.k4e * x 3 := rfl
private lemma rhs_4 (p : GlymphaticParams) (x : Fin 6 → ℝ) :
    rhs p x 4 = p.k25 * x 1 - p.k5e * x 4 := rfl
private lemma rhs_5 (p : GlymphaticParams) (x : Fin 6 → ℝ) :
    rhs p x 5 = p.k_on * x 1 - p.k_off * x 5 := rfl

private lemma steadyState_0 (p : GlymphaticParams) :
    steadyState p 0 = p.syn / p.k_rel := rfl
private lemma steadyState_1 (p : GlymphaticParams) :
    steadyState p 1 = p.syn / (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) := rfl
private lemma steadyState_2 (p : GlymphaticParams) :
    steadyState p 2 = (p.k_out / (p.k_in + p.k34)) *
      (p.syn / (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34)) := rfl
private lemma steadyState_3 (p : GlymphaticParams) :
    steadyState p 3 = ((p.k24 + kEff p.k_out p.k_in p.k34) / p.k4e) *
      (p.syn / (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34)) := rfl
private lemma steadyState_4 (p : GlymphaticParams) :
    steadyState p 4 = (p.k25 / p.k5e) *
      (p.syn / (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34)) := rfl
private lemma steadyState_5 (p : GlymphaticParams) :
    steadyState p 5 = (p.k_on / p.k_off) *
      (p.syn / (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34)) := rfl

private lemma mulVec_0 (p : GlymphaticParams) (u : Fin 6 → ℝ) :
    Matrix.mulVec (compartmentMatrix p) u 0 = -p.k_rel * u 0 := by
  simp [compartmentMatrix, dotProduct, Fin.sum_univ_six]

private lemma mulVec_1 (p : GlymphaticParams) (u : Fin 6 → ℝ) :
    Matrix.mulVec (compartmentMatrix p) u 1 =
      p.k_rel * u 0 - (p.k_out + p.k24 + p.k25 + p.k_on) * u 1 +
      p.k_in * u 2 + p.k_off * u 5 := by
  simp [compartmentMatrix, dotProduct, Fin.sum_univ_six]
  ring

private lemma mulVec_2 (p : GlymphaticParams) (u : Fin 6 → ℝ) :
    Matrix.mulVec (compartmentMatrix p) u 2 =
      p.k_out * u 1 - (p.k_in + p.k34) * u 2 := by
  simp [compartmentMatrix, dotProduct, Fin.sum_univ_six]
  ring

private lemma mulVec_3 (p : GlymphaticParams) (u : Fin 6 → ℝ) :
    Matrix.mulVec (compartmentMatrix p) u 3 =
      p.k24 * u 1 + p.k34 * u 2 - p.k4e * u 3 := by
  simp [compartmentMatrix, dotProduct, Fin.sum_univ_six]
  ring

private lemma mulVec_4 (p : GlymphaticParams) (u : Fin 6 → ℝ) :
    Matrix.mulVec (compartmentMatrix p) u 4 =
      p.k25 * u 1 - p.k5e * u 4 := by
  simp [compartmentMatrix, dotProduct, Fin.sum_univ_six]
  ring

private lemma mulVec_5 (p : GlymphaticParams) (u : Fin 6 → ℝ) :
    Matrix.mulVec (compartmentMatrix p) u 5 =
      p.k_on * u 1 - p.k_off * u 5 := by
  simp [compartmentMatrix, dotProduct, Fin.sum_univ_six]
  ring

private lemma eq_zero_of_mul_sq_eq_zero {c x : ℝ} (hc : 0 < c) (h : c * x ^ 2 = 0) : x = 0 :=
  sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (ne_of_gt hc))

private lemma kEff_pos {k_out k_in k34 : ℝ} (ho : 0 < k_out) (hi : 0 ≤ k_in) (h34 : 0 < k34) :
    0 < kEff k_out k_in k34 := by
  unfold kEff
  exact div_pos (mul_pos ho h34) (by linarith)

private lemma denom_pos {p : GlymphaticParams} (hp : Admissible p) :
    0 < p.k24 + p.k25 + kEff p.k_out p.k_in p.k34 := by
  rcases hp with ⟨_, _, hko, hki, hk24, hk25, hk34, _, _, _, _⟩
  have hke : 0 < kEff p.k_out p.k_in p.k34 := kEff_pos hko hki hk34
  linarith

private lemma totalMass_eq_six (x : Fin 6 → ℝ) :
    totalMass x = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by
  unfold totalMass
  rw [Fin.sum_univ_six]

private lemma rhs_eq_mat_add (p : GlymphaticParams) (x : Fin 6 → ℝ) :
    rhs p x = Matrix.mulVec (compartmentMatrix p) x + sourceVec p := by
  funext i
  refine fin6_cases (P := fun j => rhs p x j = (Matrix.mulVec (compartmentMatrix p) x + sourceVec p) j)
    ?_ ?_ ?_ ?_ ?_ ?_ i
  · simp only [Pi.add_apply, rhs_0, mulVec_0, sourceVec, vec6_0]; ring
  · simp only [Pi.add_apply, rhs_1, mulVec_1, sourceVec, vec6_1]; ring
  · simp only [Pi.add_apply, rhs_2, mulVec_2, sourceVec, vec6_2]; ring
  · simp only [Pi.add_apply, rhs_3, mulVec_3, sourceVec, vec6_3]; ring
  · simp only [Pi.add_apply, rhs_4, mulVec_4, sourceVec, vec6_4]; ring
  · simp only [Pi.add_apply, rhs_5, mulVec_5, sourceVec, vec6_5]; ring

private lemma lyapunov_algebraic_identity
    {k_rel k_out k_in k24 k25 k34 k4e k5e k_on k_off w4 u0 u1 u2 u3 u4 u5 : ℝ}
    (hk25 : k25 ≠ 0) (hkout : k_out ≠ 0) (hkin : k_in ≠ 0) (hkon : k_on ≠ 0)
    (hw4 : w4 = 2 * k_in * k4e / (k_in * k24 + k_out * k34))
    (hden4 : k_in * k24 + k_out * k34 ≠ 0) :
    (1 / 2 : ℝ) *
      ((k_rel / k25) * (2 * u0 * (-k_rel * u0)) +
        2 * u1 * (k_rel * u0 - (k_out + k24 + k25 + k_on) * u1 + k_in * u2 + k_off * u5) +
        (k_in / k_out) * (2 * u2 * (k_out * u1 - (k_in + k34) * u2)) +
        w4 * (2 * u3 * (k24 * u1 + k34 * u2 - k4e * u3)) +
        (k5e / (2 * k25)) * (2 * u4 * (k25 * u1 - k5e * u4)) +
        (k_off / k_on) * (2 * u5 * (k_on * u1 - k_off * u5))) +
    ((k_rel ^ 2 / (2 * k25)) * u0 ^ 2 +
      (1 / (2 * k25)) * (k_rel * u0 - k25 * u1) ^ 2 +
      (k25 / 4) * u1 ^ 2 +
      (1 / (4 * k25)) * (k25 * u1 - k5e * u4) ^ 2 +
      (k5e ^ 2 / (4 * k25)) * u4 ^ 2 +
      k_out * (u1 - (k_in / k_out) * u2) ^ 2 +
      k_on * (u1 - (k_off / k_on) * u5) ^ 2 +
      k24 * (u1 - (w4 / 2) * u3) ^ 2 +
      (k_in * k34 / k_out) * (u2 - (w4 * k_out / (2 * k_in)) * u3) ^ 2 +
      (w4 * k4e / 2) * u3 ^ 2) = 0 := by
  have hstep1 :
      (1 / 2 : ℝ) *
        ((k_rel / k25) * (2 * u0 * (-k_rel * u0)) +
          2 * u1 * (k_rel * u0 - (k_out + k24 + k25 + k_on) * u1 + k_in * u2 + k_off * u5) +
          (k_in / k_out) * (2 * u2 * (k_out * u1 - (k_in + k34) * u2)) +
          w4 * (2 * u3 * (k24 * u1 + k34 * u2 - k4e * u3)) +
          (k5e / (2 * k25)) * (2 * u4 * (k25 * u1 - k5e * u4)) +
          (k_off / k_on) * (2 * u5 * (k_on * u1 - k_off * u5))) +
      ((k_rel ^ 2 / (2 * k25)) * u0 ^ 2 +
        (1 / (2 * k25)) * (k_rel * u0 - k25 * u1) ^ 2 +
        (k25 / 4) * u1 ^ 2 +
        (1 / (4 * k25)) * (k25 * u1 - k5e * u4) ^ 2 +
        (k5e ^ 2 / (4 * k25)) * u4 ^ 2 +
        k_out * (u1 - (k_in / k_out) * u2) ^ 2 +
        k_on * (u1 - (k_off / k_on) * u5) ^ 2 +
        k24 * (u1 - (w4 / 2) * u3) ^ 2 +
        (k_in * k34 / k_out) * (u2 - (w4 * k_out / (2 * k_in)) * u3) ^ 2 +
        (w4 * k4e / 2) * u3 ^ 2) =
      (w4 ^ 2 * (k_in * k24 + k_out * k34) / (4 * k_in) - w4 * k4e / 2) * u3 ^ 2 := by
    field_simp
    ring
  rw [hstep1, hw4]
  have hstep2 :
      (2 * k_in * k4e / (k_in * k24 + k_out * k34)) ^ 2 * (k_in * k24 + k_out * k34) / (4 * k_in) -
        2 * k_in * k4e / (k_in * k24 + k_out * k34) * k4e / 2 = 0 := by
    field_simp
    ring
  rw [hstep2, zero_mul]

theorem solution_mass_balance_and_lyapunov_dissipation :
    TargetMassBalanceAndLyapunovDissipation := by
  refine ⟨rhs_eq_mat_add, ?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [compartmentMatrix, Fin.sum_univ_six]
    · simp [compartmentMatrix, Fin.sum_univ_six]; ring
    · simp [compartmentMatrix, Fin.sum_univ_six]
    · simp [compartmentMatrix, Fin.sum_univ_six]
    · simp [compartmentMatrix, Fin.sum_univ_six]
    · simp [compartmentMatrix, Fin.sum_univ_six]
  · intro p x t hx
    have hfun : (fun s => totalMass (x s)) =
        fun s => x s 0 + x s 1 + x s 2 + x s 3 + x s 4 + x s 5 := by
      funext s
      exact totalMass_eq_six (x s)
    rw [hfun]
    have hsum : HasDerivAt (fun s => x s 0 + x s 1 + x s 2 + x s 3 + x s 4 + x s 5)
        (rhs p (x t) 0 + rhs p (x t) 1 + rhs p (x t) 2 +
          rhs p (x t) 3 + rhs p (x t) 4 + rhs p (x t) 5) t :=
      ((((hx 0).add (hx 1)).add (hx 2)).add (hx 3)).add (hx 4) |>.add (hx 5)
    have hval : rhs p (x t) 0 + rhs p (x t) 1 + rhs p (x t) 2 +
        rhs p (x t) 3 + rhs p (x t) 4 + rhs p (x t) 5 =
        p.syn - p.k4e * x t 3 - p.k5e * x t 4 := by
      simp only [rhs_0, rhs_1, rhs_2, rhs_3, rhs_4, rhs_5]
      ring
    rwa [hval] at hsum
  · intro p u t hu
    have hfun : (fun s => totalMass (u s)) =
        fun s => u s 0 + u s 1 + u s 2 + u s 3 + u s 4 + u s 5 := by
      funext s
      exact totalMass_eq_six (u s)
    rw [hfun]
    have hsum : HasDerivAt (fun s => u s 0 + u s 1 + u s 2 + u s 3 + u s 4 + u s 5)
        (Matrix.mulVec (compartmentMatrix p) (u t) 0 + Matrix.mulVec (compartmentMatrix p) (u t) 1 +
          Matrix.mulVec (compartmentMatrix p) (u t) 2 + Matrix.mulVec (compartmentMatrix p) (u t) 3 +
          Matrix.mulVec (compartmentMatrix p) (u t) 4 + Matrix.mulVec (compartmentMatrix p) (u t) 5) t :=
      ((((hu 0).add (hu 1)).add (hu 2)).add (hu 3)).add (hu 4) |>.add (hu 5)
    have hval : Matrix.mulVec (compartmentMatrix p) (u t) 0 + Matrix.mulVec (compartmentMatrix p) (u t) 1 +
        Matrix.mulVec (compartmentMatrix p) (u t) 2 + Matrix.mulVec (compartmentMatrix p) (u t) 3 +
        Matrix.mulVec (compartmentMatrix p) (u t) 4 + Matrix.mulVec (compartmentMatrix p) (u t) 5 =
        -p.k4e * u t 3 - p.k5e * u t 4 := by
      simp only [mulVec_0, mulVec_1, mulVec_2, mulVec_3, mulVec_4, mulVec_5]
      ring
    rwa [hval] at hsum
  · intro p hagg
    rcases hagg with ⟨⟨_, hkrel, hkout, _, hk24, hk25, hk34, hk4e, hk5e, _, _⟩, hkin, hkon, hkoff⟩
    have hden4 : 0 < p.k_in * p.k24 + p.k_out * p.k34 := by
      have h1 : 0 ≤ p.k_in * p.k24 := mul_nonneg (le_of_lt hkin) hk24
      have h2 : 0 < p.k_out * p.k34 := mul_pos hkout hk34
      linarith
    have hw1 : 0 < p.k_rel / p.k25 := div_pos hkrel hk25
    have hw3 : 0 < p.k_in / p.k_out := div_pos hkin hkout
    have hw4 : 0 < 2 * p.k_in * p.k4e / (p.k_in * p.k24 + p.k_out * p.k34) :=
      div_pos (by positivity) hden4
    have hw5 : 0 < p.k5e / (2 * p.k25) := div_pos hk5e (by positivity)
    have hw6 : 0 < p.k_off / p.k_on := div_pos hkoff hkon
    refine ⟨?_, ?_, ?_⟩
    · intro u
      unfold lyapunovEnergy
      dsimp only
      set w1 := p.k_rel / p.k25
      set w3 := p.k_in / p.k_out
      set w4 := 2 * p.k_in * p.k4e / (p.k_in * p.k24 + p.k_out * p.k34)
      set w5 := p.k5e / (2 * p.k25)
      set w6 := p.k_off / p.k_on
      have t0 : 0 ≤ w1 * u 0 ^ 2 := mul_nonneg (le_of_lt hw1) (sq_nonneg _)
      have t1 : 0 ≤ u 1 ^ 2 := sq_nonneg _
      have t2 : 0 ≤ w3 * u 2 ^ 2 := mul_nonneg (le_of_lt hw3) (sq_nonneg _)
      have t3 : 0 ≤ w4 * u 3 ^ 2 := mul_nonneg (le_of_lt hw4) (sq_nonneg _)
      have t4 : 0 ≤ w5 * u 4 ^ 2 := mul_nonneg (le_of_lt hw5) (sq_nonneg _)
      have t5 : 0 ≤ w6 * u 5 ^ 2 := mul_nonneg (le_of_lt hw6) (sq_nonneg _)
      constructor
      · linarith
      · constructor
        · intro h0
          have hu0 : u 0 = 0 := eq_zero_of_mul_sq_eq_zero hw1 (by linarith)
          have hu1 : u 1 = 0 := sq_eq_zero_iff.mp (by linarith)
          have hu2 : u 2 = 0 := eq_zero_of_mul_sq_eq_zero hw3 (by linarith)
          have hu3 : u 3 = 0 := eq_zero_of_mul_sq_eq_zero hw4 (by linarith)
          have hu4 : u 4 = 0 := eq_zero_of_mul_sq_eq_zero hw5 (by linarith)
          have hu5 : u 5 = 0 := eq_zero_of_mul_sq_eq_zero hw6 (by linarith)
          funext i
          exact fin6_cases (P := fun j => u j = 0) hu0 hu1 hu2 hu3 hu4 hu5 i
        · intro hu
          subst hu
          simp
    · intro u
      unfold lyapunovDissipation
      dsimp only
      set w4 := 2 * p.k_in * p.k4e / (p.k_in * p.k24 + p.k_out * p.k34)
      have hc1 : 0 < p.k_rel ^ 2 / (2 * p.k25) := by positivity
      have hc3 : 0 < p.k25 / 4 := by positivity
      have hc5 : 0 < p.k5e ^ 2 / (4 * p.k25) := by positivity
      have hc10 : 0 < w4 * p.k4e / 2 := by positivity
      have s1 : 0 ≤ (p.k_rel ^ 2 / (2 * p.k25)) * u 0 ^ 2 := mul_nonneg (le_of_lt hc1) (sq_nonneg _)
      have s2 : 0 ≤ (1 / (2 * p.k25)) * (p.k_rel * u 0 - p.k25 * u 1) ^ 2 := by positivity
      have s3 : 0 ≤ (p.k25 / 4) * u 1 ^ 2 := mul_nonneg (le_of_lt hc3) (sq_nonneg _)
      have s4 : 0 ≤ (1 / (4 * p.k25)) * (p.k25 * u 1 - p.k5e * u 4) ^ 2 := by positivity
      have s5 : 0 ≤ (p.k5e ^ 2 / (4 * p.k25)) * u 4 ^ 2 := mul_nonneg (le_of_lt hc5) (sq_nonneg _)
      have s6 : 0 ≤ p.k_out * (u 1 - (p.k_in / p.k_out) * u 2) ^ 2 := by positivity
      have s7 : 0 ≤ p.k_on * (u 1 - (p.k_off / p.k_on) * u 5) ^ 2 := by positivity
      have s8 : 0 ≤ p.k24 * (u 1 - (w4 / 2) * u 3) ^ 2 := mul_nonneg hk24 (sq_nonneg _)
      have s9 : 0 ≤ (p.k_in * p.k34 / p.k_out) * (u 2 - (w4 * p.k_out / (2 * p.k_in)) * u 3) ^ 2 :=
        by positivity
      have s10 : 0 ≤ (w4 * p.k4e / 2) * u 3 ^ 2 := mul_nonneg (le_of_lt hc10) (sq_nonneg _)
      constructor
      · linarith
      · constructor
        · intro h0
          have hu0 : u 0 = 0 := eq_zero_of_mul_sq_eq_zero hc1 (by linarith)
          have hu1 : u 1 = 0 := eq_zero_of_mul_sq_eq_zero hc3 (by linarith)
          have hu4 : u 4 = 0 := eq_zero_of_mul_sq_eq_zero hc5 (by linarith)
          have hu3 : u 3 = 0 := eq_zero_of_mul_sq_eq_zero hc10 (by linarith)
          have hu2 : u 2 = 0 := by
            have hlin : u 1 - (p.k_in / p.k_out) * u 2 = 0 :=
              eq_zero_of_mul_sq_eq_zero hkout (by linarith)
            rw [hu1, zero_sub, neg_eq_zero] at hlin
            exact (mul_eq_zero.mp hlin).resolve_left (ne_of_gt hw3)
          have hu5 : u 5 = 0 := by
            have hlin : u 1 - (p.k_off / p.k_on) * u 5 = 0 :=
              eq_zero_of_mul_sq_eq_zero hkon (by linarith)
            rw [hu1, zero_sub, neg_eq_zero] at hlin
            exact (mul_eq_zero.mp hlin).resolve_left (ne_of_gt hw6)
          funext i
          exact fin6_cases (P := fun j => u j = 0) hu0 hu1 hu2 hu3 hu4 hu5 i
        · intro hu
          subst hu
          simp
    · intro u t hu
      set w1 := p.k_rel / p.k25
      set w3 := p.k_in / p.k_out
      set w4 := 2 * p.k_in * p.k4e / (p.k_in * p.k24 + p.k_out * p.k34)
      set w5 := p.k5e / (2 * p.k25)
      set w6 := p.k_off / p.k_on
      have hd0 : HasDerivAt (fun s => w1 * (u s 0) ^ 2)
          (w1 * (2 * (u t 0) ^ (2 - 1) * Matrix.mulVec (compartmentMatrix p) (u t) 0)) t :=
        ((hu 0).pow 2).const_mul w1
      have hd1 : HasDerivAt (fun s => (u s 1) ^ 2)
          (2 * (u t 1) ^ (2 - 1) * Matrix.mulVec (compartmentMatrix p) (u t) 1) t :=
        (hu 1).pow 2
      have hd2 : HasDerivAt (fun s => w3 * (u s 2) ^ 2)
          (w3 * (2 * (u t 2) ^ (2 - 1) * Matrix.mulVec (compartmentMatrix p) (u t) 2)) t :=
        ((hu 2).pow 2).const_mul w3
      have hd3 : HasDerivAt (fun s => w4 * (u s 3) ^ 2)
          (w4 * (2 * (u t 3) ^ (2 - 1) * Matrix.mulVec (compartmentMatrix p) (u t) 3)) t :=
        ((hu 3).pow 2).const_mul w4
      have hd4 : HasDerivAt (fun s => w5 * (u s 4) ^ 2)
          (w5 * (2 * (u t 4) ^ (2 - 1) * Matrix.mulVec (compartmentMatrix p) (u t) 4)) t :=
        ((hu 4).pow 2).const_mul w5
      have hd5 : HasDerivAt (fun s => w6 * (u s 5) ^ 2)
          (w6 * (2 * (u t 5) ^ (2 - 1) * Matrix.mulVec (compartmentMatrix p) (u t) 5)) t :=
        ((hu 5).pow 2).const_mul w6
      have htot := (((((hd0.fun_add hd1).fun_add hd2).fun_add hd3).fun_add hd4).fun_add hd5).const_mul (1 / 2 : ℝ)
      have hval :
          (1 / 2 : ℝ) *
            (w1 * (2 * (u t 0) ^ (2 - 1) * Matrix.mulVec (compartmentMatrix p) (u t) 0) +
              2 * (u t 1) ^ (2 - 1) * Matrix.mulVec (compartmentMatrix p) (u t) 1 +
              w3 * (2 * (u t 2) ^ (2 - 1) * Matrix.mulVec (compartmentMatrix p) (u t) 2) +
              w4 * (2 * (u t 3) ^ (2 - 1) * Matrix.mulVec (compartmentMatrix p) (u t) 3) +
              w5 * (2 * (u t 4) ^ (2 - 1) * Matrix.mulVec (compartmentMatrix p) (u t) 4) +
              w6 * (2 * (u t 5) ^ (2 - 1) * Matrix.mulVec (compartmentMatrix p) (u t) 5)) =
          -lyapunovDissipation p (u t) := by
        unfold lyapunovDissipation
        simp only [Nat.reduceSub, pow_one, mulVec_0, mulVec_1, mulVec_2, mulVec_3, mulVec_4, mulVec_5]
        have hid := lyapunov_algebraic_identity
          (k_rel := p.k_rel) (k5e := p.k5e) (k_off := p.k_off)
          (u0 := u t 0) (u1 := u t 1) (u2 := u t 2) (u3 := u t 3) (u4 := u t 4) (u5 := u t 5)
          (ne_of_gt hk25) (ne_of_gt hkout) (ne_of_gt hkin) (ne_of_gt hkon)
          (rfl : w4 = 2 * p.k_in * p.k4e / (p.k_in * p.k24 + p.k_out * p.k34)) (ne_of_gt hden4)
        dsimp only [w1, w3, w5, w6]
        linarith
      rw [hval] at htot
      exact htot

private lemma barrier_deriv_pos (p : GlymphaticParams) (hp : NonNegParams p)
    (v : Fin 6 → ℝ) (ε M t0 : ℝ) (hε : 0 < ε)
    (hM : M = 1 + p.k_rel + p.k_out + p.k_in + p.k24 + p.k25 + p.k34 + p.k_on + p.k_off)
    (k : Fin 6) (hk : v k + ε * Real.exp (M * t0) = 0)
    (hall : ∀ j : Fin 6, 0 ≤ v j + ε * Real.exp (M * t0)) :
    0 < rhs p v k + M * (ε * Real.exp (M * t0)) := by
  rcases hp with ⟨hsyn, hkrel, hkout, hkin, hk24, hk25, hk34, hk4e, hk5e, hkon, hkoff⟩
  set E := ε * Real.exp (M * t0)
  have hE : 0 < E := mul_pos hε (Real.exp_pos _)
  have h0 : -E ≤ v 0 := by linarith [hall 0]
  have h1 : -E ≤ v 1 := by linarith [hall 1]
  have h2 : -E ≤ v 2 := by linarith [hall 2]
  have h3 : -E ≤ v 3 := by linarith [hall 3]
  have h4 : -E ≤ v 4 := by linarith [hall 4]
  have h5 : -E ≤ v 5 := by linarith [hall 5]
  revert hk
  refine fin6_cases (P := fun j => v j + E = 0 → 0 < rhs p v j + M * E)
    ?_ ?_ ?_ ?_ ?_ ?_ k
  · intro hk0
    have hvk : v 0 = -E := by linarith
    rw [rhs_0, hvk, hM]; nlinarith
  · intro hk1
    have hvk : v 1 = -E := by linarith
    rw [rhs_1, hvk, hM]; nlinarith
  · intro hk2
    have hvk : v 2 = -E := by linarith
    rw [rhs_2, hvk, hM]; nlinarith
  · intro hk3
    have hvk : v 3 = -E := by linarith
    rw [rhs_3, hvk, hM]; nlinarith
  · intro hk4
    have hvk : v 4 = -E := by linarith
    rw [rhs_4, hvk, hM]; nlinarith
  · intro hk5
    have hvk : v 5 = -E := by linarith
    rw [rhs_5, hvk, hM]; nlinarith

theorem solution_metzler_positivity_and_nonnegativity :
    TargetMetzlerPositivityAndNonNegativity := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨_, hkrel, hkout, hkin, hk24, hk25, hk34, hk4e, hk5e, hkon, hkoff⟩
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [compartmentMatrix]
    · intro j
      fin_cases j <;> simp [compartmentMatrix, Fin.sum_univ_six] <;> linarith
  · intro p x hp hx
    rcases hp with ⟨hsyn, hkrel, hkout, hkin, hk24, hk25, hk34, hk4e, hk5e, hkon, hkoff⟩
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
    have hx3 := hx 3; have hx4 := hx 4; have hx5 := hx 5
    constructor
    · intro k
      refine fin6_cases (P := fun j => x j = 0 → 0 ≤ rhs p x j)
        ?_ ?_ ?_ ?_ ?_ ?_ k
      · intro h; rw [rhs_0, h]; nlinarith
      · intro h; rw [rhs_1, h]; nlinarith
      · intro h; rw [rhs_2, h]; nlinarith
      · intro h; rw [rhs_3, h]; nlinarith
      · intro h; rw [rhs_4, h]; nlinarith
      · intro h; rw [rhs_5, h]; nlinarith
    · intro h0
      rw [rhs_0, h0]
      ring
  · intro p x hp hx0 hode
    set M : ℝ := 1 + p.k_rel + p.k_out + p.k_in + p.k24 + p.k25 + p.k34 + p.k_on + p.k_off with hM_def
    have hshift : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 6,
        0 < x t i + ε * Real.exp (M * t) := by
      intro ε hε
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨t_bad, ht_bad, i_bad, hi_bad⟩
      let z : Fin 6 → ℝ → ℝ := fun i t => x t i + ε * Real.exp (M * t)
      have hz_deriv : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 6,
          HasDerivAt (z i) (rhs p (x t) i + M * (ε * Real.exp (M * t))) t := by
        intro t ht i
        have hexp : HasDerivAt (fun s => ε * Real.exp (M * s)) (M * (ε * Real.exp (M * t))) t := by
          have hmul : HasDerivAt (fun s => M * s) M t := by
            simpa using (hasDerivAt_id t).const_mul M
          have h1 : HasDerivAt (fun s => Real.exp (M * s)) (Real.exp (M * t) * M) t :=
            (Real.hasDerivAt_exp (M * t)).comp t hmul
          have h2 := h1.const_mul ε
          have heq : ε * (Real.exp (M * t) * M) = M * (ε * Real.exp (M * t)) := by ring
          rwa [heq] at h2
        exact (hode t ht i).add hexp
      let S : Set ℝ := { t : ℝ | 0 ≤ t ∧ ∃ i : Fin 6, z i t ≤ 0 }
      have hSne : S.Nonempty := ⟨t_bad, ht_bad, i_bad, hi_bad⟩
      have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
      have hSclosed : IsClosed S := by
        have hSunion : S = ⋃ i : Fin 6, (Set.Ici (0 : ℝ) ∩ (z i) ⁻¹' Set.Iic (0 : ℝ)) := by
          ext t
          simp [S, Set.mem_Ici, Set.mem_Iic]
        rw [hSunion]
        refine isClosed_iUnion_of_finite fun i => ?_
        have hcont : ContinuousOn (z i) (Set.Ici (0 : ℝ)) := fun t ht =>
          (hz_deriv t ht i).continuousAt.continuousWithinAt
        exact hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
      let t0 := sInf S
      have ht0_mem : t0 ∈ S := hSclosed.csInf_mem hSne hSbdd
      rcases ht0_mem with ⟨ht0_nn, k, hk_le⟩
      have ht0_pos : 0 < t0 := by
        rcases lt_or_eq_of_le ht0_nn with hlt | heq
        · exact hlt
        · exfalso
          have hzk0 : z k 0 = x 0 k + ε := by simp [z]
          have : 0 < z k t0 := by
            rw [← heq, hzk0]
            linarith [hx0 k]
          linarith
      have hpos_before : ∀ t ∈ Set.Ico (0 : ℝ) t0, ∀ j : Fin 6, 0 < z j t := by
        intro t ht j
        by_contra hle
        push Not at hle
        have htS : t ∈ S := ⟨ht.1, j, hle⟩
        have hle0 : t0 ≤ t := csInf_le hSbdd htS
        linarith [ht.2]
      have hnebot : (nhdsWithin t0 (Set.Ico (0 : ℝ) t0)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (ne_of_lt ht0_pos)]
        exact ⟨le_of_lt ht0_pos, le_rfl⟩
      have hall_nn : ∀ j : Fin 6, 0 ≤ z j t0 := by
        intro j
        have htend : Filter.Tendsto (z j) (nhdsWithin t0 (Set.Ico (0 : ℝ) t0)) (nhds (z j t0)) :=
          (hz_deriv t0 ht0_nn j).continuousAt.continuousWithinAt
        exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht =>
          le_of_lt (hpos_before t ht j))
      have hk_eq : z k t0 = 0 := le_antisymm hk_le (hall_nn k)
      have hd_pos : 0 < rhs p (x t0) k + M * (ε * Real.exp (M * t0)) :=
        barrier_deriv_pos p hp (x t0) ε M t0 hε hM_def k hk_eq hall_nn
      have hslope_eq : slope (z k) t0 = fun t => (z k t - z k t0) / (t - t0) := by
        funext t
        exact slope_def_field (z k) t0 t
      have hslope : Filter.Tendsto (fun t => (z k t - z k t0) / (t - t0))
          (nhdsWithin t0 {t0}ᶜ) (nhds (rhs p (x t0) k + M * (ε * Real.exp (M * t0)))) := by
        rw [← hslope_eq]
        exact hasDerivAt_iff_tendsto_slope.mp (hz_deriv t0 ht0_nn k)
      have hev_pos : ∀ᶠ t in nhdsWithin t0 {t0}ᶜ, 0 < (z k t - z k t0) / (t - t0) :=
        hslope.eventually (Ioi_mem_nhds hd_pos)
      have hsub : Set.Ico (0 : ℝ) t0 ⊆ {t0}ᶜ := fun t ht => ne_of_lt ht.2
      have hev_ico : ∀ᶠ t in nhdsWithin t0 (Set.Ico (0 : ℝ) t0),
          0 < (z k t - z k t0) / (t - t0) ∧ t ∈ Set.Ico (0 : ℝ) t0 :=
        (hev_pos.filter_mono (nhdsWithin_mono t0 hsub)).and self_mem_nhdsWithin
      rcases hev_ico.exists with ⟨t1, hquot_pos, ht1_ico⟩
      have hden_neg : t1 - t0 < 0 := by linarith [ht1_ico.2]
      have hzk_pos : 0 < z k t1 := hpos_before t1 ht1_ico k
      have hdiff_pos : 0 < z k t1 - z k t0 := by linarith
      have hquot_neg : (z k t1 - z k t0) / (t1 - t0) < 0 :=
        div_neg_of_pos_of_neg hdiff_pos hden_neg
      linarith
    intro t ht i
    by_contra hneg
    push Not at hneg
    have hE : 0 < Real.exp (M * t) := Real.exp_pos _
    set ε := (-x t i) / (2 * Real.exp (M * t))
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hgt := hshift ε hε t ht i
    have hcalc : x t i + ε * Real.exp (M * t) = x t i / 2 := by
      simp only [ε]
      have hEne : Real.exp (M * t) ≠ 0 := ne_of_gt hE
      field_simp
      ring
    linarith

private lemma steadyState_ratio_eq (p : GlymphaticParams) (hp : Admissible p) :
    steadyState p 3 / steadyState p 1 = (p.k24 + kEff p.k_out p.k_in p.k34) / p.k4e := by
  have hd : 0 < p.k24 + p.k25 + kEff p.k_out p.k_in p.k34 := denom_pos hp
  have hsyn_ne : p.syn ≠ 0 := ne_of_gt hp.1
  have hk4e_ne : p.k4e ≠ 0 := ne_of_gt hp.2.2.2.2.2.2.2.1
  have hd_ne : p.k24 + p.k25 + kEff p.k_out p.k_in p.k34 ≠ 0 := ne_of_gt hd
  rw [steadyState_3, steadyState_1]
  field_simp

theorem solution_steady_state_and_glymphatic_sensitivity :
    TargetSteadyStateAndGlymphaticSensitivity := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hagg
    have hd : 0 < p.k24 + p.k25 + kEff p.k_out p.k_in p.k34 := denom_pos hp
    rcases hp with ⟨hsyn, hkrel, hkout, hkin, hk24, hk25, hk34, hk4e, hk5e, hkon, hkoff⟩
    have hki34 : 0 < p.k_in + p.k34 := by linarith
    have hke_pos : 0 < kEff p.k_out p.k_in p.k34 := kEff_pos hkout hkin hk34
    have hx2_pos : 0 < p.syn / (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) := div_pos hsyn hd
    have hkrel_ne : p.k_rel ≠ 0 := ne_of_gt hkrel
    have hki34_ne : p.k_in + p.k34 ≠ 0 := ne_of_gt hki34
    have hk4e_ne : p.k4e ≠ 0 := ne_of_gt hk4e
    have hk5e_ne : p.k5e ≠ 0 := ne_of_gt hk5e
    have hd_ne : p.k24 + p.k25 + kEff p.k_out p.k_in p.k34 ≠ 0 := ne_of_gt hd
    have hrhs0 : rhs p (steadyState p) = 0 := by
      funext i
      refine fin6_cases (P := fun j => rhs p (steadyState p) j = (0 : Fin 6 → ℝ) j)
        ?_ ?_ ?_ ?_ ?_ ?_ i
      · simp only [Pi.zero_apply, rhs_0, steadyState_0]
        field_simp
        ring
      · simp only [Pi.zero_apply, rhs_1, steadyState_0, steadyState_1, steadyState_2, steadyState_5]
        have h6cancel : p.k_off * (p.k_on / p.k_off * (p.syn / (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34))) =
            p.k_on * (p.syn / (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34)) := by
          rcases hagg with ⟨hon0, hoff0⟩ | hoff_pos
          · rw [hon0, hoff0]; ring
          · have : p.k_off ≠ 0 := ne_of_gt hoff_pos
            field_simp
        rw [h6cancel]
        have hd_ne' : p.k24 + p.k25 + p.k_out * p.k34 / (p.k_in + p.k34) ≠ 0 := hd_ne
        unfold kEff
        field_simp
        ring
      · simp only [Pi.zero_apply, rhs_2, steadyState_1, steadyState_2]
        field_simp
        ring
      · simp only [Pi.zero_apply, rhs_3, steadyState_1, steadyState_2, steadyState_3]
        have hd_ne' : p.k24 + p.k25 + p.k_out * p.k34 / (p.k_in + p.k34) ≠ 0 := hd_ne
        unfold kEff
        field_simp
        ring
      · simp only [Pi.zero_apply, rhs_4, steadyState_1, steadyState_4]
        field_simp
        ring
      · simp only [Pi.zero_apply, rhs_5, steadyState_1, steadyState_5]
        rcases hagg with ⟨hon0, hoff0⟩ | hoff_pos
        · rw [hon0, hoff0]; ring
        · have : p.k_off ≠ 0 := ne_of_gt hoff_pos
          field_simp
          ring
    have hx0_pos : 0 < steadyState p 0 := by
      rw [steadyState_0]; exact div_pos hsyn hkrel
    have hx1_pos : 0 < steadyState p 1 := by
      rw [steadyState_1]; exact hx2_pos
    have hx2_c3_pos : 0 < steadyState p 2 := by
      rw [steadyState_2]; exact mul_pos (div_pos hkout hki34) hx2_pos
    have hx3_pos : 0 < steadyState p 3 := by
      rw [steadyState_3]; exact mul_pos (div_pos (by linarith) hk4e) hx2_pos
    have hx4_pos : 0 < steadyState p 4 := by
      rw [steadyState_4]; exact mul_pos (div_pos hk25 hk5e) hx2_pos
    have hx5_nn : 0 ≤ steadyState p 5 := by
      rw [steadyState_5]; exact mul_nonneg (div_nonneg hkon hkoff) (le_of_lt hx2_pos)
    refine ⟨hrhs0, ?_, hx0_pos, hx1_pos, hx2_c3_pos, hx3_pos, hx4_pos, ?_, ?_, ?_⟩
    · intro i
      exact fin6_cases (P := fun j => 0 ≤ steadyState p j)
        (le_of_lt hx0_pos) (le_of_lt hx1_pos) (le_of_lt hx2_c3_pos)
        (le_of_lt hx3_pos) (le_of_lt hx4_pos) hx5_nn i
    · rw [steadyState_3, steadyState_4]
      field_simp
      ring
    · exact steadyState_ratio_eq p ⟨hsyn, hkrel, hkout, hkin, hk24, hk25, hk34, hk4e, hk5e, hkon, hkoff⟩
    · intro x hx
      have e0 : p.syn - p.k_rel * x 0 = 0 := by simpa [rhs_0] using congrFun hx 0
      have e1 : p.k_rel * x 0 - (p.k_out + p.k24 + p.k25 + p.k_on) * x 1 +
          p.k_in * x 2 + p.k_off * x 5 = 0 := by simpa [rhs_1] using congrFun hx 1
      have e2 : p.k_out * x 1 - (p.k_in + p.k34) * x 2 = 0 := by simpa [rhs_2] using congrFun hx 2
      have e3 : p.k24 * x 1 + p.k34 * x 2 - p.k4e * x 3 = 0 := by simpa [rhs_3] using congrFun hx 3
      have e4 : p.k25 * x 1 - p.k5e * x 4 = 0 := by simpa [rhs_4] using congrFun hx 4
      have e5 : p.k_on * x 1 - p.k_off * x 5 = 0 := by simpa [rhs_5] using congrFun hx 5
      have ux0 : x 0 = p.syn / p.k_rel := by
        apply eq_div_of_mul_eq hkrel_ne
        linarith
      have ux2_rel : x 2 = (p.k_out / (p.k_in + p.k34)) * x 1 := by
        have h : (p.k_in + p.k34) * x 2 = p.k_out * x 1 := by linarith
        calc x 2 = ((p.k_in + p.k34) * x 2) / (p.k_in + p.k34) := by field_simp
          _ = (p.k_out * x 1) / (p.k_in + p.k34) := by rw [h]
          _ = (p.k_out / (p.k_in + p.k34)) * x 1 := by ring
      have ux1 : x 1 = p.syn / (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) := by
        have hrel0 : p.k_rel * x 0 = p.syn := by linarith
        have hoff5 : p.k_off * x 5 = p.k_on * x 1 := by linarith
        have hsub : p.syn - (p.k_out + p.k24 + p.k25 + p.k_on) * x 1 +
            p.k_in * ((p.k_out / (p.k_in + p.k34)) * x 1) + p.k_on * x 1 = 0 := by
          rw [← ux2_rel]
          linarith
        have hmain : (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) * x 1 = p.syn := by
          unfold kEff
          field_simp at hsub ⊢
          linarith
        exact eq_div_of_mul_eq hd_ne (by linarith)
      have ux2 : x 2 = (p.k_out / (p.k_in + p.k34)) *
          (p.syn / (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34)) := by
        rw [ux2_rel, ux1]
      have ux3 : x 3 = ((p.k24 + kEff p.k_out p.k_in p.k34) / p.k4e) *
          (p.syn / (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34)) := by
        have h : p.k4e * x 3 = p.k24 * x 1 + p.k34 * x 2 := by linarith
        rw [ux2_rel, ux1] at h
        have hd_ne' : p.k24 + p.k25 + p.k_out * p.k34 / (p.k_in + p.k34) ≠ 0 := hd_ne
        unfold kEff at h ⊢
        field_simp at h ⊢
        linarith
      have ux4 : x 4 = (p.k25 / p.k5e) * (p.syn / (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34)) := by
        have h : p.k5e * x 4 = p.k25 * x 1 := by linarith
        rw [ux1] at h
        field_simp at h ⊢
        linarith
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [steadyState_0]; exact ux0
      · rw [steadyState_1]; exact ux1
      · rw [steadyState_2]; exact ux2
      · rw [steadyState_3]; exact ux3
      · rw [steadyState_4]; exact ux4
      · intro hoff_pos
        have hoff_ne : p.k_off ≠ 0 := ne_of_gt hoff_pos
        have h : p.k_off * x 5 = p.k_on * x 1 := by linarith
        rw [ux1] at h
        rw [steadyState_5]
        field_simp at h ⊢
        linarith
  · intro p hp
    have hd : 0 < p.k24 + p.k25 + kEff p.k_out p.k_in p.k34 := denom_pos hp
    rcases hp with ⟨hsyn, hkrel, hkout, hkin, hk24, hk25, hk34, hk4e, hk5e, hkon, hkoff⟩
    have hki34 : 0 < p.k_in + p.k34 := by linarith
    have hki34_ne : p.k_in + p.k34 ≠ 0 := ne_of_gt hki34
    have hk4e_ne : p.k4e ≠ 0 := ne_of_gt hk4e
    have hd_ne : p.k24 + p.k25 + kEff p.k_out p.k_in p.k34 ≠ 0 := ne_of_gt hd
    have hdkEff : HasDerivAt (fun k => kEff k p.k_in p.k34) (p.k34 / (p.k_in + p.k34)) p.k_out := by
      have h1 : HasDerivAt (fun k => k * (p.k34 / (p.k_in + p.k34))) (p.k34 / (p.k_in + p.k34)) p.k_out := by
        simpa using (hasDerivAt_id p.k_out).mul_const (p.k34 / (p.k_in + p.k34))
      have heq : (fun k => k * (p.k34 / (p.k_in + p.k34))) = (fun k => kEff k p.k_in p.k34) := by
        funext k; unfold kEff; ring
      rwa [heq] at h1
    have hdratio : HasDerivAt
        (fun k => steadyState (withGlymphOut p k) 3 / steadyState (withGlymphOut p k) 1)
        (p.k34 / (p.k4e * (p.k_in + p.k34))) p.k_out := by
      have hbase : HasDerivAt (fun k => (p.k24 + kEff k p.k_in p.k34) / p.k4e)
          ((p.k34 / (p.k_in + p.k34)) / p.k4e) p.k_out :=
        (hdkEff.const_add p.k24).div_const p.k4e
      have hval : (p.k34 / (p.k_in + p.k34)) / p.k4e = p.k34 / (p.k4e * (p.k_in + p.k34)) := by
        field_simp
      rw [hval] at hbase
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi hkout] with k hk
      have hpk : Admissible (withGlymphOut p k) :=
        ⟨hsyn, hkrel, hk, hkin, hk24, hk25, hk34, hk4e, hk5e, hkon, hkoff⟩
      exact steadyState_ratio_eq (withGlymphOut p k) hpk
    have hdD : HasDerivAt (fun k => p.k24 + p.k25 + kEff k p.k_in p.k34)
        (p.k34 / (p.k_in + p.k34)) p.k_out :=
      hdkEff.const_add (p.k24 + p.k25)
    have hdx2 : HasDerivAt (fun k => steadyState (withGlymphOut p k) 1)
        (-p.syn * p.k34 /
          ((p.k_in + p.k34) * (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) ^ 2)) p.k_out := by
      have h1 : HasDerivAt (fun k => p.syn / (p.k24 + p.k25 + kEff k p.k_in p.k34))
          ((0 * (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) -
            p.syn * (p.k34 / (p.k_in + p.k34))) /
            (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) ^ 2) p.k_out :=
        (hasDerivAt_const p.k_out p.syn).fun_div hdD hd_ne
      have hval : (0 * (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) -
            p.syn * (p.k34 / (p.k_in + p.k34))) /
            (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) ^ 2 =
          -p.syn * p.k34 /
            ((p.k_in + p.k34) * (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) ^ 2) := by
        field_simp
        ring
      rw [hval] at h1
      have hfn : (fun k => p.syn / (p.k24 + p.k25 + kEff k p.k_in p.k34)) =
          (fun k => steadyState (withGlymphOut p k) 1) := by
        funext k; rw [steadyState_1]; rfl
      rwa [hfn] at h1
    have hdx4 : HasDerivAt (fun k => steadyState (withGlymphOut p k) 3)
        (p.syn * p.k25 * p.k34 /
          (p.k4e * (p.k_in + p.k34) * (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) ^ 2)) p.k_out := by
      have hnum : HasDerivAt (fun k => (p.k24 + kEff k p.k_in p.k34) / p.k4e)
          ((p.k34 / (p.k_in + p.k34)) / p.k4e) p.k_out :=
        (hdkEff.const_add p.k24).div_const p.k4e
      have hprod := hnum.fun_mul hdx2
      have hval : ((p.k34 / (p.k_in + p.k34)) / p.k4e) * steadyState (withGlymphOut p p.k_out) 1 +
          ((p.k24 + kEff p.k_out p.k_in p.k34) / p.k4e) *
            (-p.syn * p.k34 /
              ((p.k_in + p.k34) * (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) ^ 2)) =
          p.syn * p.k25 * p.k34 /
            (p.k4e * (p.k_in + p.k34) * (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) ^ 2) := by
        rw [steadyState_1]
        dsimp only [withGlymphOut]
        field_simp
        ring
      rw [hval] at hprod
      have hfn : (fun k => (p.k24 + kEff k p.k_in p.k34) / p.k4e *
            steadyState (withGlymphOut p k) 1) =
          (fun k => steadyState (withGlymphOut p k) 3) := by
        funext k; rw [steadyState_3, steadyState_1]; rfl
      rwa [hfn] at hprod
    refine ⟨hdratio, by positivity, hdx4, by positivity, hdx2, ?_⟩
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  · intro p alpha hp halpha
    rcases hp with ⟨hsyn, hkrel, hkout, hkin, hk24, hk25, hk34, hk4e, hk5e, hkon, hkoff⟩
    have hpa : Admissible (scaleGlymph p alpha) :=
      ⟨hsyn, hkrel, mul_pos halpha hkout, mul_nonneg (le_of_lt halpha) hkin,
        hk24, hk25, hk34, hk4e, hk5e, hkon, hkoff⟩
    have hd : 0 < p.k24 + p.k25 + kEff (alpha * p.k_out) (alpha * p.k_in) p.k34 := denom_pos hpa
    have hd_ne : p.k24 + p.k25 + kEff (alpha * p.k_out) (alpha * p.k_in) p.k34 ≠ 0 := ne_of_gt hd
    have hden : 0 < alpha * p.k_in + p.k34 := by
      have : 0 ≤ alpha * p.k_in := mul_nonneg (le_of_lt halpha) hkin
      linarith
    have hden_ne : alpha * p.k_in + p.k34 ≠ 0 := ne_of_gt hden
    have hk4e_ne : p.k4e ≠ 0 := ne_of_gt hk4e
    have hdkEff : HasDerivAt (fun a => kEff (a * p.k_out) (a * p.k_in) p.k34)
        (p.k_out * p.k34 ^ 2 / (alpha * p.k_in + p.k34) ^ 2) alpha := by
      have hnum : HasDerivAt (fun a => a * p.k_out * p.k34) (p.k_out * p.k34) alpha := by
        have h1 : HasDerivAt (fun a => a * (p.k_out * p.k34)) (p.k_out * p.k34) alpha := by
          simpa using (hasDerivAt_id alpha).mul_const (p.k_out * p.k34)
        have heq : (fun a => a * (p.k_out * p.k34)) = (fun a => a * p.k_out * p.k34) := by
          funext a; ring
        rwa [heq] at h1
      have hbot : HasDerivAt (fun a => a * p.k_in + p.k34) p.k_in alpha := by
        simpa using ((hasDerivAt_id alpha).mul_const p.k_in).add_const p.k34
      have hq := hnum.fun_div hbot hden_ne
      have hval : (p.k_out * p.k34 * (alpha * p.k_in + p.k34) - alpha * p.k_out * p.k34 * p.k_in) /
          (alpha * p.k_in + p.k34) ^ 2 = p.k_out * p.k34 ^ 2 / (alpha * p.k_in + p.k34) ^ 2 := by
        field_simp
        ring
      rw [hval] at hq
      exact hq
    have hdratio : HasDerivAt
        (fun a => steadyState (scaleGlymph p a) 3 / steadyState (scaleGlymph p a) 1)
        (p.k_out * p.k34 ^ 2 / (p.k4e * (alpha * p.k_in + p.k34) ^ 2)) alpha := by
      have hbase : HasDerivAt (fun a => (p.k24 + kEff (a * p.k_out) (a * p.k_in) p.k34) / p.k4e)
          ((p.k_out * p.k34 ^ 2 / (alpha * p.k_in + p.k34) ^ 2) / p.k4e) alpha :=
        (hdkEff.const_add p.k24).div_const p.k4e
      have hval : (p.k_out * p.k34 ^ 2 / (alpha * p.k_in + p.k34) ^ 2) / p.k4e =
          p.k_out * p.k34 ^ 2 / (p.k4e * (alpha * p.k_in + p.k34) ^ 2) := by
        field_simp
      rw [hval] at hbase
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi halpha] with a ha
      have hpa' : Admissible (scaleGlymph p a) :=
        ⟨hsyn, hkrel, mul_pos ha hkout, mul_nonneg (le_of_lt ha) hkin,
          hk24, hk25, hk34, hk4e, hk5e, hkon, hkoff⟩
      exact steadyState_ratio_eq (scaleGlymph p a) hpa'
    have hdD : HasDerivAt (fun a => p.k24 + p.k25 + kEff (a * p.k_out) (a * p.k_in) p.k34)
        (p.k_out * p.k34 ^ 2 / (alpha * p.k_in + p.k34) ^ 2) alpha :=
      hdkEff.const_add (p.k24 + p.k25)
    have hdx2 : HasDerivAt (fun a => steadyState (scaleGlymph p a) 1)
        ((0 * (p.k24 + p.k25 + kEff (alpha * p.k_out) (alpha * p.k_in) p.k34) -
          p.syn * (p.k_out * p.k34 ^ 2 / (alpha * p.k_in + p.k34) ^ 2)) /
          (p.k24 + p.k25 + kEff (alpha * p.k_out) (alpha * p.k_in) p.k34) ^ 2) alpha := by
      have h1 := (hasDerivAt_const alpha p.syn).fun_div hdD hd_ne
      have hfn : (fun a => p.syn / (p.k24 + p.k25 + kEff (a * p.k_out) (a * p.k_in) p.k34)) =
          (fun a => steadyState (scaleGlymph p a) 1) := by
        funext a; rw [steadyState_1]; rfl
      rwa [hfn] at h1
    have hdx4 : HasDerivAt (fun a => steadyState (scaleGlymph p a) 3)
        (p.syn * p.k25 * p.k_out * p.k34 ^ 2 /
          (p.k4e * (alpha * p.k_in + p.k34) ^ 2 *
            (p.k24 + p.k25 + kEff (alpha * p.k_out) (alpha * p.k_in) p.k34) ^ 2)) alpha := by
      have hnum : HasDerivAt (fun a => (p.k24 + kEff (a * p.k_out) (a * p.k_in) p.k34) / p.k4e)
          ((p.k_out * p.k34 ^ 2 / (alpha * p.k_in + p.k34) ^ 2) / p.k4e) alpha :=
        (hdkEff.const_add p.k24).div_const p.k4e
      have hprod := hnum.fun_mul hdx2
      have hval :
          ((p.k_out * p.k34 ^ 2 / (alpha * p.k_in + p.k34) ^ 2) / p.k4e) *
            steadyState (scaleGlymph p alpha) 1 +
          ((p.k24 + kEff (alpha * p.k_out) (alpha * p.k_in) p.k34) / p.k4e) *
            ((0 * (p.k24 + p.k25 + kEff (alpha * p.k_out) (alpha * p.k_in) p.k34) -
              p.syn * (p.k_out * p.k34 ^ 2 / (alpha * p.k_in + p.k34) ^ 2)) /
              (p.k24 + p.k25 + kEff (alpha * p.k_out) (alpha * p.k_in) p.k34) ^ 2) =
          p.syn * p.k25 * p.k_out * p.k34 ^ 2 /
            (p.k4e * (alpha * p.k_in + p.k34) ^ 2 *
              (p.k24 + p.k25 + kEff (alpha * p.k_out) (alpha * p.k_in) p.k34) ^ 2) := by
        rw [steadyState_1]
        dsimp only [scaleGlymph]
        field_simp
        ring
      rw [hval] at hprod
      have hfn : (fun a => (p.k24 + kEff (a * p.k_out) (a * p.k_in) p.k34) / p.k4e *
            steadyState (scaleGlymph p a) 1) =
          (fun a => steadyState (scaleGlymph p a) 3) := by
        funext a; rw [steadyState_3, steadyState_1]; rfl
      rwa [hfn] at hprod
    refine ⟨hdkEff, hdratio, by positivity, hdx4, by positivity⟩
  · intro p alpha_wake alpha_sleep hp haw hlt
    have has : 0 < alpha_sleep := lt_trans haw hlt
    rcases hp with ⟨hsyn, hkrel, hkout, hkin, hk24, hk25, hk34, hk4e, hk5e, hkon, hkoff⟩
    have hpw : Admissible (scaleGlymph p alpha_wake) :=
      ⟨hsyn, hkrel, mul_pos haw hkout, mul_nonneg (le_of_lt haw) hkin,
        hk24, hk25, hk34, hk4e, hk5e, hkon, hkoff⟩
    have hps : Admissible (scaleGlymph p alpha_sleep) :=
      ⟨hsyn, hkrel, mul_pos has hkout, mul_nonneg (le_of_lt has) hkin,
        hk24, hk25, hk34, hk4e, hk5e, hkon, hkoff⟩
    have hdw_den : 0 < alpha_wake * p.k_in + p.k34 := by
      have : 0 ≤ alpha_wake * p.k_in := mul_nonneg (le_of_lt haw) hkin
      linarith
    have hds_den : 0 < alpha_sleep * p.k_in + p.k34 := by
      have : 0 ≤ alpha_sleep * p.k_in := mul_nonneg (le_of_lt has) hkin
      linarith
    have hkEff_lt : kEff (alpha_wake * p.k_out) (alpha_wake * p.k_in) p.k34 <
        kEff (alpha_sleep * p.k_out) (alpha_sleep * p.k_in) p.k34 := by
      unfold kEff
      rw [div_lt_div_iff₀ hdw_den hds_den]
      have hdiff : alpha_sleep * p.k_out * p.k34 * (alpha_wake * p.k_in + p.k34) -
          alpha_wake * p.k_out * p.k34 * (alpha_sleep * p.k_in + p.k34) =
          (alpha_sleep - alpha_wake) * p.k_out * p.k34 ^ 2 := by ring
      have hpos : 0 < (alpha_sleep - alpha_wake) * p.k_out * p.k34 ^ 2 := by
        have : 0 < alpha_sleep - alpha_wake := sub_pos.mpr hlt
        positivity
      linarith
    set kw := kEff (alpha_wake * p.k_out) (alpha_wake * p.k_in) p.k34
    set ks := kEff (alpha_sleep * p.k_out) (alpha_sleep * p.k_in) p.k34
    have hDw : 0 < p.k24 + p.k25 + kw := denom_pos hpw
    have hDs : 0 < p.k24 + p.k25 + ks := denom_pos hps
    have hx2_lt : steadyState (scaleGlymph p alpha_sleep) 1 <
        steadyState (scaleGlymph p alpha_wake) 1 := by
      rw [steadyState_1, steadyState_1]
      dsimp only [scaleGlymph]
      exact div_lt_div_of_pos_left hsyn hDw (by linarith)
    have hx4_lt : steadyState (scaleGlymph p alpha_wake) 3 <
        steadyState (scaleGlymph p alpha_sleep) 3 := by
      rw [steadyState_3, steadyState_3]
      dsimp only [scaleGlymph]
      have h1 : (p.k24 + kw) / p.k4e * (p.syn / (p.k24 + p.k25 + kw)) =
          (p.syn / p.k4e) * ((p.k24 + kw) / (p.k24 + p.k25 + kw)) := by ring
      have h2 : (p.k24 + ks) / p.k4e * (p.syn / (p.k24 + p.k25 + ks)) =
          (p.syn / p.k4e) * ((p.k24 + ks) / (p.k24 + p.k25 + ks)) := by ring
      rw [h1, h2]
      apply mul_lt_mul_of_pos_left _ (div_pos hsyn hk4e)
      rw [div_lt_div_iff₀ hDw hDs]
      nlinarith
    have hratio_lt :
        steadyState (scaleGlymph p alpha_wake) 3 / steadyState (scaleGlymph p alpha_wake) 1 <
        steadyState (scaleGlymph p alpha_sleep) 3 / steadyState (scaleGlymph p alpha_sleep) 1 := by
      rw [steadyState_ratio_eq (scaleGlymph p alpha_wake) hpw,
        steadyState_ratio_eq (scaleGlymph p alpha_sleep) hps]
      dsimp only [scaleGlymph]
      exact div_lt_div_of_pos_right (by linarith) hk4e
    refine ⟨hx4_lt, hx2_lt, hratio_lt, ?_⟩
    intro hkon_pos hkoff_pos
    rw [steadyState_5, steadyState_5]
    dsimp only [scaleGlymph]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hsyn hDw (by linarith))
      (div_pos hkon_pos hkoff_pos)

end BioProblems.Proofs.GlymphaticSixCompartment
