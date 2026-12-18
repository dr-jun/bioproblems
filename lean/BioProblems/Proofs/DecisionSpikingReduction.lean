import BioProblems.Statements.DecisionSpikingReduction
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Formal Proofs for Dimension Reduction and Dynamics of a Spiking Neural Network Model for Decision Making under Neuromodulation

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites analyzing and auditing
P. Eckhoff, K. Wong-Lin & P. Holmes (2011),
*Dimension Reduction and Dynamics of a Spiking Neural Network Model for Decision Making under
Neuromodulation*, *SIAM Journal on Applied Dynamical Systems* 10(1):148-188,
PMC3388156, PMID:22768006, DOI:10.1137/090770096:

1. `solution_synaptic_gating_invariance_and_qss`
2. `solution_fi_transfer_curves_and_erratum1`
3. `solution_neuromodulation_caseB_and_inhibition_threshold`
4. `solution_z2_symmetry_jacobian_and_pitchfork_ordering`
5. `solution_coherence_symmetry_breaking_and_reward_rate`
6. `solution_poisson_gaussian_noise_and_campbell_gap`
7. `solution_appendixC_caseA_audit_and_errata4_5`
-/

namespace BioProblems.DecisionSpikingReduction

noncomputable section

open Filter Topology

/-! ### Private Helper Lemmas -/

/-- For `g > 0` and `x != 0`, `1 - exp(-g * x)` is strictly nonzero with the same sign as `x`. -/
private lemma one_sub_exp_neg_ne_zero {g x : ℝ} (hg : 0 < g) (hx : x ≠ 0) :
    1 - Real.exp (-g * x) ≠ 0 := by
  intro h
  have heq : Real.exp (-g * x) = Real.exp 0 := by rw [Real.exp_zero]; linarith
  have harg : -g * x = 0 := Real.exp_injective heq
  rcases mul_eq_zero.mp harg with hg0 | hx0
  · linarith
  · exact hx hx0

/-- Strict positivity of `phiACCore g x` for all `g > 0` and `x in R`. -/
private lemma phiACCore_pos {g : ℝ} (hg : 0 < g) (x : ℝ) : 0 < phiACCore g x := by
  unfold phiACCore
  split_ifs with hx
  · positivity
  · rcases lt_or_gt_of_ne hx with hlt | hgt
    · have harg : 0 < -g * x := by nlinarith
      have hexp : 1 < Real.exp (-g * x) := Real.one_lt_exp_iff.mpr harg
      exact div_pos_of_neg_of_neg hlt (by linarith)
    · have harg : -g * x < 0 := by nlinarith
      have hexp : Real.exp (-g * x) < 1 := Real.exp_lt_one_iff.mpr harg
      exact div_pos hgt (by linarith)

/-- Below threshold (`x < 0`), `phiACCore g x < 1 / g`. -/
private lemma phiACCore_lt_inv_of_neg {g x : ℝ} (hg : 0 < g) (hx : x < 0) :
    phiACCore g x < 1 / g := by
  unfold phiACCore
  rw [if_neg (ne_of_lt hx)]
  have harg : 0 < -g * x := by nlinarith
  have h1 : (-g * x) + 1 < Real.exp (-g * x) := Real.add_one_lt_exp (ne_of_gt harg)
  have hden : 1 - Real.exp (-g * x) < 0 := by linarith
  rw [div_lt_iff_of_neg hden, div_mul_eq_mul_div, div_lt_iff₀ hg]
  nlinarith

/-- Above threshold (`x > 0`), `1 / g < phiACCore g x`. -/
private lemma inv_lt_phiACCore_of_pos {g x : ℝ} (hg : 0 < g) (hx : 0 < x) :
    1 / g < phiACCore g x := by
  unfold phiACCore
  rw [if_neg (ne_of_gt hx)]
  have harg : -g * x < 0 := by nlinarith
  have h1 : (-g * x) + 1 < Real.exp (-g * x) := Real.add_one_lt_exp (ne_of_lt harg)
  have hexp : Real.exp (-g * x) < 1 := Real.exp_lt_one_iff.mpr harg
  have hden : 0 < 1 - Real.exp (-g * x) := by linarith
  rw [div_lt_div_iff₀ hg hden]
  nlinarith

/-- Exact derivative of the smooth core `x / (1 - exp(-g * x))` for `x != 0`. -/
private lemma hasDerivAt_phiACCore_raw {g x : ℝ} (hg : 0 < g) (hx : x ≠ 0) :
    HasDerivAt (fun y => y / (1 - Real.exp (-g * y)))
      (((1 - Real.exp (-g * x)) - x * (g * Real.exp (-g * x))) / (1 - Real.exp (-g * x)) ^ 2) x := by
  have h1 : HasDerivAt (fun y => -g * y) (-g) x := by
    simpa using (hasDerivAt_id x).const_mul (-g)
  have h2 : HasDerivAt (fun y => Real.exp (-g * y)) (Real.exp (-g * x) * (-g)) x :=
    h1.exp
  have h3 : HasDerivAt (fun y => 1 - Real.exp (-g * y)) (0 - Real.exp (-g * x) * (-g)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub h2
  have hq := (hasDerivAt_id x).div h3 (one_sub_exp_neg_ne_zero hg hx)
  exact hq.congr_deriv (by simp; ring)

/-- The derivative of `x / (1 - exp(-g * x))` is strictly positive for all `x != 0`. -/
private lemma phiACCore_raw_deriv_pos {g x : ℝ} (hg : 0 < g) (hx : x ≠ 0) :
    0 < ((1 - Real.exp (-g * x)) - x * (g * Real.exp (-g * x))) / (1 - Real.exp (-g * x)) ^ 2 := by
  have hden : 0 < (1 - Real.exp (-g * x)) ^ 2 :=
    sq_pos_of_ne_zero (one_sub_exp_neg_ne_zero hg hx)
  have hgx : g * x ≠ 0 := mul_ne_zero (ne_of_gt hg) hx
  have hlt : g * x + 1 < Real.exp (g * x) := Real.add_one_lt_exp hgx
  have hexp_pos : 0 < Real.exp (-g * x) := Real.exp_pos _
  have hprod : Real.exp (g * x) * Real.exp (-g * x) = 1 := by
    rw [← Real.exp_add]
    simp
  have hnum : 0 < (1 - Real.exp (-g * x)) - x * (g * Real.exp (-g * x)) := by
    have hmul : (g * x + 1) * Real.exp (-g * x) < Real.exp (g * x) * Real.exp (-g * x) :=
      mul_lt_mul_of_pos_right hlt hexp_pos
    rw [hprod] at hmul
    linarith
  exact div_pos hnum hden

/-- Strict monotonicity of `phiACCore g` on all of `R` for `g > 0`. -/
private lemma phiACCore_strictMono {g : ℝ} (hg : 0 < g) : StrictMono (phiACCore g) := by
  have hmono_pos : StrictMonoOn (fun y => y / (1 - Real.exp (-g * y))) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · intro x hx
      exact (hasDerivAt_phiACCore_raw hg (ne_of_gt hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hasDerivAt_phiACCore_raw hg (ne_of_gt hx)).deriv]
      exact phiACCore_raw_deriv_pos hg (ne_of_gt hx)
  have hmono_neg : StrictMonoOn (fun y => y / (1 - Real.exp (-g * y))) (Set.Iio 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio 0) ?_ ?_
    · intro x hx
      exact (hasDerivAt_phiACCore_raw hg (ne_of_lt hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Iio] at hx
      rw [(hasDerivAt_phiACCore_raw hg (ne_of_lt hx)).deriv]
      exact phiACCore_raw_deriv_pos hg (ne_of_lt hx)
  intro x1 x2 h12
  rcases lt_trichotomy x1 0 with h1neg | rfl | h1pos
  · rcases lt_trichotomy x2 0 with h2neg | rfl | h2pos
    · simp only [phiACCore, if_neg (ne_of_lt h1neg), if_neg (ne_of_lt h2neg)]
      exact hmono_neg h1neg h2neg h12
    · calc
        phiACCore g x1 < 1 / g := phiACCore_lt_inv_of_neg hg h1neg
        _ = phiACCore g 0 := by simp [phiACCore]
    · calc
        phiACCore g x1 < 1 / g := phiACCore_lt_inv_of_neg hg h1neg
        _ < phiACCore g x2 := inv_lt_phiACCore_of_pos hg h2pos
  · calc
      phiACCore g 0 = 1 / g := by simp [phiACCore]
      _ < phiACCore g x2 := inv_lt_phiACCore_of_pos hg h12
  · have h2pos : 0 < x2 := lt_trans h1pos h12
    simp only [phiACCore, if_neg (ne_of_gt h1pos), if_neg (ne_of_gt h2pos)]
    exact hmono_pos h1pos h2pos h12

/-- Exact equivalence between the verbatim Eq. (24) form `phiEbDirect` and the harmonic-saturation
    form `phiSat` for all `I in R` whenever `phi_max > 0` and `g > 0`. -/
private lemma phiEbDirect_eq_phiSat {ϕ_0 ϕ_max c g I_th : ℝ}
    (hmax : 0 < ϕ_max) (hg : 0 < g) (I : ℝ) :
    phiEbDirect ϕ_0 ϕ_max c g I_th I = phiSat ϕ_0 ϕ_max c g I_th I := by
  unfold phiEbDirect phiSat phiAC phiACCore
  dsimp only
  set x := c * (I - I_th)
  split_ifs with hx
  · have h1 : g ≠ 0 := ne_of_gt hg
    have h2 : g * ϕ_max + 1 ≠ 0 := by positivity
    have h3 : ϕ_max + 1 / g ≠ 0 := by positivity
    field_simp
  · set e := 1 - Real.exp (-g * x)
    have hne : e ≠ 0 := one_sub_exp_neg_ne_zero hg hx
    have hpos_ac : 0 < x / e := by
      have hp := phiACCore_pos hg x
      unfold phiACCore at hp
      rwa [if_neg hx] at hp
    have hsum_pos : 0 < ϕ_max + x / e := by linarith
    have hm : ϕ_max ≠ 0 := ne_of_gt hmax
    have hs : ϕ_max + x / e ≠ 0 := ne_of_gt hsum_pos
    field_simp

/-- Exact derivative of `nmdaSteady T_NMDA γ_s` for `nu >= 0`. -/
private lemma hasDerivAt_nmdaSteady {T_NMDA γ_s ν : ℝ}
    (hT : 0 < T_NMDA) (hγ : 0 < γ_s) (hν : 0 ≤ ν) :
    HasDerivAt (nmdaSteady T_NMDA γ_s) (nmdaSteadyDeriv T_NMDA γ_s ν) ν := by
  have hden : 1000 + γ_s * ν * T_NMDA ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x => γ_s * x * T_NMDA) (γ_s * T_NMDA) ν := by
    have h1 : HasDerivAt (fun x => γ_s * x) γ_s ν := by
      simpa using (hasDerivAt_id ν).const_mul γ_s
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1.mul_const T_NMDA
  have hbot : HasDerivAt (fun x => 1000 + γ_s * x * T_NMDA) (0 + γ_s * T_NMDA) ν :=
    (hasDerivAt_const ν (1000 : ℝ)).add hnum
  have hq := hnum.div hbot hden
  exact hq.congr_deriv (by unfold nmdaSteadyDeriv; ring)

/-- Fundamental-Theorem-of-Calculus helper for `int_eps^1 (p * u^(p - 1)) du = 1 - eps^p`
    for all `0 < eps <= 1`. -/
private lemma integral_beta_monomial {p ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ u in ε..1, p * u ^ (p - 1) = 1 - ε ^ p := by
  have hderiv : ∀ u ∈ Set.uIcc ε 1, HasDerivAt (fun x => x ^ p) (p * u ^ (p - 1)) u := by
    intro u hu
    rw [Set.uIcc_of_le hε1] at hu
    have hu_pos : u ≠ 0 := ne_of_gt (lt_of_lt_of_le hε0 hu.1)
    exact Real.hasDerivAt_rpow_const (Or.inl hu_pos)
  have hint : IntervalIntegrable (fun u => p * u ^ (p - 1)) MeasureTheory.volume ε 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    rw [Set.uIcc_of_le hε1] at hu
    have hu_ne : u ≠ 0 := ne_of_gt (lt_of_lt_of_le hε0 hu.1)
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const u (p - 1) (Or.inl hu_ne))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.one_rpow]

/-- Exact limit `eps^p -> 0` as `eps -> 0+` for every `p > 0`. -/
private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ => ε ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun ε : ℝ => ε ^ p) 0 :=
    Real.continuousAt_rpow_const 0 p (Or.inr (le_of_lt hp))
  have ht : Tendsto (fun ε : ℝ => ε ^ p) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ p)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  rwa [Real.zero_rpow (ne_of_gt hp)] at ht

/-! ### Theorem 1: Synaptic Gating Invariance, NMDA Saturation & Published Erratum 3 -/

/-- **Theorem 1 (`solution_synaptic_gating_invariance_and_qss`)** — Eqs. (4)-(5), (16)-(19),
    (30)-(31), (38), (57):
    Proves Nagumo inward boundary invariance of `S_NMDA in [0, 1]` for both microscopic and
    population NMDA ODEs, exact steady-state saturation `psi(nu) in [0, 1)`, exact exponential
    relaxation decomposition `dS/dt = -(1/(T_NMDA (1 - psi(nu)))) (S - psi(nu))`, strict
    monotonicity and strict concavity of `psi(nu)` with exact `HasDerivAt`, fast AMPA/GABA
    quasi-steady states and timescale separation ratios (`50x` and `20x`), and **Published
    Erratum 3**: Eq. (57) prints `K_NMDA` missing the numerator factor `1000`, making it
    strictly `1000x` smaller than the true derivative `psi'(phi_{3,0})`. -/
theorem solution_synaptic_gating_invariance_and_qss :
    (∀ τ α x : ℝ, 0 < τ → 0 < α → 0 ≤ x →
      0 ≤ nmdaMicroRHS τ α x 0 ∧
      nmdaMicroRHS τ α x 1 < 0 ∧
      0 ≤ nmdaMicroSteady τ α x ∧
      nmdaMicroSteady τ α x < 1 ∧
      nmdaMicroRHS τ α x (nmdaMicroSteady τ α x) = 0) ∧
    (∀ T_NMDA γ_s ν : ℝ, 0 < T_NMDA → 0 < γ_s → 0 ≤ ν →
      0 ≤ nmdaPopRHS T_NMDA γ_s ν 0 ∧
      nmdaPopRHS T_NMDA γ_s ν 1 < 0 ∧
      0 ≤ nmdaSteady T_NMDA γ_s ν ∧
      nmdaSteady T_NMDA γ_s ν < 1 ∧
      nmdaPopRHS T_NMDA γ_s ν (nmdaSteady T_NMDA γ_s ν) = 0 ∧
      (∀ S : ℝ, nmdaPopRHS T_NMDA γ_s ν S =
        -(1 / (T_NMDA * (1 - nmdaSteady T_NMDA γ_s ν))) * (S - nmdaSteady T_NMDA γ_s ν)) ∧
      HasDerivAt (nmdaSteady T_NMDA γ_s) (nmdaSteadyDeriv T_NMDA γ_s ν) ν ∧
      0 < nmdaSteadyDeriv T_NMDA γ_s ν) ∧
    (∀ T_NMDA γ_s ν1 ν2 : ℝ, 0 < T_NMDA → 0 < γ_s → 0 ≤ ν1 → ν1 < ν2 →
      nmdaSteady T_NMDA γ_s ν1 < nmdaSteady T_NMDA γ_s ν2 ∧
      nmdaSteadyDeriv T_NMDA γ_s ν2 < nmdaSteadyDeriv T_NMDA γ_s ν1) ∧
    (∀ T_type ν : ℝ, 0 < T_type → 0 ≤ ν →
      0 ≤ fastSynapseRHS T_type ν 0 ∧
      fastSynapseRHS T_type ν (fastSynapseSteady T_type ν) = 0 ∧
      (∀ S : ℝ, fastSynapseRHS T_type ν S = -(1 / T_type) * (S - fastSynapseSteady T_type ν))) ∧
    (witnessEckhoffBase.T_NMDA / witnessEckhoffBase.T_AMPA = 50 ∧
      witnessEckhoffBase.T_NMDA / witnessEckhoffBase.T_GABA = 20) ∧
    (∀ T_NMDA γ_s ϕ30 : ℝ, 0 < T_NMDA → 0 < γ_s → 0 ≤ ϕ30 →
      nmdaSteadyDeriv T_NMDA γ_s ϕ30 = 1000 * kNMDAPrintedEq57 T_NMDA γ_s ϕ30 ∧
      kNMDAPrintedEq57 T_NMDA γ_s ϕ30 < nmdaSteadyDeriv T_NMDA γ_s ϕ30) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ α x hτ hα hx
    have hden : 0 < 1 + α * τ * x := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold nmdaMicroRHS; simp; positivity
    · unfold nmdaMicroRHS
      have hpos : 0 < 1 / τ := by positivity
      linarith
    · unfold nmdaMicroSteady; positivity
    · unfold nmdaMicroSteady
      rw [div_lt_one hden]
      linarith
    · unfold nmdaMicroRHS nmdaMicroSteady
      have hτ0 : τ ≠ 0 := ne_of_gt hτ
      have hd0 : 1 + α * τ * x ≠ 0 := ne_of_gt hden
      field_simp
      ring
  · intro T_NMDA γ_s ν hT hγ hν
    have hden : 0 < 1000 + γ_s * ν * T_NMDA := by positivity
    have hlt1 : nmdaSteady T_NMDA γ_s ν < 1 := by
      unfold nmdaSteady
      rw [div_lt_one hden]
      linarith
    refine ⟨?_, ?_, ?_, hlt1, ?_, ?_, hasDerivAt_nmdaSteady hT hγ hν, ?_⟩
    · unfold nmdaPopRHS; simp; positivity
    · unfold nmdaPopRHS
      have hpos : 0 < 1 / T_NMDA := by positivity
      linarith
    · unfold nmdaSteady; positivity
    · unfold nmdaPopRHS nmdaSteady
      have hT0 : T_NMDA ≠ 0 := ne_of_gt hT
      have hd0 : 1000 + γ_s * ν * T_NMDA ≠ 0 := ne_of_gt hden
      field_simp
      ring
    · intro S
      unfold nmdaPopRHS nmdaSteady
      have hT0 : T_NMDA ≠ 0 := ne_of_gt hT
      have hd0 : 1000 + γ_s * ν * T_NMDA ≠ 0 := ne_of_gt hden
      have h1s : 1 - γ_s * ν * T_NMDA / (1000 + γ_s * ν * T_NMDA) =
          1000 / (1000 + γ_s * ν * T_NMDA) := by
        field_simp
        ring
      rw [h1s]
      field_simp
      ring
    · unfold nmdaSteadyDeriv; positivity
  · intro T_NMDA γ_s ν1 ν2 hT hγ hν1 h12
    have hν2 : 0 ≤ ν2 := le_of_lt (lt_of_le_of_lt hν1 h12)
    have hd1 : 0 < 1000 + γ_s * ν1 * T_NMDA := by positivity
    have hd2 : 0 < 1000 + γ_s * ν2 * T_NMDA := by positivity
    constructor
    · unfold nmdaSteady
      rw [div_lt_div_iff₀ hd1 hd2]
      have hgt : 0 < 1000 * γ_s * T_NMDA * (ν2 - ν1) := by nlinarith [mul_pos hγ hT]
      linarith
    · unfold nmdaSteadyDeriv
      have hd1' : 0 < 1000 + γ_s * T_NMDA * ν1 := by positivity
      have hd2' : 0 < 1000 + γ_s * T_NMDA * ν2 := by positivity
      have hlt : 1000 + γ_s * T_NMDA * ν1 < 1000 + γ_s * T_NMDA * ν2 := by
        nlinarith [mul_pos hγ hT]
      have hsq : (1000 + γ_s * T_NMDA * ν1) ^ 2 < (1000 + γ_s * T_NMDA * ν2) ^ 2 := by
        nlinarith
      exact div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos hd1') hsq
  · intro T_type ν hT hν
    have hT0 : T_type ≠ 0 := ne_of_gt hT
    refine ⟨?_, ?_, ?_⟩
    · unfold fastSynapseRHS; simp; positivity
    · unfold fastSynapseRHS fastSynapseSteady; field_simp; ring
    · intro S; unfold fastSynapseRHS fastSynapseSteady; field_simp; ring
  · unfold witnessEckhoffBase; norm_num
  · intro T_NMDA γ_s ϕ30 hT hγ hϕ
    have hpos : 0 < kNMDAPrintedEq57 T_NMDA γ_s ϕ30 := by
      unfold kNMDAPrintedEq57; positivity
    have heq : nmdaSteadyDeriv T_NMDA γ_s ϕ30 = 1000 * kNMDAPrintedEq57 T_NMDA γ_s ϕ30 := by
      unfold nmdaSteadyDeriv kNMDAPrintedEq57; ring
    exact ⟨heq, by linarith⟩

/-! ### Theorem 2: Single-Neuron f-I Transfer Curves & Published Erratum 1 -/

/-- **Theorem 2 (`solution_fi_transfer_curves_and_erratum1`)** — Eqs. (22)-(26), (55), (59):
    Proves global positivity, strict monotonicity, and above-threshold linear lower bound for
    Abbott-Chance `phi_AC(I)`; exact harmonic-saturation equivalence `phiEbDirect = phiSat` for
    both `phi_{E,a}` and `phi_{E,b}`; strict uniform range `(phi_0, phi_0 + phi_max)` (`(1, 101)`
    Hz for `phi_{E,b}`, `(0, 500)` Hz for `phi_{E,a}`); strict global monotonicity and gain-
    compression derivative identity; and **Published Erratum 1**: Eqs. (25), (26), and (55)
    write a Heaviside step `phi_0 + c theta(I - I_th)` omitting `(I - I_th)`, disagreeing with
    the repaired threshold-linear ramp (Eq. 59) at every `I > I_th` except `I = I_th + 1` and
    exhibiting a 600 Hz step discontinuity at `I_{th,I} = 0.29 nA`. -/
theorem solution_fi_transfer_curves_and_erratum1 :
    (∀ c g I_th I : ℝ, 0 < c → 0 < g →
      0 < phiAC c g I_th I ∧
      phiAC c g I_th I_th = 1 / g ∧
      (I_th < I → c * (I - I_th) < phiAC c g I_th I)) ∧
    (∀ c g I_th I1 I2 : ℝ, 0 < c → 0 < g → I1 < I2 →
      phiAC c g I_th I1 < phiAC c g I_th I2) ∧
    (∀ ϕ_0 ϕ_max c g I_th I : ℝ, 0 < ϕ_max → 0 < c → 0 < g →
      phiEbDirect ϕ_0 ϕ_max c g I_th I = phiSat ϕ_0 ϕ_max c g I_th I ∧
      ϕ_0 < phiEbDirect ϕ_0 ϕ_max c g I_th I ∧
      phiEbDirect ϕ_0 ϕ_max c g I_th I < ϕ_0 + ϕ_max ∧
      phiEbDirect ϕ_0 ϕ_max c g I_th I_th = ϕ_0 + ϕ_max / (g * ϕ_max + 1)) ∧
    (∀ ϕ_0 ϕ_max c g I_th I1 I2 : ℝ, 0 < ϕ_max → 0 < c → 0 < g → I1 < I2 →
      phiEbDirect ϕ_0 ϕ_max c g I_th I1 < phiEbDirect ϕ_0 ϕ_max c g I_th I2) ∧
    (∀ I : ℝ,
      1 < phiEbDirect 1 100 352 1 (384 / 1000) I ∧
      phiEbDirect 1 100 352 1 (384 / 1000) I < 101 ∧
      0 < phiEaDirect (2 / 1000) 310 (16 / 100) (403 / 1000) I ∧
      phiEaDirect (2 / 1000) 310 (16 / 100) (403 / 1000) I < 500) ∧
    (∀ ϕ_0 c I_th I : ℝ, 0 < c → I_th < I →
      phiHeavisideLiteral ϕ_0 c I_th I - phiThresholdLinear ϕ_0 c I_th I =
        c * (1 - (I - I_th)) ∧
      (phiHeavisideLiteral ϕ_0 c I_th I = phiThresholdLinear ϕ_0 c I_th I ↔ I = I_th + 1)) ∧
    (phiHeavisideLiteral 3 600 (29 / 100) (30 / 100) = 603 ∧
      phiThresholdLinear 3 600 (29 / 100) (30 / 100) = 9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c g I_th I hc hg
    refine ⟨phiACCore_pos hg _, ?_, ?_⟩
    · simp [phiAC, phiACCore]
    · intro hgt
      have hx : 0 < c * (I - I_th) := mul_pos hc (sub_pos.mpr hgt)
      unfold phiAC phiACCore
      rw [if_neg (ne_of_gt hx)]
      have hexp_pos : 0 < Real.exp (-g * (c * (I - I_th))) := Real.exp_pos _
      have hexp_lt : Real.exp (-g * (c * (I - I_th))) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith)
      have hden : 0 < 1 - Real.exp (-g * (c * (I - I_th))) := by linarith
      rw [lt_div_iff₀ hden]
      nlinarith
  · intro c g I_th I1 I2 hc hg h12
    unfold phiAC
    exact phiACCore_strictMono hg (by nlinarith)
  · intro ϕ_0 ϕ_max c g I_th I hmax hc hg
    have heq := phiEbDirect_eq_phiSat (ϕ_0 := ϕ_0) (c := c) (I_th := I_th) hmax hg I
    have hac : 0 < phiAC c g I_th I := phiACCore_pos hg _
    have hsum : 0 < ϕ_max + phiAC c g I_th I := by linarith
    refine ⟨heq, ?_, ?_, ?_⟩
    · rw [heq]; unfold phiSat
      have hpos : 0 < ϕ_max * phiAC c g I_th I / (ϕ_max + phiAC c g I_th I) := by positivity
      linarith
    · rw [heq]; unfold phiSat
      have hlt : ϕ_max * phiAC c g I_th I / (ϕ_max + phiAC c g I_th I) < ϕ_max := by
        rw [div_lt_iff₀ hsum]
        nlinarith
      linarith
    · unfold phiEbDirect; simp
  · intro ϕ_0 ϕ_max c g I_th I1 I2 hmax hc hg h12
    rw [phiEbDirect_eq_phiSat hmax hg I1, phiEbDirect_eq_phiSat hmax hg I2]
    unfold phiSat
    have ha1 : 0 < phiAC c g I_th I1 := phiACCore_pos hg _
    have ha2 : 0 < phiAC c g I_th I2 := phiACCore_pos hg _
    have halt : phiAC c g I_th I1 < phiAC c g I_th I2 :=
      phiACCore_strictMono hg (by nlinarith)
    have hd1 : 0 < ϕ_max + phiAC c g I_th I1 := by linarith
    have hd2 : 0 < ϕ_max + phiAC c g I_th I2 := by linarith
    have hfrac : ϕ_max * phiAC c g I_th I1 / (ϕ_max + phiAC c g I_th I1) <
        ϕ_max * phiAC c g I_th I2 / (ϕ_max + phiAC c g I_th I2) := by
      rw [div_lt_div_iff₀ hd1 hd2]
      nlinarith [sq_pos_of_pos hmax]
    linarith
  · intro I
    have he1 := phiEbDirect_eq_phiSat (ϕ_0 := 1) (ϕ_max := 100) (c := 352) (g := 1)
      (I_th := 384 / 1000) (by norm_num) (by norm_num) I
    have ha1 : 0 < phiAC 352 1 (384 / 1000) I := phiACCore_pos (by norm_num) _
    have he2 : phiEaDirect (2 / 1000) 310 (16 / 100) (403 / 1000) I =
        phiSat 0 500 310 (16 / 100) (403 / 1000) I := by
      unfold phiEaDirect
      have h500 : (1 : ℝ) / (2 / 1000) = 500 := by norm_num
      rw [h500]
      exact phiEbDirect_eq_phiSat (by norm_num) (by norm_num) I
    have ha2 : 0 < phiAC 310 (16 / 100) (403 / 1000) I := phiACCore_pos (by norm_num) _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [he1]; unfold phiSat
      have hp : 0 < 100 * phiAC 352 1 (384 / 1000) I / (100 + phiAC 352 1 (384 / 1000) I) := by
        positivity
      linarith
    · rw [he1]; unfold phiSat
      have hlt : 100 * phiAC 352 1 (384 / 1000) I / (100 + phiAC 352 1 (384 / 1000) I) < 100 := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    · rw [he2]; unfold phiSat; positivity
    · rw [he2]; unfold phiSat
      have hlt : 500 * phiAC 310 (16 / 100) (403 / 1000) I /
          (500 + phiAC 310 (16 / 100) (403 / 1000) I) < 500 := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
  · intro ϕ_0 c I_th I hc hgt
    have hmax : max (I - I_th) 0 = I - I_th := max_eq_left (le_of_lt (sub_pos.mpr hgt))
    unfold phiHeavisideLiteral phiThresholdLinear
    rw [if_pos hgt, hmax]
    constructor
    · ring
    · constructor
      · intro heq
        have h0 : c * (1 - (I - I_th)) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with hc0 | h1
        · linarith
        · linarith
      · intro hI; subst hI; ring
  · constructor
    · unfold phiHeavisideLiteral; norm_num
    · unfold phiThresholdLinear; norm_num

/-! ### Theorem 3: Neuromodulation, Case (B) Pooled-Inhibition Saturation & Mutual-Inhibition Threshold -/

/-- **Theorem 3 (`solution_neuromodulation_caseB_and_inhibition_threshold`)** — Eqs. (39)-(41),
    (88)-(91), Appendix A:
    Proves that in the Case (B) reduction (region of good decision performance):
    1. `Gamma_I(gamma_I) = 1 + gamma_I K_I >= 1 > 0` for all `gamma_I >= 0` (no singular locus);
    2. Exact pooled-inhibition saturation identity:
       `alpha_{1c}(gamma_E, gamma_I) = -gamma_E * N_1 * J_{NMDA,I}^0 * rho_GABA * (gamma_I K_I / (1 + gamma_I K_I))`
       (and analogously for `beta_{1c}`), strictly bounded above in magnitude by
       `gamma_E * N_1 * J_{NMDA,I}^0 * rho_GABA` and strictly decreasing (more inhibitory) in `gamma_I`;
    3. **Antisymmetric Cancellation Invariance**: `alpha_- = alpha_1 - alpha_2` and
       `beta_- = beta_1 - beta_2` are strictly positive and completely independent of `gamma_I`;
    4. **Sharp Mutual-Inhibition Threshold Theorem**: for `rho_GABA * J_{NMDA,I}^0 > omega_- * J_{NMDA,p}^0`,
       effective cross-population mutual inhibition `alpha_2(gamma_E, gamma_I) < 0` holds if and
       only if `gamma_I > gamma_I*` (independent of `gamma_E > 0`);
    5. **Unconditional Self-Excitation**: for `omega_+ * J_{NMDA,p}^0 > rho_GABA * J_{NMDA,I}^0`,
       `alpha_1(gamma_E, gamma_I) > 0` holds for every `gamma_E > 0` and every `gamma_I >= 0`;
    6. Exact numerical bounds on the published `witnessEckhoffBase` parameters (`0.208 < gamma_I* < 0.210`). -/
theorem solution_neuromodulation_caseB_and_inhibition_threshold :
    (∀ (P : CorticalNetworkBase) (γ_E γ_I : ℝ), 0 < γ_E → 0 ≤ γ_I →
      1 ≤ GammaI P γ_I ∧
      alpha1c P γ_E γ_I =
        -(γ_E * P.N1 * P.J_NI0 * P.ρ_GABA * (γ_I * K_I P / (1 + γ_I * K_I P))) ∧
      beta1c P γ_E γ_I =
        -(γ_E * P.N1 * P.J_AI0 * (P.T_AMPA / 1000) * P.ρ_GABA *
          (γ_I * K_I P / (1 + γ_I * K_I P))) ∧
      -(γ_E * P.N1 * P.J_NI0 * P.ρ_GABA) < alpha1c P γ_E γ_I ∧
      alpha1c P γ_E γ_I ≤ 0) ∧
    (∀ (P : CorticalNetworkBase) (γ_E γ_I : ℝ), 0 < γ_E →
      alpha1 P γ_E γ_I - alpha2 P γ_E γ_I = γ_E * P.N1 * (P.ω_plus - P.ω_minus) * P.J_Np0 ∧
      0 < alpha1 P γ_E γ_I - alpha2 P γ_E γ_I ∧
      beta1 P γ_E γ_I - beta2 P γ_E γ_I =
        γ_E * P.N1 * (P.ω_plus - P.ω_minus) * P.J_Ap0 * (P.T_AMPA / 1000) ∧
      0 < beta1 P γ_E γ_I - beta2 P γ_E γ_I) ∧
    (∀ (P : CorticalNetworkBase) (γ_E γ_I1 γ_I2 : ℝ),
      0 < γ_E → 0 ≤ γ_I1 → γ_I1 < γ_I2 →
      alpha1c P γ_E γ_I2 < alpha1c P γ_E γ_I1 ∧
      alpha2 P γ_E γ_I2 < alpha2 P γ_E γ_I1) ∧
    (∀ (P : CorticalNetworkBase) (γ_E γ_I : ℝ),
      0 < γ_E → 0 ≤ γ_I →
      P.ω_minus * P.J_Np0 < P.ρ_GABA * P.J_NI0 →
      (alpha2 P γ_E γ_I < 0 ↔ gammaICritNMDA P < γ_I)) ∧
    (∀ (P : CorticalNetworkBase) (γ_E γ_I : ℝ),
      0 < γ_E → 0 ≤ γ_I →
      P.ρ_GABA * P.J_NI0 < P.ω_plus * P.J_Np0 →
      0 < alpha1 P γ_E γ_I) ∧
    (208 / 1000 < gammaICritNMDA witnessEckhoffBase ∧
      gammaICritNMDA witnessEckhoffBase < 210 / 1000 ∧
      (∀ γ_E γ_I : ℝ, 0 < γ_E → 0 ≤ γ_I → 0 < alpha1 witnessEckhoffBase γ_E γ_I)) := by
  have hKI_pos : ∀ P : CorticalNetworkBase, 0 < K_I P := by
    intro P
    unfold K_I
    have := P.hc_I; have := P.hNI; have := P.hJ_GI_abs0; have := P.hT_GABA
    positivity
  have halpha1c_eq : ∀ (P : CorticalNetworkBase) (γ_E γ_I : ℝ),
      alpha1c P γ_E γ_I =
        -(γ_E * P.N1 * P.J_NI0 * P.ρ_GABA * (γ_I * K_I P / (1 + γ_I * K_I P))) := by
    intro P γ_E γ_I
    unfold alpha1c GammaI K_I
    ring
  have hbeta1c_eq : ∀ (P : CorticalNetworkBase) (γ_E γ_I : ℝ),
      beta1c P γ_E γ_I =
        -(γ_E * P.N1 * P.J_AI0 * (P.T_AMPA / 1000) * P.ρ_GABA *
          (γ_I * K_I P / (1 + γ_I * K_I P))) := by
    intro P γ_E γ_I
    unfold beta1c GammaI K_I
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P γ_E γ_I hE hI
    have hK := hKI_pos P
    have hG : 1 ≤ GammaI P γ_I := by unfold GammaI; nlinarith
    have hden : 0 < 1 + γ_I * K_I P := by linarith [show GammaI P γ_I = 1 + γ_I * K_I P from rfl]
    have hfrac_lt : γ_I * K_I P / (1 + γ_I * K_I P) < 1 := by
      rw [div_lt_one hden]; linarith
    have hfrac_nonneg : 0 ≤ γ_I * K_I P / (1 + γ_I * K_I P) := by positivity
    have hscale : 0 < γ_E * P.N1 * P.J_NI0 * P.ρ_GABA := by
      have := P.hN1; have := P.hJ_NI0; have := P.hρ_GABA; positivity
    refine ⟨hG, halpha1c_eq P γ_E γ_I, hbeta1c_eq P γ_E γ_I, ?_, ?_⟩
    · rw [halpha1c_eq]
      nlinarith
    · rw [halpha1c_eq]
      nlinarith
  · intro P γ_E γ_I hE
    have h1 : alpha1 P γ_E γ_I - alpha2 P γ_E γ_I =
        γ_E * P.N1 * (P.ω_plus - P.ω_minus) * P.J_Np0 := by
      unfold alpha1 alpha2; ring
    have h2 : beta1 P γ_E γ_I - beta2 P γ_E γ_I =
        γ_E * P.N1 * (P.ω_plus - P.ω_minus) * P.J_Ap0 * (P.T_AMPA / 1000) := by
      unfold beta1 beta2; ring
    have hω : 0 < P.ω_plus - P.ω_minus := sub_pos.mpr P.hω_order
    have := P.hN1; have := P.hJ_Np0; have := P.hJ_Ap0; have := P.hT_AMPA
    exact ⟨h1, by rw [h1]; positivity, h2, by rw [h2]; positivity⟩
  · intro P γ_E γ_I1 γ_I2 hE hI1 h12
    have hK := hKI_pos P
    have hI2 : 0 ≤ γ_I2 := le_of_lt (lt_of_le_of_lt hI1 h12)
    have hd1 : 0 < 1 + γ_I1 * K_I P := by nlinarith
    have hd2 : 0 < 1 + γ_I2 * K_I P := by nlinarith
    have hfrac : γ_I1 * K_I P / (1 + γ_I1 * K_I P) < γ_I2 * K_I P / (1 + γ_I2 * K_I P) := by
      rw [div_lt_div_iff₀ hd1 hd2]
      nlinarith
    have hscale : 0 < γ_E * P.N1 * P.J_NI0 * P.ρ_GABA := by
      have := P.hN1; have := P.hJ_NI0; have := P.hρ_GABA; positivity
    have ha1c : alpha1c P γ_E γ_I2 < alpha1c P γ_E γ_I1 := by
      rw [halpha1c_eq, halpha1c_eq]
      nlinarith
    exact ⟨ha1c, by unfold alpha2; linarith⟩
  · intro P γ_E γ_I hE hI hgap
    have hK := hKI_pos P
    have hden : 0 < 1 + γ_I * K_I P := by nlinarith
    have hdiff : 0 < P.ρ_GABA * P.J_NI0 - P.ω_minus * P.J_Np0 := sub_pos.mpr hgap
    have hEN1 : 0 < γ_E * P.N1 := mul_pos hE P.hN1
    have hrewrite : alpha2 P γ_E γ_I =
        γ_E * P.N1 * (P.ω_minus * P.J_Np0 -
          γ_I * K_I P * (P.ρ_GABA * P.J_NI0 - P.ω_minus * P.J_Np0)) / (1 + γ_I * K_I P) := by
      unfold alpha2
      rw [halpha1c_eq]
      have hd0 : 1 + γ_I * K_I P ≠ 0 := ne_of_gt hden
      field_simp
      ring
    rw [hrewrite, div_lt_iff₀ hden, zero_mul]
    have h1 : γ_E * P.N1 * (P.ω_minus * P.J_Np0 -
        γ_I * K_I P * (P.ρ_GABA * P.J_NI0 - P.ω_minus * P.J_Np0)) < 0 ↔
        P.ω_minus * P.J_Np0 < γ_I * (K_I P * (P.ρ_GABA * P.J_NI0 - P.ω_minus * P.J_Np0)) := by
      constructor
      · intro hlt
        have hneg : P.ω_minus * P.J_Np0 -
            γ_I * K_I P * (P.ρ_GABA * P.J_NI0 - P.ω_minus * P.J_Np0) < 0 := by
          nlinarith
        linarith
      · intro hgt
        nlinarith
    rw [h1]
    unfold gammaICritNMDA
    have hkd : 0 < K_I P * (P.ρ_GABA * P.J_NI0 - P.ω_minus * P.J_Np0) := mul_pos hK hdiff
    rw [div_lt_iff₀ hkd]
  · intro P γ_E γ_I hE hI hdom
    have hK := hKI_pos P
    have hden : 0 < 1 + γ_I * K_I P := by nlinarith
    have hfrac : γ_I * K_I P / (1 + γ_I * K_I P) < 1 := by
      rw [div_lt_one hden]; linarith
    have hEN1 : 0 < γ_E * P.N1 := mul_pos hE P.hN1
    unfold alpha1
    rw [halpha1c_eq]
    have hpos_r : 0 < P.ρ_GABA * P.J_NI0 := mul_pos P.hρ_GABA P.hJ_NI0
    have hlt1 : P.ρ_GABA * P.J_NI0 * (γ_I * K_I P / (1 + γ_I * K_I P)) < P.ρ_GABA * P.J_NI0 := by
      nlinarith
    have hlt2 : P.ρ_GABA * P.J_NI0 * (γ_I * K_I P / (1 + γ_I * K_I P)) < P.ω_plus * P.J_Np0 :=
      lt_trans hlt1 hdom
    nlinarith
  · refine ⟨?_, ?_, ?_⟩
    · unfold gammaICritNMDA K_I witnessEckhoffBase; norm_num
    · unfold gammaICritNMDA K_I witnessEckhoffBase; norm_num
    · intro γ_E γ_I hE hI
      have hK := hKI_pos witnessEckhoffBase
      have hden : 0 < 1 + γ_I * K_I witnessEckhoffBase := by nlinarith
      have hfrac : γ_I * K_I witnessEckhoffBase / (1 + γ_I * K_I witnessEckhoffBase) < 1 := by
        rw [div_lt_one hden]; linarith
      unfold alpha1
      rw [halpha1c_eq]
      have hdom : witnessEckhoffBase.ρ_GABA * witnessEckhoffBase.J_NI0 <
          witnessEckhoffBase.ω_plus * witnessEckhoffBase.J_Np0 := by
        unfold witnessEckhoffBase; norm_num
      have hpos_r : 0 < witnessEckhoffBase.ρ_GABA * witnessEckhoffBase.J_NI0 := by
        unfold witnessEckhoffBase; norm_num
      have hEN1 : 0 < γ_E * witnessEckhoffBase.N1 := mul_pos hE witnessEckhoffBase.hN1
      have hlt1 : witnessEckhoffBase.ρ_GABA * witnessEckhoffBase.J_NI0 *
          (γ_I * K_I witnessEckhoffBase / (1 + γ_I * K_I witnessEckhoffBase)) <
          witnessEckhoffBase.ρ_GABA * witnessEckhoffBase.J_NI0 := by nlinarith
      have hlt2 : witnessEckhoffBase.ρ_GABA * witnessEckhoffBase.J_NI0 *
          (γ_I * K_I witnessEckhoffBase / (1 + γ_I * K_I witnessEckhoffBase)) <
          witnessEckhoffBase.ω_plus * witnessEckhoffBase.J_Np0 := lt_trans hlt1 hdom
      nlinarith

/-! ### Theorem 4: Z_2 Symmetry, Exact 4x4 Jacobian Block-Diagonalization & Pitchfork Ordering -/

/-- **Theorem 4 (`solution_z2_symmetry_jacobian_and_pitchfork_ordering`)** — Eqs. (30)-(35),
    Sections 3.5, 4.2.2-4.2.3:
    Proves:
    1. Exact `Z_2` population-exchange equivariance of the 4D two-population vector field under
       symmetric inputs (`I_c1 = I_c2`) and strict invariance of the undecided diagonal
       `{S_1 = S_2, nu_1 = nu_2}`;
    2. Exact `4x4` matrix similarity block-diagonalization
       `P^{-1} * J * P = blockDiag4(J_+, J_-)` separating the symmetric (`+`) and antisymmetric
       (`-`, winner-take-all decision) modes;
    3. Exact mode determinant/trace identities at a symmetric NMDA equilibrium
       (`r_S = 1 / (T_NMDA (1 - S*))`, `q_S / r_S = psi'(nu*)`), proving no antisymmetric Hopf
       bifurcation whenever `kappa * beta_- < 1` and exact pitchfork threshold
       `kappa * (beta_- + psi'(nu*) * alpha_-) = 1`;
    4. **Exact 2D Slow-Manifold Bifurcation Equivalence**: `lambda_m^(2D) = -(T_pop2 / (1 - kappa * beta_m)) * det(J_m)`,
       guaranteeing identical sign and bifurcation loci between the 4D system and its 2D `(S_1, S_2)`
       phase-plane projection whenever `1 - kappa * beta_m > 0`;
    5. **Bifurcation Ordering Theorem**: exact identity
       `det(J_+) - det(J_-) = -(2 * r_S * kappa / T_pop2) * (beta_2 + psi'(nu*) * alpha_2)`,
       proving that mutual inhibition (`alpha_2 < 0, beta_2 <= 0`) forces pitchfork symmetry
       breaking (`det(J_-) < det(J_+)`) strictly before any symmetric saddle-node fold, while
       inhibition failure (`alpha_2 > 0, beta_2 >= 0`) reverses the ordering (`det(J_+) < det(J_-)`). -/
theorem solution_z2_symmetry_jacobian_and_pitchfork_ordering :
    (∀ (Q : TwoPopParams) (ϕ : ℝ → ℝ) (x : Fin 4 → ℝ),
      Q.I_c1 = Q.I_c2 →
      twoPopRHS Q ϕ (swapPop x) = swapPop (twoPopRHS Q ϕ x) ∧
      (x 0 = x 1 → x 2 = x 3 →
        twoPopRHS Q ϕ x 0 = twoPopRHS Q ϕ x 1 ∧
        twoPopRHS Q ϕ x 2 = twoPopRHS Q ϕ x 3)) ∧
    (symAntisymBasisInv * symAntisymBasis = (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      symAntisymBasis * symAntisymBasisInv = (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
    (∀ α1 α2 β1 β2 T_pop2 rS qS κ : ℝ,
      symAntisymBasisInv * twoPopJacobianSym α1 α2 β1 β2 T_pop2 rS qS κ * symAntisymBasis =
        blockDiag4
          (modeBlock2x2 (α1 + α2) (β1 + β2) T_pop2 rS qS κ)
          (modeBlock2x2 (α1 - α2) (β1 - β2) T_pop2 rS qS κ)) ∧
    (∀ T_NMDA γ_s ν T_pop2 α_m β_m κ : ℝ,
      0 < T_NMDA → 0 < γ_s → 0 ≤ ν → 0 < T_pop2 →
      let S := nmdaSteady T_NMDA γ_s ν
      let rS := 1 / T_NMDA + γ_s * ν / 1000
      let qS := γ_s * (1 - S) / 1000
      let dpsi := nmdaSteadyDeriv T_NMDA γ_s ν
      rS = 1 / (T_NMDA * (1 - S)) ∧
      qS / rS = dpsi ∧
      modeDet α_m β_m T_pop2 rS qS κ =
        (rS / T_pop2) * (1 - κ * (β_m + dpsi * α_m)) ∧
      (κ * β_m < 1 →
        modeTrace β_m T_pop2 rS κ < 0 ∧
        (0 < modeDet α_m β_m T_pop2 rS qS κ ↔ κ * (β_m + dpsi * α_m) < 1) ∧
        slowEigenvalue2D α_m β_m rS qS κ =
          -(T_pop2 / (1 - κ * β_m)) * modeDet α_m β_m T_pop2 rS qS κ ∧
        (slowEigenvalue2D α_m β_m rS qS κ < 0 ↔ 0 < modeDet α_m β_m T_pop2 rS qS κ))) ∧
    (∀ T_NMDA γ_s ν T_pop2 α1 α2 β1 β2 κ : ℝ,
      0 < T_NMDA → 0 < γ_s → 0 ≤ ν → 0 < T_pop2 → 0 < κ →
      let S := nmdaSteady T_NMDA γ_s ν
      let rS := 1 / T_NMDA + γ_s * ν / 1000
      let qS := γ_s * (1 - S) / 1000
      let dpsi := nmdaSteadyDeriv T_NMDA γ_s ν
      modeDet (α1 + α2) (β1 + β2) T_pop2 rS qS κ -
        modeDet (α1 - α2) (β1 - β2) T_pop2 rS qS κ =
        -(2 * rS * κ / T_pop2) * (β2 + dpsi * α2) ∧
      (α2 < 0 → β2 ≤ 0 →
        modeDet (α1 - α2) (β1 - β2) T_pop2 rS qS κ <
        modeDet (α1 + α2) (β1 + β2) T_pop2 rS qS κ) ∧
      (0 < α2 → 0 ≤ β2 →
        modeDet (α1 + α2) (β1 + β2) T_pop2 rS qS κ <
        modeDet (α1 - α2) (β1 - β2) T_pop2 rS qS κ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q ϕ x hIc
    constructor
    · ext i
      fin_cases i
      · simp [twoPopRHS, swapPop]
      · simp [twoPopRHS, swapPop]
      · have hi : iSyn1 Q (x 1) (x 0) (x 3) (x 2) = iSyn2 Q (x 0) (x 1) (x 2) (x 3) := by
          unfold iSyn1 iSyn2; rw [hIc]; ring
        simp [twoPopRHS, swapPop, hi]
      · have hi : iSyn2 Q (x 1) (x 0) (x 3) (x 2) = iSyn1 Q (x 0) (x 1) (x 2) (x 3) := by
          unfold iSyn1 iSyn2; rw [hIc]; ring
        simp [twoPopRHS, swapPop, hi]
    · intro hS hν
      constructor
      · simp [twoPopRHS, hS, hν]
      · have hi : iSyn1 Q (x 0) (x 1) (x 3) (x 3) = iSyn2 Q (x 0) (x 1) (x 3) (x 3) := by
          unfold iSyn1 iSyn2; rw [hIc, hS]; ring
        simp [twoPopRHS, hν, hi]
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, symAntisymBasisInv, symAntisymBasis, Fin.sum_univ_four] <;>
        norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, symAntisymBasisInv, symAntisymBasis, Fin.sum_univ_four] <;>
        norm_num
  · intro α1 α2 β1 β2 T_pop2 rS qS κ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, symAntisymBasisInv, twoPopJacobianSym, symAntisymBasis,
        blockDiag4, modeBlock2x2, Fin.sum_univ_four] <;>
      ring
  · intro T_NMDA γ_s ν T_pop2 α_m β_m κ hT hγ hν hTp
    dsimp only
    have hden : 0 < 1000 + γ_s * ν * T_NMDA := by positivity
    have hT0 : T_NMDA ≠ 0 := ne_of_gt hT
    have hd0 : 1000 + γ_s * ν * T_NMDA ≠ 0 := ne_of_gt hden
    have hTp0 : T_pop2 ≠ 0 := ne_of_gt hTp
    have hrS_pos : 0 < 1 / T_NMDA + γ_s * ν / 1000 := by positivity
    have hrS_eq : 1 / T_NMDA + γ_s * ν / 1000 =
        1 / (T_NMDA * (1 - nmdaSteady T_NMDA γ_s ν)) := by
      unfold nmdaSteady
      have h1s : 1 - γ_s * ν * T_NMDA / (1000 + γ_s * ν * T_NMDA) =
          1000 / (1000 + γ_s * ν * T_NMDA) := by
        field_simp; ring
      rw [h1s]
      field_simp
    have hq_div_r : (γ_s * (1 - nmdaSteady T_NMDA γ_s ν) / 1000) /
        (1 / T_NMDA + γ_s * ν / 1000) = nmdaSteadyDeriv T_NMDA γ_s ν := by
      unfold nmdaSteady nmdaSteadyDeriv
      have h1s : 1 - γ_s * ν * T_NMDA / (1000 + γ_s * ν * T_NMDA) =
          1000 / (1000 + γ_s * ν * T_NMDA) := by
        field_simp; ring
      rw [h1s]
      have hden_r : 1 / T_NMDA + γ_s * ν / 1000 = (1000 + γ_s * ν * T_NMDA) / (1000 * T_NMDA) := by
        field_simp
      rw [hden_r]
      field_simp
    have hdet_eq : modeDet α_m β_m T_pop2 (1 / T_NMDA + γ_s * ν / 1000)
        (γ_s * (1 - nmdaSteady T_NMDA γ_s ν) / 1000) κ =
        ((1 / T_NMDA + γ_s * ν / 1000) / T_pop2) *
          (1 - κ * (β_m + nmdaSteadyDeriv T_NMDA γ_s ν * α_m)) := by
      have hq_eq : γ_s * (1 - nmdaSteady T_NMDA γ_s ν) / 1000 =
          nmdaSteadyDeriv T_NMDA γ_s ν * (1 / T_NMDA + γ_s * ν / 1000) := by
        rw [← hq_div_r]
        have hr0 : 1 / T_NMDA + γ_s * ν / 1000 ≠ 0 := ne_of_gt hrS_pos
        field_simp
      unfold modeDet
      rw [hq_eq]
      ring
    refine ⟨hrS_eq, hq_div_r, hdet_eq, ?_⟩
    intro hkb
    have h1kb : 0 < 1 - κ * β_m := sub_pos.mpr hkb
    have h1kb0 : 1 - κ * β_m ≠ 0 := ne_of_gt h1kb
    have htr : modeTrace β_m T_pop2 (1 / T_NMDA + γ_s * ν / 1000) κ < 0 := by
      unfold modeTrace
      have h2 : (κ * β_m - 1) / T_pop2 < 0 := div_neg_of_neg_of_pos (by linarith) hTp
      linarith
    have hdet_iff : 0 < modeDet α_m β_m T_pop2 (1 / T_NMDA + γ_s * ν / 1000)
        (γ_s * (1 - nmdaSteady T_NMDA γ_s ν) / 1000) κ ↔
        κ * (β_m + nmdaSteadyDeriv T_NMDA γ_s ν * α_m) < 1 := by
      rw [hdet_eq]
      have hfac : 0 < (1 / T_NMDA + γ_s * ν / 1000) / T_pop2 := div_pos hrS_pos hTp
      constructor
      · intro hpos
        have h1 : 0 < 1 - κ * (β_m + nmdaSteadyDeriv T_NMDA γ_s ν * α_m) := by nlinarith
        linarith
      · intro hlt
        exact mul_pos hfac (sub_pos.mpr hlt)
    have h2d : slowEigenvalue2D α_m β_m (1 / T_NMDA + γ_s * ν / 1000)
        (γ_s * (1 - nmdaSteady T_NMDA γ_s ν) / 1000) κ =
        -(T_pop2 / (1 - κ * β_m)) * modeDet α_m β_m T_pop2 (1 / T_NMDA + γ_s * ν / 1000)
          (γ_s * (1 - nmdaSteady T_NMDA γ_s ν) / 1000) κ := by
      unfold slowEigenvalue2D modeDet
      field_simp
      ring
    have h2d_iff : slowEigenvalue2D α_m β_m (1 / T_NMDA + γ_s * ν / 1000)
        (γ_s * (1 - nmdaSteady T_NMDA γ_s ν) / 1000) κ < 0 ↔
        0 < modeDet α_m β_m T_pop2 (1 / T_NMDA + γ_s * ν / 1000)
          (γ_s * (1 - nmdaSteady T_NMDA γ_s ν) / 1000) κ := by
      rw [h2d]
      have hfac : 0 < T_pop2 / (1 - κ * β_m) := div_pos hTp h1kb
      constructor <;> intro h <;> nlinarith
    exact ⟨htr, hdet_iff, h2d, h2d_iff⟩
  · intro T_NMDA γ_s ν T_pop2 α1 α2 β1 β2 κ hT hγ hν hTp hκ
    dsimp only
    have hrS_pos : 0 < 1 / T_NMDA + γ_s * ν / 1000 := by positivity
    have hdpsi_pos : 0 < nmdaSteadyDeriv T_NMDA γ_s ν := by
      unfold nmdaSteadyDeriv; positivity
    have hq_eq : γ_s * (1 - nmdaSteady T_NMDA γ_s ν) / 1000 =
        nmdaSteadyDeriv T_NMDA γ_s ν * (1 / T_NMDA + γ_s * ν / 1000) := by
      have hden : 0 < 1000 + γ_s * ν * T_NMDA := by positivity
      have hT0 : T_NMDA ≠ 0 := ne_of_gt hT
      have hd0 : 1000 + γ_s * ν * T_NMDA ≠ 0 := ne_of_gt hden
      unfold nmdaSteady nmdaSteadyDeriv
      field_simp
      ring
    have hdiff : modeDet (α1 + α2) (β1 + β2) T_pop2 (1 / T_NMDA + γ_s * ν / 1000)
        (γ_s * (1 - nmdaSteady T_NMDA γ_s ν) / 1000) κ -
        modeDet (α1 - α2) (β1 - β2) T_pop2 (1 / T_NMDA + γ_s * ν / 1000)
        (γ_s * (1 - nmdaSteady T_NMDA γ_s ν) / 1000) κ =
        -(2 * (1 / T_NMDA + γ_s * ν / 1000) * κ / T_pop2) *
          (β2 + nmdaSteadyDeriv T_NMDA γ_s ν * α2) := by
      unfold modeDet
      rw [hq_eq]
      ring
    have hfac : 0 < 2 * (1 / T_NMDA + γ_s * ν / 1000) * κ / T_pop2 := by positivity
    refine ⟨hdiff, ?_, ?_⟩
    · intro hα2 hβ2
      have hneg : β2 + nmdaSteadyDeriv T_NMDA γ_s ν * α2 < 0 := by nlinarith
      nlinarith
    · intro hα2 hβ2
      have hpos : 0 < β2 + nmdaSteadyDeriv T_NMDA γ_s ν * α2 := by nlinarith
      nlinarith

/-! ### Theorem 5: Coherence Symmetry Breaking, Published Erratum 2 & Speed-Accuracy Tradeoff -/

/-- **Theorem 5 (`solution_coherence_symmetry_breaking_and_reward_rate`)** — Eqs. (1), (30)-(35),
    (37), (40), (85), Section 5:
    Proves:
    1. Nonzero positive coherence `E > 0` strictly breaks `Z_2` symmetry on the undecided diagonal
       `{S_1 = S_2, nu_1 = nu_2}`: `d(S_1 - S_2)/dt = 0` while `d(nu_1 - nu_2)/dt > 0` strictly
       for the empirical transfer curve `phi_{E,b}`, immediately pushing trajectories into the
       correct-choice half-space `{nu_1 > nu_2}`;
    2. Exact linear scaling of the 1D reduced drift rate with stimulus coherence `E` and
       excitatory neuromodulatory gain `gamma_E`;
    3. **Published Erratum 2**: verbatim Eqs. (40) & (85) write `1 +- E/100` for fractional
       `E in [0, 1]`, shrinking stimulus bias `I_{stim,1} - I_{stim,2}` by an exact factor of `100`
       compared to Eq. (37), while Section 3.1's inline formula omits `T_AMPA / 1000`, inflating
       stimulus bias by `500x` at `T_AMPA = 2 ms`;
    4. Exact behavioral reward rate monotonicity (`RR` increasing in accuracy, decreasing in
       `DT`, `NDL`, `RSI`) and the **Exact RSI Speed-Accuracy Tradeoff Crossing Theorem**:
       a faster/less-accurate high-gain policy `(A_f, D_f)` outperforms a slower/more-accurate
       low-gain policy `(A_s, D_s)` if and only if `RSI < RSI* = (A_f D_s - A_s D_f)/(A_s - A_f) - NDL`. -/
theorem solution_coherence_symmetry_breaking_and_reward_rate :
    (∀ (Q : TwoPopParams) (ϕ_0 ϕ_max c g I_th S ν : ℝ),
      0 < ϕ_max → 0 < c → 0 < g → Q.I_c2 < Q.I_c1 →
      let rhs := twoPopRHS Q (phiEbDirect ϕ_0 ϕ_max c g I_th) ![S, S, ν, ν]
      rhs 0 = rhs 1 ∧ rhs 3 < rhs 2) ∧
    (∀ J_Aext_p0 γ_E μ0 E T_AMPA qS κ β_m : ℝ,
      0 < J_Aext_p0 → 0 < γ_E → 0 < μ0 → 0 < E → 0 < T_AMPA →
      0 < qS → 0 < κ → κ * β_m < 1 →
      let ΔI := stimCurrentEq37 (γ_E * J_Aext_p0) μ0 E T_AMPA 1 -
                stimCurrentEq37 (γ_E * J_Aext_p0) μ0 E T_AMPA (-1)
      ΔI = 2 * γ_E * J_Aext_p0 * μ0 * E * (T_AMPA / 1000) ∧
      0 < ΔI ∧
      0 < driftRate1D qS κ β_m ΔI) ∧
    (∀ J_Aext_p μ0 E T_AMPA : ℝ,
      (stimCurrentEq37 J_Aext_p μ0 E T_AMPA 1 - stimCurrentEq37 J_Aext_p μ0 E T_AMPA (-1)) =
        100 * (stimCurrentEq40 J_Aext_p μ0 E T_AMPA 1 - stimCurrentEq40 J_Aext_p μ0 E T_AMPA (-1)) ∧
      (stimCurrentSec31 J_Aext_p μ0 E 1 - stimCurrentSec31 J_Aext_p μ0 E (-1)) =
        (1000 / 2) * (stimCurrentEq37 J_Aext_p μ0 E 2 1 - stimCurrentEq37 J_Aext_p μ0 E 2 (-1))) ∧
    (∀ acc1 acc2 dt ndl rsi : ℝ, 0 < dt + ndl + rsi → acc1 < acc2 →
      rewardRate acc1 dt ndl rsi < rewardRate acc2 dt ndl rsi) ∧
    (∀ acc dt ndl rsi1 rsi2 : ℝ, 0 < acc → 0 < dt + ndl + rsi1 → rsi1 < rsi2 →
      rewardRate acc dt ndl rsi2 < rewardRate acc dt ndl rsi1) ∧
    (∀ A_f D_f A_s D_s ndl rsi : ℝ,
      0 < A_f → A_f < A_s → 0 ≤ D_f → D_f < D_s →
      0 < D_f + ndl + rsi → 0 < D_s + ndl + rsi →
      (rewardRate A_s D_s ndl rsi < rewardRate A_f D_f ndl rsi ↔
        rsi < rsiCrossover A_f D_f A_s D_s ndl)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q ϕ_0 ϕ_max c g I_th S ν hmax hc hg hIc
    dsimp only
    constructor
    · simp [twoPopRHS]
    · simp [twoPopRHS, iSyn1, iSyn2]
      have hI_lt : Q.α2 * S + Q.α1 * S + Q.β2 * ν + Q.β1 * ν + Q.I_c2 <
          Q.α1 * S + Q.α2 * S + Q.β1 * ν + Q.β2 * ν + Q.I_c1 := by linarith
      have hphi_lt : phiEbDirect ϕ_0 ϕ_max c g I_th
            (Q.α2 * S + Q.α1 * S + Q.β2 * ν + Q.β1 * ν + Q.I_c2) <
          phiEbDirect ϕ_0 ϕ_max c g I_th
            (Q.α1 * S + Q.α2 * S + Q.β1 * ν + Q.β2 * ν + Q.I_c1) := by
        rw [phiEbDirect_eq_phiSat hmax hg, phiEbDirect_eq_phiSat hmax hg]
        unfold phiSat
        have ha1 : 0 < phiAC c g I_th (Q.α2 * S + Q.α1 * S + Q.β2 * ν + Q.β1 * ν + Q.I_c2) :=
          phiACCore_pos hg _
        have ha2 : 0 < phiAC c g I_th (Q.α1 * S + Q.α2 * S + Q.β1 * ν + Q.β2 * ν + Q.I_c1) :=
          phiACCore_pos hg _
        have halt : phiAC c g I_th (Q.α2 * S + Q.α1 * S + Q.β2 * ν + Q.β1 * ν + Q.I_c2) <
            phiAC c g I_th (Q.α1 * S + Q.α2 * S + Q.β1 * ν + Q.β2 * ν + Q.I_c1) :=
          phiACCore_strictMono hg (by nlinarith)
        have hfrac : ϕ_max * phiAC c g I_th (Q.α2 * S + Q.α1 * S + Q.β2 * ν + Q.β1 * ν + Q.I_c2) /
              (ϕ_max + phiAC c g I_th (Q.α2 * S + Q.α1 * S + Q.β2 * ν + Q.β1 * ν + Q.I_c2)) <
            ϕ_max * phiAC c g I_th (Q.α1 * S + Q.α2 * S + Q.β1 * ν + Q.β2 * ν + Q.I_c1) /
              (ϕ_max + phiAC c g I_th (Q.α1 * S + Q.α2 * S + Q.β1 * ν + Q.β2 * ν + Q.I_c1)) := by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]
          nlinarith [sq_pos_of_pos hmax]
        linarith
      have hTp := Q.hT_pop2
      exact div_lt_div_of_pos_right (by linarith) hTp
  · intro J_Aext_p0 γ_E μ0 E T_AMPA qS κ β_m hJ hE hμ hcoh hTA hqS hκ hkb
    dsimp only
    have hΔ : stimCurrentEq37 (γ_E * J_Aext_p0) μ0 E T_AMPA 1 -
        stimCurrentEq37 (γ_E * J_Aext_p0) μ0 E T_AMPA (-1) =
        2 * γ_E * J_Aext_p0 * μ0 * E * (T_AMPA / 1000) := by
      unfold stimCurrentEq37; ring
    have hΔ_pos : 0 < stimCurrentEq37 (γ_E * J_Aext_p0) μ0 E T_AMPA 1 -
        stimCurrentEq37 (γ_E * J_Aext_p0) μ0 E T_AMPA (-1) := by
      rw [hΔ]; positivity
    have h1kb : 0 < 1 - κ * β_m := sub_pos.mpr hkb
    refine ⟨hΔ, hΔ_pos, ?_⟩
    unfold driftRate1D
    positivity
  · intro J_Aext_p μ0 E T_AMPA
    constructor
    · unfold stimCurrentEq37 stimCurrentEq40; ring
    · unfold stimCurrentSec31 stimCurrentEq37; ring
  · intro acc1 acc2 dt ndl rsi hden h12
    unfold rewardRate
    exact div_lt_div_of_pos_right h12 hden
  · intro acc dt ndl rsi1 rsi2 hacc hd1 h12
    unfold rewardRate
    exact div_lt_div_of_pos_left hacc hd1 (by linarith)
  · intro A_f D_f A_s D_s ndl rsi hAf hAs hDf hDs hdf hds
    have hdiff : 0 < A_s - A_f := sub_pos.mpr hAs
    unfold rewardRate rsiCrossover
    rw [div_lt_div_iff₀ hds hdf, lt_sub_iff_add_lt, lt_div_iff₀ hdiff]
    constructor <;> intro h <;> nlinarith

/-! ### Theorem 6: Appendix B Poisson-to-Gaussian Noise Derivation & Campbell Variance Gap -/

/-- **Theorem 6 (`solution_poisson_gaussian_noise_and_campbell_gap`)** — Eqs. (6)-(8), (27)-(29),
    (42)-(54), Appendix B:
    Proves:
    1. Exact Fundamental-Theorem-of-Calculus periodic spike-train average (Eqs. 42-43):
       `f * int_0^(1/f) S_peak * exp(-t/tau) dt = f * tau * g` with `S_peak > g`;
    2. Exact Beta(`alpha, 1`) moment integrals on `[eps, 1]` and exact `eps -> 0+` limits for
       every `alpha = f * tau > 0` (Eqs. 47-48, 51-54): normalization `-> 1`, zero mean
       `E[eta] -> 0`, and exact variance `Var(eta) -> f * g^2 * tau / (f * tau + 2)` confirming
       exact linear scaling of `SD(eta)` with synaptic conductance `g` (and hence with `gamma_E`);
    3. **Exact OU Noise Stationary Variance Attenuation vs. Campbell's Theorem**:
       `Var_Eq29(S_bar) = (f * tau / (f * tau + 2)) * Var_Campbell(S_bar) < Var_Campbell(S_bar)`
       strictly for all `f, tau, N > 0`, with exact published attenuation ratio `12 / 17` at
       `f = 2.4 kHz, tau = 2 ms` (`f * tau = 4.8`). -/
theorem solution_poisson_gaussian_noise_and_campbell_gap :
    (∀ g f τ : ℝ, 0 < g → 0 < f → 0 < τ →
      g < periodicPeak g f τ ∧
      f * (∫ t in (0 : ℝ)..(1 / f), periodicPeak g f τ * Real.exp (-(t / τ))) = f * τ * g) ∧
    (∀ g α : ℝ, 0 < α →
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∫ u in ε..1, α * u ^ (α - 1) = 1 - ε ^ α) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∫ u in ε..1, etaFluctOfBeta g α u * (α * u ^ (α - 1)) =
          g * α * (ε ^ α - ε ^ (α + 1))) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∫ u in ε..1, (etaFluctOfBeta g α u) ^ 2 * (α * u ^ (α - 1)) =
          α * g ^ 2 / (α + 2) -
            g ^ 2 * α * (((α + 1) ^ 2 / (α + 2)) * ε ^ (α + 2) -
              2 * α * ε ^ (α + 1) + α * ε ^ α)) ∧
      Tendsto (fun ε : ℝ => ∫ u in ε..1, α * u ^ (α - 1)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun ε : ℝ => ∫ u in ε..1, etaFluctOfBeta g α u * (α * u ^ (α - 1)))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => ∫ u in ε..1, (etaFluctOfBeta g α u) ^ 2 * (α * u ^ (α - 1)))
        (𝓝[>] 0) (𝓝 (α * g ^ 2 / (α + 2)))) ∧
    (∀ g f τ γ_E : ℝ, 0 < f → 0 < τ →
      etaVarEq48 (γ_E * g) f τ = γ_E ^ 2 * etaVarEq48 g f τ) ∧
    (∀ f τ N : ℝ, 0 < f → 0 < τ → 0 < N →
      ouStatVarEq29 f τ N = (f * τ / (f * τ + 2)) * campbellStatVarEq8 f τ N ∧
      ouStatVarEq29 f τ N < campbellStatVarEq8 f τ N) ∧
    (ouStatVarEq29 (24 / 10) 2 240 / campbellStatVarEq8 (24 / 10) 2 240 = 12 / 17) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g f τ hg hf hτ
    have harg : -(1 / (f * τ)) < 0 := by
      have hp : 0 < 1 / (f * τ) := by positivity
      linarith
    have hexp_pos : 0 < Real.exp (-(1 / (f * τ))) := Real.exp_pos _
    have hexp_lt : Real.exp (-(1 / (f * τ))) < 1 := Real.exp_lt_one_iff.mpr harg
    have hden : 0 < 1 - Real.exp (-(1 / (f * τ))) := by linarith
    constructor
    · unfold periodicPeak
      rw [lt_div_iff₀ hden]
      nlinarith
    · have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / f),
          HasDerivAt (fun x => -τ * periodicPeak g f τ * Real.exp (-(x / τ)))
            (periodicPeak g f τ * Real.exp (-(t / τ))) t := by
        intro t _
        have h1 : HasDerivAt (fun x => -(x / τ)) (-(1 / τ)) t :=
          ((hasDerivAt_id t).div_const τ).neg
        have h2 := (h1.exp).const_mul (-τ * periodicPeak g f τ)
        refine h2.congr_deriv ?_
        have hτ0 : τ ≠ 0 := ne_of_gt hτ
        field_simp
      have hint : IntervalIntegrable (fun t => periodicPeak g f τ * Real.exp (-(t / τ)))
          MeasureTheory.volume 0 (1 / f) := by
        refine ContinuousOn.intervalIntegrable ?_
        exact (continuous_const.mul (Real.continuous_exp.comp
          (continuous_id.div_const τ).neg)).continuousOn
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [zero_div, neg_zero, Real.exp_zero, mul_one]
      have hdiv : (1 / f) / τ = 1 / (f * τ) := by
        have hf0 : f ≠ 0 := ne_of_gt hf
        have hτ0 : τ ≠ 0 := ne_of_gt hτ
        field_simp
      rw [hdiv]
      unfold periodicPeak
      have hden0 : 1 - Real.exp (-(1 / (f * τ))) ≠ 0 := ne_of_gt hden
      field_simp
      ring
  · intro g α hα
    have hI0 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∫ u in ε..1, α * u ^ (α - 1) = 1 - ε ^ α :=
      fun ε hε0 hε1 => integral_beta_monomial hε0 hε1
    have hI1 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∫ u in ε..1, etaFluctOfBeta g α u * (α * u ^ (α - 1)) =
          g * α * (ε ^ α - ε ^ (α + 1)) := by
      intro ε hε0 hε1
      have hderiv : ∀ u ∈ Set.uIcc ε 1,
          HasDerivAt (fun x => g * α * (x ^ (α + 1) - x ^ α))
            (etaFluctOfBeta g α u * (α * u ^ (α - 1))) u := by
        intro u hu
        rw [Set.uIcc_of_le hε1] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hε0 hu.1
        have hu_ne : u ≠ 0 := ne_of_gt hu_pos
        have ha1 : HasDerivAt (fun x => x ^ (α + 1)) ((α + 1) * u ^ ((α + 1) - 1)) u :=
          Real.hasDerivAt_rpow_const (Or.inl hu_ne)
        have ha0 : HasDerivAt (fun x => x ^ α) (α * u ^ (α - 1)) u :=
          Real.hasDerivAt_rpow_const (Or.inl hu_ne)
        have hsub := (ha1.sub ha0).const_mul (g * α)
        refine hsub.congr_deriv ?_
        unfold etaFluctOfBeta
        have hpow : u ^ ((α + 1) - 1) = u * u ^ (α - 1) := by
          have h1 : (α + 1) - 1 = 1 + (α - 1) := by ring
          rw [h1, Real.rpow_add hu_pos, Real.rpow_one]
        rw [hpow]
        ring
      have hint : IntervalIntegrable
          (fun u => etaFluctOfBeta g α u * (α * u ^ (α - 1))) MeasureTheory.volume ε 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        intro u hu
        rw [Set.uIcc_of_le hε1] at hu
        have hu_ne : u ≠ 0 := ne_of_gt (lt_of_lt_of_le hε0 hu.1)
        have hc1 : ContinuousAt (etaFluctOfBeta g α) u := by
          unfold etaFluctOfBeta; fun_prop
        have hc2 : ContinuousAt (fun x => α * x ^ (α - 1)) u :=
          continuousAt_const.mul (Real.continuousAt_rpow_const u (α - 1) (Or.inl hu_ne))
        exact (hc1.mul hc2).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        Real.one_rpow, Real.one_rpow]
      ring
    have hI2 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∫ u in ε..1, (etaFluctOfBeta g α u) ^ 2 * (α * u ^ (α - 1)) =
          α * g ^ 2 / (α + 2) -
            g ^ 2 * α * (((α + 1) ^ 2 / (α + 2)) * ε ^ (α + 2) -
              2 * α * ε ^ (α + 1) + α * ε ^ α) := by
      intro ε hε0 hε1
      have hα2 : α + 2 ≠ 0 := by linarith
      have hderiv : ∀ u ∈ Set.uIcc ε 1,
          HasDerivAt (fun x => g ^ 2 * α *
              (((α + 1) ^ 2 / (α + 2)) * x ^ (α + 2) - 2 * α * x ^ (α + 1) + α * x ^ α))
            ((etaFluctOfBeta g α u) ^ 2 * (α * u ^ (α - 1))) u := by
        intro u hu
        rw [Set.uIcc_of_le hε1] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hε0 hu.1
        have hu_ne : u ≠ 0 := ne_of_gt hu_pos
        have ha2 : HasDerivAt (fun x => x ^ (α + 2)) ((α + 2) * u ^ ((α + 2) - 1)) u :=
          Real.hasDerivAt_rpow_const (Or.inl hu_ne)
        have ha1 : HasDerivAt (fun x => x ^ (α + 1)) ((α + 1) * u ^ ((α + 1) - 1)) u :=
          Real.hasDerivAt_rpow_const (Or.inl hu_ne)
        have ha0 : HasDerivAt (fun x => x ^ α) (α * u ^ (α - 1)) u :=
          Real.hasDerivAt_rpow_const (Or.inl hu_ne)
        have hcomb := (((ha2.const_mul ((α + 1) ^ 2 / (α + 2))).sub
          (ha1.const_mul (2 * α))).add (ha0.const_mul α)).const_mul (g ^ 2 * α)
        refine hcomb.congr_deriv ?_
        unfold etaFluctOfBeta
        have hp1 : u ^ ((α + 1) - 1) = u * u ^ (α - 1) := by
          have h1 : (α + 1) - 1 = 1 + (α - 1) := by ring
          rw [h1, Real.rpow_add hu_pos, Real.rpow_one]
        have hp2 : u ^ ((α + 2) - 1) = u ^ 2 * u ^ (α - 1) := by
          have h2 : (α + 2) - 1 = (2 : ℝ) + (α - 1) := by ring
          rw [h2, Real.rpow_add hu_pos, Real.rpow_two]
        rw [hp1, hp2]
        field_simp
        ring
      have hint : IntervalIntegrable
          (fun u => (etaFluctOfBeta g α u) ^ 2 * (α * u ^ (α - 1))) MeasureTheory.volume ε 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        intro u hu
        rw [Set.uIcc_of_le hε1] at hu
        have hu_ne : u ≠ 0 := ne_of_gt (lt_of_lt_of_le hε0 hu.1)
        have hc1 : ContinuousAt (fun x => (etaFluctOfBeta g α x) ^ 2) u := by
          unfold etaFluctOfBeta; fun_prop
        have hc2 : ContinuousAt (fun x => α * x ^ (α - 1)) u :=
          continuousAt_const.mul (Real.continuousAt_rpow_const u (α - 1) (Or.inl hu_ne))
        exact (hc1.mul hc2).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        Real.one_rpow, Real.one_rpow, Real.one_rpow]
      field_simp
      ring
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε h1 h2
      exact ⟨h1, le_of_lt h2⟩
    have ht0 : Tendsto (fun ε : ℝ => ε ^ α) (𝓝[>] 0) (𝓝 0) :=
      tendsto_rpow_nhdsGT_zero hα
    have ht1 : Tendsto (fun ε : ℝ => ε ^ (α + 1)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_rpow_nhdsGT_zero (by linarith)
    have ht2 : Tendsto (fun ε : ℝ => ε ^ (α + 2)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_rpow_nhdsGT_zero (by linarith)
    refine ⟨hI0, hI1, hI2, ?_, ?_, ?_⟩
    · refine Tendsto.congr' ?_ (by simpa using tendsto_const_nhds.sub ht0)
      filter_upwards [hev] with ε hε using (hI0 ε hε.1 hε.2).symm
    · refine Tendsto.congr' ?_ (by simpa using (ht0.sub ht1).const_mul (g * α))
      filter_upwards [hev] with ε hε using (hI1 ε hε.1 hε.2).symm
    · have htail : Tendsto (fun ε : ℝ =>
          α * g ^ 2 / (α + 2) -
            g ^ 2 * α * (((α + 1) ^ 2 / (α + 2)) * ε ^ (α + 2) -
              2 * α * ε ^ (α + 1) + α * ε ^ α))
          (𝓝[>] 0) (𝓝 (α * g ^ 2 / (α + 2))) := by
        simpa using tendsto_const_nhds.sub
          ((((ht2.const_mul ((α + 1) ^ 2 / (α + 2))).sub
            (ht1.const_mul (2 * α))).add (ht0.const_mul α)).const_mul (g ^ 2 * α))
      refine Tendsto.congr' ?_ htail
      filter_upwards [hev] with ε hε using (hI2 ε hε.1 hε.2).symm
  · intro g f τ γ_E _ _
    unfold etaVarEq48; ring
  · intro f τ N hf hτ hN
    have hft : 0 < f * τ := mul_pos hf hτ
    have hden : 0 < f * τ + 2 := by linarith
    have heq : ouStatVarEq29 f τ N = (f * τ / (f * τ + 2)) * campbellStatVarEq8 f τ N := by
      unfold ouStatVarEq29 campbellStatVarEq8
      have hN0 : N ≠ 0 := ne_of_gt hN
      have hd0 : f * τ + 2 ≠ 0 := ne_of_gt hden
      field_simp
    have hratio_lt : f * τ / (f * τ + 2) < 1 := by
      rw [div_lt_one hden]; linarith
    have hcamp : 0 < campbellStatVarEq8 f τ N := by
      unfold campbellStatVarEq8; positivity
    exact ⟨heq, by rw [heq]; nlinarith⟩
  · unfold ouStatVarEq29 campbellStatVarEq8; norm_num

/-! ### Theorem 7: Appendix C Case (A) Audit & Verbatim Published Errata 4 and 5 -/

/-- **Theorem 7 (`solution_appendixC_caseA_audit_and_errata4_5`)** — Eqs. (10), (62)-(66),
    (73)-(83), (87), (89), Appendix A:
    Proves:
    1. Exact Cramer verification of Eqs. (63)-(66) for any nonsingular `2x2` system (`Gamma != 0`);
    2. **Published Erratum 4 (Case A Cramer-rule cascade)**:
       - (4a) Eq. (77) differs from exact `Delta phi_I(S_1)` by `2 c_3 a_2 N_1 J_{NMDA,p} S_1 / Gamma != 0`;
       - (4b) Eqs. (80) & (83) flip the overall sign of both `alpha_{1b}` and `beta_{1b}`
         (`alpha1bEq80 = -alpha1bExact`, `beta1bEq83 = -beta1bExact`);
       - (4c) Eqs. (80) & (83) copy-paste the `(b_2, b_1)` numerator from `Delta phi_3` into
         `alpha_{1c}` and `beta_{1c}` instead of `(a_2, a_1)` from `Delta phi_I`;
       - (4d) Eq. (87) flips the exact sign of `d phi_3 / d I` (`dPhi3dIEq87 = -dPhi3dIExact`),
         and at the published standard gain `(gamma_E, gamma_I) = (1, 1)` exact `d phi_3 / d I < 0`
         (matching Fig. 17 right panel) whereas printed Eq. (87) is strictly positive (`> 0`);
    3. **Published Erratum 5 (Eq. 89 & Appendix A `J_{AMPA,ext,I}`)**:
       - Eq. (89) applies pyramidal conductances `J_{NMDA,p}, J_{AMPA,p}` to interneuron inputs
         `I_{NMDA,3,I}, I_{AMPA,3,I}`, inflating them by exact ratios `10487 / 8262` (`> 26.9%`)
         and `5 / 4` (`25%`);
       - Appendix A's `g_{AMPA,ext,I} = 1.65 nS` in Eq. (10) at `V_bar = -52.5 mV` produces
         `0.086625 nA != 0.08505 nA` (exact gap `63 / 40000 nA`, whereas `0.08505 nA` comes from
         `g_{AMPA,ext,I} = 1.62 nS`), while all other 5 exact rational currents match Eq. (10)
         identically and the spiking network ODE count is exactly `9200`. -/
theorem solution_appendixC_caseA_audit_and_errata4_5 :
    (∀ a1 b1 a2 b2 d1 d2 : ℝ, caseADet a1 b1 a2 b2 ≠ 0 →
      a1 * caseAPhi3 a1 b1 a2 b2 d1 d2 + b1 * caseAPhiI a1 b1 a2 b2 d1 d2 + d1 = 0 ∧
      a2 * caseAPhi3 a1 b1 a2 b2 d1 d2 + b2 * caseAPhiI a1 b1 a2 b2 d1 d2 + d2 = 0) ∧
    (∀ a1 b1 a2 b2 c3 cI N1 JNp JNI S1 : ℝ, caseADet a1 b1 a2 b2 ≠ 0 →
      dPhiIExact a1 b1 a2 b2 c3 cI N1 JNp JNI S1 -
        dPhiIEq77 a1 b1 a2 b2 c3 cI N1 JNp JNI S1 =
        2 * c3 * a2 * N1 * JNp / caseADet a1 b1 a2 b2 * S1) ∧
    (∀ a1 b1 a2 b2 c3 cI N1 N3 NI ω_m TA TG K_N JGp JAp JAI JNp JNI : ℝ,
      alpha1bEq80 a1 b1 a2 b2 c3 cI N1 N3 ω_m TA K_N JAp JNp JNI =
        -alpha1bExact a1 b1 a2 b2 c3 cI N1 N3 ω_m TA K_N JAp JNp JNI ∧
      beta1bEq83 a1 b1 a2 b2 c3 cI N1 N3 ω_m TA K_N JAp JAI JNp =
        -beta1bExact a1 b1 a2 b2 c3 cI N1 N3 ω_m TA K_N JAp JAI JNp ∧
      alpha1cExact a1 b1 a2 b2 c3 cI N1 NI TG JGp JNp JNI -
        alpha1cEq80 a1 b1 a2 b2 c3 cI N1 NI TG JGp JNp JNI =
        NI * (TG / 1000) * JGp *
          ((c3 * (a2 - b2) * N1 * JNp - cI * (a1 - b1) * N1 * JNI) /
            caseADet a1 b1 a2 b2) ∧
      beta1cExact a1 b1 a2 b2 c3 cI N1 NI TA TG JGp JAp JAI -
        beta1cEq83 a1 b1 a2 b2 c3 cI N1 NI TA TG JGp JAp JAI =
        NI * (TG / 1000) * JGp *
          ((c3 * (a2 - b2) * N1 * JAp * TA - cI * (a1 - b1) * N1 * JAI * TA) /
            (1000 * caseADet a1 b1 a2 b2)) ∧
      dPhi3dIEq87 a1 b1 a2 b2 c3 cI = -dPhi3dIExact a1 b1 a2 b2 c3 cI) ∧
    (let P := witnessEckhoffBase
     let K_ex := nmdaSteadyDeriv P.T_NMDA P.γ_s P.ϕ_p0
     let a1 := P.c_p * P.N3 * (P.J_Ap0 * (P.T_AMPA / 1000) + P.J_Np0 * K_ex) - 1
     let b1 := P.c_p * P.NI * (-(P.ρ_GABA * P.J_GI_abs0)) * (P.T_GABA / 1000)
     let a2 := P.c_I * P.N3 * (P.J_AI0 * (P.T_AMPA / 1000) + P.J_NI0 * K_ex)
     let b2 := P.c_I * P.NI * (-P.J_GI_abs0) * (P.T_GABA / 1000) - 1
     0 < caseADet a1 b1 a2 b2 ∧
     dPhi3dIExact a1 b1 a2 b2 P.c_p P.c_I < 0 ∧
     0 < dPhi3dIEq87 a1 b1 a2 b2 P.c_p P.c_I ∧
     0 < dPhiIExact a1 b1 a2 b2 P.c_p P.c_I P.N1 P.J_Np0 P.J_NI0 1 ∧
     dPhiIEq77 a1 b1 a2 b2 P.c_p P.c_I P.N1 P.J_Np0 P.J_NI0 1 < 0) ∧
    (witnessEckhoffBase.J_Np0 / witnessEckhoffBase.J_NI0 = 10487 / 8262 ∧
      witnessEckhoffBase.J_Ap0 / witnessEckhoffBase.J_AI0 = 5 / 4 ∧
      effectiveCurrentEq10 (165 / 100) (-105 / 2) 0 = 86625 / 1000000 ∧
      effectiveCurrentEq10 (165 / 100) (-105 / 2) 0 - witnessEckhoffBase.J_Aext_I0 = 63 / 40000 ∧
      effectiveCurrentEq10 (162 / 100) (-105 / 2) 0 = witnessEckhoffBase.J_Aext_I0 ∧
      effectiveCurrentEq10 (5 / 100) (-105 / 2) 0 = witnessEckhoffBase.J_Ap0 ∧
      effectiveCurrentEq10 (4 / 100) (-105 / 2) 0 = witnessEckhoffBase.J_AI0 ∧
      effectiveCurrentEq10 1 (-105 / 2) (-70) = -witnessEckhoffBase.J_GI_abs0 ∧
      (2000 : ℕ) + 2000 + 3 * 1600 + 400 = 9200) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a1 b1 a2 b2 d1 d2 hdet
    unfold caseAPhi3 caseAPhiI caseADet at *
    set Δ := a1 * b2 - a2 * b1
    have hΔ : Δ ≠ 0 := hdet
    constructor
    · have h1 : a1 * ((-d1 * b2 + d2 * b1) / Δ) + b1 * ((d1 * a2 - d2 * a1) / Δ) + d1 =
          (a1 * (-d1 * b2 + d2 * b1) + b1 * (d1 * a2 - d2 * a1) + d1 * Δ) / Δ := by
        field_simp [hΔ]
      rw [h1]
      have hnum : a1 * (-d1 * b2 + d2 * b1) + b1 * (d1 * a2 - d2 * a1) + d1 * Δ = 0 := by
        simp only [Δ]; ring
      rw [hnum, zero_div]
    · have h2 : a2 * ((-d1 * b2 + d2 * b1) / Δ) + b2 * ((d1 * a2 - d2 * a1) / Δ) + d2 =
          (a2 * (-d1 * b2 + d2 * b1) + b2 * (d1 * a2 - d2 * a1) + d2 * Δ) / Δ := by
        field_simp [hΔ]
      rw [h2]
      have hnum : a2 * (-d1 * b2 + d2 * b1) + b2 * (d1 * a2 - d2 * a1) + d2 * Δ = 0 := by
        simp only [Δ]; ring
      rw [hnum, zero_div]
  · intro a1 b1 a2 b2 c3 cI N1 JNp JNI S1 hdet
    unfold dPhiIExact dPhiIEq77
    field_simp [hdet]
    ring
  · intro a1 b1 a2 b2 c3 cI N1 N3 NI ω_m TA TG K_N JGp JAp JAI JNp JNI
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold alpha1bEq80 alpha1bExact; ring
    · unfold beta1bEq83 beta1bExact; ring
    · unfold alpha1cExact alpha1cEq80; ring
    · unfold beta1cExact beta1cEq83; ring
    · unfold dPhi3dIEq87 dPhi3dIExact; ring
  · dsimp only
    simp only [witnessEckhoffBase, nmdaSteadyDeriv, dPhi3dIExact, dPhi3dIEq87,
      dPhiIExact, dPhiIEq77, caseADet]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · unfold witnessEckhoffBase effectiveCurrentEq10
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end BioProblems.DecisionSpikingReduction
