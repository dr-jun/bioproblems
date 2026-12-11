import Mathlib

/-!
# Transcranial Electrical Stimulation (TES) Induced Electric Field Biophysics

Source: Liu A, Vöröslakos M, Kronberg G, Henin S, Krause MR, Huang Y, Opitz A,
Mehta A, Pack CC, Krekelberg B, Berényi A, Parra LC, Melloni L, Devinsky O,
Buzsáki G (2018), *Immediate neurophysiological effects of transcranial
electrical stimulation*, Nature Communications 9:5092 (`PMC6269428`,
DOI `10.1038/s41467-018-07233-7`).

We formalize the three core biophysical laws governing TES-induced intracranial
electric fields and acute subthreshold membrane polarization reviewed across
Sections *Biophysics of induced electric fields*, *Box 1 Terminology*,
*Hypothesized immediate effects of electric fields on neural activity*,
*Acute effects of electric fields in vitro*, *Ex vivo human studies*,
*In vivo human studies*, and *Novel TES methods*:

1. **Quasistatic Ohmic Volume Conduction, Joule Power Density & Scalp Shunting**
   (Ex vivo human studies; In vivo human studies; Box 1 Shunting):
   Scalp, skull, CSF, and brain tissue behave as linear ohmic conductors
   (`J = σ • E`, frequency-independent across 5–1000 Hz) with non-negative
   local Joule power dissipation density `p = ⟪J, E⟫ = σ ‖E‖² = ‖J‖² / σ ≥ 0`.
   The stark resistivity contrast between scalp (`ρ_scalp ≈ 2 Ω·m`) and skull
   (`ρ_skull ≈ 160 Ω·m`) causes `> 75%` of applied transcutaneous current to
   shunt across the scalp whenever `ρ_skull > 3 ρ_scalp`.
2. **Directional Passive-Cable Transmembrane Polarization**
   (Biophysics of induced electric fields, Fig. 1; Acute effects in vitro;
   Targeting neural circuits):
   Steady-state somatic polarization obeys `ΔV_m = λ E cos θ` (and in 3D,
   `ΔV_m = λ ⟪E, u⟫` for unit soma-dendritic axis `u` with `‖u‖ = 1`), yielding
   the sharp orientation bound `|ΔV_m| ≤ λ |E|` (and `|ΔV_m| ≤ λ ‖E‖`), exact
   polarity reversal under `θ ↦ θ + π` (anodal depolarization vs cathodal
   hyperpolarization), vanishing polarization for perpendicular fields
   (`θ = π / 2`), and exact angular sensitivity `d(ΔV_m)/dθ = -λ E sin θ`.
3. **RC Membrane Low-Pass AC Frequency Attenuation**
   (Hypothesized immediate effects; Acute effects in vitro; Novel TES methods):
   For alternating current (tACS, temporal interference, ISP) of angular
   frequency `ω = 2 π f` and neuronal membrane time constant `τ_m` (`~30 ms`
   in cortical neurons), the transmembrane polarization amplitude satisfies
   `|ΔV_m(ω)| = ΔV_0 / √(1 + (ω τ_m)²)`, recovering `ΔV_0` at DC (`ω = 0`),
   dropping to half power (`ΔV_0 / √2`) at `ω_c = 1 / τ_m`
   (`f_c = 1 / (2 π τ_m)`), decreasing strictly with `ω > 0` with exact
   derivative `-ΔV_0 τ_m² ω / (1 + (ω τ_m)²)^(3/2)`, and obeying the strict
   high-frequency envelope `|ΔV_m(ω)| < ΔV_0 / (ω τ_m)`.
-/

namespace BioProblems.Statements.TESElectricFieldBiophysics

/-- Quasistatic ohmic current density `J = σ E` (A/m²) in brain/head tissue with
electrical conductivity `σ` (S/m) and induced electric field `E` (V/m)
(Liu et al. 2018, *Ex vivo human studies*). -/
noncomputable def ohmicCurrentDensity (σ : ℝ) (E : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  σ • E

/-- Local Joule electrical power dissipation density `p = ⟪J, E⟫` (W/m³) in an
ohmic volume conductor with conductivity `σ` and electric field `E`. -/
noncomputable def joulePowerDensity (σ : ℝ) (E : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ (ohmicCurrentDensity σ E) E

/-- Parallel two-path ohmic scalp-shunting fraction `I_scalp / I_total` for
low-resistivity scalp (`ρ_scalp ≈ 2 Ω·m`) in parallel with high-resistivity
skull (`ρ_skull ≈ 160 Ω·m`) (Liu et al. 2018, *In vivo human studies* & *Box 1*). -/
noncomputable def shuntFraction (ρScalp ρSkull : ℝ) : ℝ :=
  ρSkull / (ρScalp + ρSkull)

/-- Directional passive-cable steady-state transmembrane polarization
`ΔV_m = λ E cos(θ)` (V) for polarization length constant `lam` (m, `~0.2 mm`
in rat hippocampal/neocortical pyramidal cells), field amplitude `E` (V/m),
and angle `θ` between the field and soma-dendritic axis
(Liu et al. 2018, *Biophysics of induced electric fields*, Fig. 1;
*Acute effects of electric fields in vitro*). -/
noncomputable def directionalPolarization (lam E θ : ℝ) : ℝ :=
  lam * E * Real.cos θ

/-- Coordinate-free 3D directional passive-cable transmembrane polarization
`ΔV_m = λ ⟪E, u⟫` for electric field `E` (V/m) and neuronal soma-dendritic
orientation vector `u` (`‖u‖ = 1`). -/
noncomputable def vectorPolarization (lam : ℝ) (E u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  lam * inner ℝ E u

/-- Passive RC neuronal membrane AC polarization amplitude
`|ΔV_m(ω)| = ΔV_0 / √(1 + (ω τ_m)²)` for DC polarization magnitude `ΔV0`,
angular stimulation frequency `ω = 2 π f` (rad/s), and membrane time constant
`τ` (s, `~30 ms` for cortical neurons)
(Liu et al. 2018, *Hypothesized immediate effects*; *Acute effects in vitro*;
*Novel TES methods*). -/
noncomputable def acPolarizationAmp (ΔV0 ω τ : ℝ) : ℝ :=
  ΔV0 / Real.sqrt (1 + (ω * τ) ^ 2)

/-- Target 1: Quasistatic ohmic volume conduction (`J = σ E`), Joule power
density identity `p = σ ‖E‖² = ‖J‖² / σ ≥ 0`, quadratic intensity scaling,
zero-dissipation characterization, and ohmic scalp-shunting inequality
(`> 75%` shunted whenever `ρ_skull > 3 ρ_scalp`). -/
def TargetOhmicVolumeConduction : Prop :=
  (∀ (σ c : ℝ) (E1 E2 : EuclideanSpace ℝ (Fin 3)),
    ohmicCurrentDensity σ (E1 + E2) = ohmicCurrentDensity σ E1 + ohmicCurrentDensity σ E2 ∧
    ohmicCurrentDensity σ (c • E1) = c • ohmicCurrentDensity σ E1) ∧
  (∀ (σ : ℝ) (E : EuclideanSpace ℝ (Fin 3)),
    joulePowerDensity σ E = σ * ‖E‖ ^ 2) ∧
  (∀ (σ : ℝ) (E : EuclideanSpace ℝ (Fin 3)),
    0 ≤ σ → 0 ≤ joulePowerDensity σ E) ∧
  (∀ (σ : ℝ) (E : EuclideanSpace ℝ (Fin 3)),
    0 < σ → (joulePowerDensity σ E = 0 ↔ E = 0)) ∧
  (∀ (σ c : ℝ) (E : EuclideanSpace ℝ (Fin 3)),
    joulePowerDensity σ (c • E) = c ^ 2 * joulePowerDensity σ E) ∧
  (∀ (σ : ℝ) (E : EuclideanSpace ℝ (Fin 3)),
    0 < σ → joulePowerDensity σ E = ‖ohmicCurrentDensity σ E‖ ^ 2 / σ) ∧
  (∀ (ρScalp ρSkull : ℝ),
    0 < ρScalp → 0 < ρSkull →
    shuntFraction ρScalp ρSkull = (1 / ρScalp) / (1 / ρScalp + 1 / ρSkull) ∧
    0 < shuntFraction ρScalp ρSkull ∧
    shuntFraction ρScalp ρSkull < 1 ∧
    (3 * ρScalp < ρSkull → (3 / 4 : ℝ) < shuntFraction ρScalp ρSkull))

/-- Target 2: Directional passive-cable transmembrane polarization
`ΔV_m = λ E cos(θ)` sharp bound `|ΔV_m| ≤ λ |E|`, parallel/perpendicular/
antiparallel polarity laws (Fig. 1), polarity-reversal antisymmetry, exact
angular derivative `-λ E sin(θ)`, and 3D Cauchy-Schwarz bound with exact
attainment along aligned unit soma-dendritic axes. -/
def TargetDirectionalPolarization : Prop :=
  (∀ (lam E θ : ℝ), 0 ≤ lam → |directionalPolarization lam E θ| ≤ lam * |E|) ∧
  (∀ (lam E : ℝ),
    directionalPolarization lam E 0 = lam * E ∧
    directionalPolarization lam E (Real.pi / 2) = 0 ∧
    directionalPolarization lam E Real.pi = -(lam * E)) ∧
  (∀ (lam E θ : ℝ),
    directionalPolarization lam E (θ + Real.pi) = -directionalPolarization lam E θ) ∧
  (∀ (lam E θ : ℝ),
    HasDerivAt (fun φ => directionalPolarization lam E φ) (-(lam * E * Real.sin θ)) θ) ∧
  (∀ (lam : ℝ) (E u : EuclideanSpace ℝ (Fin 3)),
    0 ≤ lam → ‖u‖ = 1 → |vectorPolarization lam E u| ≤ lam * ‖E‖) ∧
  (∀ (lam : ℝ) (E : EuclideanSpace ℝ (Fin 3)),
    0 ≤ lam → E ≠ 0 →
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ vectorPolarization lam E u = lam * ‖E‖) ∧
  (∀ (lam : ℝ) (E u : EuclideanSpace ℝ (Fin 3)),
    vectorPolarization lam (-E) u = -vectorPolarization lam E u)

/-- Target 3: RC passive neuronal membrane low-pass AC attenuation
`|ΔV_m(ω)| = ΔV_0 / √(1 + (ω τ_m)²)`: DC limit, even symmetry, `(0, ΔV_0]`
range, exact `-3 dB` half-power corner at `ω_c = 1 / τ_m`
(`f_c = 1 / (2 π τ_m)`), strict monotone roll-off for `ω ≥ 0`, exact
frequency derivative, strict high-frequency envelope `ΔV_0 / (ω τ_m)`,
and exact squared-impedance identity. -/
def TargetRCMembraneLowPass : Prop :=
  (∀ (ΔV0 τ : ℝ), acPolarizationAmp ΔV0 0 τ = ΔV0) ∧
  (∀ (ΔV0 ω τ : ℝ), acPolarizationAmp ΔV0 (-ω) τ = acPolarizationAmp ΔV0 ω τ) ∧
  (∀ (ΔV0 ω τ : ℝ), 0 < ΔV0 →
    0 < acPolarizationAmp ΔV0 ω τ ∧ acPolarizationAmp ΔV0 ω τ ≤ ΔV0) ∧
  (∀ (ΔV0 τ : ℝ), 0 < τ →
    acPolarizationAmp ΔV0 (1 / τ) τ = ΔV0 / Real.sqrt 2 ∧
    acPolarizationAmp ΔV0 (1 / τ) τ ^ 2 = ΔV0 ^ 2 / 2 ∧
    acPolarizationAmp ΔV0 (2 * Real.pi * (1 / (2 * Real.pi * τ))) τ = ΔV0 / Real.sqrt 2) ∧
  (∀ (ΔV0 ω1 ω2 τ : ℝ), 0 < ΔV0 → 0 < τ → 0 ≤ ω1 → ω1 < ω2 →
    acPolarizationAmp ΔV0 ω2 τ < acPolarizationAmp ΔV0 ω1 τ) ∧
  (∀ (ΔV0 ω τ : ℝ),
    HasDerivAt (fun w => acPolarizationAmp ΔV0 w τ)
      (-(ΔV0 * τ ^ 2 * ω) / (Real.sqrt (1 + (ω * τ) ^ 2)) ^ 3) ω) ∧
  (∀ (ΔV0 ω τ : ℝ), 0 < ΔV0 → 0 < ω → 0 < τ →
    acPolarizationAmp ΔV0 ω τ < ΔV0 / (ω * τ)) ∧
  (∀ (ΔV0 ω τ : ℝ),
    acPolarizationAmp ΔV0 ω τ ^ 2 * (1 + (ω * τ) ^ 2) = ΔV0 ^ 2)

/-- Non-vacuity witness grounded in concrete human/cortical parameters from
Liu et al. (2018):
- Scalp/skull resistivities `ρ_scalp = 2 Ω·m`, `ρ_skull = 160 Ω·m` give
  ohmic shunting fraction `80 / 81 > 3 / 4` (`> 75%` shunting);
- Pyramidal polarization length `λ = 0.2 mm = 2 × 10⁻⁴ m` gives `0.2 mV`
  somatic polarization at `E = 1 V/m` (`θ = 0`), `0.1 mV` at `E = 0.5 V/m`,
  and `0 V` at perpendicular orientation `θ = π / 2`;
- Cortical membrane time constant `τ_m = 30 ms = 3 / 100 s` gives exact DC
  retention at `ω = 0` and exact half-power attenuation at `ω_c = 100 / 3 rad/s`. -/
theorem nonvacuous :
    shuntFraction 2 160 = 80 / 81 ∧
    (3 / 4 : ℝ) < shuntFraction 2 160 ∧
    directionalPolarization (2 / 10000) 1 0 = 2 / 10000 ∧
    directionalPolarization (2 / 10000) (1 / 2) 0 = 1 / 10000 ∧
    directionalPolarization (2 / 10000) 1 (Real.pi / 2) = 0 ∧
    acPolarizationAmp (2 / 10000) 0 (3 / 100) = 2 / 10000 ∧
    acPolarizationAmp (2 / 10000) (100 / 3) (3 / 100) ^ 2 = (2 / 10000) ^ 2 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold shuntFraction; norm_num
  · unfold shuntFraction; norm_num
  · unfold directionalPolarization; simp
  · unfold directionalPolarization; norm_num
  · unfold directionalPolarization; simp
  · unfold acPolarizationAmp; norm_num
  · unfold acPolarizationAmp
    have h1 : (1 : ℝ) + ((100 / 3 : ℝ) * (3 / 100 : ℝ)) ^ 2 = 2 := by norm_num
    rw [h1, div_pow, Real.sq_sqrt (by norm_num)]

end BioProblems.Statements.TESElectricFieldBiophysics
