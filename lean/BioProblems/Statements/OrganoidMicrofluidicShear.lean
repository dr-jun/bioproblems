import Mathlib

/-!
# Vascularized Organoid-on-Chip Microfluidic Fluid Dynamics: Continuity, Hagen-Poiseuille Shear & Hydrodynamic Trapping

Source: Quintard C, Tubbs E, Jonsson G, Jiao J, Wang J, Werschler N, Laporte C, Pitaval A,
Bah TS, Pomeranz G, Bissardon C, Kaal J, Leopoldi A, Long DA, Blandin P, Achard JL, Battail C,
Hagelkruys A, Navarro F, Fouillet Y, Penninger JM, Gidrol X (2024),
*A microfluidic platform integrating functional vascularized organoids-on-chip*,
Nature Communications 15 (`PMC10873332`, DOI `10.1038/s41467-024-45710-4`).

We formalize the three coupled microfluidic transport equations underlying the serpentine-trap
organoid-on-chip platform from Results (*Design of a microfluidic device for precise encapsulation
of organoids*, *Establishment of interconnected perfusable endothelial networks*, *Functional
anastomosis between HUVEC networks and BVOs-on-chip*), Discussion, and Methods (*Microfluidic
device fabrication*, *Trapping mechanism and cell seeding procedure*):

1. **Continuity Equation & Inverse-Area Velocity Scaling** (Results, Fig. 2f, 2h, 2i):
   Under constant syringe-pump perfusion `Q` (`Q_- = 0.1 uL/min`, `Q_+ = 10 uL/min`, long-term
   `1 uL/min`), mean linear velocity obeys `meanVelocity Q A = Q / A`. We formalize mass
   conservation `A * vbar = Q`, exact inverse-area velocity ratios, strict deceleration into wider
   un-endothelialized chamber corners, the area derivative `-Q / A^2` with elasticity `-1`,
   quadratic inverse-radius scaling in circular vessels, and exact axisymmetric cross-sectional
   integration of the parabolic Hagen-Poiseuille velocity profile (`∫ r in 0..R, 2*pi*r*v(r) = dP/R_hyd`)
   showing `v_center = 2 * vbar`.
2. **Hagen-Poiseuille Wall Shear Rate & Quartic Hydraulic Resistance** (Results, Fig. 2i, Fig. 5b-c,
   Supplementary Notes 2-3; Discussion):
   In the verified laminar regime (`Re` in `10^-3` to `10^-1`), wall shear rate is given in the
   paper by `gamma_dot_w = 4 * vbar / R = 4 * Q / (pi * R^3)` (`27` to `2000 s^-1` in Results;
   `25` to `2000 s^-1` in Discussion) and cylindrical hydraulic resistance is
   `R_hyd = 8 * mu * L / (pi * R^4)`. We prove exact equivalence of velocity, volumetric-flow, and
   wall velocity-gradient (`-v'(R)`) formulations, exact wall shear stress force balance
   `tau_w = dP * R / (2 * L)`, exact cubic/quartic inverse-radius scaling with radial derivatives
   and elasticities `-3` and `-4`, and exact preservation of the `25-2000 s^-1` physiological
   window for `R = 15 um` over the measured velocity range `100-7500 um/s`.
3. **Parallel Two-Path Hydrodynamic Trap Flow-Splitting** (Results, Fig. 1d, Fig. 2f; Methods,
   *Trapping mechanism and cell seeding procedure*):
   Between Path A (U-cup trap, resistance `R_A = R_1`) and Path B (serpentine loop, resistance
   `R_B = R_2`) sharing pressure drop `dP = R_A * Q_A = R_B * Q_B` and total flow `Q_A + Q_B = Q_tot`,
   we prove uniqueness of the flow split, exact inverse-resistance ratio `Q_A / Q_B = R_B / R_A`,
   parallel conductance addition `1 / R_eq = 1 / R_A + 1 / R_B`, the trapping criterion
   `R_A < R_B <-> Q_A > Q_B` and occupancy-induced diversion derivative `dQ_A/dR_A < 0`,
   the Helmholtz-Thomson minimum viscous dissipation variational identity, and quartic radius
   flow-splitting `(R_1 / R_2)^4` explaining low bead entry into narrow `8 um` BVO capillaries
   parallel to `37 um` HUVEC vessels (Fig. 5c).
-/

namespace BioProblems.Statements.OrganoidMicrofluidicShear

/-- Mean linear fluid velocity `vbar = Q / A` from the continuity equation `Q = A * vbar`
(Quintard et al. 2024, Results, *Establishment of interconnected perfusable endothelial networks*). -/
noncomputable def meanVelocity (Q A : ℝ) : ℝ :=
  Q / A

/-- Circular microvessel cross-sectional area `A(R) = pi * R^2` for lumen radius `R`. -/
noncomputable def circleArea (R : ℝ) : ℝ :=
  Real.pi * R ^ 2

/-- Parabolic laminar Hagen-Poiseuille axial velocity profile `v(r) = dP / (4 * mu * L) * (R^2 - r^2)`
at radial coordinate `r` in a cylindrical vessel of radius `R`, length `L`, dynamic viscosity `mu`,
under pressure drop `dP` (Results, laminar regime `Re` in `[10^-3, 10^-1]`). -/
noncomputable def poiseuilleProfile (dP mu L R r : ℝ) : ℝ :=
  dP / (4 * mu * L) * (R ^ 2 - r ^ 2)

/-- Wall shear rate `gamma_dot_w = 4 * vbar / R` from mean linear velocity `vbar` and vessel
radius `R` (exact formula in Quintard et al. 2024, Results & Supplementary Note 3). -/
noncomputable def wallShearFromVelocity (vbar R : ℝ) : ℝ :=
  4 * vbar / R

/-- Wall shear rate `gamma_dot_w = 4 * Q / (pi * R^3)` expressed in terms of volumetric flow
rate `Q` and cylindrical vessel radius `R`. -/
noncomputable def wallShearFromFlow (Q R : ℝ) : ℝ :=
  4 * Q / (Real.pi * R ^ 3)

/-- Hagen-Poiseuille cylindrical hydraulic resistance `R_hyd = 8 * mu * L / (pi * R^4)`
(Quintard et al. 2024, Results *Functional anastomosis* & Methods *Trapping mechanism*). -/
noncomputable def hydraulicResistance (mu L R : ℝ) : ℝ :=
  8 * mu * L / (Real.pi * R ^ 4)

/-- Newtonian wall shear stress `tau_w = mu * gamma_dot_w = 4 * mu * Q / (pi * R^3)`. -/
noncomputable def wallShearStress (mu Q R : ℝ) : ℝ :=
  mu * wallShearFromFlow Q R

/-- Volumetric flow rate routed through Path A (U-cup trap, resistance `RA`) in a two-path parallel
microfluidic circuit with Path B (serpentine loop, resistance `RB`) and total flow `Qtot`
(Methods, *Trapping mechanism and cell seeding procedure*). -/
noncomputable def parallelFlowA (RA RB Qtot : ℝ) : ℝ :=
  RB / (RA + RB) * Qtot

/-- Volumetric flow rate routed through Path B (serpentine loop, resistance `RB`) in a two-path
parallel microfluidic circuit with Path A (U-cup trap, resistance `RA`) and total flow `Qtot`. -/
noncomputable def parallelFlowB (RA RB Qtot : ℝ) : ℝ :=
  RA / (RA + RB) * Qtot

/-- Equivalent hydraulic resistance `R_eq = RA * RB / (RA + RB)` of two parallel microfluidic paths. -/
noncomputable def parallelEqResistance (RA RB : ℝ) : ℝ :=
  RA * RB / (RA + RB)

/-- Total viscous power dissipation `P(qA, qB) = RA * qA^2 + RB * qB^2` in a two-path laminar
microfluidic circuit. -/
def viscousPower (RA RB qA qB : ℝ) : ℝ :=
  RA * qA ^ 2 + RB * qB ^ 2

/-- Target 1: Continuity equation `Q = A * vbar`, exact inverse-area velocity scaling and strict
deceleration in wider un-endothelialized regions, area-derivative elasticity `-1`, quadratic
inverse-radius velocity scaling, and exact cross-sectional Hagen-Poiseuille flux integration
yielding `Q = dP / R_hyd` and `v(0) = 2 * vbar`. -/
def TargetContinuityInverseAreaScaling : Prop :=
  (∀ (Q A : ℝ), 0 < A → A * meanVelocity Q A = Q) ∧
  (∀ (Q A1 A2 : ℝ), 0 < Q → 0 < A1 → 0 < A2 →
    meanVelocity Q A1 / meanVelocity Q A2 = A2 / A1 ∧
    (A1 < A2 ↔ meanVelocity Q A2 < meanVelocity Q A1)) ∧
  (∀ (Q A : ℝ), 0 < Q → 0 < A →
    HasDerivAt (fun a => meanVelocity Q a) (-(Q / A ^ 2)) A ∧
    -(Q / A ^ 2) < 0 ∧
    A * (-(Q / A ^ 2)) = -meanVelocity Q A) ∧
  (∀ (Q R1 R2 : ℝ), 0 < Q → 0 < R1 → 0 < R2 →
    meanVelocity Q (circleArea R1) / meanVelocity Q (circleArea R2) = (R2 / R1) ^ 2) ∧
  (∀ (dP mu L R : ℝ), 0 < dP → 0 < mu → 0 < L → 0 < R →
    (∫ r in (0 : ℝ)..R, 2 * Real.pi * r * poiseuilleProfile dP mu L R r) =
      dP / hydraulicResistance mu L R ∧
    poiseuilleProfile dP mu L R 0 =
      2 * meanVelocity (dP / hydraulicResistance mu L R) (circleArea R))

/-- Target 2: Hagen-Poiseuille wall shear rate `gamma_dot_w = 4 * vbar / R = 4 * Q / (pi * R^3)`
and quartic hydraulic resistance `R_hyd = 8 * mu * L / (pi * R^4)`: exact derivation from the
radial wall velocity gradient `-v'(R)`, axial wall shear stress balance `tau_w = dP * R / (2 * L)`,
cubic/quartic inverse-radius scaling ratios and radial derivatives with elasticities `-3` and `-4`,
and containment within the `25-2000 s^-1` physiological regime for `R = 15 um` and `vbar` in
`[100, 7500] um/s`. -/
def TargetHagenPoiseuilleShearAndResistance : Prop :=
  (∀ (dP mu L R : ℝ), 0 < dP → 0 < mu → 0 < L → 0 < R →
    let Q := dP / hydraulicResistance mu L R
    let vbar := meanVelocity Q (circleArea R)
    wallShearFromVelocity vbar R = wallShearFromFlow Q R ∧
    HasDerivAt (fun r => poiseuilleProfile dP mu L R r) (-wallShearFromFlow Q R) R ∧
    wallShearStress mu Q R = dP * R / (2 * L)) ∧
  (∀ (Q R R1 R2 : ℝ), 0 < Q → 0 < R → 0 < R1 → 0 < R2 →
    wallShearFromFlow Q R1 / wallShearFromFlow Q R2 = (R2 / R1) ^ 3 ∧
    HasDerivAt (fun r => wallShearFromFlow Q r) (-(12 * Q / (Real.pi * R ^ 4))) R ∧
    R * (-(12 * Q / (Real.pi * R ^ 4))) = -3 * wallShearFromFlow Q R ∧
    (R1 < R2 → wallShearFromFlow Q R2 < wallShearFromFlow Q R1)) ∧
  (∀ (mu L R R1 R2 : ℝ), 0 < mu → 0 < L → 0 < R → 0 < R1 → 0 < R2 →
    hydraulicResistance mu L R1 / hydraulicResistance mu L R2 = (R2 / R1) ^ 4 ∧
    HasDerivAt (fun r => hydraulicResistance mu L r) (-(32 * mu * L / (Real.pi * R ^ 5))) R ∧
    R * (-(32 * mu * L / (Real.pi * R ^ 5))) = -4 * hydraulicResistance mu L R ∧
    (R1 < R2 → hydraulicResistance mu L R2 < hydraulicResistance mu L R1)) ∧
  (∀ (vbar : ℝ), 100 ≤ vbar → vbar ≤ 7500 →
    25 ≤ wallShearFromVelocity vbar 15 ∧
    80 / 3 ≤ wallShearFromVelocity vbar 15 ∧
    wallShearFromVelocity vbar 15 ≤ 2000)

/-- Target 3: Parallel two-path hydrodynamic trap flow-splitting `Q_A / Q_B = R_B / R_A`:
unique circuit solution under `Q_A + Q_B = Q_tot` and `R_A * Q_A = R_B * Q_B`, parallel conductance
addition `1 / R_eq = 1 / R_A + 1 / R_B` with `R_eq < min R_A R_B`, trapping preference criterion
`R_A < R_B <-> Q_A > Q_B`, occupancy-induced trap-flow sensitivity `dQ_A/dR_A < 0`, Helmholtz-Thomson
minimum viscous power dissipation optimality, and quartic radius flow-splitting `(R_1 / R_2)^4`
between parallel cylindrical microvessels of equal length and viscosity. -/
def TargetParallelTrapFlowSplitting : Prop :=
  (∀ (RA RB Qtot QA QB : ℝ), 0 < RA → 0 < RB → 0 < Qtot →
    QA + QB = Qtot → RA * QA = RB * QB →
    QA = parallelFlowA RA RB Qtot ∧
    QB = parallelFlowB RA RB Qtot ∧
    0 < QA ∧ 0 < QB ∧
    QA / QB = RB / RA ∧
    RA * QA = parallelEqResistance RA RB * Qtot ∧
    1 / parallelEqResistance RA RB = 1 / RA + 1 / RB ∧
    parallelEqResistance RA RB < min RA RB) ∧
  (∀ (RA RB Qtot : ℝ), 0 < RA → 0 < RB → 0 < Qtot →
    (RA < RB ↔ parallelFlowB RA RB Qtot < parallelFlowA RA RB Qtot) ∧
    HasDerivAt (fun rA => parallelFlowA rA RB Qtot) (-(RB * Qtot / (RA + RB) ^ 2)) RA ∧
    (∀ (RA2 : ℝ), RA < RA2 → parallelFlowA RA2 RB Qtot < parallelFlowA RA RB Qtot)) ∧
  (∀ (RA RB Qtot qA qB : ℝ), 0 < RA → 0 < RB → 0 < Qtot →
    qA + qB = Qtot →
    viscousPower RA RB qA qB =
      parallelEqResistance RA RB * Qtot ^ 2 +
        (RA + RB) * (qA - parallelFlowA RA RB Qtot) ^ 2 ∧
    viscousPower RA RB (parallelFlowA RA RB Qtot) (parallelFlowB RA RB Qtot) ≤
      viscousPower RA RB qA qB ∧
    (viscousPower RA RB qA qB =
        viscousPower RA RB (parallelFlowA RA RB Qtot) (parallelFlowB RA RB Qtot) ↔
      qA = parallelFlowA RA RB Qtot ∧ qB = parallelFlowB RA RB Qtot)) ∧
  (∀ (mu L RvA RvB Qtot : ℝ), 0 < mu → 0 < L → 0 < RvA → 0 < RvB → 0 < Qtot →
    parallelFlowA (hydraulicResistance mu L RvA) (hydraulicResistance mu L RvB) Qtot /
      parallelFlowB (hydraulicResistance mu L RvA) (hydraulicResistance mu L RvB) Qtot =
      (RvA / RvB) ^ 4)

/-- Non-vacuity witness using published parameters from Quintard et al. (2024):
1. `400 um x 400 um` vs `800 um x 800 um` COC microchannel continuity velocity ratio (`4:1`).
2. Wall shear rate at `R = 15 um` for measured `v_min = 100 um/s` (`80/3 ≈ 26.7 s^-1`) and
   `v_max = 7500 um/s` (`2000 s^-1` exact upper bound).
3. Quartic hydraulic resistance contrast between `8 um` BVO capillaries (`R = 4 um`) and `37 um`
   HUVEC vessels (`R = 37/2 um`): `(37/8)^4 = 1874161 / 4096`.
4. Parallel trap split with `R_A = 1 < R_B = 3` at `Q_+ = 10 uL/min` routing `7.5 uL/min` through
   Path A and `2.5 uL/min` through Path B (`Q_A / Q_B = 3`). -/
theorem nonvacuous :
    meanVelocity 10 (400 * 400) / meanVelocity 10 (800 * 800) = 4 ∧
    wallShearFromVelocity 100 15 = 80 / 3 ∧
    wallShearFromVelocity 7500 15 = 2000 ∧
    hydraulicResistance 1 1 4 / hydraulicResistance 1 1 (37 / 2) = 1874161 / 4096 ∧
    parallelFlowA 1 3 10 = 15 / 2 ∧
    parallelFlowB 1 3 10 = 5 / 2 ∧
    parallelFlowA 1 3 10 / parallelFlowB 1 3 10 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold meanVelocity; norm_num
  · unfold wallShearFromVelocity; norm_num
  · unfold wallShearFromVelocity; norm_num
  · unfold hydraulicResistance
    have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
    norm_num
  · unfold parallelFlowA; norm_num
  · unfold parallelFlowB; norm_num
  · unfold parallelFlowA parallelFlowB; norm_num

end BioProblems.Statements.OrganoidMicrofluidicShear
