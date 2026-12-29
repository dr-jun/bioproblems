import Mathlib

/-!
# Nonequilibrium Calcium Dynamics Optimizes the Energetic Efficiency of Mitochondrial Metabolism

Formal specification for Voorsluijs, Avanzini, Falasco, Esposito, and Skupin (2023),
arXiv:2303.08822 (q-bio.MN, cond-mat.other).
Encodes the 18-ODE mitochondrial-cytosol-ER reaction-transport dynamical invariants (L250-L267),
the exact 13x24 conservation-law matrix L and 24x11 stoichiometric matrix S satisfying L * S = 0
(Eq. eq:stoichioMatrix L386-L414, Eq. eq:conserLaws L424-L440), the exact nonconservative force
decompositions F_ATPc and F_Hc+ into elementary reaction Gibbs free energies (L533, L539, L563, L570),
the Second Law efficiency bound 0 <= eta_bar <= 1 (L639-L650), and individual reaction entropy
production non-negativity with periodic driving-work balance (L276, L613-L624).
-/

namespace BioProblems.MitochondrialCalciumEnergetics

/-- Reaction fluxes of the 17-reaction mitochondrial-cytosol-ER model (L250-L267). -/
structure MitoFluxes where
  jANT : ℝ
  jHyd : ℝ
  jSERCA : ℝ
  jF1 : ℝ
  jSL : ℝ
  jIDH : ℝ
  jKGDH : ℝ
  jERout : ℝ
  jNCX : ℝ
  jUNI : ℝ
  jCS : ℝ
  jACO : ℝ
  jSDH : ℝ
  jFH : ℝ
  jMDH : ℝ
  jOx : ℝ
  jHl : ℝ

/-- Geometric and buffering scaling factors (L250-L267). -/
structure MitoGeom where
  delta : ℝ
  gamma : ℝ
  alpha : ℝ
  fc : ℝ
  fm : ℝ
  fER : ℝ
  hdelta : delta ≠ 0
  hgamma : gamma ≠ 0
  halpha : alpha ≠ 0
  hfc : fc ≠ 0
  hfm : fm ≠ 0
  hfER : fER ≠ 0

/-- Exact 24x11 stoichiometric matrix S from Eq. (eq:stoichioMatrix) (L386-L414) over Q.
    Rows (24): ATPm, ADPm, NADH, NAD, OAA, CIT, ISOC, aKG, SCoA, SUC, FUM, MAL |
               ADPc, Pim, Hm, O2, H2Om, AcCoA, CoA, CO2, CoQH2, CoQ | ATPc, Hc.
    Cols (11): ANT, F1, OX, CS, ACO, IDH, KGDH, SL, SDH, FH, MDH. -/
def stoichList : List (List ℚ) :=
  [ [-1,  1,  0,  0,  0,  0,  0,  1,  0,  0,  0],
    [ 1, -1,  0,  0,  0,  0,  0, -1,  0,  0,  0],
    [ 0,  0, -1,  0,  0,  1,  1,  0,  0,  0,  1],
    [ 0,  0,  1,  0,  0, -1, -1,  0,  0,  0, -1],
    [ 0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  1],
    [ 0,  0,  0,  1, -1,  0,  0,  0,  0,  0,  0],
    [ 0,  0,  0,  0,  1, -1,  0,  0,  0,  0,  0],
    [ 0,  0,  0,  0,  0,  1, -1,  0,  0,  0,  0],
    [ 0,  0,  0,  0,  0,  0,  1, -1,  0,  0,  0],
    [ 0,  0,  0,  0,  0,  0,  0,  1, -1,  0,  0],
    [ 0,  0,  0,  0,  0,  0,  0,  0,  1, -1,  0],
    [ 0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -1],
    [-1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
    [ 0, -1,  0,  0,  0,  0,  0, -1,  0,  0,  0],
    [ 0,  3,-10,  0,  0,  0,  0,  0,  0,  0,  0],
    [ 0,  0, -(1/2 : ℚ), 0, 0, 0, 0, 0, 0, 0, 0],
    [ 0,  1,  1, -1,  0,  0,  0,  0,  0, -1,  0],
    [ 0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0],
    [ 0,  0,  0,  1,  0,  0, -1,  1,  0,  0,  0],
    [ 0,  0,  0,  0,  0,  1,  1,  0,  0,  0,  0],
    [ 0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0],
    [ 0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0],
    [ 1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
    [ 0, -3, 10,  0,  0,  0,  0,  0,  0,  0,  0] ]

/-- Exact 13x24 conservation-law matrix L from Eq. (eq:conserLaws) (L424-L440) over Q. -/
def consList : List (List ℚ) :=
  [ [ 0, 0,   0, 0,   0,   0,   0,   0,   0,   0,  0, 0,  0, 0,  1,  0, 0,  0,  0,  0,  0,  0, 0, 1],
    [ 0, 0,   0, 0,   0,   0,   0,   0,   0,   0,  0, 0,  1, 0,  0,  0, 0,  0,  0,  0,  0,  0, 1, 0],
    [ 3, 0,  10, 0, -10, -10, -10, -20, -30, -33,  0, 0, -3, 0, -1,  0, 0,  0,  0,  0,  0, 33, 0, 0],
    [-3, 0, -10, 0,  10,  10,  10,  20,  30,  33,  0, 0,  3, 0,  1,  0, 0,  0,  0,  0, 33,  0, 0, 0],
    [-6, 0, -20, 0,  20,  20,  20,   7,  -6,   0,  0, 0,  6, 0,  2,  0, 0,  0,  0, 33,  0,  0, 0, 0],
    [-3, 0, -10, 0,  10, -23, -23, -13,  30,   0,  0, 0,  3, 0,  1,  0, 0,  0, 33,  0,  0,  0, 0, 0],
    [ 3, 0,  10, 0, -10,  23,  23,  13,   3,   0,  0, 0, -3, 0, -1,  0, 0, 33,  0,  0,  0,  0, 0, 0],
    [-1, 0,   1, 0,  -1,   0,   0,  -1,  -2,  -1, -1, 0,  1, 0,  0,  0, 1,  0,  0,  0,  0,  0, 0, 0],
    [ 3, 0,  -1, 0,   1,   1,   1,   2,   3,   0,  0, 0, -3, 0, -1, 22, 0,  0,  0,  0,  0,  0, 0, 0],
    [ 1, 0,   0, 0,   0,   0,   0,   0,   0,   0,  0, 0, -1, 1,  0,  0, 0,  0,  0,  0,  0,  0, 0, 0],
    [ 0, 0,   0, 0,   1,   1,   1,   1,   1,   1,  1, 1,  0, 0,  0,  0, 0,  0,  0,  0,  0,  0, 0, 0],
    [ 0, 0,   1, 1,   0,   0,   0,   0,   0,   0,  0, 0,  0, 0,  0,  0, 0,  0,  0,  0,  0,  0, 0, 0],
    [ 1, 1,   0, 0,   0,   0,   0,   0,   0,   0,  0, 0,  0, 0,  0,  0, 0,  0,  0,  0,  0,  0, 0, 0] ]

def stoichMat : Matrix (Fin 24) (Fin 11) ℚ :=
  Matrix.of (fun i j => ((stoichList.getD i.val []).getD j.val 0))

def consMat : Matrix (Fin 13) (Fin 24) ℚ :=
  Matrix.of (fun i j => ((consList.getD i.val []).getD j.val 0))

/-- Reaction Gibbs free energy Delta_r G'_rho = sum_i S_i^rho * mu_i (L283). -/
def rxnDeltaG (mu : Fin 24 → ℝ) (rho : Fin 11) : ℝ :=
  ∑ i : Fin 24, (stoichMat i rho : ℝ) * mu i

/-- Nonconservative force F_ATPc from Eq. (eq:ncforce1a) (L533). -/
noncomputable def forceATPc (mu : Fin 24 → ℝ) : ℝ :=
  -(mu 17) / 11 - mu 12 + mu 22 + 2 * mu 19 / 11 + mu 18 / 11 -
    mu 21 / 11 + mu 20 / 11 + mu 16 - 3 * mu 15 / 22 - mu 13

/-- Nonconservative force F_Hc+ from Eq. (eq:ncforce2a) (L539). -/
noncomputable def forceHc (mu : Fin 24 → ℝ) : ℝ :=
  -(mu 17) / 33 + 2 * mu 19 / 33 + mu 18 / 33 - mu 21 / 33 +
    mu 20 / 33 + mu 23 - mu 14 - mu 15 / 22

/-- Statement 1: All five exact dynamical conservation laws of the 18-ODE system (L250-L267),
    together with the published L257 sign erratum in d_t[Ca]_ER whose stray leading minus sign
    violates total Ca2+ conservation by 2 * (J_ERout - J_SERCA) != 0 whenever J_SERCA != J_ERout. -/
def Statement18ODEConservationLaws : Prop :=
  ∀ (g : MitoGeom) (f : MitoFluxes),
    let dADPc := -g.delta * f.jANT + f.jHyd + (1 / 2) * f.jSERCA
    let dATPc := g.delta * f.jANT - f.jHyd - (1 / 2) * f.jSERCA
    let dADPm := f.jANT - f.jF1 - f.jSL
    let dATPm := -f.jANT + f.jF1 + f.jSL
    let dNADm := f.jOx - f.jIDH - f.jKGDH - f.jMDH
    let dNADHm := -f.jOx + f.jIDH + f.jKGDH + f.jMDH
    let dOAA := f.jMDH - f.jCS
    let dCIT := f.jCS - f.jACO
    let dISOC := f.jACO - f.jIDH
    let daKG := f.jIDH - f.jKGDH
    let dSCoA := f.jKGDH - f.jSL
    let dSUC := f.jSL - f.jSDH
    let dFUM := f.jSDH - f.jFH
    let dMAL := f.jFH - f.jMDH
    let dCac := (g.fc / g.gamma) * (-f.jSERCA + f.jERout + g.delta * (f.jNCX - f.jUNI))
    let dCam := (g.fm / g.gamma) * (f.jUNI - f.jNCX)
    let dCaER_true := (g.fER / (g.gamma * g.alpha)) * (f.jSERCA - f.jERout)
    let dCaER_printedL257 := -(g.fER / (g.gamma * g.alpha)) * (f.jSERCA - f.jERout)
    dADPc + dATPc = 0 ∧
    dADPm + dATPm = 0 ∧
    dNADm + dNADHm = 0 ∧
    dOAA + dCIT + dISOC + daKG + dSCoA + dSUC + dFUM + dMAL = 0 ∧
    (g.gamma / g.fc) * dCac + (g.delta * g.gamma / g.fm) * dCam +
      (g.alpha * g.gamma / g.fER) * dCaER_true = 0 ∧
    (g.gamma / g.fc) * dCac + (g.delta * g.gamma / g.fm) * dCam +
      (g.alpha * g.gamma / g.fER) * dCaER_printedL257 = 2 * (f.jERout - f.jSERCA)

/-- Statement 2: Exact left-nullspace property L * S = 0 for all 13 x 11 entries (L386-L440). -/
def StatementConservationMatrixNullspace : Prop :=
  consMat * stoichMat = 0

/-- Statement 3: Exact decomposition of F_ATPc (L533 = L563) and F_Hc+ (L539 = L570)
    into elementary reaction Gibbs free energies for arbitrary chemical potentials mu. -/
def StatementNonconservativeForceDecompositions : Prop :=
  ∀ mu : Fin 24 → ℝ,
    let dGTCA := rxnDeltaG mu 3 + rxnDeltaG mu 4 + rxnDeltaG mu 5 + rxnDeltaG mu 6 +
      rxnDeltaG mu 7 + rxnDeltaG mu 8 + rxnDeltaG mu 9 + rxnDeltaG mu 10
    forceATPc mu = rxnDeltaG mu 0 + (10 / 11) * rxnDeltaG mu 1 +
      (3 / 11) * rxnDeltaG mu 2 + (1 / 11) * dGTCA ∧
    forceHc mu = -(1 / 33) * rxnDeltaG mu 1 + (1 / 11) * rxnDeltaG mu 2 +
      (1 / 33) * dGTCA

/-- Statement 4: Second Law of thermodynamics implies 0 <= eta_bar <= 1 with unit efficiency
    iff entropy production vanishes (L105, L125, L639-L650). -/
def StatementSecondLawEfficiencyBound : Prop :=
  ∀ wIn wOut wDriv Tsigma : ℝ,
    Tsigma = wIn + wOut + wDriv →
    0 ≤ Tsigma →
    wOut ≤ 0 →
    0 < wIn + wDriv →
    let etaBar := -wOut / (wIn + wDriv)
    0 ≤ etaBar ∧ etaBar ≤ 1 ∧ (etaBar = 1 ↔ Tsigma = 0)

/-- Statement 5: Individual reaction entropy production non-negativity (L276),
    net TCA internal cancellation, and periodic driving work balance (L623). -/
def StatementEntropyProductionAndDrivingWork : Prop :=
  (∀ J dG T : ℝ, 0 < T → J * dG ≤ 0 → 0 ≤ -(J * dG) / T) ∧
  (∀ Tsigma wNc wDriv : ℝ, Tsigma = wNc + wDriv → wDriv = Tsigma - wNc) ∧
  (∀ mu : Fin 24 → ℝ,
    let dGTCA := rxnDeltaG mu 3 + rxnDeltaG mu 4 + rxnDeltaG mu 5 + rxnDeltaG mu 6 +
      rxnDeltaG mu 7 + rxnDeltaG mu 8 + rxnDeltaG mu 9 + rxnDeltaG mu 10
    dGTCA = mu 0 - mu 1 + 3 * mu 2 - 3 * mu 3 - mu 13 - 2 * mu 16 - mu 17 +
      mu 18 + 2 * mu 19 + mu 20 - mu 21)

theorem nonvacuous :
    ∃ g : MitoGeom, ∃ f : MitoFluxes, g.delta = 1 ∧ f.jANT = 1 :=
  ⟨⟨1, 1, 1, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero,
    one_ne_zero, one_ne_zero⟩,
   ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, rfl, rfl⟩

end BioProblems.MitochondrialCalciumEnergetics
