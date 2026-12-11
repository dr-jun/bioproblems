import Mathlib

/-!
# Dendritic Spine Neck Compartmentalization Biophysics (Tønnesen et al., 2014)

Source: Tønnesen J, Katona G, Rózsa B, Nägerl UV (2014),
*Spine neck plasticity regulates compartmentalization of synapses*,
Nature Neuroscience (DOI `10.1038/nn.3682`, PMID `24657968`).

We formalize the core biophysical compartmentalization model from Results and Online Methods:
1. **Diffusional Compartmentalization & Morphological Scaling** (Results, Eq. 1, Fig. 3b–g;
   Online Methods, "STED microscope and imaging" & "FRAP experiments"):
   The FRAP recovery time constant `τ = V · L / (D · A)` for a spheroidal/spherical spine head
   (`V = (4/3) π (w_h/2)^2 (h_L/2)`) coupled via a cylindrical neck (`A = π (w_n/2)^2`) cancels
   `π` identically to `τ = 2 w_h^2 h_L L / (3 D w_n^2)` (and `2 w_h^3 L / (3 D w_n^2)` for
   spherical heads). We formalize exact inverse-square scaling in neck width `w_n`, cubic scaling
   in head width `w_h`, exact sensitivity derivatives (`HasDerivAt`) giving log-elasticities
   `-2` and `+3`, strict monotonicity, and geometry-independent tracer diffusivity ratios.
2. **Ohm–Fick Neck Resistance Equivalence & LTP Biochemical–Electrical Dissociation** (Results,
   Eqs. 2–3, Fig. 4 & Fig. 6i–l; Discussion):
   The morphological Ohm's-law estimate `R_morph = ρ · L / A` and the diffusional Fick's-law
   estimate `R_τ = ρ · D · τ / V` coincide identically under Eq. 1 (`R_τ = R_morph`), independent
   of tracer diffusivity `D` and head volume `V`. Under coordinated uLTP remodeling
   `(V, L, w_n) ↦ (α_V V, α_L L, α_w w_n)`, neck shortening (`α_L < 1`) and widening (`α_w > 1`)
   strictly lower `R_neck` by `α_L / α_w^2`, whereas biochemical compartmentalization `τ` is
   preserved iff `α_V · α_L = α_w^2`, rigorously formalizing electrical–biochemical dissociation.
3. **Passive Two-Compartment Voltage-Divider EPSP Model** (Results, Eqs. 4–5, Fig. 7a–e;
   Online Methods, "Simulations of EPSPs", following Koch & Zador 1993):
   For `R_spine = R_neck + R_dend`, `EPSP_spine = E_syn G_syn R_spine / (1 + G_syn R_spine)` and
   `EPSP_dend = E_syn G_syn R_dend / (1 + G_syn R_spine)`. We formalize Kirchhoff current
   conservation, the exact conductance- and reversal-potential-independent voltage-divider ratio
   `EPSP_spine / EPSP_dend = 1 + R_neck / R_dend`, opposite `R_neck` sensitivities (`HasDerivAt`),
   exact LTP 50%-drop relative-change identities, and the sharp AM–GM upper bound on spine EPSP
   suppression attained at `R_neck* = √(2 R_dend (1 + G_syn R_dend) / G_syn)`.
-/

namespace BioProblems.Statements.SpineNeckCompartmentalization

/-- Circular cross-sectional area `A = π (w_n / 2)^2` of a cylindrical spine neck of FWHM
width (diameter) `wNeck` (Results, Eqs. 1–2; Online Methods, "STED microscope and imaging"). -/
noncomputable def neckArea (wNeck : ℝ) : ℝ :=
  Real.pi * (wNeck / 2) ^ 2

/-- Spheroidal spine head volume `V = (4/3) π (w_h / 2)^2 (0.5 · h_L)` as defined in Online
Methods ("STED microscope and imaging", p. 26). -/
noncomputable def spheroidHeadVolume (wHead hLen : ℝ) : ℝ :=
  (4 / 3) * Real.pi * (wHead / 2) ^ 2 * (hLen / 2)

/-- Spherical specialization (`hLen = wHead`) of the spine head volume, `V = (π / 6) w_h^3`,
underlying the cubic head-width dependence in Fig. 3c. -/
noncomputable def sphericalHeadVolume (wHead : ℝ) : ℝ :=
  spheroidHeadVolume wHead wHead

/-- Eq. 1 (Results, p. 7): compartmental FRAP diffusion recovery time constant
`τ = V · L / (D · A)` for head volume `V`, neck length `L`, diffusivity `D`, and neck area `A`. -/
noncomputable def tauDiff (V L D A : ℝ) : ℝ :=
  V * L / (D * A)

/-- Geometric form of Eq. 1 for a spheroidal spine head `(wHead, hLen)` and cylindrical neck
`(L, wNeck)`. -/
noncomputable def tauGeom (wHead hLen L D wNeck : ℝ) : ℝ :=
  tauDiff (spheroidHeadVolume wHead hLen) L D (neckArea wNeck)

/-- Spherical-head geometric form of Eq. 1 (`hLen = wHead`), scaling as `wHead^3 / wNeck^2`. -/
noncomputable def tauSphere (wHead L D wNeck : ℝ) : ℝ :=
  tauDiff (sphericalHeadVolume wHead) L D (neckArea wNeck)

/-- Eq. 2 (Results, p. 8): Ohm's-law morphological spine neck electrical resistance
`R_morph = ρ · L / A`, where `ρ` is cytoplasmic resistivity (`150 Ω·cm = 1.5 MΩ·μm`). -/
noncomputable def rNeckMorph (rho L A : ℝ) : ℝ :=
  rho * L / A

/-- Cylindrical-neck morphological electrical resistance `R_morph(ρ, L, w_n) = ρ L / (π (w_n/2)^2)`. -/
noncomputable def rNeckMorphGeom (rho L wNeck : ℝ) : ℝ :=
  rNeckMorph rho L (neckArea wNeck)

/-- Eq. 3 (Results, p. 8): Fick's-law diffusional spine neck electrical resistance
`R_τ = ρ · D · τ / V` estimated from FRAP recovery time constant `τ`. -/
noncomputable def rNeckTau (rho D tau V : ℝ) : ℝ :=
  rho * D * tau / V

/-- Total series spine input resistance `R_spine = R_neck + R_dend` (Results, p. 13;
Online Methods, "Simulations of EPSPs", p. 29). -/
def rSpine (rNeck rDend : ℝ) : ℝ :=
  rNeck + rDend

/-- Eq. 4 (Results, p. 12–13; Online Methods, p. 29): steady-state passive spine-head EPSP
amplitude `EPSP_spine = E_syn · G_syn · R_spine / (1 + G_syn · R_spine)`. -/
noncomputable def epspSpine (eSyn gSyn rNeck rDend : ℝ) : ℝ :=
  eSyn * gSyn * rSpine rNeck rDend / (1 + gSyn * rSpine rNeck rDend)

/-- Eq. 5 (Results, p. 13; Online Methods, p. 29): steady-state passive dendritic-shaft EPSP
amplitude `EPSP_dend = E_syn · G_syn · R_dend / (1 + G_syn · R_spine)`. -/
noncomputable def epspDend (eSyn gSyn rNeck rDend : ℝ) : ℝ :=
  eSyn * gSyn * rDend / (1 + gSyn * rSpine rNeck rDend)

/-- Target 1: Exact geometric scaling, inverse-square neck-width dependence, cubic head-width
dependence, partial derivatives (`HasDerivAt`) with log-elasticities `-2` and `+3`, strict
monotonicity, and geometry-independent tracer diffusivity ratio for Eq. 1. -/
def TargetDiffusionMorphologyScaling : Prop :=
  (∀ (wHead hLen L D wNeck : ℝ), D ≠ 0 → wNeck ≠ 0 →
    tauGeom wHead hLen L D wNeck = (2 * wHead ^ 2 * hLen * L) / (3 * D * wNeck ^ 2) ∧
    tauSphere wHead L D wNeck = (2 * wHead ^ 3 * L) / (3 * D * wNeck ^ 2)) ∧
  (∀ (wHead L D wNeck kh kL kD kn : ℝ), 0 < D → 0 < wNeck → 0 < kD → 0 < kn →
    tauSphere (kh * wHead) (kL * L) (kD * D) (kn * wNeck) =
      (kh ^ 3 * kL / (kD * kn ^ 2)) * tauSphere wHead L D wNeck) ∧
  (∀ (V L D wNeck kn : ℝ), 0 < D → 0 < wNeck → 0 < kn →
    tauDiff V L D (neckArea (kn * wNeck)) = (1 / kn ^ 2) * tauDiff V L D (neckArea wNeck)) ∧
  (∀ (V L D wNeck : ℝ), 0 < V → 0 < L → 0 < D → 0 < wNeck →
    HasDerivAt (fun w => tauDiff V L D (neckArea w))
      (-(2 / wNeck) * tauDiff V L D (neckArea wNeck)) wNeck) ∧
  (∀ (wHead L D wNeck : ℝ), 0 < wHead → 0 < L → 0 < D → 0 < wNeck →
    HasDerivAt (fun wh => tauSphere wh L D wNeck)
      ((3 / wHead) * tauSphere wHead L D wNeck) wHead) ∧
  (∀ (V L D w1 w2 : ℝ), 0 < V → 0 < L → 0 < D → 0 < w1 → w1 < w2 →
    tauDiff V L D (neckArea w2) < tauDiff V L D (neckArea w1)) ∧
  (∀ (h1 h2 L D wNeck : ℝ), 0 < h1 → h1 < h2 → 0 < L → 0 < D → 0 < wNeck →
    tauSphere h1 L D wNeck < tauSphere h2 L D wNeck) ∧
  (∀ (V L D1 D2 A : ℝ), 0 < V → 0 < L → 0 < D1 → 0 < D2 → 0 < A →
    tauDiff V L D1 A / tauDiff V L D2 A = D2 / D1)

/-- Target 2: Exact Ohm–Fick equivalence `R_morph = R_τ` (Eqs. 1–3), tracer-independence of `R_τ`,
cylindrical neck resistance scaling under remodeling, and the exact LTP biochemical–electrical
dissociation criterion (`τ` is invariant iff `α_V · α_L = α_w^2` while `R_neck` strictly drops
whenever `α_L < α_w^2`). -/
def TargetOhmFickEquivalenceAndLTPDissociation : Prop :=
  (∀ (rho V L D A : ℝ), V ≠ 0 → D ≠ 0 → A ≠ 0 →
    rNeckTau rho D (tauDiff V L D A) V = rNeckMorph rho L A) ∧
  (∀ (rho V L D1 D2 A : ℝ), 0 < rho → 0 < V → 0 < L → 0 < D1 → 0 < D2 → 0 < A →
    tauDiff V L D1 A = (V / (rho * D1)) * rNeckMorph rho L A ∧
    rNeckTau rho D1 (tauDiff V L D1 A) V = rNeckTau rho D2 (tauDiff V L D2 A) V) ∧
  (∀ (rho L wNeck alphaL alphaW : ℝ),
    0 < rho → 0 < L → 0 < wNeck → 0 < alphaL → 0 < alphaW →
    rNeckMorphGeom rho (alphaL * L) (alphaW * wNeck) =
      (alphaL / alphaW ^ 2) * rNeckMorphGeom rho L wNeck ∧
    (alphaL < 1 → 1 < alphaW →
      rNeckMorphGeom rho (alphaL * L) (alphaW * wNeck) < rNeckMorphGeom rho L wNeck)) ∧
  (∀ (rho V L D wNeck alphaV alphaL alphaW : ℝ),
    0 < rho → 0 < V → 0 < L → 0 < D → 0 < wNeck →
    0 < alphaV → 0 < alphaL → 0 < alphaW →
    tauDiff (alphaV * V) (alphaL * L) D (neckArea (alphaW * wNeck)) =
      (alphaV * alphaL / alphaW ^ 2) * tauDiff V L D (neckArea wNeck) ∧
    (tauDiff (alphaV * V) (alphaL * L) D (neckArea (alphaW * wNeck)) =
      tauDiff V L D (neckArea wNeck) ↔ alphaV * alphaL = alphaW ^ 2) ∧
    (alphaL < alphaW ^ 2 → alphaV = alphaW ^ 2 / alphaL →
      rNeckMorphGeom rho (alphaL * L) (alphaW * wNeck) < rNeckMorphGeom rho L wNeck ∧
      tauDiff (alphaV * V) (alphaL * L) D (neckArea (alphaW * wNeck)) =
        tauDiff V L D (neckArea wNeck)))

/-- Target 3: Exact two-compartment passive spine circuit (Eqs. 4–5): Kirchhoff current
conservation, exact voltage-divider ratio `EPSP_spine / EPSP_dend = 1 + R_neck / R_dend`
strictly independent of `G_syn` and `E_syn`, opposite exact `R_neck` sensitivities (`HasDerivAt`),
exact 50%-drop LTP fractional-change identities, and the sharp AM–GM upper bound on spine-head
EPSP attenuation attained at `R_neck* = √(2 R_dend (1 + G_syn R_dend) / G_syn)`. -/
def TargetTwoCompartmentEPSPDivider : Prop :=
  (∀ (eSyn gSyn rNeck rDend : ℝ), 0 < eSyn → 0 < gSyn → 0 < rNeck → 0 < rDend →
    let vs := epspSpine eSyn gSyn rNeck rDend
    let vd := epspDend eSyn gSyn rNeck rDend
    gSyn * (eSyn - vs) = (vs - vd) / rNeck ∧ (vs - vd) / rNeck = vd / rDend) ∧
  (∀ (eSyn gSyn rNeck rDend : ℝ), 0 < eSyn → 0 < gSyn → 0 ≤ rNeck → 0 < rDend →
    epspSpine eSyn gSyn rNeck rDend / epspDend eSyn gSyn rNeck rDend = 1 + rNeck / rDend ∧
    epspDend eSyn gSyn rNeck rDend / epspSpine eSyn gSyn rNeck rDend = rDend / (rNeck + rDend) ∧
    0 < epspDend eSyn gSyn rNeck rDend ∧
    epspDend eSyn gSyn rNeck rDend ≤ epspSpine eSyn gSyn rNeck rDend ∧
    epspSpine eSyn gSyn rNeck rDend < eSyn ∧
    (0 < rNeck → epspDend eSyn gSyn rNeck rDend < epspSpine eSyn gSyn rNeck rDend)) ∧
  (∀ (e1 e2 g1 g2 rNeck rDend : ℝ),
    0 < e1 → 0 < e2 → 0 < g1 → 0 < g2 → 0 ≤ rNeck → 0 < rDend →
    epspSpine e1 g1 rNeck rDend / epspDend e1 g1 rNeck rDend =
      epspSpine e2 g2 rNeck rDend / epspDend e2 g2 rNeck rDend) ∧
  (∀ (eSyn gSyn rNeck rDend : ℝ), 0 < eSyn → 0 < gSyn → 0 ≤ rNeck → 0 < rDend →
    HasDerivAt (fun r => epspSpine eSyn gSyn r rDend)
      (eSyn * gSyn / (1 + gSyn * (rNeck + rDend)) ^ 2) rNeck ∧
    HasDerivAt (fun r => epspDend eSyn gSyn r rDend)
      (-(eSyn * gSyn ^ 2 * rDend) / (1 + gSyn * (rNeck + rDend)) ^ 2) rNeck ∧
    HasDerivAt (fun g => epspSpine eSyn g rNeck rDend)
      (eSyn * (rNeck + rDend) / (1 + gSyn * (rNeck + rDend)) ^ 2) gSyn ∧
    HasDerivAt (fun g => epspDend eSyn g rNeck rDend)
      (eSyn * rDend / (1 + gSyn * (rNeck + rDend)) ^ 2) gSyn) ∧
  (∀ (eSyn gSyn rNeck rDend : ℝ), 0 < eSyn → 0 < gSyn → 0 < rNeck → 0 < rDend →
    (1 / 2) * epspSpine eSyn gSyn rNeck rDend < epspSpine eSyn gSyn (rNeck / 2) rDend ∧
    epspSpine eSyn gSyn (rNeck / 2) rDend < epspSpine eSyn gSyn rNeck rDend ∧
    (epspSpine eSyn gSyn rNeck rDend - epspSpine eSyn gSyn (rNeck / 2) rDend) /
        epspSpine eSyn gSyn rNeck rDend =
      (rNeck / 2) / ((rNeck + rDend) * (1 + gSyn * (rNeck / 2 + rDend))) ∧
    epspDend eSyn gSyn rNeck rDend < epspDend eSyn gSyn (rNeck / 2) rDend ∧
    epspDend eSyn gSyn (rNeck / 2) rDend < 2 * epspDend eSyn gSyn rNeck rDend ∧
    (epspDend eSyn gSyn (rNeck / 2) rDend - epspDend eSyn gSyn rNeck rDend) /
        epspDend eSyn gSyn rNeck rDend =
      (gSyn * (rNeck / 2)) / (1 + gSyn * (rNeck / 2 + rDend)) ∧
    (epspSpine eSyn gSyn rNeck rDend - epspSpine eSyn gSyn (rNeck / 2) rDend) /
        epspSpine eSyn gSyn rNeck rDend ≤
      1 / (2 * (1 + (3 / 2) * gSyn * rDend +
        Real.sqrt (2 * gSyn * rDend * (1 + gSyn * rDend))))) ∧
  (∀ (eSyn gSyn rDend : ℝ), 0 < eSyn → 0 < gSyn → 0 < rDend →
    let rStar := Real.sqrt (2 * rDend * (1 + gSyn * rDend) / gSyn)
    0 < rStar ∧
    (epspSpine eSyn gSyn rStar rDend - epspSpine eSyn gSyn (rStar / 2) rDend) /
        epspSpine eSyn gSyn rStar rDend =
      1 / (2 * (1 + (3 / 2) * gSyn * rDend +
        Real.sqrt (2 * gSyn * rDend * (1 + gSyn * rDend)))))

/-- Non-vacuity witness using Tønnesen et al. (2014) exact published biophysical parameters:
- `R_dend = 50 MΩ`, `R_neck = 56 MΩ` (median, Fig. 4b & Fig. 7a), `E_syn = +70 mV`,
  `G_syn = 0.5 nS = 1/2000 MΩ⁻¹` (Online Methods, p. 29):
  `EPSP_spine = 3710/1053 mV`, `EPSP_dend = 1750/1053 mV`, ratio `53/25 = 2.12`.
- After a 50% LTP drop in `R_neck` (`56 → 28 MΩ`): `EPSP_spine = 2730/1039 mV` (`-25.4%`)
  while `EPSP_dend = 1750/1039 mV` (`+1.35%`).
- Published YFP/Alexa-488 diffusivities `D_yfp = 16 μm²/s`, `D_alexa = 120 μm²/s`, cytoplasmic
  resistivity `ρ = 150 Ω·cm = 3/2 MΩ·μm`, and median organotypic spine dimensions
  (`w_n = 147 nm`, `L = 667 nm`, `w_h = 519 nm`, Table 1). -/
theorem nonvacuous :
    epspSpine 70 (1 / 2000) 56 50 = 3710 / 1053 ∧
    epspDend 70 (1 / 2000) 56 50 = 1750 / 1053 ∧
    epspSpine 70 (1 / 2000) 56 50 / epspDend 70 (1 / 2000) 56 50 = 53 / 25 ∧
    epspSpine 70 (1 / 2000) 28 50 = 2730 / 1039 ∧
    epspDend 70 (1 / 2000) 28 50 = 1750 / 1039 ∧
    tauSphere (519 / 1000) (667 / 1000) 16 (147 / 1000) = 3453537239 / 19208000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold epspSpine rSpine; norm_num
  · unfold epspDend rSpine; norm_num
  · unfold epspSpine epspDend rSpine; norm_num
  · unfold epspSpine rSpine; norm_num
  · unfold epspDend rSpine; norm_num
  · unfold tauSphere tauDiff sphericalHeadVolume spheroidHeadVolume neckArea
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num

end BioProblems.Statements.SpineNeckCompartmentalization
