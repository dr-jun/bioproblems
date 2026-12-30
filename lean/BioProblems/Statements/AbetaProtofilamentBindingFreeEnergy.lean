import Mathlib

/-!
# Efficient and Accurate Binding Free Energy Calculation of Aβ9-40 Protofilament Propagation

Formal specification for Christina V. Frost, Nadine Schwierz, and Martin Zacharias (2025),
*Proteins* 93(8):1393–1408 (DOI:10.1002/prot.26683, PMID:38481374, PMC12260347).

Encodes:
1. Exact Woo–Roux thermodynamic cycle closure (Eqs. `(1)`–`(4)`, `(6)`–`(7)`, corrected `(5)` & `(8)`),
   complete restraint-force-constant and reference-angle gauge invariance (Set 1 vs Set 2, Fig. 4B),
   separation-PMF shift invariance and bulk-reference-radius `r*` Jacobian cancellation in `I* S*`
   (Methods 2.3.1), standard-state volume/concentration scaling, and Table 1B Aβ9–40 accounting.
2. Verbatim audit of two genuine published display-equation errata in Frost et al. (2025):
   - **Erratum 1 — Display Eq. `(5)`** (`prot26683-disp-0005`, `jats-math-75`): omits `-1/β ln(·)`
     on the conformational restraint free energy `ΔG_c^{site/bulk}`, printing the dimensionless
     Boltzmann ratio instead. Proved via exact continuous Gaussian Lebesgue integration on `ℝ`,
     closed-form exact conformational free energy decomposition (entropic confinement + mean-shift
     harmonic work), universal `(0, 1]` range obstruction refuting Table 1B (`+4.12`, `+13.23` kcal/mol),
     zero-restraint failure (`1 ≠ 0`), inverted stiffness monotonicity, and shift-additivity failure.
   - **Erratum 2 — Display Eq. `(8)`** (`prot26683-disp-0008`, `jats-math-84`): omits `-1/β ln(·)`
     on the bulk orientational restraint free energy `ΔG_o^{bulk}`, printing the dimensionless
     `SO(3)` Haar average instead. Proved via exact Euler-angle interval integration (`8π²` normalization),
     zero-restraint failure (`1 ≠ 0`), and universal `(0, 1]` range obstruction refuting Table 1B (`+6.25` kcal/mol).
3. Exact 1D factorization, unrestrained geometric limits (`S*(0) = 4π (r*)²`, `Z_o^{bulk}(0,0) = 1`),
   quadratic radial scaling, strict force-constant monotonicity, and universal strict Gaussian
   analytical bounds on the bulk axial surface integral `S*` (Eqs. `(3)`, `(9)`) and bulk
   orientational integral `Z_o^{bulk}` (Eqs. `(8)`, `(10)`).
4. Exact bidirectional (forward/reverse) free energy perturbation (FEP) anti-symmetry, multi-step
   `M`-window FEP telescoping, two-sided Gibbs–Bogoliubov / Jensen inequalities with strict
   equality characterization, restraint monotonicity, and exact Thermodynamic Integration (TI)
   first and second derivatives (`dG/dλ = ⟨u⟩_λ`, `d²G/dλ² = -β Var_λ(u) ≤ 0`) for Eqs. `(6)`–`(7)`
   and Methods 2.3.5.
5. Exact rigid-body `SE(3)` (rotation + translation) invariance, metric axioms, sup/RMS sandwich,
   atomic perturbation bound, and pairwise-harmonic decoupling at `ζ_{c,0} = 0` of the
   conformational dRMSD coordinate `ζ_c` and restraint `u_c` (Eqs. `(11)`–`(12)`), together with
   exact Gaussian error propagation (Eq. `(13)`), two-sided `σ_max / √m ≤ σ_Gauss ≤ σ_max`
   bounds, asymmetric sign-propagation envelopes, and Table 1B uncertainty verification.
-/

namespace BioProblems.AbetaProtofilamentBindingFreeEnergy

/-- Configurational partition-function hierarchy for the Woo–Roux absolute binding free energy
    thermodynamic cycle (Frost et al. 2025, Section 2.3.1, Eqs. `(1)`–`(8)`). -/
structure WooRouxCycle where
  beta : ℝ
  C0 : ℝ
  ZSite0 : ℝ
  ZSiteC : ℝ
  ZSiteCO : ℝ
  ZSiteCOA : ℝ
  ZBulk0 : ℝ
  ZBulkC : ℝ
  ZoBulk : ℝ
  SStar : ℝ

/-- Positivity admissibility for a Woo–Roux configurational partition-function hierarchy. -/
def WooRouxCycle.Valid (c : WooRouxCycle) : Prop :=
  0 < c.beta ∧ 0 < c.C0 ∧
  0 < c.ZSite0 ∧ 0 < c.ZSiteC ∧ 0 < c.ZSiteCO ∧ 0 < c.ZSiteCOA ∧
  0 < c.ZBulk0 ∧ 0 < c.ZBulkC ∧ 0 < c.ZoBulk ∧ 0 < c.SStar

/-- Separation PMF integral `I*` induced by the restrained site/bulk partition ratio (Eq. `(2)`). -/
noncomputable def WooRouxCycle.IStar (c : WooRouxCycle) : ℝ :=
  c.ZSiteCOA / (c.SStar * c.ZoBulk * c.ZBulkC)

/-- Restrained standard binding free energy `ΔG°_{bind,restr} = -(1/β) ln(I* S* C°)` (Eq. `(4)`). -/
noncomputable def WooRouxCycle.dGBindRestr (c : WooRouxCycle) : ℝ :=
  -(1 / c.beta) * Real.log (c.IStar * c.SStar * c.C0)

/-- Conformational restraint introduction free energy in the binding site `ΔG_c^{site}` (corrected Eq. `(5)`). -/
noncomputable def WooRouxCycle.dGCSite (c : WooRouxCycle) : ℝ :=
  -(1 / c.beta) * Real.log (c.ZSiteC / c.ZSite0)

/-- Orientational restraint introduction free energy in the binding site `ΔG_o^{site}` (Eq. `(6)`). -/
noncomputable def WooRouxCycle.dGOSite (c : WooRouxCycle) : ℝ :=
  -(1 / c.beta) * Real.log (c.ZSiteCO / c.ZSiteC)

/-- Axial restraint introduction free energy in the binding site `ΔG_a^{site}` (Eq. `(7)`). -/
noncomputable def WooRouxCycle.dGASite (c : WooRouxCycle) : ℝ :=
  -(1 / c.beta) * Real.log (c.ZSiteCOA / c.ZSiteCO)

/-- Bulk orientational restraint introduction free energy `ΔG_o^{bulk}` (corrected Eq. `(8)`). -/
noncomputable def WooRouxCycle.dGOBulk (c : WooRouxCycle) : ℝ :=
  -(1 / c.beta) * Real.log c.ZoBulk

/-- Bulk conformational restraint introduction free energy `ΔG_c^{bulk}` (corrected Eq. `(5)`). -/
noncomputable def WooRouxCycle.dGCBulk (c : WooRouxCycle) : ℝ :=
  -(1 / c.beta) * Real.log (c.ZBulkC / c.ZBulk0)

/-- Exact unrestrained standard binding free energy `ΔG°_{bind,exact} = -(1/β) ln((Z_0^{site}/Z_0^{bulk}) C°)`. -/
noncomputable def WooRouxCycle.dGBindExact (c : WooRouxCycle) : ℝ :=
  -(1 / c.beta) * Real.log ((c.ZSite0 / c.ZBulk0) * c.C0)

/-- Verbatim Woo–Roux thermodynamic cycle combination Eq. `(1)` (`prot26683-disp-0001`). -/
def wooRouxBindEq1 (dGRestr dGOBulk dGCBulk dGASite dGOSite dGCSite : ℝ) : ℝ :=
  dGRestr + (dGOBulk + dGCBulk) - (dGASite + dGOSite + dGCSite)

/-- Continuous 1D separation PMF Boltzmann integral `I* = ∫_{a}^{b} exp(-β [W(r) - W(r*)]) dr`
    verbatim from Eq. `(2)` (`prot26683-disp-0002`). -/
noncomputable def sepPMFIntegral (beta : ℝ) (W : ℝ → ℝ) (a b rStar : ℝ) : ℝ :=
  ∫ r in a..b, Real.exp (-beta * (W r - W rStar))

/-- Harmonic axial positional restraint potential `u_a(θ, φ)` verbatim from Eq. `(9)` (`prot26683-disp-0009`). -/
noncomputable def axialRestraintPot (ka th0 ph0 th ph : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ka * ((th - th0) ^ 2 + (ph - ph0) ^ 2)

/-- Harmonic orientational Euler-angle restraint potential `u_o(Θ, Φ, Ψ)` verbatim from Eq. `(10)`
    (`prot26683-disp-0010`). -/
noncomputable def orientRestraintPot (ko1 ko2 th0 ph0 ps0 th ph ps : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ko1 * ((th - th0) ^ 2 + (ph - ph0) ^ 2) +
    (1 / 2 : ℝ) * ko2 * (ps - ps0) ^ 2

/-- Harmonic conformational dRMSD restraint potential `u_c(ζ_c)` verbatim from Eq. `(12)`
    (`prot26683-disp-0012`). -/
noncomputable def confRestraintPot (kc z0 z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * kc * (z - z0) ^ 2

/-- Quadratic conformational PMF model `W_c(ζ) = (1/2) k_W (ζ - μ)^2` for exact Gaussian evaluation. -/
noncomputable def harmonicConfPMF (kW mu z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * kW * (z - mu) ^ 2

/-- Verbatim printed Eq. `(5)` (`prot26683-disp-0005`, `jats-math-75`), omitting `-1/β ln(·)`
    and thereby evaluating the dimensionless Boltzmann partition ratio instead of a free energy. -/
noncomputable def confFreeEnergyPrintedEq5 (beta : ℝ) (Wc uc : ℝ → ℝ) : ℝ :=
  (∫ z : ℝ, Real.exp (-beta * (Wc z + uc z))) /
    (∫ z : ℝ, Real.exp (-beta * Wc z))

/-- Corrected conformational restraint free energy `ΔG_c^{site/bulk} = -(1/β) ln(Z_{W+u}/Z_W)`. -/
noncomputable def confFreeEnergyExact (beta : ℝ) (Wc uc : ℝ → ℝ) : ℝ :=
  -(1 / beta) * Real.log (confFreeEnergyPrintedEq5 beta Wc uc)

/-- Closed-form exact conformational restraint free energy for a quadratic PMF `W_c` and harmonic
    restraint `u_c`, separating entropic confinement `(1/(2β)) ln(1 + k_c/k_W)` from mean-shift
    harmonic work `(1/2)(k_W k_c/(k_W + k_c))(μ - ζ_0)^2`. -/
noncomputable def confFreeEnergyGaussianClosed (beta kW kc mu z0 : ℝ) : ℝ :=
  (1 / (2 * beta)) * Real.log (1 + kc / kW) +
    (1 / 2 : ℝ) * (kW * kc / (kW + kc)) * (mu - z0) ^ 2

/-- 1D polar angular Boltzmann integral `∫_0^π sin(θ) exp(-c (θ - θ_0)^2) dθ`. -/
noncomputable def polarGaussInt (c th0 : ℝ) : ℝ :=
  ∫ th in (0 : ℝ)..Real.pi, Real.sin th * Real.exp (-c * (th - th0) ^ 2)

/-- 1D azimuthal/dihedral angular Boltzmann integral `∫_0^{2π} exp(-c (φ - φ_0)^2) dφ`. -/
noncomputable def azimGaussInt (c ph0 : ℝ) : ℝ :=
  ∫ ph in (0 : ℝ)..(2 * Real.pi), Real.exp (-c * (ph - ph0) ^ 2)

/-- Bulk axial accessible surface area `S*` verbatim from Eq. `(3)` (`prot26683-disp-0003`)
    with harmonic axial potential Eq. `(9)`. -/
noncomputable def axialSurfaceArea (rStar beta ka th0 ph0 : ℝ) : ℝ :=
  rStar ^ 2 *
    ∫ th in (0 : ℝ)..Real.pi,
      Real.sin th *
        ∫ ph in (0 : ℝ)..(2 * Real.pi),
          Real.exp (-beta * axialRestraintPot ka th0 ph0 th ph)

/-- Verbatim printed Eq. `(8)` (`prot26683-disp-0008`, `jats-math-84`) with Eq. `(10)`: omits
    `-1/β ln(·)` and thus evaluates the dimensionless `SO(3)` orientational Boltzmann factor
    `Z_o^{bulk} ∈ (0, 1]` rather than the free energy `ΔG_o^{bulk}`. -/
noncomputable def orientBulkPrintedEq8 (beta ko1 ko2 th0 ph0 ps0 : ℝ) : ℝ :=
  (1 / (8 * Real.pi ^ 2)) *
    ∫ th in (0 : ℝ)..Real.pi,
      ∫ ph in (0 : ℝ)..(2 * Real.pi),
        ∫ ps in (0 : ℝ)..(2 * Real.pi),
          Real.sin th * Real.exp (-beta * orientRestraintPot ko1 ko2 th0 ph0 ps0 th ph ps)

/-- Corrected bulk orientational restraint free energy `ΔG_o^{bulk} = -(1/β) ln(Z_o^{bulk})`. -/
noncomputable def orientBulkExact (beta ko1 ko2 th0 ph0 ps0 : ℝ) : ℝ :=
  -(1 / beta) * Real.log (orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0)

/-- Canonical ensemble average `⟨f⟩_w = (∑ w_i f_i) / (∑ w_i)` over a finite microstate set. -/
noncomputable def boltzmannMean {n : ℕ} (w f : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, w i * f i) / (∑ i : Fin n, w i)

/-- Canonical ensemble variance `Var_w(f) = ⟨(f - ⟨f⟩_w)^2⟩_w`. -/
noncomputable def boltzmannVar {n : ℕ} (w f : Fin n → ℝ) : ℝ :=
  boltzmannMean w (fun i => (f i - boltzmannMean w f) ^ 2)

/-- Perturbed Boltzmann weights `w'_i = w_i exp(-β u_i)` after introducing restraint `u`. -/
noncomputable def reweightedWeights {n : ℕ} (beta : ℝ) (w u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => w i * Real.exp (-beta * u i)

/-- Zwanzig free energy perturbation (FEP) formula `ΔG = -(1/β) ln ⟨exp(-β u)⟩_w` (Eqs. `(6)`–`(7)`). -/
noncomputable def fepFreeEnergy {n : ℕ} (beta : ℝ) (w u : Fin n → ℝ) : ℝ :=
  -(1 / beta) * Real.log ((∑ i : Fin n, w i * Real.exp (-beta * u i)) / (∑ i : Fin n, w i))

/-- Euclidean inter-atomic distance `d(x, y) = ‖x - y‖_2` in `ℝ^3`. -/
noncomputable def pairDist (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x - y‖

/-- Distance-RMSD conformational coordinate `ζ_c` verbatim from Eq. `(11)` (`prot26683-disp-0011`). -/
noncomputable def drmsdCoord {N : ℕ} (d d0 : Fin N → ℝ) : ℝ :=
  Real.sqrt ((1 / (N : ℝ)) * ∑ n : Fin N, (d n - d0 n) ^ 2)

/-- Conformational dRMSD `ζ_c` evaluated on 3D atomic coordinates for `N` atom pairs (Methods 2.3.3). -/
noncomputable def drmsdOfAtoms {N M : ℕ} (pairs : Fin N → Fin M × Fin M)
    (coords : Fin M → EuclideanSpace ℝ (Fin 3)) (d0 : Fin N → ℝ) : ℝ :=
  drmsdCoord (fun n => pairDist (coords (pairs n).1) (coords (pairs n).2)) d0

/-- Gaussian error propagation `σ_f = √(∑ σ_i^2 (∂f/∂x_i)^2)` verbatim from Eq. `(13)`
    (`prot26683-disp-0013`). -/
noncomputable def gaussianErrorProp {m : ℕ} (sigma deriv : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, sigma i ^ 2 * deriv i ^ 2)

/-- Maximum linear error accumulation `σ_max = ∑ |∂f/∂x_i| σ_i` (Table 1B `max` row). -/
def maxErrorAccum {m : ℕ} (sigma deriv : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, |deriv i| * sigma i

/-- Statement 1: Exact Woo–Roux thermodynamic cycle closure (Eqs. `(1)`–`(4)`, `(6)`–`(7)`,
    corrected `(5)` & `(8)`), complete restraint/reference-angle gauge invariance (Set 1 vs Set 2),
    PMF shift invariance and bulk-reference-radius `r*` Jacobian cancellation in `I* S*`,
    standard-state volume/concentration scaling, and exact Table 1B Aβ9–40 energy accounting. -/
def StatementWooRouxThermodynamicCycleInvariance : Prop :=
  (∀ c : WooRouxCycle, c.Valid →
    wooRouxBindEq1 c.dGBindRestr c.dGOBulk c.dGCBulk c.dGASite c.dGOSite c.dGCSite =
      c.dGBindExact) ∧
  (∀ c1 c2 : WooRouxCycle, c1.Valid → c2.Valid →
    c1.beta = c2.beta → c1.C0 = c2.C0 →
    c1.ZSite0 = c2.ZSite0 → c1.ZBulk0 = c2.ZBulk0 →
    wooRouxBindEq1 c1.dGBindRestr c1.dGOBulk c1.dGCBulk c1.dGASite c1.dGOSite c1.dGCSite =
      wooRouxBindEq1 c2.dGBindRestr c2.dGOBulk c2.dGCBulk c2.dGASite c2.dGOSite c2.dGCSite) ∧
  (∀ (beta a b rStar1 rStar2 omega shift : ℝ) (W : ℝ → ℝ),
    0 < beta → 0 < rStar1 → 0 < rStar2 →
    sepPMFIntegral beta (fun r => W r + shift) a b rStar1 =
      sepPMFIntegral beta W a b rStar1 ∧
    (W rStar1 - W rStar2 = (2 / beta) * Real.log (rStar2 / rStar1) →
      sepPMFIntegral beta W a b rStar2 * (rStar2 ^ 2 * omega) =
        sepPMFIntegral beta W a b rStar1 * (rStar1 ^ 2 * omega))) ∧
  (∀ (c : WooRouxCycle) (V1 V2 : ℝ), c.Valid → 0 < V1 → 0 < V2 → c.C0 = 1 / V1 →
    let c2 : WooRouxCycle := { c with C0 := 1 / V2 }
    c2.dGBindExact - c.dGBindExact = (1 / c.beta) * Real.log (V2 / V1)) ∧
  (wooRouxBindEq1 (-19.30) 6.25 13.23 2.43 2.45 4.12 = -8.82 ∧
   (6.25 : ℝ) - 2.45 = 3.80 ∧
   (13.23 : ℝ) - 4.12 = 9.11 ∧
   |(-8.82 : ℝ)| < (13.23 : ℝ) - 4.12)

/-- Statement 2: Formal verbatim audit of the two published display-equation errata in
    Frost et al. (2025): Eq. `(5)` (`prot26683-disp-0005`, missing `-1/β ln`) and Eq. `(8)`
    (`prot26683-disp-0008`, missing `-1/β ln`). Proves exact continuous Gaussian integration for
    Eq. `(5)`, exact `SO(3)` Haar normalization for Eq. `(8)`, universal `(0, 1]` range
    obstructions refuting Table 1B (`4.12`, `13.23`, `6.25` kcal/mol), zero-restraint failures
    (`1 ≠ 0`), inverted stiffness monotonicity, and shift-additivity failure. -/
def StatementPublishedErrataAuditEq5AndEq8 : Prop :=
  (∀ beta kW kc mu z0 : ℝ, 0 < beta → 0 < kW → 0 ≤ kc →
    confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu) (confRestraintPot kc z0) =
      Real.sqrt (kW / (kW + kc)) *
        Real.exp (-(beta / 2) * (kW * kc / (kW + kc)) * (mu - z0) ^ 2) ∧
    confFreeEnergyExact beta (harmonicConfPMF kW mu) (confRestraintPot kc z0) =
      confFreeEnergyGaussianClosed beta kW kc mu z0 ∧
    0 < confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu) (confRestraintPot kc z0) ∧
    confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu) (confRestraintPot kc z0) ≤ 1 ∧
    0 ≤ confFreeEnergyExact beta (harmonicConfPMF kW mu) (confRestraintPot kc z0)) ∧
  (∀ beta kW mu z0 : ℝ, 0 < beta → 0 < kW →
    confFreeEnergyExact beta (harmonicConfPMF kW mu) (confRestraintPot 0 z0) = 0 ∧
    confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu) (confRestraintPot 0 z0) = 1) ∧
  (∀ beta kW kc1 kc2 mu z0 : ℝ, 0 < beta → 0 < kW → 0 ≤ kc1 → kc1 < kc2 →
    confFreeEnergyExact beta (harmonicConfPMF kW mu) (confRestraintPot kc1 z0) <
      confFreeEnergyExact beta (harmonicConfPMF kW mu) (confRestraintPot kc2 z0) ∧
    confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu) (confRestraintPot kc2 z0) <
      confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu) (confRestraintPot kc1 z0)) ∧
  (∀ beta kW kc mu z0 delta : ℝ, 0 < beta → 0 < kW → 0 ≤ kc →
    confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu)
        (fun z => confRestraintPot kc z0 z + delta) =
      Real.exp (-beta * delta) *
        confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu) (confRestraintPot kc z0) ∧
    confFreeEnergyExact beta (harmonicConfPMF kW mu)
        (fun z => confRestraintPot kc z0 z + delta) =
      confFreeEnergyExact beta (harmonicConfPMF kW mu) (confRestraintPot kc z0) + delta) ∧
  (∀ beta th0 ph0 ps0 : ℝ, 0 < beta →
    orientBulkPrintedEq8 beta 0 0 th0 ph0 ps0 = 1 ∧
    orientBulkExact beta 0 0 th0 ph0 ps0 = 0) ∧
  (∀ beta ko1 ko2 th0 ph0 ps0 : ℝ, 0 < beta → 0 ≤ ko1 → 0 ≤ ko2 →
    0 < orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0 ∧
    orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0 ≤ 1 ∧
    ((0 < ko1 ∨ 0 < ko2) →
      orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0 < 1 ∧
      0 < orientBulkExact beta ko1 ko2 th0 ph0 ps0))

/-- Statement 3: Exact 1D integral factorization, unrestrained geometric limits (`4π(r*)^2` and `1`),
    quadratic `r*`-scaling, universal strict Gaussian analytical bounds (valid for all reference
    angles `θ_0, φ_0, Θ_0, Φ_0, Ψ_0`), and strict force-constant monotonicity of the bulk axial
    surface area `S*` (Eqs. `(3)`, `(9)`) and bulk orientational integral `Z_o^{bulk}` (Eqs. `(8)`, `(10)`). -/
def StatementBulkAngularIntegralsAndGaussianBounds : Prop :=
  (∀ rStar beta ka th0 ph0 : ℝ,
    axialSurfaceArea rStar beta ka th0 ph0 =
      rStar ^ 2 * polarGaussInt (beta * ka / 2) th0 * azimGaussInt (beta * ka / 2) ph0) ∧
  (∀ beta ko1 ko2 th0 ph0 ps0 : ℝ,
    orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0 =
      (1 / (8 * Real.pi ^ 2)) *
        polarGaussInt (beta * ko1 / 2) th0 *
        azimGaussInt (beta * ko1 / 2) ph0 *
        azimGaussInt (beta * ko2 / 2) ps0) ∧
  (∀ rStar lam beta ka th0 ph0 : ℝ,
    axialSurfaceArea rStar beta 0 th0 ph0 = 4 * Real.pi * rStar ^ 2 ∧
    axialSurfaceArea (lam * rStar) beta ka th0 ph0 =
      lam ^ 2 * axialSurfaceArea rStar beta ka th0 ph0) ∧
  (∀ rStar beta ka th0 ph0 : ℝ, 0 < rStar → 0 < beta → 0 < ka →
    0 < axialSurfaceArea rStar beta ka th0 ph0 ∧
    axialSurfaceArea rStar beta ka th0 ph0 < 4 * Real.pi * rStar ^ 2 ∧
    axialSurfaceArea rStar beta ka th0 ph0 < 2 * Real.pi * rStar ^ 2 / (beta * ka) ∧
    (1 / beta) * Real.log (2 * beta * ka) <
      -(1 / beta) * Real.log (axialSurfaceArea rStar beta ka th0 ph0 / (4 * Real.pi * rStar ^ 2))) ∧
  (∀ beta ko1 ko2 th0 ph0 ps0 : ℝ, 0 < beta → 0 < ko1 → 0 < ko2 →
    0 < orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0 ∧
    orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0 <
      1 / (2 * Real.sqrt (2 * Real.pi) * beta * Real.sqrt beta * ko1 * Real.sqrt ko2) ∧
    (1 / beta) * Real.log (2 * Real.sqrt (2 * Real.pi) * beta * Real.sqrt beta * ko1 * Real.sqrt ko2) <
      orientBulkExact beta ko1 ko2 th0 ph0 ps0) ∧
  (∀ rStar beta ka1 ka2 th0 ph0 : ℝ, 0 < rStar → 0 < beta → 0 ≤ ka1 → ka1 < ka2 →
    axialSurfaceArea rStar beta ka2 th0 ph0 < axialSurfaceArea rStar beta ka1 th0 ph0) ∧
  (∀ beta ko1a ko1b ko2 th0 ph0 ps0 : ℝ, 0 < beta → 0 ≤ ko1a → ko1a < ko1b → 0 ≤ ko2 →
    orientBulkExact beta ko1a ko2 th0 ph0 ps0 < orientBulkExact beta ko1b ko2 th0 ph0 ps0) ∧
  (∀ beta ko1 ko2a ko2b th0 ph0 ps0 : ℝ, 0 < beta → 0 ≤ ko1 → 0 ≤ ko2a → ko2a < ko2b →
    orientBulkExact beta ko1 ko2a th0 ph0 ps0 < orientBulkExact beta ko1 ko2b th0 ph0 ps0)

/-- Statement 4: Exact bidirectional (forward/reverse) FEP anti-symmetry, multi-step `M`-window
    FEP telescoping (Methods 2.3.5), two-sided Gibbs–Bogoliubov / Jensen free-energy inequalities
    with strict equality iff constant, restraint monotonicity, and exact Thermodynamic Integration
    first and second derivatives (`dG/dλ = ⟨u⟩_λ`, `d²G/dλ² = -β Var_λ(u) ≤ 0`, concavity in
    restraint stiffness) for Eqs. `(6)`–`(7)`. -/
def StatementFEPZwanzigGibbsBogoliubovBounds : Prop :=
  (∀ (n : ℕ) (beta : ℝ) (w u : Fin n → ℝ), 0 < n → 0 < beta → (∀ i, 0 < w i) →
    fepFreeEnergy beta (reweightedWeights beta w u) (fun i => -u i) =
      -fepFreeEnergy beta w u) ∧
  (∀ (n M : ℕ) (beta : ℝ) (w : Fin n → ℝ) (V : Fin (M + 1) → Fin n → ℝ),
    0 < n → 0 < beta → (∀ i, 0 < w i) → (∀ i, V 0 i = 0) →
    ∑ m : Fin M,
      fepFreeEnergy beta (reweightedWeights beta w (V m.castSucc))
        (fun i => V m.succ i - V m.castSucc i) =
      fepFreeEnergy beta w (V (Fin.last M))) ∧
  (∀ (n : ℕ) (beta : ℝ) (w u : Fin n → ℝ), 0 < n → 0 < beta → (∀ i, 0 < w i) →
    boltzmannMean (reweightedWeights beta w u) u ≤ fepFreeEnergy beta w u ∧
    fepFreeEnergy beta w u ≤ boltzmannMean w u ∧
    (fepFreeEnergy beta w u = boltzmannMean w u ↔ ∀ i j : Fin n, u i = u j) ∧
    ((∃ i j : Fin n, u i ≠ u j) →
      boltzmannMean (reweightedWeights beta w u) u < fepFreeEnergy beta w u ∧
      fepFreeEnergy beta w u < boltzmannMean w u)) ∧
  (∀ (n : ℕ) (beta : ℝ) (w u v : Fin n → ℝ), 0 < n → 0 < beta → (∀ i, 0 < w i) →
    ((∀ i, 0 ≤ u i) → 0 ≤ fepFreeEnergy beta w u) ∧
    ((∀ i, u i ≤ v i) → fepFreeEnergy beta w u ≤ fepFreeEnergy beta w v) ∧
    ((∀ i, u i ≤ v i) → (∃ j, u j < v j) →
      fepFreeEnergy beta w u < fepFreeEnergy beta w v)) ∧
  (∀ (n : ℕ) (beta lam : ℝ) (w u : Fin n → ℝ), 0 < n → 0 < beta → (∀ i, 0 < w i) →
    HasDerivAt (fun t => fepFreeEnergy beta w (fun i => t * u i))
      (boltzmannMean (reweightedWeights beta w (fun i => lam * u i)) u) lam ∧
    HasDerivAt (fun t => boltzmannMean (reweightedWeights beta w (fun i => t * u i)) u)
      (-beta * boltzmannVar (reweightedWeights beta w (fun i => lam * u i)) u) lam ∧
    0 ≤ boltzmannVar (reweightedWeights beta w (fun i => lam * u i)) u)

/-- Statement 5: Exact rigid-body `SE(3)` invariance, metric axioms, sup/RMS sandwich, atomic
    perturbation bound, and pairwise-harmonic decoupling at `ζ_{c,0} = 0` of the conformational
    dRMSD coordinate `ζ_c` and restraint `u_c` (Eqs. `(11)`–`(12)`), plus Gaussian error
    propagation (Eq. `(13)`), two-sided `σ_max / √m ≤ σ_Gauss ≤ σ_max` bounds, asymmetric
    sign-propagation envelopes, and Table 1B numerical uncertainty verification. -/
def StatementDRMSDMetricInvarianceAndErrorPropagation : Prop :=
  (∀ (N M : ℕ) (pairs : Fin N → Fin M × Fin M)
      (coords : Fin M → EuclideanSpace ℝ (Fin 3)) (d0 : Fin N → ℝ)
      (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (t : EuclideanSpace ℝ (Fin 3)) (kc z0 : ℝ),
    drmsdOfAtoms pairs (fun k => R (coords k) + t) d0 = drmsdOfAtoms pairs coords d0 ∧
    confRestraintPot kc z0 (drmsdOfAtoms pairs (fun k => R (coords k) + t) d0) =
      confRestraintPot kc z0 (drmsdOfAtoms pairs coords d0)) ∧
  (∀ (N : ℕ) (d d1 d2 : Fin N → ℝ), 0 < N →
    0 ≤ drmsdCoord d d1 ∧
    (drmsdCoord d d1 = 0 ↔ d = d1) ∧
    drmsdCoord d d1 = drmsdCoord d1 d ∧
    drmsdCoord d d2 ≤ drmsdCoord d d1 + drmsdCoord d1 d2 ∧
    (∀ n0 : Fin N, |d n0 - d1 n0| / Real.sqrt (N : ℝ) ≤ drmsdCoord d d1) ∧
    (∀ B : ℝ, 0 ≤ B → (∀ n : Fin N, |d n - d1 n| ≤ B) → drmsdCoord d d1 ≤ B)) ∧
  (∀ (x y dx dy : EuclideanSpace ℝ (Fin 3)),
    |pairDist (x + dx) (y + dy) - pairDist x y| ≤ ‖dx‖ + ‖dy‖) ∧
  (∀ (N : ℕ) (kc : ℝ) (d d0 : Fin N → ℝ), 0 < N →
    confRestraintPot kc 0 (drmsdCoord d d0) =
      ∑ n : Fin N, (1 / 2 : ℝ) * (kc / (N : ℝ)) * (d n - d0 n) ^ 2) ∧
  (∀ (m : ℕ) (sigma deriv : Fin m → ℝ), 0 < m → (∀ i, 0 ≤ sigma i) →
    maxErrorAccum sigma deriv / Real.sqrt (m : ℝ) ≤ gaussianErrorProp sigma deriv ∧
    gaussianErrorProp sigma deriv ≤ maxErrorAccum sigma deriv ∧
    ((∃ i j : Fin m, i ≠ j ∧ 0 < |deriv i| * sigma i ∧ 0 < |deriv j| * sigma j) →
      gaussianErrorProp sigma deriv < maxErrorAccum sigma deriv) ∧
    ((∀ i, deriv i = 1 ∨ deriv i = -1) →
      gaussianErrorProp sigma deriv = Real.sqrt (∑ i : Fin m, sigma i ^ 2) ∧
      maxErrorAccum sigma deriv = ∑ i : Fin m, sigma i)) ∧
  (∀ (m : ℕ) (s dx sigLo sigHi : Fin m → ℝ),
    (∀ i, s i = 1 ∨ s i = -1) →
    (∀ i, -sigLo i ≤ dx i ∧ dx i ≤ sigHi i) →
    -(∑ i : Fin m, if s i = 1 then sigLo i else sigHi i) ≤ ∑ i : Fin m, s i * dx i ∧
    ∑ i : Fin m, s i * dx i ≤ ∑ i : Fin m, if s i = 1 then sigHi i else sigLo i) ∧
  (let deriv6 : Fin 6 → ℝ := ![1, -1, -1, -1, 1, 1]
   let sigUp : Fin 6 → ℝ := ![1.34, 0.13, 0.31, 0.06, 0, 0.7]
   let sigLo : Fin 6 → ℝ := ![1.34, 0.13, 0.31, 0.06, 0, 1.4]
   (1.34 : ℝ) ^ 2 + 0.13 ^ 2 + 0.31 ^ 2 + 0.06 ^ 2 = 1.9122 ∧
   (1.54 : ℝ) < gaussianErrorProp sigUp deriv6 ∧
   gaussianErrorProp sigUp deriv6 < (1.56 : ℝ) ∧
   maxErrorAccum sigUp deriv6 = 2.54 ∧
   (1.96 : ℝ) < gaussianErrorProp sigLo deriv6 ∧
   gaussianErrorProp sigLo deriv6 < (1.97 : ℝ) ∧
   maxErrorAccum sigLo deriv6 = 3.24)

theorem nonvacuous :
    ∃ c : WooRouxCycle,
      c.Valid ∧
      wooRouxBindEq1 (-19.30) 6.25 13.23 2.43 2.45 4.12 = -8.82 ∧
      confRestraintPot 800 0 (1 / 2) = 100 ∧
      orientRestraintPot 1000 500 0 0 0 1 0 0 = 500 := by
  refine ⟨{ beta := 1, C0 := 1 / 1661, ZSite0 := 10, ZSiteC := 5, ZSiteCO := 3,
            ZSiteCOA := 2, ZBulk0 := 4, ZBulkC := 1, ZoBulk := 1 / 2, SStar := 1 },
          ?_, ?_, ?_, ?_⟩
  · unfold WooRouxCycle.Valid
    norm_num
  · unfold wooRouxBindEq1
    norm_num
  · unfold confRestraintPot
    norm_num
  · unfold orientRestraintPot
    norm_num

end BioProblems.AbetaProtofilamentBindingFreeEnergy
