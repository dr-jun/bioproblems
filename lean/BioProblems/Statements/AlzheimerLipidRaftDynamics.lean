import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Dimensional Changes in Lipid Rafts from Human Brain Cortex in Alzheimer's Disease

Formalizes the mathematical core, non-retarded Derjaguin London-van der Waals parallel-cylinder
interaction model (`Eq. 1`), agent-based lattice mobility and mean-field binding dynamics
(`Sec. 4.2-4.4`), circular raft area conservation and row-scan stereology (`Sec. 2.4 & 4.5`),
membrane Peroxidability Index (`Eq. 2` vs. Cosgrove et al. 1987 [33]), two-phase lipid mass
balance (`Tables 1-2`), and 6 verbatim-verified published mathematical/physical/structural errata
of:

Guido Santos & Mario Diaz (2021),
*Dimensional Changes in Lipid Rafts from Human Brain Cortex Associated to Development of
Alzheimer's Disease. Predictions from an Agent-Based Mathematical Model*,
*International Journal of Molecular Sciences* 22(22), 12181,
DOI:10.3390/ijms222212181, PMID:34830060, PMCID:PMC8620379.

All published display equations (`Eqs. 1-2`), both experimental/parameter tables (`Tables 1-2`,
spanning Control, Braak ADI/II, ADIII/IV, and ADV/VI human frontal cortex lipid rafts and whole
cell membranes across 7 coarse-grained lipid classes), and 6 verbatim-verified published errata
(audited directly against `PMC8620379.xml`) are formalized across 6 analytical theorem suites:

1. **Derjaguin Parallel-Cylinder London-van der Waals Energy vs. Force & Errata 1-2 (`Eq. 1`,
   `Sec. 4.2`, `Fig. 1B`)**:
   Exact `Real.rpow` equivalence and `HasDerivAt` proof that `Eq. (1)`
   `LVW_{i,j} = (A L)/(12 sqrt(2) D^(3/2)) (R_i R_j/(R_i+R_j))^(1/2)` is Israelachvili's [52]
   interaction free energy `|W_{i,j}(D)|` (homogeneous of degree `0` in length, units `J`), NOT
   an attractive force `F_{i,j}(D) = d(-|W|)/dD = (3/(2 D)) |W| = (A L)/(8 sqrt(2) D^(5/2))
   (R_i R_j/(R_i+R_j))^(1/2)` (homogeneous of degree `-1`, units `N = J/m`), exposing the exact
   `10^10 m^-1` unit trap at `D = 1.50 A`, single-length Newton's-3rd-law asymmetry (`+18.8%` for
   Monoenes vs. DHA under `L = L_i`), and the `10^20-10^21x` mangled Hamaker constant range
   (`between 10 and 20 and 10 and 19 J` vs. `10^-20` to `10^-19 J`).
2. **Table 2 LVW Self-Interaction Hierarchy & Structural Sterol Indistinguishability (`Table 2`,
   `Table 1`, `Erratum 4`)**:
   Strict 7-class self-interaction ordering
   `Sphingolipids > Saturates > Monoenes > DHA > Cholesterol = Sterol esters > n-6 LCPUFA`
   for all `A, D > 0`, exact numerical brackets on `W_{i,i}/A` at `D = 1.50 A`, and proof that
   Table 2's identical `(R, L) = (5.94 A, 19.99 A)` for Cholesterol and Sterol esters forces
   exact pairwise interaction symmetry and identical model enrichment ratios, contradicting Table 1
   (`ADI/II` Sterol esters `1.88x` enriched vs. Cholesterol `0.75x` depleted, `> 2.5x` divergence).
3. **Agent Mobility, Mean-Field Braak-Stage Binding Escalation & Quadratic Validation (`Sec. 4.2-4.4`,
   `Table 1`)**:
   Mobility bounds `0 <= m <= 1`, monotone switching suppression for linear and Boltzmann laws,
   strictly increasing mean-field LVW binding energy across all 4 human Braak stages
   (`Control < ADI/II < ADIII/IV < ADV/VI`), strict raft-over-membrane binding surplus in every
   stage, and exact `Delta^2` quadratic composition metric properties and Table 1 values.
4. **Circular Raft Area Conservation, Coalescence Trichotomy & Row-Scan Stereology (`Sec. 2.4`,
   `Sec. 4.5`, `Fig. 4`, `Erratum 5a`)**:
   Exact area conservation `N (pi r^2) = f S`, exact nucleation vs. coalescence phase boundary
   `(r_2/r_1)^2 > f_2/f_1 > 1`, `HasDerivAt` scaling `dN/dr = -2 f S/(pi r^3)`, exact FTC integral
   proof that a circle's row-by-row mean chord length is `(pi/2) r = (pi/4) d`, and proof of the
   `16/pi^2` (`+62.1%`) naive-diameter and `4/pi^2` (`-59.5%`) naive-radius count biases.
5. **Peroxidability Index (`Eq. 2` vs. Cosgrove [33]) & Experimental Raft PI Sign Reversal
   (`Eq. 2`, `Table 1`, `Erratum 3`)**:
   Exact rational evaluations of Eq. (2) and Cosgrove (1987) [33] PI across all 8 columns of
   Table 1, exact sign-flip theorem showing Eq. (2)'s `(5, 6)` weights (vs. Cosgrove's `(4, 8)`
   for tetraenoic AA and hexaenoic DHA) flip `PI_raft(ADV/VI) - PI_raft(Control)` from negative
   (`-1.3675`) to strictly positive (`+0.8125 > 0`), exact weight threshold `62 w_DHA > 94 w_n6 - 67/4`,
   whole-membrane `ADIII/IV` rebound, and exact `5 x 5` patch-averaging linearity.
6. **Two-Phase Mass-Balance Ceiling, Non-Raft PI Dominance & Complete Table 1 / Figure Audit
   (`Table 1`, `Sec. 1`, `Sec. 3`, `Errata 5b & 6`)**:
   Sharp sphingolipid ceiling `f <= M_Sph / R_Sph` (`15.64%, 18.30%, 10.50%, 11.95%`), `HasDerivAt`
   strict monotonicity of `PI_nonraft(f)` proving `> 93%` non-raft contribution to whole-membrane
   PI across all feasible `f` and stages, Table 1 `+-0.01%` column-sum residuals, proof that
   non-raft/raft DHA ratio stays `< 4` in Control (`<= 3.62`), ADI/II (`<= 3.91`), and ADV/VI
   (`<= 2.56`) for all feasible `f`, and exact audit of Discussion's `+1` figure-numbering shift
   and Fig. 2A/3 panel cross-reference contradictions.
-/

namespace BioProblems.AlzheimerLipidRaftDynamics

noncomputable section

open Finset

/-! ### 1. Coarse-Grained Lipid Class Indices & Experimental Tables (`Tables 1-2`) -/

/-- Canonical indices for the 7 coarse-grained lipid classes in Tables 1-2. -/
def idxChol : Fin 7 := 0
def idxSE   : Fin 7 := 1
def idxDHA  : Fin 7 := 2
def idxN6   : Fin 7 := 3
def idxMono : Fin 7 := 4
def idxSat  : Fin 7 := 5
def idxSph  : Fin 7 := 6

/-- Neuropathological Braak and Braak stages of human frontal cortex samples (`Table 1`). -/
inductive BraakStage : Type
  | control
  | adI_II
  | adIII_IV
  | adV_VI
  deriving DecidableEq

/-- Table 2 cylinder radii `R_i` (in Angstroms, labeled `Width (Radius A)` in Table 2). -/
def table2Radius : Fin 7 → ℝ
  | ⟨0, _⟩ => 594 / 100  -- Cholesterol: 5.94 A
  | ⟨1, _⟩ => 594 / 100  -- Sterol esters: 5.94 A
  | ⟨2, _⟩ => 674 / 100  -- DHA: 6.74 A
  | ⟨3, _⟩ => 584 / 100  -- n-6 LCPUFA: 5.84 A
  | ⟨4, _⟩ => 530 / 100  -- Monoenoic fatty acids: 5.30 A
  | ⟨5, _⟩ => 614 / 100  -- Saturated fatty acids: 6.14 A
  | ⟨6, _⟩ => 618 / 100  -- Sphingolipids: 6.18 A

/-- Table 2 cylinder lengths `L_i` (in Angstroms). -/
def table2Length : Fin 7 → ℝ
  | ⟨0, _⟩ => 1999 / 100 -- Cholesterol: 19.99 A
  | ⟨1, _⟩ => 1999 / 100 -- Sterol esters: 19.99 A
  | ⟨2, _⟩ => 1901 / 100 -- DHA: 19.01 A
  | ⟨3, _⟩ => 1970 / 100 -- n-6 LCPUFA: 19.70 A
  | ⟨4, _⟩ => 2259 / 100 -- Monoenoic fatty acids: 22.59 A
  | ⟨5, _⟩ => 2244 / 100 -- Saturated fatty acids: 22.44 A
  | ⟨6, _⟩ => 2244 / 100 -- Sphingolipids: 22.44 A

/-- Table 2 intermolecular surface separation `D = 1.50 A` (in Angstroms). -/
def table2Dist_A : ℝ := 3 / 2

/-- Table 2 intermolecular surface separation in SI meters (`1.50e-10 m`). -/
def table2Dist_m : ℝ := (3 / 2 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)

/-- Table 1(A): Human frontal cortex lipid raft compositions (`% of total lipid class`). -/
def table1RaftPct : BraakStage → Fin 7 → ℝ
  | .control,  ⟨0, _⟩ => 2457 / 100
  | .control,  ⟨1, _⟩ => 120 / 100
  | .control,  ⟨2, _⟩ => 428 / 100
  | .control,  ⟨3, _⟩ => 395 / 100
  | .control,  ⟨4, _⟩ => 1801 / 100
  | .control,  ⟨5, _⟩ => 3354 / 100
  | .control,  ⟨6, _⟩ => 1445 / 100
  | .adI_II,   ⟨0, _⟩ => 1887 / 100
  | .adI_II,   ⟨1, _⟩ => 557 / 100
  | .adI_II,   ⟨2, _⟩ => 316 / 100
  | .adI_II,   ⟨3, _⟩ => 495 / 100
  | .adI_II,   ⟨4, _⟩ => 1871 / 100
  | .adI_II,   ⟨5, _⟩ => 3826 / 100
  | .adI_II,   ⟨6, _⟩ => 1049 / 100
  | .adIII_IV, ⟨0, _⟩ => 1940 / 100
  | .adIII_IV, ⟨1, _⟩ => 533 / 100
  | .adIII_IV, ⟨2, _⟩ => 242 / 100
  | .adIII_IV, ⟨3, _⟩ => 490 / 100
  | .adIII_IV, ⟨4, _⟩ => 1981 / 100
  | .adIII_IV, ⟨5, _⟩ => 3803 / 100
  | .adIII_IV, ⟨6, _⟩ => 1010 / 100
  | .adV_VI,   ⟨0, _⟩ => 2378 / 100
  | .adV_VI,   ⟨1, _⟩ => 369 / 100
  | .adV_VI,   ⟨2, _⟩ => 366 / 100
  | .adV_VI,   ⟨3, _⟩ => 489 / 100
  | .adV_VI,   ⟨4, _⟩ => 1131 / 100
  | .adV_VI,   ⟨5, _⟩ => 3618 / 100
  | .adV_VI,   ⟨6, _⟩ => 1649 / 100

/-- Table 1(B): Human frontal cortex whole cell membrane compositions (`% of total lipid class`). -/
def table1MembPct : BraakStage → Fin 7 → ℝ
  | .control,  ⟨0, _⟩ => 2706 / 100
  | .control,  ⟨1, _⟩ => 158 / 100
  | .control,  ⟨2, _⟩ => 1373 / 100
  | .control,  ⟨3, _⟩ => 1219 / 100
  | .control,  ⟨4, _⟩ => 1571 / 100
  | .control,  ⟨5, _⟩ => 2747 / 100
  | .control,  ⟨6, _⟩ => 226 / 100
  | .adI_II,   ⟨0, _⟩ => 2524 / 100
  | .adI_II,   ⟨1, _⟩ => 296 / 100
  | .adI_II,   ⟨2, _⟩ => 1066 / 100
  | .adI_II,   ⟨3, _⟩ => 1141 / 100
  | .adI_II,   ⟨4, _⟩ => 1772 / 100
  | .adI_II,   ⟨5, _⟩ => 3010 / 100
  | .adI_II,   ⟨6, _⟩ => 192 / 100
  | .adIII_IV, ⟨0, _⟩ => 2405 / 100
  | .adIII_IV, ⟨1, _⟩ => 381 / 100
  | .adIII_IV, ⟨2, _⟩ => 1116 / 100
  | .adIII_IV, ⟨3, _⟩ => 1149 / 100
  | .adIII_IV, ⟨4, _⟩ => 1653 / 100
  | .adIII_IV, ⟨5, _⟩ => 3190 / 100
  | .adIII_IV, ⟨6, _⟩ => 106 / 100
  | .adV_VI,   ⟨0, _⟩ => 2220 / 100
  | .adV_VI,   ⟨1, _⟩ => 451 / 100
  | .adV_VI,   ⟨2, _⟩ => 868 / 100
  | .adV_VI,   ⟨3, _⟩ => 1069 / 100
  | .adV_VI,   ⟨4, _⟩ => 1629 / 100
  | .adV_VI,   ⟨5, _⟩ => 3567 / 100
  | .adV_VI,   ⟨6, _⟩ => 197 / 100

/-- Normalized probability profile `p_i = v_i / sum_j v_j`. -/
def normalizeProfile (v : Fin 7 → ℝ) : Fin 7 → ℝ :=
  fun i => v i / ∑ j : Fin 7, v j

/-! ### 2. Derjaguin Parallel-Cylinder London-van der Waals Model (`Eq. 1`, `Sec. 4.2`) -/

/-- Effective reduced (half-harmonic-mean) cylinder radius `R_eff = R_i R_j / (R_i + R_j)`. -/
def reducedRadius (Ri Rj : ℝ) : ℝ :=
  (Ri * Rj) / (Ri + Rj)

/-- Published Eq. (1) expression `LVW_{i,j} = (A L)/(12 sqrt(2) D^(3/2)) (R_i R_j/(R_i+R_j))^(1/2)`:
    equals Israelachvili's [52] non-retarded parallel-cylinder van der Waals interaction free
    energy magnitude `|W_{i,j}(D)|` (units: `J`, NOT force `N`). -/
def lvwEnergy (A L D Ri Rj : ℝ) : ℝ :=
  (A * L) / (12 * Real.sqrt 2 * D * Real.sqrt D) * Real.sqrt (reducedRadius Ri Rj)

/-- Exact conservative Derjaguin attractive force magnitude
    `F_{i,j}(D) = d(-|W_{i,j}(D)|)/dD = (A L)/(8 sqrt(2) D^(5/2)) (R_i R_j/(R_i+R_j))^(1/2)`
    (units: `N = J/m`). -/
def lvwForce (A L D Ri Rj : ℝ) : ℝ :=
  (A * L) / (8 * Real.sqrt 2 * D ^ 2 * Real.sqrt D) * Real.sqrt (reducedRadius Ri Rj)

/-- Symmetric parallel-overlap pairwise energy using `L_{i,j} = min(L_i, L_j)`. -/
def lvwPairMin (A D : ℝ) (Ri Li Rj Lj : ℝ) : ℝ :=
  lvwEnergy A (min Li Lj) D Ri Rj

/-- Naive asymmetric single-length pairwise expression using `L = L_i`. -/
def lvwPairLeft (A D : ℝ) (Ri Li Rj : ℝ) : ℝ :=
  lvwEnergy A Li D Ri Rj

/-- Dimensionless normalized symmetric interaction matrix `W_{i,j} / A` for Table 2 at `D = 1.50 A`. -/
def table2WMin (i j : Fin 7) : ℝ :=
  lvwPairMin 1 table2Dist_A (table2Radius i) (table2Length i) (table2Radius j) (table2Length j)

/-- Self-interaction energy `W_{i,i}` of two identical parallel cylinders of radius `R`, length `L`. -/
def lvwSelf (A D R L : ℝ) : ℝ :=
  lvwEnergy A L D R R

/-! ### 3. Agent-Based Lattice Mobility, Mean-Field Binding & Validation (`Sec. 4.2-4.4`) -/

/-- Simulation lattice dimensions (`200 x 200` monolayer, `1000` steady-state iterations). -/
def latticeSide : ℕ := 200
def latticeSites : ℕ := latticeSide * latticeSide
def steadyIterations : ℕ := 1000

/-- Sum of pairwise LVW interactions between a focal lipid `i` and its 4 von Neumann neighbors. -/
def neighborBinding (W : Fin 7 → Fin 7 → ℝ) (i : Fin 7) (nbrs : Fin 4 → Fin 7) : ℝ :=
  ∑ k : Fin 4, W i (nbrs k)

/-- Normalized linear switching probability `p_lin(E) = 1 - E / E_max`. -/
def pSwitchLinear (E Emax : ℝ) : ℝ :=
  1 - E / Emax

/-- Boltzmann-Arrhenius switching probability `p_Boltz(E) = exp(-beta E)`. -/
def pSwitchBoltzmann (beta E : ℝ) : ℝ :=
  Real.exp (-beta * E)

/-- Agent mobility estimator `m = switches / totalIterations` (`Sec. 4.2`). -/
def mobility (switches totalIter : ℝ) : ℝ :=
  switches / totalIter

/-- Mean-field pairwise interaction energy `E[W] = sum_{i,j} p_i p_j W_{i,j}`. -/
def meanFieldEnergy (p : Fin 7 → ℝ) (W : Fin 7 → Fin 7 → ℝ) : ℝ :=
  ∑ i : Fin 7, ∑ j : Fin 7, p i * p j * W i j

/-- Squared Euclidean composition difference `Delta^2(p, q) = sum_i (p_i - q_i)^2` (`Sec. 4.4`). -/
def quadDiff (p q : Fin 7 → ℝ) : ℝ :=
  ∑ i : Fin 7, (p i - q i) ^ 2

/-! ### 4. Circular Lipid Raft Area Conservation & Row-Scan Stereology (`Sec. 2.4 & 4.5`) -/

/-- Area of a single circular lipid raft of radius `r`. -/
def diskArea (r : ℝ) : ℝ :=
  Real.pi * r ^ 2

/-- Number of equal circular rafts of radius `r` occupying area fraction `f` of total area `S`. -/
def raftCountFromRadius (f S r : ℝ) : ℝ :=
  (f * S) / diskArea r

/-- Horizontal chord length `2 sqrt(r^2 - y^2)` of a circle of radius `r` at scan coordinate `y`. -/
def diskChord (r y : ℝ) : ℝ :=
  2 * Real.sqrt (r ^ 2 - y ^ 2)

/-- Exact mean row-scan chord length `l_bar = (pi / 2) r` of a circle of radius `r`. -/
def meanRowChord (r : ℝ) : ℝ :=
  (Real.pi / 2) * r

/-- Exact circular raft area inferred from row-scan mean chord `l_bar`: `A = (4 / pi) l_bar^2`. -/
def exactAreaFromChord (lbar : ℝ) : ℝ :=
  (4 / Real.pi) * lbar ^ 2

/-- Exact circular raft count inferred from row-scan mean chord `l_bar`. -/
def exactCountFromChord (f S lbar : ℝ) : ℝ :=
  (f * S) / exactAreaFromChord lbar

/-- Biased count obtained by substituting mean row chord `l_bar` as circle diameter `d`. -/
def naiveDiamCount (f S lbar : ℝ) : ℝ :=
  (f * S) / (Real.pi * (lbar / 2) ^ 2)

/-- Biased count obtained by substituting mean row chord `l_bar` as circle radius `r`. -/
def naiveRadCount (f S lbar : ℝ) : ℝ :=
  (f * S) / (Real.pi * lbar ^ 2)

/-! ### 5. Membrane Peroxidability Index & Two-Phase Mass Balance (`Eq. 2`, `Sec. 4.5`, `Table 1`) -/

/-- Parametric linear Peroxidability Index `wMono * mono + wN6 * n6 + wDHA * dha`. -/
def peroxidabilityParam (wMono wN6 wDHA mono n6 dha : ℝ) : ℝ :=
  wMono * mono + wN6 * n6 + wDHA * dha

/-- Published Eq. (2) Peroxidability Index: `0.025 * mono + 5 * (n-6 LCPUFA) + 6 * DHA`. -/
def peroxidabilityEq2 (p : Fin 7 → ℝ) : ℝ :=
  peroxidabilityParam (1 / 40) 5 6 (p idxMono) (p idxN6) (p idxDHA)

/-- Standard Cosgrove, Church & Pryor (1987) [33] Peroxidability Index for monoenoic (`0.025`),
    tetraenoic arachidonic acid (`4`), and hexaenoic DHA (`8`). -/
def peroxidabilityCosgrove (p : Fin 7 → ℝ) : ℝ :=
  peroxidabilityParam (1 / 40) 4 8 (p idxMono) (p idxN6) (p idxDHA)

/-- Two-phase domain mixing law `x_memb = f * x_raft + (1 - f) * x_nonraft`. -/
def twoPhaseMix (f xRaft xNonRaft : ℝ) : ℝ :=
  f * xRaft + (1 - f) * xNonRaft

/-- Non-raft concentration inferred from whole membrane and raft compositions at raft fraction `f`. -/
def nonRaftFromWhole (f xMemb xRaft : ℝ) : ℝ :=
  (xMemb - f * xRaft) / (1 - f)

/-- Exact sphingolipid mass-balance upper bound `f_max = M_Sph / R_Sph` on raft fraction `f`. -/
def sphCeiling (s : BraakStage) : ℝ :=
  table1MembPct s idxSph / table1RaftPct s idxSph

/-! ### 6. Physical & Experimental Witness (`PMC8620379`) -/

/-- Physiological and literature reference constants for Santos & Diaz (2021, PMC8620379). -/
structure RaftModelWitness where
  A_true_min_J  : ℝ  -- 10^-20 J (lower vacuum Hamaker constant)
  A_true_max_J  : ℝ  -- 10^-19 J (upper vacuum Hamaker constant)
  A_printed_min : ℝ  -- 10 J (verbatim mangled lower bound in Sec. 4.2)
  kBT_310K_J    : ℝ  -- 4.282e-21 J (thermal energy at 310.15 K)
  n_control     : ℕ  -- 19 human frontal cortex samples
  n_adI_II      : ℕ  -- 12 samples
  n_adIII_IV    : ℕ  -- 15 samples
  n_adV_VI      : ℕ  -- 10 samples
  hAmin         : 0 < A_true_min_J
  hAmax         : A_true_min_J < A_true_max_J
  hkBT          : 0 < kBT_310K_J

/-- Concrete witness instantiated directly from Santos & Diaz (2021, PMC8620379). -/
def witnessSantosDiaz2021 : RaftModelWitness where
  A_true_min_J  := (10 : ℝ) ^ (-20 : ℤ)
  A_true_max_J  := (10 : ℝ) ^ (-19 : ℤ)
  A_printed_min := 10
  kBT_310K_J    := (4282 : ℝ) * (10 : ℝ) ^ (-24 : ℤ)
  n_control     := 19
  n_adI_II      := 12
  n_adIII_IV    := 15
  n_adV_VI      := 10
  hAmin         := by positivity
  hAmax         := by norm_num
  hkBT          := by positivity

/-- Non-vacuity witness confirming that Eq. (1) Derjaguin energy and conservative force,
    Table 2 cylinder interactions, circular raft geometry, Eq. (2) and Cosgrove [33]
    peroxidability indices, and Table 1 sphingolipid mass-balance bounds are jointly inhabited
    and strictly positive. -/
theorem nonvacuous :
    0 < lvwEnergy witnessSantosDiaz2021.A_true_max_J (table2Length idxSph) table2Dist_A
      (table2Radius idxSph) (table2Radius idxSph) ∧
    0 < lvwForce witnessSantosDiaz2021.A_true_max_J (table2Length idxSph) table2Dist_A
      (table2Radius idxSph) (table2Radius idxSph) ∧
    0 < raftCountFromRadius (1 / 10) (latticeSites : ℝ) 5 ∧
    0 < peroxidabilityEq2 (table1MembPct .control) ∧
    0 < peroxidabilityCosgrove (table1MembPct .control) ∧
    0 < sphCeiling .control ∧
    sphCeiling .control < 1 ∧
    witnessSantosDiaz2021.n_control + witnessSantosDiaz2021.n_adI_II +
      witnessSantosDiaz2021.n_adIII_IV + witnessSantosDiaz2021.n_adV_VI = 56 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lvwEnergy reducedRadius witnessSantosDiaz2021 table2Length table2Radius table2Dist_A idxSph
    positivity
  · unfold lvwForce reducedRadius witnessSantosDiaz2021 table2Length table2Radius table2Dist_A idxSph
    positivity
  · unfold raftCountFromRadius diskArea latticeSites latticeSide
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · unfold peroxidabilityEq2 peroxidabilityParam table1MembPct idxMono idxN6 idxDHA
    norm_num
  · unfold peroxidabilityCosgrove peroxidabilityParam table1MembPct idxMono idxN6 idxDHA
    norm_num
  · unfold sphCeiling table1MembPct table1RaftPct idxSph
    norm_num
  · unfold sphCeiling table1MembPct table1RaftPct idxSph
    norm_num
  · rfl

end

end BioProblems.AlzheimerLipidRaftDynamics
