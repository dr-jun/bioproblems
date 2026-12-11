import Mathlib

/-!
# C-I-TASSER Deep-Learning Contact-Guided Protein Folding: Local Cα Frames, Smooth Restraint Potential, REMC Ladder & TM-Score Jensen Bound

Source: Zheng W, Zhang C, Li Y, Pearce R, Bell EW, Zhang Y (2021),
*Folding non-homologous proteins by coupling deep-learning contact maps with I-TASSER assembly
simulations*, Cell Reports Methods 1(3):100014 (`PMC8336924`, DOI `10.1016/j.crmeth.2021.100014`).

We formalize and prove four exact mathematical results from STAR★Methods (Equations S13–S15,
S18, S21, S22):
1. **Local Cα Orthonormal Coordinate Frame** (Equations S13–S15):
   For any two non-collinear unit Cα bond vectors `u, v ∈ ℝ³` (`‖u‖ = ‖v‖ = 1`, `u + v ≠ 0`,
   `u - v ≠ 0`, `u × v ≠ 0`), the local residue triad
   `e_x = (u + v) / ‖u + v‖`, `e_y = (u × v) / ‖u × v‖`, `e_z = (u - v) / ‖u - v‖`
   is automatically mutually orthonormal (`⟨e_x, e_z⟩ = ⟨e_x, e_y⟩ = ⟨e_y, e_z⟩ = 0`,
   `‖e_x‖ = ‖e_y‖ = ‖e_z‖ = 1`) and satisfies the parallelogram identity `‖u + v‖² + ‖u - v‖² = 4`.
2. **Smooth Deep-Learning Contact Restraint Potential `E_Scon(d)`** (Equation S21):
   For `U > 0` and thresholds `0 < d_cut < D < 80`, the 4-regime sinusoidal contact potential
   is bounded in `[-U, U]`, continuous and **C¹ differentiable with exact zero derivative** at all
   three switching thresholds `d = d_cut`, `d = D`, and `d = 80`, and monotone non-decreasing on `ℝ`.
3. **REMC Geometric Temperature Ladder & TM-Score vs RMSD Jensen Inequality** (Equations S18, S22):
   - The replica temperature ladder `T(i) = T_min (T_max / T_min)^(i / (N - 1))` (`0 ≤ i ≤ N - 1`)
     interpolates `[T_min, T_max]`, is strictly increasing, and preserves a constant consecutive
     temperature ratio `(T_max / T_min)^(1 / (N - 1))`.
   - For aligned residue errors `d_i ≥ 0` (`1 ≤ L_ali ≤ L`, `d_0 > 0`),
     `TM-score = (1 / L) ∑ 1 / (1 + (d_i / d_0)²)` lies in `(0, L_ali / L] ⊆ (0, 1]`, equals `1`
     iff `L_ali = L` and every `d_i = 0`, and satisfies the universal **Jensen lower bound**
     `TM-score ≥ (L_ali / L) / (1 + RMSD² / d_0²)` (formally grounding STAR★Methods' proof that
     TM-score is strictly less sensitive to outlier local distance errors than RMSD).
-/

namespace BioProblems.Statements.CITasserContactFolding

/-- 3D Euclidean dot product on `Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- 3D Euclidean squared norm. -/
def normSq3 (u : Fin 3 → ℝ) : ℝ :=
  dot3 u u

/-- 3D cross product `u × v` (used in C-I-TASSER Equation S14). -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Scale a 3D vector by a real scalar. -/
def smul3 (c : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => c * u k

/-- Normalize a 3D vector by its Euclidean norm. -/
noncomputable def normalize3 (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  smul3 (1 / Real.sqrt (normSq3 u)) u

/-- C-I-TASSER local Cα frame vectors `e_x`, `e_y`, `e_z` (Equations S13–S15). -/
noncomputable def localEx (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  normalize3 (fun k => u k + v k)

noncomputable def localEy (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  normalize3 (cross3 u v)

noncomputable def localEz (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  normalize3 (fun k => u k - v k)

/-- Smooth 4-branch deep-learning contact-map restraint energy `E_Scon(d)` (Equation S21). -/
noncomputable def contactEnergy (U dCut D dMax d : ℝ) : ℝ :=
  if d < dCut then -U
  else if d < D then
    -(U / 2) * (1 - Real.sin ((d - (dCut + D) / 2) / (D - dCut) * Real.pi))
  else if d < dMax then
    (U / 2) * (1 + Real.sin ((d - (D + dMax) / 2) / (dMax - D) * Real.pi))
  else U

/-- Replica-Exchange Monte Carlo (REMC) geometric temperature ladder (Equation S18, 0-indexed). -/
noncomputable def remcTemp (tMin tMax : ℝ) (N i : ℕ) : ℝ :=
  tMin * (tMax / tMin) ^ ((i : ℝ) / ((N : ℝ) - 1))

/-- Global structural similarity TM-score (Equation S22) over `m` aligned residue pairs
for target length `L` and length scale `d0`. -/
noncomputable def tmScore {m : ℕ} (L d0 : ℝ) (d : Fin m → ℝ) : ℝ :=
  (1 / L) * ∑ i : Fin m, 1 / (1 + (d i / d0) ^ 2)

/-- Mean squared residue distance `RMSD²` over `m` aligned residue pairs. -/
noncomputable def rmsdSq {m : ℕ} (d : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, (d i) ^ 2

/-- Target 1: Exact orthonormality and parallelogram law of the C-I-TASSER local Cα frame
(Equations S13–S15). -/
def TargetLocalCAFrameOrthonormality : Prop :=
  ∀ (u v : Fin 3 → ℝ),
    normSq3 u = 1 → normSq3 v = 1 →
    0 < normSq3 (fun k => u k + v k) →
    0 < normSq3 (fun k => u k - v k) →
    0 < normSq3 (cross3 u v) →
    normSq3 (fun k => u k + v k) + normSq3 (fun k => u k - v k) = 4 ∧
    normSq3 (localEx u v) = 1 ∧
    normSq3 (localEy u v) = 1 ∧
    normSq3 (localEz u v) = 1 ∧
    dot3 (localEx u v) (localEz u v) = 0 ∧
    dot3 (localEx u v) (localEy u v) = 0 ∧
    dot3 (localEy u v) (localEz u v) = 0

/-- Target 2: Global bounds `[-U, U]`, exact switching values `(-U, 0, U)`, monotonicity, and
zero-derivative `C¹` boundary matching of the sinusoidal contact potential (Equation S21). -/
def TargetContactPotentialSmoothness : Prop :=
  ∀ (U dCut D dMax : ℝ), 0 < U → dCut < D → D < dMax →
    (∀ d : ℝ, -U ≤ contactEnergy U dCut D dMax d ∧ contactEnergy U dCut D dMax d ≤ U) ∧
    contactEnergy U dCut D dMax dCut = -U ∧
    contactEnergy U dCut D dMax D = 0 ∧
    contactEnergy U dCut D dMax dMax = U ∧
    (∀ d1 d2 : ℝ, d1 ≤ d2 → contactEnergy U dCut D dMax d1 ≤ contactEnergy U dCut D dMax d2) ∧
    HasDerivAt (fun d => -(U / 2) * (1 - Real.sin ((d - (dCut + D) / 2) / (D - dCut) * Real.pi))) 0 dCut ∧
    HasDerivAt (fun d => -(U / 2) * (1 - Real.sin ((d - (dCut + D) / 2) / (D - dCut) * Real.pi))) 0 D ∧
    HasDerivAt (fun d => (U / 2) * (1 + Real.sin ((d - (D + dMax) / 2) / (dMax - D) * Real.pi))) 0 D ∧
    HasDerivAt (fun d => (U / 2) * (1 + Real.sin ((d - (D + dMax) / 2) / (dMax - D) * Real.pi))) 0 dMax

/-- Target 3: REMC geometric ladder monotonicity & constant adjacent ratio (Equation S18), plus
TM-score range, exact perfection condition, and universal Jensen lower bound against RMSD
(Equation S22). -/
def TargetREMCLadderAndTMScoreJensen : Prop :=
  (∀ (tMin tMax : ℝ) (N : ℕ), 0 < tMin → tMin < tMax → 2 ≤ N →
    remcTemp tMin tMax N 0 = tMin ∧
    remcTemp tMin tMax N (N - 1) = tMax ∧
    (∀ i : ℕ, i + 1 < N →
      remcTemp tMin tMax N i < remcTemp tMin tMax N (i + 1) ∧
      remcTemp tMin tMax N (i + 1) / remcTemp tMin tMax N i =
        (tMax / tMin) ^ (1 / ((N : ℝ) - 1)))) ∧
  (∀ (m : ℕ) (L d0 : ℝ) (d : Fin m → ℝ),
    0 < m → (m : ℝ) ≤ L → 0 < d0 →
    0 < tmScore L d0 d ∧
    tmScore L d0 d ≤ (m : ℝ) / L ∧
    tmScore L d0 d ≤ 1 ∧
    ((m : ℝ) / L) / (1 + rmsdSq d / d0 ^ 2) ≤ tmScore L d0 d ∧
    (tmScore L d0 d = 1 ↔ (m : ℝ) = L ∧ ∀ i : Fin m, d i = 0))

/-- Non-vacuity witness: orthogonal Cα unit vectors `(1,0,0)` and `(0,1,0)`, C-I-TASSER contact
cutoffs (`dCut = 8 Å`, `D = 16 Å`, `dMax = 80 Å`), and a 2-residue fold witness. -/
theorem nonvacuous :
    normSq3 ![1, 0, 0] = 1 ∧
    contactEnergy 1 8 16 80 16 = 0 ∧
    tmScore 2 4 (![0, 0] : Fin 2 → ℝ) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold normSq3 dot3; simp
  · unfold contactEnergy
    have h1 : ¬ ((16 : ℝ) < 8) := by norm_num
    have h2 : ¬ ((16 : ℝ) < 16) := by norm_num
    have h3 : (16 : ℝ) < 80 := by norm_num
    rw [if_neg h1, if_neg h2, if_pos h3]
    have harg : (16 - (16 + 80) / 2) / (80 - 16) * Real.pi = -(Real.pi / 2) := by ring
    rw [harg, Real.sin_neg, Real.sin_pi_div_two]
    ring
  · unfold tmScore
    norm_num [Fin.sum_univ_two]

end BioProblems.Statements.CITasserContactFolding
