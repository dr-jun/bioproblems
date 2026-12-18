import Mathlib

/-!
# Regulation of Protein–Ligand Binding Affinity by Hydrogen-Bond Pairing

Source: Chen D, Oezguen N, Urvil P, Ferguson C, Dann SM, Savidge TC (2016),
*Regulation of protein-ligand binding affinity by hydrogen bond pairing*,
*Science Advances* 2, e1501240 (DOI: `10.1126/sciadv.1501240`, PMID: `27051863`).

We formalize the complete thermodynamic and QSAR mathematical framework of Chen et al. (2016):

1. **Competing H-Bond Pairing Thermodynamics, Unique `k = 1 / H_W` Calibration, Four-Quadrant
   Sign Theorem & Saddle-Point Geometry** (`TargetHBondPairingThermodynamics`):
   For Eq. (4) exchange `A₁···H-D₂ + A₂···H-D₁ ↔ A₁···H-D₁ + A₂···H-D₂`, Eq. (6)
   `ΔG(A → B | P) = k (H_W - H_P) (H_B - H_A)`, and Eq. (7)
   `ΔG_HB(H_P, H_L) = k (H_W - H_P) (H_L - H_W)` (`k > 0`, `H_W > 0`):
   - Exact bilinear exchange identity `ΔG_ex = -k (D₂ - D₁) (A₂ - A₁) < 0` whenever `D₁ < D₂` and
     `A₁ < A₂`, specializing to Eq. (7) at `(D₁, D₂, A₁, A₂) = (H_W, H_P, H_W, H_L)`;
   - Exact thermodynamic cycle consistency `ΔG_HB(H_P, H_B) - ΔG_HB(H_P, H_A) = ΔG(A → B | P)`,
     cocycle path-independence, and antisymmetry;
   - Unique calibration `k = 1 / H_W` from nonpolar-site water/hexadecane validation (Fig. 2:
     `ΔG(A → B | H_P = 0) = H_B - H_A`), yielding symmetric boundary laws
     `ΔG_HB(0, H_L) = H_L - H_W`, `ΔG_HB(H_P, 0) = H_P - H_W`, and pure hydrophobic recovery
     `ΔG_HB(0, 0) = -H_W < 0`;
   - Exact four-quadrant sign theorem (Fig. 1D): favorable (`ΔG_HB < 0`) iff s–s or w–w pairing,
     neutral (`ΔG_HB = 0`) iff water-matched (`H_P = H_W ∨ H_L = H_W`, Fig. 5), and unfavorable
     (`ΔG_HB > 0`) iff mixed s–w or w–s pairing;
   - Exact sensitivity `∂ΔG_HB/∂H_L = k (H_W - H_P)` proving affinity-slope reversal across
     `H_P = H_W`, and strict hyperbolic saddle-point geometry at `(H_W, H_W)`.

2. **Multi-Site Assortative s–s/w–w Pairing Optimality** (`TargetMultiSiteAssortativePairing`):
   Generalizing Eq. (4) to any `n`-site donor–acceptor network (e.g., streptavidin–biotin Fig. 4,
   melamine–cyanuric acid Fig. 7): when donor capabilities `D` and acceptor capabilities `A` are
   monotone on `Fin n`, assortative pairing minimizes total bilinear H-bond energy over ALL
   permutations `σ : Equiv.Perm (Fin n)`, and is the **unique** strict global minimizer whenever
   `D` and `A` are strictly monotone.

3. **Two-Solvent Partition Inversion & Hammett Electronic Substituent Law**
   (`TargetPartitionInversionAndHammettQSAR`):
   For Materials & Methods Eqs. (M3)–(M9):
   - Exact additive atomic decomposition equivalence (Eqs. M3 & M5);
   - Exact oxygen-elimination identity (Eq. M9): `E_OH - E_OH^oct / f_O = E_H (1 - f_H / f_O)`,
     unique closed-form recovery of `(E_O, E_H)` iff `f_O ≠ f_H`, and exact non-identifiability
     degeneracy when `f_O = f_H`;
   - Hammett linear free-energy substituent shift (Eq. M4 + Eq. 7):
     `ΔG_HB(H_P, E₀ + ρ σ) = ΔG_HB(H_P, E₀) + k ρ (H_W - H_P) σ`, reversing sign across `H_P = H_W`.

4. **Exact Quantitative Validation of Published Drug-Design & Catalysis Benchmarks**
   (`TargetExperimentalBenchmarksValidation`):
   - Scytalone dehydratase inhibitors 1 & 2 (Fig. 3A–B): exact `ΔG_HB(1 → 2) = -432 / 13 kJ/mol`
     (`≈ -33.23 kJ/mol`), s–s gain `-24246 / 1300 < 0` vs s–w penalty `1458 / 100 > 0`, and rotor-adjusted
     total `-3358 / 130 kJ/mol` (`≈ -25.83 kJ/mol`, within `0.25 kJ/mol` of experimental `-25.6 kJ/mol`);
   - Ketosteroid isomerase (Fig. 9E): parameter-free scaling `ΔG'_ref = ΔG'_enz * (H_W2 / H_enz)`
     implying `ΔG'_ref < -215163 / 55000 < -3.91 kcal/mol`;
   - Gas-phase ionic H-bond benchmark (Eq. 5, Table 2 Row 1): `ΔH = -19.9 kcal/mol < 0`.
-/

noncomputable section

namespace BioProblems.Statements.HydrogenBondPairingAffinity

/-- Bilinear donor–acceptor H-bond interaction energy `U(H_D, H_A) = -k H_D H_A`. -/
def bilinearEnergy (k Hd Ha : ℝ) : ℝ :=
  -k * Hd * Ha

/-- General H-bond exchange free energy (Eq. 4):
    `A₁···H-D₂ + A₂···H-D₁ ↔ A₁···H-D₁ + A₂···H-D₂`. -/
def exchangeDeltaG (k D1 D2 A1 A2 : ℝ) : ℝ :=
  (bilinearEnergy k D1 A1 + bilinearEnergy k D2 A2) -
    (bilinearEnergy k D2 A1 + bilinearEnergy k D1 A2)

/-- Competing H-bond pairing free energy difference between ligand atoms `A` and `B`
    at the same protein atom `P` (Eq. 6): `ΔG = k (H_W - H_P) (H_B - H_A)`. -/
def deltaGComp (k Hw Hp Ha Hb : ℝ) : ℝ :=
  k * (Hw - Hp) * (Hb - Ha)

/-- Free energy contribution of a single protein–ligand H-bond in aqueous solution (Eq. 7):
    `ΔG_HB = k (H_W - H_P) (H_L - H_W)`. -/
def deltaGHB (k Hw Hp Hl : ℝ) : ℝ :=
  k * (Hw - Hp) * (Hl - Hw)

/-- Hammett substituent model for atomic H-bonding capability (Eq. M4): `E = E₀ + ρ σ`. -/
def hammettCap (E0 rho sigma : ℝ) : ℝ :=
  E0 + rho * sigma

/-- Saturated hydrocarbon transfer free energy regression (Eq. M1). -/
def alkaneTransferG (sasa flex : ℝ) : ℝ :=
  (19124 / 100000) * sasa - (4824 / 10000) * flex - (3116 / 1000)

/-- Molecular H-bonding capability from hexadecane/water partition coefficient (Eq. M2). -/
def molHBondCap (sasa flex rt logPhxd : ℝ) : ℝ :=
  alkaneTransferG sasa flex - (2303 / 1000) * rt * logPhxd

/-- Target 1: Complete thermodynamic, calibration, sign-quadrant, and saddle-point theory
    of Eqs. (4), (6), and (7). -/
def TargetHBondPairingThermodynamics : Prop :=
  ∀ k Hw : ℝ, 0 < k → 0 < Hw →
    -- (a) Eq. (4) exchange identity, strict s-s/w-w favorability, and reduction to Eq. (7)
    (∀ D1 D2 A1 A2 : ℝ,
      exchangeDeltaG k D1 D2 A1 A2 = -k * (D2 - D1) * (A2 - A1) ∧
      (D1 < D2 → A1 < A2 → exchangeDeltaG k D1 D2 A1 A2 < 0)) ∧
    (∀ Hp Hl : ℝ, exchangeDeltaG k Hw Hp Hw Hl = deltaGHB k Hw Hp Hl) ∧
    -- (b) Thermodynamic cycle consistency (Eq. 6 = difference of Eq. 7), cocycle & antisymmetry
    (∀ Hp Ha Hb Hc : ℝ,
      deltaGHB k Hw Hp Hb - deltaGHB k Hw Hp Ha = deltaGComp k Hw Hp Ha Hb ∧
      deltaGComp k Hw Hp Ha Hb + deltaGComp k Hw Hp Hb Hc = deltaGComp k Hw Hp Ha Hc ∧
      deltaGComp k Hw Hp Ha Hb = -deltaGComp k Hw Hp Hb Ha) ∧
    -- (c) Unique calibration `k = 1 / Hw` from Fig. 2 nonpolar site & symmetric boundary laws
    (∀ Ha Hb : ℝ, Ha ≠ Hb →
      (deltaGComp k Hw 0 Ha Hb = Hb - Ha ↔ k = 1 / Hw)) ∧
    (∀ Hp Hl : ℝ,
      deltaGHB (1 / Hw) Hw 0 Hl = Hl - Hw ∧
      deltaGHB (1 / Hw) Hw Hp 0 = Hp - Hw ∧
      deltaGHB (1 / Hw) Hw 0 0 = -Hw ∧
      deltaGHB (1 / Hw) Hw 0 0 < 0) ∧
    -- (d) Four-quadrant sign characterization (Fig. 1D & Fig. 5)
    (∀ Hp Hl : ℝ,
      (deltaGHB k Hw Hp Hl < 0 ↔ (Hw < Hp ∧ Hw < Hl) ∨ (Hp < Hw ∧ Hl < Hw)) ∧
      (deltaGHB k Hw Hp Hl = 0 ↔ Hp = Hw ∨ Hl = Hw) ∧
      (0 < deltaGHB k Hw Hp Hl ↔ (Hw < Hp ∧ Hl < Hw) ∨ (Hp < Hw ∧ Hw < Hl))) ∧
    -- (e) Exact ligand-strength derivative, slope reversal across `Hp = Hw`, and saddle geometry
    (∀ Hp Hl : ℝ,
      HasDerivAt (fun x => deltaGHB k Hw Hp x) (k * (Hw - Hp)) Hl ∧
      deltaGHB k Hw Hp Hl = deltaGHB k Hw Hl Hp) ∧
    (∀ Hp Ha Hb : ℝ, Ha < Hb →
      (deltaGComp k Hw Hp Ha Hb < 0 ↔ Hw < Hp) ∧
      (deltaGComp k Hw Hp Ha Hb = 0 ↔ Hp = Hw) ∧
      (0 < deltaGComp k Hw Hp Ha Hb ↔ Hp < Hw)) ∧
    (∀ δ : ℝ, δ ≠ 0 →
      deltaGHB k Hw (Hw + δ) (Hw + δ) = -k * δ ^ 2 ∧
      deltaGHB k Hw (Hw + δ) (Hw + δ) < 0 ∧
      deltaGHB k Hw (Hw + δ) (Hw - δ) = k * δ ^ 2 ∧
      0 < deltaGHB k Hw (Hw + δ) (Hw - δ))

/-- Target 2: Multi-site assortative s–s/w–w pairing optimality for arbitrary `n`-bond networks
    (rearrangement optimality + strict uniqueness under distinct donor/acceptor capabilities). -/
def TargetMultiSiteAssortativePairing : Prop :=
  ∀ (n : ℕ) (k : ℝ) (D A : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
    0 < k →
    (Monotone D → Monotone A →
      ∑ i : Fin n, bilinearEnergy k (D i) (A i) ≤
        ∑ i : Fin n, bilinearEnergy k (D i) (A (σ i))) ∧
    (StrictMono D → StrictMono A → σ ≠ 1 →
      ∑ i : Fin n, bilinearEnergy k (D i) (A i) <
        ∑ i : Fin n, bilinearEnergy k (D i) (A (σ i)))

/-- Target 3: Materials & Methods Eqs. (M3)–(M9) additive decomposition, two-solvent `2 × 2`
    identifiability & degeneracy, and Hammett electronic substituent affinity shift law. -/
def TargetPartitionInversionAndHammettQSAR : Prop :=
  -- (a) Additive atomic decomposition equivalence (Eqs. M3 & M5)
  (∀ (s : Finset ℕ) (j : ℕ) (E : ℕ → ℝ) (EM : ℝ), j ∈ s →
    (EM = ∑ i ∈ s, E i ↔ E j = EM - ∑ i ∈ s.erase j, E i)) ∧
  -- (b) Two-solvent oxygen-elimination identity (Eq. M9) & unique 2x2 recovery iff `fO ≠ fH`
  (∀ E_O E_H f_O f_H E_OH E_OH_oct : ℝ,
    f_O ≠ 0 →
    E_OH = E_O + E_H →
    E_OH_oct = f_O * E_O + f_H * E_H →
    E_OH - E_OH_oct / f_O = E_H * (1 - f_H / f_O) ∧
    (f_O ≠ f_H →
      E_H = (f_O * E_OH - E_OH_oct) / (f_O - f_H) ∧
      E_O = (E_OH_oct - f_H * E_OH) / (f_O - f_H))) ∧
  -- Non-identifiability degeneracy when `fO = fH`
  (∀ E_O E_H f t : ℝ,
    (E_O + t) + (E_H - t) = E_O + E_H ∧
    f * (E_O + t) + f * (E_H - t) = f * E_O + f * E_H) ∧
  -- (c) Hammett substituent response law (Eq. M4 + Eq. 7)
  (∀ k Hw Hp E0 rho sigma : ℝ,
    deltaGHB k Hw Hp (hammettCap E0 rho sigma) =
      deltaGHB k Hw Hp E0 + k * rho * (Hw - Hp) * sigma ∧
    HasDerivAt (fun s => deltaGHB k Hw Hp (hammettCap E0 rho s))
      (k * rho * (Hw - Hp)) sigma)

/-- Target 4: Exact rational verification of Chen et al.'s key experimental benchmarks
    (Scytalone dehydratase Fig. 3, Ketosteroid isomerase Fig. 9E, Halide exchange Eq. 5 / Table 2). -/
def TargetExperimentalBenchmarksValidation : Prop :=
  -- (a) Scytalone dehydratase inhibitors 1 & 2 (Fig. 3A-B)
  (let Hw : ℝ := 702 / 100
   let k : ℝ := 1 / Hw
   let Hp : ℝ := 216 / 10
   deltaGComp k Hw Hp 0 16 = -(432 / 13) ∧
   deltaGHB k Hw Hp 16 = -(24246 / 1300) ∧
   deltaGHB k Hw Hp 16 < 0 ∧
   deltaGHB k Hw Hp 0 = 1458 / 100 ∧
   0 < deltaGHB k Hw Hp 0 ∧
   deltaGComp k Hw Hp 0 16 + 74 / 10 = -(3358 / 130) ∧
   |(deltaGComp k Hw Hp 0 16 + 74 / 10) - (-(256 / 10))| < 1 / 4) ∧
  -- (b) Ketosteroid isomerase (KSI) aqueous reference barrier reduction bound (Fig. 9E)
  (∀ k H_enz H_W2 H_GS H_TS : ℝ,
    0 < H_enz → 0 < H_W2 →
    deltaGComp k 0 H_W2 H_GS H_TS =
      deltaGComp k 0 H_enz H_GS H_TS * (H_W2 / H_enz)) ∧
  (∀ dG_enz : ℝ, dG_enz < -(613 / 100) →
    dG_enz * ((1404 / 100) / 22) < -(215163 / 55000) ∧
    -(215163 / 55000 : ℝ) < -(391 / 100)) ∧
  -- (c) Gas-phase ionic H-bond exchange benchmark (Eq. 5, Table 2 Row 1)
  ((231 / 10 + 386 / 10 : ℝ) - (218 / 10 + 598 / 10) = -(199 / 10) ∧
    -(199 / 10 : ℝ) < 0)

/-- Non-vacuity witness using Chen et al. (2016) physical constants (`H_W = 7.02 kJ/mol`,
    Tyr30/Tyr50 `H_P = 21.6 kJ/mol`, cyano `H_L = 16.0 kJ/mol`, phenol `f_O = 0.7092`). -/
theorem nonvacuous :
    ∃ Hw k Hp Hl fO fH : ℝ,
      Hw = 702 / 100 ∧ 0 < Hw ∧ k = 1 / Hw ∧ 0 < k ∧
      Hw < Hp ∧ Hw < Hl ∧ fO = 7092 / 10000 ∧ fO ≠ 0 ∧ fO ≠ fH := by
  refine ⟨702 / 100, 1 / (702 / 100), 216 / 10, 16, 7092 / 10000, 1 / 2, ?_⟩
  norm_num

end BioProblems.Statements.HydrogenBondPairingAffinity
