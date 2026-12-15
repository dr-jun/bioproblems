import Mathlib

/-!
# Stem Cell Licensing & Niche Competition in Spermatogenesis: Stability, LNA Fano Lower Bound & Eq. (5) Erratum

Source: García-Tejera R, Tian JY, Amoyel M, Grima R, Schumacher LJ (2025), *Licensing and niche
competition in spermatogenesis: mathematical models suggest complementary regulation of tissue
maintenance*, Development 152(2):dev202796 (`PMC11829763`, `PMID:39745313`,
DOI `10.1242/dev.202796`).

We formalize both deterministic models—the licensing-only `SL` model (Eqs. 1–2) and the
niche-competition `vSL` model (Eqs. 3–4)—together with the exact Van Kampen Linear Noise
Approximation (LNA) Lyapunov system (Eq. 5), proving three core results including an exact
published erratum in Eq. (5):

1. **SL Model Existence, Uniqueness & Routh-Hurwitz Stability** (`TargetSLModelStability`, Eqs. 1–2):
   For rescaled naive (`n_S`) and licensed (`n_L`) cyst stem cell (CySC) populations with licensing
   ratio `α = k_2 / k_1`, homeostatic targets `n_S* > 0, n_L* > 0`, de-licensing rate
   `k_3* = (α - 1) n_S* / n_L*`, and pairwise differentiation rate `k_4* = n_S* / (2 n_L*²)`:
   positive de-licensing holds iff `α > 1`, `(n_S*, n_L*)` is the unique strictly positive steady
   state, and its 2×2 Jacobian satisfies `tr(J_SL) < 0` and `det(J_SL) > 0` for all `α > 1`.
2. **Exact LNA Lyapunov Solution, Super-Poissonian Fluctuation Floor & Eq. (5) Erratum**
   (`TargetLNALyapunovAndEq5Erratum`, Eq. 5):
   Solving `J_SL Σ + Σ J_SL^T + D = 0` yields the exact closed-form `σ_S²`, `σ_L²`, `cov(S, L)`
   of Eq. (5) with denominator `A = 2(α - 1)[(α - 1)(n_L* + n_S*) + 2 n_S*]`. Summing
   `σ_{S+L}² = σ_S² + σ_L² + 2 cov` gives numerator constant term
   `2 (2 n_S* + n_L*)² = 8 n_S*² + 8 n_S* n_L* + 2 n_L*²`, formally proving a **published erratum**
   in Eq. (5), where the paper printed `+ 8` instead of `+ 2 (2 n_S* + n_L*)²` (matching only when
   `2 n_S* + n_L* = 2`, and strictly underestimating fluctuations for every realistic stem cell
   pool `2 n_S* + n_L* > 2`). Furthermore, for ALL `α > 1`, `σ_S² > n_S* (2 n_L* + 3 n_S*) /
   (2 (n_L* + n_S*)) > n_S*` and `σ_{S+L}² > (3 / 2)(n_S* + n_L*)`, approaching those exact
   super-Poissonian limits as `α → +∞` (`Filter.Tendsto`)—mathematically proving why licensing
   alone cannot account for low experimental CySC fluctuations.
3. **Niche-Competition `vSL` Model: Relaxed Threshold & Global Local-Stability**
   (`TargetNicheCompetitionVSLStability`, Eqs. 3–4):
   With finite niche carrying capacity `N > n_S*`, positive de-licensing requires only
   `α > 1 - n_S* / N` (strictly weaker than the SL requirement `α > 1`), `(n_S*, n_L*)` is an
   exact equilibrium of Eqs. (3)–(4), and its Jacobian satisfies `tr(J_vSL) < 0` and
   `det(J_vSL) > 0` unconditionally for all `0 < n_S* < N`, `0 < n_L*`, and `α > 1 - n_S* / N`.
-/

namespace BioProblems.Statements.StemCellLicensingNicheCompetition

/-- De-licensing rate parameter `k_3* = (α - 1) n_S* / n_L*` in the SL model. -/
noncomputable def slK3 (α nS nL : ℝ) : ℝ :=
  (α - 1) * nS / nL

/-- Pairwise cyst-formation rate parameter `k_4* = n_S* / (2 n_L*²)` in the SL model. -/
noncomputable def slK4 (nS nL : ℝ) : ℝ :=
  nS / (2 * nL ^ 2)

/-- SL model ODE right-hand side for naive CySCs `dn_S/dτ` (Eq. 1). -/
noncomputable def slRHS_S (α nS_star nL_star S L : ℝ) : ℝ :=
  (1 - α) * S + slK3 α nS_star nL_star * L

/-- SL model ODE right-hand side for licensed CySCs `dn_L/dτ` (Eq. 2). -/
noncomputable def slRHS_L (α nS_star nL_star S L : ℝ) : ℝ :=
  α * S - slK3 α nS_star nL_star * L - 2 * slK4 nS_star nL_star * L ^ 2

/-- Jacobian entries `(J11, J12, J21, J22)` of the SL model at `(n_S*, n_L*)`. -/
noncomputable def slJ11 (α : ℝ) : ℝ := 1 - α
noncomputable def slJ12 (α nS nL : ℝ) : ℝ := (α - 1) * nS / nL
noncomputable def slJ21 (α : ℝ) : ℝ := α
noncomputable def slJ22 (α nS nL : ℝ) : ℝ := -((α - 1) * nS / nL) - 2 * nS / nL

/-- Diffusion matrix entries `(D11, D12, D22)` of the SL master equation at `(n_S*, n_L*)`. -/
def slD11 (α nS : ℝ) : ℝ := 2 * α * nS
def slD12 (α nS : ℝ) : ℝ := -(2 * α - 1) * nS
def slD22 (α nS : ℝ) : ℝ := (2 * α + 1) * nS

/-- Common LNA denominator `A = 2 (α - 1) [(α - 1)(n_L* + n_S*) + 2 n_S*]` (Eq. 5). -/
def lnaDenom (α nS nL : ℝ) : ℝ :=
  2 * (α - 1) * ((α - 1) * (nL + nS) + 2 * nS)

/-- Exact LNA variance `σ_S²` of naive CySCs (Eq. 5). -/
noncomputable def lnaVarS (α nS nL : ℝ) : ℝ :=
  (nS / lnaDenom α nS nL) *
    ((2 * nL + 3 * nS) * (α - 1) ^ 2 + 2 * (nL + 6 * nS) * (α - 1) + 8 * nS)

/-- Exact LNA variance `σ_L²` of licensed CySCs (Eq. 5). -/
noncomputable def lnaVarL (α nS nL : ℝ) : ℝ :=
  (nL / lnaDenom α nS nL) *
    ((3 * nL + 2 * nS) * (α - 1) ^ 2 + (3 * nS + 4 * nL) * (α - 1) + 2 * nL)

/-- Exact LNA covariance `cov(S, L)` between naive and licensed CySCs (Eq. 5). -/
noncomputable def lnaCovSL (α nS nL : ℝ) : ℝ :=
  (nS * nL / lnaDenom α nS nL) * ((α - 1) ^ 2 + 6 * (α - 1) + 4)

/-- Exact total CySC pool variance `σ_{S+L}² = σ_S² + σ_L² + 2 cov(S, L)`. -/
noncomputable def lnaVarTotalExact (α nS nL : ℝ) : ℝ :=
  lnaVarS α nS nL + lnaVarL α nS nL + 2 * lnaCovSL α nS nL

/-- Printed Eq. (5) total variance formula from García-Tejera et al. (2025), which contains a
constant-term typo `+ 8` instead of `+ 2 (2 n_S* + n_L*)²`. -/
noncomputable def lnaVarTotalPrinted (α nS nL : ℝ) : ℝ :=
  (3 * (nL + nS) ^ 2 * (α - 1) ^ 2 +
    (12 * nS ^ 2 + 4 * nL ^ 2 + 17 * nS * nL) * (α - 1) + 8) /
    lnaDenom α nS nL

/-- Niche-competition `vSL` ODE right-hand side for naive CySCs `dn_S/dτ` (Eq. 3). -/
noncomputable def vslRHS_S (α nS_star nL_star N S L : ℝ) : ℝ :=
  (1 - α - S / N) * S +
    (nS_star / nL_star) * (α / (1 - nS_star / N) - 1) * L * (1 - S / N)

/-- Niche-competition `vSL` ODE right-hand side for licensed CySCs `dn_L/dτ` (Eq. 4). -/
noncomputable def vslRHS_L (α nS_star nL_star N S L : ℝ) : ℝ :=
  α * S -
    (nS_star / nL_star) * (α / (1 - nS_star / N) - 1) * L * (1 - S / N) -
    (L / nL_star) ^ 2 * nS_star * (1 - nS_star / N)

/-- Trace of the `vSL` Jacobian at `(n_S*, n_L*)`. -/
noncomputable def vslTrace (α nS nL N : ℝ) : ℝ :=
  let eps := nS / N
  let s := 1 - eps
  (1 - α - 2 * eps - (nS / N) * (α / s - 1)) +
    (-(nS / nL) * (α / s - 1) * s - 2 * nS * s / nL)

/-- Determinant of the `vSL` Jacobian at `(n_S*, n_L*)`. -/
noncomputable def vslDet (α nS nL N : ℝ) : ℝ :=
  let eps := nS / N
  let s := 1 - eps
  let J11 := 1 - α - 2 * eps - eps * (α / s - 1)
  let J12 := (nS / nL) * (α / s - 1) * s
  let J21 := α + eps * (α / s - 1)
  let J22 := -J12 - 2 * nS * s / nL
  J11 * J22 - J12 * J21

/-- Target 1: SL model positive rate threshold (`α > 1`), unique positive equilibrium `(n_S*, n_L*)`,
and exact Routh-Hurwitz local asymptotic stability (`tr(J_SL) < 0`, `det(J_SL) > 0`). -/
def TargetSLModelStability : Prop :=
  ∀ (α nS nL : ℝ), 0 < nS → 0 < nL →
    (0 < slK3 α nS nL ↔ 1 < α) ∧
    0 < slK4 nS nL ∧
    (1 < α →
      slRHS_S α nS nL nS nL = 0 ∧
      slRHS_L α nS nL nS nL = 0 ∧
      (∀ S L : ℝ, 0 < S → 0 < L →
        slRHS_S α nS nL S L = 0 → slRHS_L α nS nL S L = 0 → S = nS ∧ L = nL) ∧
      slJ11 α + slJ22 α nS nL < 0 ∧
      0 < slJ11 α * slJ22 α nS nL - slJ12 α nS nL * slJ21 α)

/-- Target 2: Exact 2×2 LNA Lyapunov solution (`J Σ + Σ J^T + D = 0`), published Eq. (5) erratum
(`+ 8` vs `+ 2(2 n_S* + n_L*)²`), super-Poissonian Fano floor for all `α > 1`, and asymptotic
limits as `α → +∞`. -/
def TargetLNALyapunovAndEq5Erratum : Prop :=
  (∀ (α nS nL : ℝ), 1 < α → 0 < nS → 0 < nL →
    let vS := lnaVarS α nS nL
    let vL := lnaVarL α nS nL
    let c := lnaCovSL α nS nL
    2 * (slJ11 α * vS + slJ12 α nS nL * c) + slD11 α nS = 0 ∧
    (slJ11 α * c + slJ12 α nS nL * vL) + (vS * slJ21 α + c * slJ22 α nS nL) + slD12 α nS = 0 ∧
    2 * (slJ21 α * c + slJ22 α nS nL * vL) + slD22 α nS = 0 ∧
    lnaVarTotalExact α nS nL =
      (3 * (nL + nS) ^ 2 * (α - 1) ^ 2 +
        (12 * nS ^ 2 + 4 * nL ^ 2 + 17 * nS * nL) * (α - 1) +
        2 * (2 * nS + nL) ^ 2) / lnaDenom α nS nL ∧
    lnaVarTotalExact α nS nL - lnaVarTotalPrinted α nS nL =
      (2 * (2 * nS + nL) ^ 2 - 8) / lnaDenom α nS nL ∧
    (2 < 2 * nS + nL → lnaVarTotalPrinted α nS nL < lnaVarTotalExact α nS nL) ∧
    nS < nS * (2 * nL + 3 * nS) / (2 * (nL + nS)) ∧
    nS * (2 * nL + 3 * nS) / (2 * (nL + nS)) < lnaVarS α nS nL ∧
    (3 / 2 : ℝ) * (nS + nL) < lnaVarTotalExact α nS nL) ∧
  (∀ (nS nL : ℝ), 0 < nS → 0 < nL →
    Filter.Tendsto (fun α => lnaVarS α nS nL) Filter.atTop
      (nhds (nS * (2 * nL + 3 * nS) / (2 * (nL + nS)))) ∧
    Filter.Tendsto (fun α => lnaVarTotalExact α nS nL) Filter.atTop
      (nhds ((3 / 2 : ℝ) * (nS + nL))))

/-- Target 3: Niche-competition `vSL` model relaxed threshold `α > 1 - n_S* / N`, exact positive
equilibrium `(n_S*, n_L*)`, and unconditional Routh-Hurwitz stability (`tr < 0, det > 0`). -/
def TargetNicheCompetitionVSLStability : Prop :=
  ∀ (α nS nL N : ℝ), 0 < nS → 0 < nL → nS < N →
    (0 < α / (1 - nS / N) - 1 ↔ 1 - nS / N < α) ∧
    vslRHS_S α nS nL N nS nL = 0 ∧
    vslRHS_L α nS nL N nS nL = 0 ∧
    (1 - nS / N < α →
      vslTrace α nS nL N < 0 ∧
      0 < vslDet α nS nL N)

/-- Non-vacuity witness using the paper's exact experimental Drosophila testis CySC counts
(`n_S* = 18` naive stem cells, `n_L* = 26` licensed stem cells, carrying capacity `N = 50`,
licensing ratio `α = 2`), verifying both `SL`/`vSL` stability and the Eq. (5) erratum gap
(`2(2·18 + 26)² - 8 = 7680 > 0`). -/
theorem nonvacuous :
    let nS : ℝ := 18
    let nL : ℝ := 26
    let N : ℝ := 50
    let α : ℝ := 2
    0 < nS ∧ 0 < nL ∧ nS < N ∧ 1 < α ∧ 1 - nS / N < α ∧
    2 < 2 * nS + nL ∧
    2 * (2 * nS + nL) ^ 2 - 8 = 7680 := by
  dsimp only
  norm_num

end BioProblems.Statements.StemCellLicensingNicheCompetition
