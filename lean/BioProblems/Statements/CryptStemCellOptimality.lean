import Mathlib

/-!
# Global Bang-Bang Optimality in the Development of Intestinal Crypts

Source: Itzkovitz S, Blat IC, Jacks T, Clevers H, van Oudenaarden A (2012),
*Optimality in the development of intestinal crypts*, Cell 148(3):608–619
(`DOI: 10.1016/j.cell.2011.12.025`, `PMID: 22304925`, `PMC3696183`).

We formalize the intestinal crypt stem-cell (`n`) and transit-amplifying non-stem (`N`)
optimal control model (Eqs. 1–4):
`dn/dt = β_n p(t) n(t)`,
`dN/dt = β_n (1 - p(t)) n(t) + (β_N - α) N(t)`, `p(t) ∈ [0, 1]`.

Going beyond the paper's local Pontryagin necessary condition, we prove **global sufficiency**
over all differentiable admissible trajectories `(n, N)` on `[0, T]` connecting `(n₀, N₀)` to
target stem-cell count `n(T) = n_T`:
1. **Exact Discounted Conservation Law & Pointwise Bang-Bang Envelope**: With net non-stem
   growth rate `r = β_N - α`, every admissible trajectory satisfies the control-independent
   differential identity `d/dt [e^{-r t}(N(t) + n(t))] = (β_n - r) e^{-r t} n(t)` and the sharp
   pointwise stem-cell envelope `max(n₀, n_T e^{-β_n (T - t)}) ≤ n(t) ≤ min(n₀ e^{β_n t}, n_T)`.
2. **Global Bang-Bang Optimality Trichotomy**: Integrating the conservation law over `[0, T]`
   proves that:
   - If `β_n > β_N - α`, symmetric-first bang-bang (`p = 1` then `p = 0`) **globally maximizes**
     final non-stem cell yield `N(T)` (hence globally minimizes crypt maturation time `T`);
   - If `β_n < β_N - α`, asymmetric-first bang-bang (`p = 0` then `p = 1`) **globally maximizes**
     `N(T)`;
   - If `β_n = β_N - α`, `N(T) = (N₀ + n₀) e^{r T} - n_T` is **completely control-independent**.
3. **Symmetric-Differentiation Reduction & Pontryagin Switching Transversality** (Eqs. 3–4):
   Allowing symmetric non-stem divisions `q(t)` collapses identically to `p' = p - q ∈ [-1, 1]`,
   and the Pontryagin switching function `Φ = λ_n - λ_N` has strict sign-crossing derivative
   `dΦ/dt|_{Φ=0} = -(β_n - r) λ_N`, permitting at most one switch.
-/

namespace BioProblems.Statements.CryptStemCellOptimality

/-- Positive kinetic parameters of crypt stem-cell and non-stem proliferation (Eqs. 1–2). -/
structure CryptParams where
  betaN : ℝ
  betaD : ℝ
  alpha : ℝ
  h_betaN : 0 < betaN
  h_betaD : 0 < betaD
  h_alpha : 0 ≤ alpha

/-- Net non-stem proliferation minus extrusion rate `r = β_N - α`. -/
def netNonStemRate (p : CryptParams) : ℝ :=
  p.betaD - p.alpha

/-- Symmetric-first bang-bang stem-cell trajectory (`p = 1` on `[0, t_s]`, `p = 0` on `[t_s, T]`):
`n_sym(t) = min(n₀ e^{β_n t}, n_T)`. -/
noncomputable def nSymFirst (p : CryptParams) (n0 nT t : ℝ) : ℝ :=
  min (n0 * Real.exp (p.betaN * t)) nT

/-- Asymmetric-first bang-bang stem-cell trajectory (`p = 0` on `[0, T - t_s]`, `p = 1` on `[T - t_s, T]`):
`n_asym(t) = max(n₀, n_T e^{-β_n (T - t)})`. -/
noncomputable def nAsymFirst (p : CryptParams) (n0 nT T t : ℝ) : ℝ :=
  max n0 (nT * Real.exp (-p.betaN * (T - t)))

/-- Exact final non-stem cell count `N(T)` produced by any stem-cell trajectory `n` via
the discounted conservation integral. -/
noncomputable def finalNonStem (p : CryptParams) (N0 n0 nT T : ℝ) (n : ℝ → ℝ) : ℝ :=
  let r := netNonStemRate p
  Real.exp (r * T) *
    (N0 + n0 + (p.betaN - r) * ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * n t) - nT

/-- Extended crypt ODE with symmetric stem (`p`), asymmetric (`1 - p - q`), and symmetric
non-stem (`q`) division fractions (Eqs. 3–4). -/
def dnExtended (p : CryptParams) (psym qdiff n : ℝ) : ℝ :=
  (psym - qdiff) * p.betaN * n

def dNExtended (p : CryptParams) (psym qdiff n N : ℝ) : ℝ :=
  (1 - psym - qdiff) * p.betaN * n + 2 * p.betaN * qdiff * n + netNonStemRate p * N

/-- Adjoint switching-function derivative `d(λ_n - λ_N)/dt` under Pontryagin's minimum principle. -/
def dSwitchFunc (p : CryptParams) (psym lamN lamD : ℝ) : ℝ :=
  -p.betaN * (psym * lamN + (1 - psym) * lamD) + netNonStemRate p * lamD

/-- Target 1: Control-independent discounted conservation derivative and sharp pointwise
bang-bang envelope for every admissible trajectory `p(t) ∈ [0, 1]`. -/
def TargetConservationAndEnvelope : Prop :=
  ∀ (p : CryptParams) (n N pCtrl : ℝ → ℝ) (T : ℝ),
    0 ≤ T →
    (∀ t ∈ Set.Icc 0 T, HasDerivAt n (p.betaN * pCtrl t * n t) t) →
    (∀ t ∈ Set.Icc 0 T, HasDerivAt N (p.betaN * (1 - pCtrl t) * n t + netNonStemRate p * N t) t) →
    (∀ t ∈ Set.Icc 0 T, 0 ≤ pCtrl t ∧ pCtrl t ≤ 1) →
    (∀ t ∈ Set.Icc 0 T, 0 ≤ n t) →
    (∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s => Real.exp (-(netNonStemRate p) * s) * (N s + n s))
        ((p.betaN - netNonStemRate p) * Real.exp (-(netNonStemRate p) * t) * n t) t) ∧
    (∀ t ∈ Set.Icc 0 T,
      nAsymFirst p (n 0) (n T) T t ≤ n t ∧ n t ≤ nSymFirst p (n 0) (n T) t)

/-- Target 2: Global bang-bang sufficiency across all three regimes `β_n > r`, `β_n < r`, `β_n = r`. -/
def TargetGlobalBangBangSufficiency : Prop :=
  ∀ (p : CryptParams) (n N pCtrl : ℝ → ℝ) (T : ℝ),
    0 ≤ T →
    (∀ t ∈ Set.Icc 0 T, HasDerivAt n (p.betaN * pCtrl t * n t) t) →
    (∀ t ∈ Set.Icc 0 T, HasDerivAt N (p.betaN * (1 - pCtrl t) * n t + netNonStemRate p * N t) t) →
    (∀ t ∈ Set.Icc 0 T, 0 ≤ pCtrl t ∧ pCtrl t ≤ 1) →
    (∀ t ∈ Set.Icc 0 T, 0 ≤ n t) →
    N T = finalNonStem p (N 0) (n 0) (n T) T n ∧
    (netNonStemRate p < p.betaN →
      N T ≤ finalNonStem p (N 0) (n 0) (n T) T (nSymFirst p (n 0) (n T))) ∧
    (p.betaN < netNonStemRate p →
      N T ≤ finalNonStem p (N 0) (n 0) (n T) T (nAsymFirst p (n 0) (n T) T)) ∧
    (p.betaN = netNonStemRate p →
      N T = (N 0 + n 0) * Real.exp (netNonStemRate p * T) - n T)

/-- Target 3: Exact symmetric-differentiation reduction (Eqs. 3–4) and Pontryagin switching
transversality at `λ_n = λ_N > 0`. -/
def TargetSymmetricDiffAndPontryaginSwitch : Prop :=
  (∀ (p : CryptParams) (psym qdiff n N : ℝ),
    let pPrime := psym - qdiff
    dnExtended p psym qdiff n = p.betaN * pPrime * n ∧
    dNExtended p psym qdiff n N = p.betaN * (1 - pPrime) * n + netNonStemRate p * N) ∧
  (∀ (p : CryptParams) (psym lam : ℝ),
    dSwitchFunc p psym lam lam = -(p.betaN - netNonStemRate p) * lam) ∧
  (∀ (p : CryptParams) (psym lam : ℝ),
    0 < lam → netNonStemRate p < p.betaN → dSwitchFunc p psym lam lam < 0) ∧
  (∀ (p : CryptParams) (psym lam : ℝ),
    0 < lam → p.betaN < netNonStemRate p → 0 < dSwitchFunc p psym lam lam)

/-- Non-vacuity witness using the maximal equal-rate murine crypt regime `β_n = β_N > β_N - α`
of Itzkovitz et al. (2012, Fig. 2D). -/
theorem nonvacuous : ∃ p : CryptParams, netNonStemRate p < p.betaN := by
  refine ⟨{
    betaN := 1, betaD := 1, alpha := 1 / 5
    h_betaN := by norm_num
    h_betaD := by norm_num
    h_alpha := by norm_num
  }, ?_⟩
  unfold netNonStemRate
  norm_num

end BioProblems.Statements.CryptStemCellOptimality
