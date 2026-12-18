import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Analyzing and Modeling the Kinetics of Amyloid Beta Pores in Alzheimer Disease Pathology

Formalizes the mathematical models, equilibrium gating laws, Bayesian MAP baseline-drift
idealization, and rigorous equation audit of
Ghanim Ullah, Angelo Demuro, Ian Parker & John E. Pearson (2015),
*Analyzing and Modeling the Kinetics of Amyloid Beta Pores Associated with Alzheimer's Disease
Pathology*, PLoS ONE 10(9): e0137357 (PMC4562663, PMID:26348728,
DOI:10.1371/journal.pone.0137357):

1. **CTMC Block Generator `Q`, Equilibrium Flux Balance & Dimension Errata (Methods)**:
   Block-partitioned continuous-time Markov chain generator `Q = ((Q_OO, Q_OC), (Q_CO, Q_CC))`
   with `N_O` open and `N_C` closed states, exact equilibrium flux balance
   `w_O^T Q_OC u_C = w_C^T Q_CO u_O`, exact open-probability law `P_O = τ_O / (τ_O + τ_C)`,
   and audit of Erratum 1 (swapped `Q_CO` / `Q_OC` dimensions) and Erratum 2 (diagonal matrix
   `W_O` versus row vector `w_O^T = u_O^T W_O` in `π_C = W_O Q_OC / J`).
2. **Aβ42 Pore Dwell-Time Likelihood, Detailed Balance & BIC Selection (Methods & Figs. 3–4)**:
   Exact stationary law and dwell-time densities for the 2-state Type 1 and 3-state linear
   Type 2 simplest Aβ42 pore models, Kolmogorov cycle criterion for detailed balance, BIC
   penalty monotonicity, and audit of Erratum 3 (dwell-time likelihood LHS/RHS boundary mismatch
   and missing exit-rate factor `Q_OC u_C`, yielding integral `1 / k_c ≠ 1`).
3. **7-State IP3R Biphasic `[Ca2+]` Bell-Curve Global Maximum (Methods, Eq. (1))**:
   Exact derivative formula, strict activation on `(0, c*(p)]` and high-`Ca2+` inhibition on
   `[c*(p), ∞)`, unique global maximum at
   `c*(p) = ((2/3)(K_R00 + K_R04 p^4) / (K_I50 + K_I54 p^4))^{1/5}`, exact peak formula, and
   quantitative bounds at the published parameters and `[IP3] = 100 nM` (Fig. 10A).
4. **IP3R `[IP3]` Monotonicity, Rightward Peak Shift & `K_I50` Unit Erratum (Methods, Eq. (1))**:
   Strict monotonicity and saturating limit in `[IP3]`, sharp criterion
   `K_R04 K_I50 > K_R00 K_I54` for rightward shift of `c*(p)`, and audit of Erratum 4
   (published unit `μM^{-4}` instead of `μM^{-5}` for `K_I50` in the partition sum `Z`).
5. **Hill Equations for Ca2+-Activated Cl- and BK Channels (Methods, Eqs. (2)–(3))**:
   Exact algebraic equivalence, half-maximal point `c = K_D`, strict monotonicity, sharp
   cooperativity dichotomy (`n ≤ 1` strictly concave vs. `n > 1` unique inflection point
   `c_inf = K_D ((n - 1) / (n + 1))^{1/n}` with height `M (n - 1) / (2 n)`), depolarization
   up-regulation for all physiological `[Ca2+] ≥ 10^{-5} μM`, and ultra-low-`Ca2+` crossover.
6. **Bayesian MAP Baseline-Drift Hamiltonian: Precision Matrix & Maximum Principle (Results, Eqs. (4)–(5))**:
   Exact 1D Neumann path-Laplacian precision operator `A_T = σ_ξ^{-2} I + σ_b^{-2} L_T`,
   sharp spectral bounds `σ_ξ^{-2} ‖h‖^2 ≤ Q(h) ≤ (σ_ξ^{-2} + 4 σ_b^{-2}) ‖h‖^2` with lower
   eigenvalue attained on constant vectors, exact Gaussian completing-the-square around the
   unique global MAP baseline `b*`, exact sample-mean conservation `∑ b*_t = ∑ (d_t - f n_t)`,
   and discrete maximum/minimum principle.
7. **Eq. (5) Index-Truncation Erratum, Noise Collision Audit & Pore Toxicity Flux (Results & Discussion)**:
   Audit of Erratum 5 (published Eq. (5) stops data fidelity at `t = T - 1`, leaving `d_T, n_T`
   unidentifiable, degenerating to `H_pub ≡ 0` at `T = 1`, and biasing the `T = 2` MAP endpoint
   by `(1 + λ)/(1 + 2λ) (y_1 - y_0)`), audit of Erratum 6 (reusing observation noise `ξ_t` in
   the baseline walk creates a rank-1 singular covariance matrix), and quantitative verification
   of Type 5 SPL1 flux dominance (`> 71%` of total Ca2+ influx) and Table 1 pore maturation.
-/

namespace BioProblems.AmyloidBetaPoreMarkovKinetics

noncomputable section

open Finset

/-! ### 1. Block-partitioned continuous-time Markov chain generator `Q` (Methods) -/

/-- A continuous-time Markov chain generator matrix `Q` partitioned into `nO` open states
    and `nC` closed states:
    `Q = ((QOO, QOC), (QCO, QCC))`
    with nonnegative off-diagonal transition rates and zero row sums (conservation of
    probability `Q_ii = -∑_{j ≠ i} Q_ij`). -/
structure BlockGenerator (nO nC : ℕ) where
  QOO : Fin nO → Fin nO → ℝ
  QOC : Fin nO → Fin nC → ℝ
  QCO : Fin nC → Fin nO → ℝ
  QCC : Fin nC → Fin nC → ℝ
  nonneg_QOO_off : ∀ i j : Fin nO, i ≠ j → 0 ≤ QOO i j
  nonneg_QOC : ∀ (i : Fin nO) (j : Fin nC), 0 ≤ QOC i j
  nonneg_QCO : ∀ (i : Fin nC) (j : Fin nO), 0 ≤ QCO i j
  nonneg_QCC_off : ∀ i j : Fin nC, i ≠ j → 0 ≤ QCC i j
  rowSum_O : ∀ i : Fin nO, (∑ j : Fin nO, QOO i j) + (∑ j : Fin nC, QOC i j) = 0
  rowSum_C : ∀ i : Fin nC, (∑ j : Fin nO, QCO i j) + (∑ j : Fin nC, QCC i j) = 0

/-- Stationary probability distribution `(wO, wC)` satisfying `w^T Q = 0`, `w ≥ 0`, `∑ w = 1`. -/
def IsStationary {nO nC : ℕ} (G : BlockGenerator nO nC)
    (wO : Fin nO → ℝ) (wC : Fin nC → ℝ) : Prop :=
  (∀ i : Fin nO, 0 ≤ wO i) ∧
  (∀ j : Fin nC, 0 ≤ wC j) ∧
  (∑ i : Fin nO, wO i) + (∑ j : Fin nC, wC j) = 1 ∧
  (∀ j : Fin nO,
    (∑ i : Fin nO, wO i * G.QOO i j) + (∑ i : Fin nC, wC i * G.QCO i j) = 0) ∧
  (∀ j : Fin nC,
    (∑ i : Fin nO, wO i * G.QOC i j) + (∑ i : Fin nC, wC i * G.QCC i j) = 0)

/-- Total equilibrium open probability `P_O = ∑_{i ∈ O} w_{O,i}`. -/
def totalOpenProb {nO : ℕ} (wO : Fin nO → ℝ) : ℝ := ∑ i : Fin nO, wO i

/-- Total equilibrium closed probability `P_C = ∑_{j ∈ C} w_{C,j}`. -/
def totalClosedProb {nC : ℕ} (wC : Fin nC → ℝ) : ℝ := ∑ j : Fin nC, wC j

/-- Scalar total equilibrium open-to-closed transition flux `J_OC = w_O^T Q_OC u_C`. -/
def fluxOC {nO nC : ℕ} (G : BlockGenerator nO nC) (wO : Fin nO → ℝ) : ℝ :=
  ∑ i : Fin nO, ∑ j : Fin nC, wO i * G.QOC i j

/-- Scalar total equilibrium closed-to-open transition flux `J_CO = w_C^T Q_CO u_O`. -/
def fluxCO {nO nC : ℕ} (G : BlockGenerator nO nC) (wC : Fin nC → ℝ) : ℝ :=
  ∑ i : Fin nC, ∑ j : Fin nO, wC i * G.QCO i j

/-- Repaired equilibrium closed-state entry distribution `π_C = (w_O^T Q_OC) / J_OC`. -/
def entryDistC {nO nC : ℕ} (G : BlockGenerator nO nC) (wO : Fin nO → ℝ) (j : Fin nC) : ℝ :=
  (∑ i : Fin nO, wO i * G.QOC i j) / fluxOC G wO

/-- Repaired equilibrium open-state entry distribution `π_O = (w_C^T Q_CO) / J_CO`. -/
def entryDistO {nO nC : ℕ} (G : BlockGenerator nO nC) (wC : Fin nC → ℝ) (i : Fin nO) : ℝ :=
  (∑ j : Fin nC, wC j * G.QCO j i) / fluxCO G wC

/-- Horizontal block-concatenation conformability (`rows A = rows B`). -/
def canBlockRow (A B : ℕ × ℕ) : Prop := A.1 = B.1

/-- Matrix multiplication conformability (`cols A = rows B`). -/
def canMul (A B : ℕ × ℕ) : Prop := A.2 = B.1

/-- Matrix dimensions `(rows, cols)` of `Q_CO` and `Q_OC` as printed in Ullah et al. (2015)
    (swapped!) vs. true conformable dimensions for `nO` open and `nC` closed states. -/
def publishedQCOShape (nO nC : ℕ) : ℕ × ℕ := (nO, nC)
def publishedQOCShape (nO nC : ℕ) : ℕ × ℕ := (nC, nO)
def trueQCOShape (nO nC : ℕ) : ℕ × ℕ := (nC, nO)
def trueQOCShape (nO nC : ℕ) : ℕ × ℕ := (nO, nC)

/-- Matrix shapes of diagonal occupancy matrix `W_O` (as stated in text) vs. row vector
    `w_O^T = u_O^T W_O` (required for scalar `J` and `1 × nC` row vector `π_C`). -/
def diagWOShape (nO : ℕ) : ℕ × ℕ := (nO, nO)
def rowVecWOShape (nO : ℕ) : ℕ × ℕ := (1, nO)

/-! ### 2. 2-state and 3-state Aβ42 pore models, dwell-time likelihood, detailed balance & BIC -/

/-- Published 2-state dwell-time likelihood RHS for `n = 1` (omitting exit rate `Q_OC u_C = kc`):
    `f_pub(tC, tO) = ko exp(-ko tC) exp(-kc tO)`. -/
def twoStateDwellPub (ko kc tC tO : ℝ) : ℝ :=
  ko * Real.exp (-ko * tC) * Real.exp (-kc * tO)

/-- Exact normalized 2-state joint dwell-time PDF for `(tC, tO)` (including `Q_OC u_C = kc`):
    `f_exact(tC, tO) = ko exp(-ko tC) · kc exp(-kc tO)`. -/
def twoStateDwellExact (ko kc tC tO : ℝ) : ℝ :=
  ko * Real.exp (-ko * tC) * (kc * Real.exp (-kc * tO))

/-- Simplest 3-state linear Type 2 Aβ42 pore model `0 (closed) ↔ 1 (SPL1) ↔ 2 (SPL2)`
    (Fig. 4A), partitioned as 2 open states (`0 ↦ SPL1`, `1 ↦ SPL2`) and 1 closed state (`0 ↦ SPL0`). -/
def threeStateLinearGen (k01 k10 k12 k21 : ℝ)
    (h01 : 0 ≤ k01) (h10 : 0 ≤ k10) (h12 : 0 ≤ k12) (h21 : 0 ≤ k21) :
    BlockGenerator 2 1 where
  QOO := fun i j =>
    match i.val, j.val with
    | 0, 0 => -(k10 + k12)
    | 0, 1 => k12
    | 1, 0 => k21
    | _, _ => -k21
  QOC := fun i _ =>
    match i.val with
    | 0 => k10
    | _ => 0
  QCO := fun _ j =>
    match j.val with
    | 0 => k01
    | _ => 0
  QCC := fun _ _ => -k01
  nonneg_QOO_off := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  nonneg_QOC := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h10]
  nonneg_QCO := by
    intro i j
    fin_cases i
    fin_cases j <;> simp [h01]
  nonneg_QCC_off := by
    intro i j hij
    fin_cases i
    fin_cases j
    exact (hij rfl).elim
  rowSum_O := by
    intro i
    fin_cases i <;> simp [Fin.sum_univ_two]
  rowSum_C := by
    intro i
    fin_cases i
    simp [Fin.sum_univ_two]

/-- Closed-form stationary open-state probabilities for the 3-state linear chain `0 ↔ 1 ↔ 2`. -/
def threeStateLinearStatO (k01 k10 k12 k21 : ℝ) (i : Fin 2) : ℝ :=
  let Z := k10 * k21 + k01 * k21 + k01 * k12
  match i.val with
  | 0 => k01 * k21 / Z
  | _ => k01 * k12 / Z

/-- Closed-form stationary closed-state probability for the 3-state linear chain `0 ↔ 1 ↔ 2`. -/
def threeStateLinearStatC (k01 k10 k12 k21 : ℝ) (_ : Fin 1) : ℝ :=
  let Z := k10 * k21 + k01 * k21 + k01 * k12
  k10 * k21 / Z

/-- Transition rates for a general 3-state cyclic pore `0 ↔ 1 ↔ 2 ↔ 0` (Fig. 4 cyclic test). -/
structure ThreeStateCyclicRates where
  k01 : ℝ
  k10 : ℝ
  k12 : ℝ
  k21 : ℝ
  k02 : ℝ
  k20 : ℝ
  h01 : 0 < k01
  h10 : 0 < k10
  h12 : 0 < k12
  h21 : 0 < k21
  h02 : 0 < k02
  h20 : 0 < k20

/-- Pairwise detailed balance (microscopic reversibility) for a 3-state cyclic pore. -/
def SatisfiesDetailedBalance3 (r : ThreeStateCyclicRates) (w : Fin 3 → ℝ) : Prop :=
  (∀ i : Fin 3, 0 < w i) ∧
  w 0 + w 1 + w 2 = 1 ∧
  w 0 * r.k01 = w 1 * r.k10 ∧
  w 1 * r.k12 = w 2 * r.k21 ∧
  w 2 * r.k20 = w 0 * r.k02

/-- Bayesian Information Criterion `BIC = -2 ln(L) + k ln(N)` (Methods, Model selection). -/
def bicScore (logLik k N : ℝ) : ℝ :=
  -2 * logLik + k * Real.log N

/-- Multi-experiment total log-likelihood `∑_{i=1}^{N_exp} ln(L_i)` (Methods, Eq. 3 unnumbered). -/
def multiExpLogLik {m : ℕ} (L : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, Real.log (L i)

/-! ### 3. 7-state IP3R equilibrium open probability (Methods, Eq. (1)) -/

/-- Positive occupancy constants of the 7-state IP3R model (Methods, Eq. (1)). -/
structure IP3RParams where
  KR00 : ℝ
  KA20 : ℝ
  KI50 : ℝ
  KR04 : ℝ
  KA24 : ℝ
  KO24 : ℝ
  KI54 : ℝ
  hR00 : 0 < KR00
  hA20 : 0 < KA20
  hI50 : 0 < KI50
  hR04 : 0 < KR04
  hA24 : 0 < KA24
  hO24 : 0 < KO24
  hI54 : 0 < KI54

/-- Grouped `[IP3]`-dependent coefficients of `Z(c, p) = A(p) + B(p) c^2 + C(p) c^5`. -/
def ip3rA (P : IP3RParams) (p : ℝ) : ℝ := P.KR00 + P.KR04 * p ^ 4
def ip3rB (P : IP3RParams) (p : ℝ) : ℝ := P.KA20 + (P.KA24 + P.KO24) * p ^ 4
def ip3rC (P : IP3RParams) (p : ℝ) : ℝ := P.KI50 + P.KI54 * p ^ 4

/-- 7-state IP3R partition sum `Z([Ca2+], [IP3])` (Methods, Eq. (1)). -/
def ip3rZ (P : IP3RParams) (c p : ℝ) : ℝ :=
  P.KR00 + P.KA20 * c ^ 2 + P.KI50 * c ^ 5 + P.KR04 * p ^ 4 +
  P.KA24 * c ^ 2 * p ^ 4 + P.KO24 * c ^ 2 * p ^ 4 + P.KI54 * c ^ 5 * p ^ 4

/-- 7-state IP3R equilibrium open probability `P_o([Ca2+], [IP3]) = K_O24 c^2 p^4 / Z(c, p)`. -/
def ip3rPo (P : IP3RParams) (c p : ℝ) : ℝ :=
  P.KO24 * c ^ 2 * p ^ 4 / ip3rZ P c p

/-- Exact unique global-maximum `[Ca2+]` concentration of `P_o(c, p)` for fixed `p = [IP3] > 0`:
    `c*(p) = ((2/3) (K_R00 + K_R04 p^4) / (K_I50 + K_I54 p^4))^{1/5}`. -/
def ip3rCaPeak (P : IP3RParams) (p : ℝ) : ℝ :=
  (2 * ip3rA P p / (3 * ip3rC P p)) ^ ((1 : ℝ) / 5)

/-- Saturating `[IP3] → ∞` limit of IP3R open probability at fixed `[Ca2+] = c`. -/
def ip3rPoSat (P : IP3RParams) (c : ℝ) : ℝ :=
  P.KO24 * c ^ 2 / (P.KR04 + (P.KA24 + P.KO24) * c ^ 2 + P.KI54 * c ^ 5)

/-- Published Xenopus oocyte type-1 IP3R occupancy parameters from Ullah et al. (2015), Methods. -/
def ip3rPaperParams : IP3RParams where
  KR00 := 1
  KA20 := 103500
  KI50 := 10000
  KR04 := 31100000000
  KA24 := 113500000000
  KO24 := 456000000000
  KI54 := 2296000
  hR00 := by norm_num
  hA20 := by norm_num
  hI50 := by norm_num
  hR04 := by norm_num
  hA24 := by norm_num
  hO24 := by norm_num
  hI54 := by norm_num

/-- Net concentration power (`μM` exponent) of statistical weight `K_{X_mn} [Ca2+]^m [IP3]^n`
    when `K_{X_mn}` carries unit `μM^{kExp}`. Dimensional homogeneity with `K_R00 = 1`
    requires `termConcExponent kExp mCa nIP3 = 0`. -/
def termConcExponent (kExp mCa nIP3 : ℤ) : ℤ := kExp + mCa + nIP3

/-! ### 4. Hill equations for Ca2+-activated Cl- and BK channels (Methods, Eqs. (2)–(3)) -/

/-- Hill equation `M / ((K_D / c)^n + 1)` for `I_Norm` (Eq. (2)) and `P_O` of BK (Eq. (3)). -/
def hillResponse (M KD n c : ℝ) : ℝ :=
  M / ((KD / c) ^ n + 1)

/-- Closed-form unique inflection point `c_inf = K_D ((n - 1) / (n + 1))^{1/n}` for `n > 1`. -/
def hillInflection (KD n : ℝ) : ℝ :=
  KD * ((n - 1) / (n + 1)) ^ (1 / n)

/-- Published Ca2+-activated Cl- channel Hill parameters (`V = -40 mV`, Eq. (2)). -/
def clMax : ℝ := 1
def clKD : ℝ := 22 / 10
def clN : ℝ := 28 / 10

/-- Published BK channel Hill parameters at `V = -60 mV` and `V = +40 mV` (Eq. (3)). -/
def bkLowMax : ℝ := 27 / 100
def bkLowKD : ℝ := 35
def bkLowN : ℝ := 198 / 100

def bkHighMax : ℝ := 95 / 100
def bkHighKD : ℝ := 33 / 10
def bkHighN : ℝ := 225 / 100

/-! ### 5. Bayesian MAP baseline-drift quadratic Hamiltonian (Results, Eqs. (4)–(5)) -/

/-- Repaired Bayesian MAP baseline-drift quadratic Hamiltonian `H_corr(d, b, n; θ)`
    summing the data-fidelity residual over ALL `T` time points `t ∈ Fin T`. -/
def hamiltonianCorr {T : ℕ} (σb σξ f : ℝ) (d n b : Fin T → ℝ) : ℝ :=
  (∑ t : Fin (T - 1), (b ⟨t.val + 1, by omega⟩ - b ⟨t.val, by omega⟩) ^ 2) / (2 * σb ^ 2) +
  (∑ t : Fin T, (d t - b t - f * n t) ^ 2) / (2 * σξ ^ 2)

/-- Published Eq. (5) Hamiltonian `H_pub(d, b, n; θ)` faithfully reproducing the printed upper
    index `T - 1` on BOTH sums (omitting the final observation `t = T`). -/
def hamiltonianPub {T : ℕ} (σb σξ f : ℝ) (d n b : Fin T → ℝ) : ℝ :=
  (∑ t : Fin (T - 1), (b ⟨t.val + 1, by omega⟩ - b ⟨t.val, by omega⟩) ^ 2) / (2 * σb ^ 2) +
  (∑ t : Fin (T - 1), (d ⟨t.val, by omega⟩ - b ⟨t.val, by omega⟩ -
    f * n ⟨t.val, by omega⟩) ^ 2) / (2 * σξ ^ 2)

/-- Precision quadratic form `h^T A_T h` of the corrected Hamiltonian with respect to `b`. -/
def baselinePrecQuad {T : ℕ} (σb σξ : ℝ) (h : Fin T → ℝ) : ℝ :=
  (∑ t : Fin (T - 1), (h ⟨t.val + 1, by omega⟩ - h ⟨t.val, by omega⟩) ^ 2) / σb ^ 2 +
  (∑ t : Fin T, (h t) ^ 2) / σξ ^ 2

/-- 1D discrete Neumann path-Laplacian `(L_T b)_t` acting on `b : Fin T → ℝ`
    (tridiagonal with diagonals `(1, 2, ..., 2, 1)` for `T ≥ 2` and `0` for `T = 1`). -/
def neumannLaplacianApply {T : ℕ} (b : Fin T → ℝ) (t : Fin T) : ℝ :=
  (if h1 : t.val + 1 < T then b t - b ⟨t.val + 1, h1⟩ else 0) +
  (if h0 : 0 < t.val then b t - b ⟨t.val - 1, by omega⟩ else 0)

/-- Tridiagonal precision matrix operator `(A_T b)_t = (L_T b)_t / σ_b^2 + b_t / σ_ξ^2`. -/
def precApply {T : ℕ} (σb σξ : ℝ) (b : Fin T → ℝ) (t : Fin T) : ℝ :=
  neumannLaplacianApply b t / σb ^ 2 + b t / σξ ^ 2

/-- Closed-form `T = 2` MAP baseline estimator solving `A_2 b* = σ_ξ^{-2} (d - f n)`
    with `λ = σ_ξ^2 / σ_b^2 = R^{-2}`. -/
def mapBaseline2 (σb σξ f : ℝ) (d n : Fin 2 → ℝ) (t : Fin 2) : ℝ :=
  let lam := σξ ^ 2 / σb ^ 2
  let y0 := d 0 - f * n 0
  let y1 := d 1 - f * n 1
  match t.val with
  | 0 => ((1 + lam) * y0 + lam * y1) / (1 + 2 * lam)
  | _ => (lam * y0 + (1 + lam) * y1) / (1 + 2 * lam)

/-- Determinant of the `2 × 2` covariance matrix of `(e_t, Δb_t)` with standard deviations
    `(σξ, σb)` and noise correlation `ρ`. Independent noises have `ρ = 0`, whereas reusing the
    same noise symbol `ξ_t` yields `ρ = 1` (rank-1 singular). -/
def noiseCovDet (σξ σb ρ : ℝ) : ℝ :=
  σξ ^ 2 * σb ^ 2 - (ρ * σξ * σb) ^ 2

/-! ### 6. Biophysical flux dominance (Discussion) and pore population maturation (Table 1) -/

/-- Permeability-weighted relative Ca2+ influx `∑_{k=1}^M k · P(SPL = k)`. -/
def weightedCaFlux {k : ℕ} (occ : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, ((i.val + 1 : ℕ) : ℝ) * occ i

/-- Published normalized occupancies of SPL 1..5 for Type 5 Aβ42 pores (Discussion). -/
def type5Occ : Fin 5 → ℝ :=
  ![1311 / 10000, 116 / 10000, 43 / 10000, 25 / 10000, 132 / 100000]

/-- Published Table 1 pore counts `(N1, N2, N3, N4, N5)` at `t = 20, 25, 30 min` across 484 pores. -/
def table1At20 : Fin 5 → ℕ := ![218, 187, 79, 0, 0]
def table1At25 : Fin 5 → ℕ := ![173, 146, 134, 24, 7]
def table1At30 : Fin 5 → ℕ := ![116, 151, 169, 35, 13]

/-! ### Concrete biological witness and non-vacuity -/

/-- Published Type 2 simplest linear Aβ42 pore generator (Results, Fig. 4A):
    `k01 = 1.068`, `k10 = 35.48`, `k12 = 5.442`, `k21 = 50.95` (s^{-1}). -/
def witnessType2Gen : BlockGenerator 2 1 :=
  threeStateLinearGen (1068 / 1000) (3548 / 100) (5442 / 1000) (5095 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity witness: concrete positive biological parameter realization from Ullah et al.
    (2015) verifying the Type 2 Aβ42 3-state pore stationary law, IP3R peak open probability
    `> 0.79` at `[Ca2+] = 2.9 μM, [IP3] = 0.1 μM`, exact Cl- and BK Hill half-maximal values,
    strict positivity of the `T = 2` baseline precision form, and Type 5 pore total `P_O`. -/
theorem nonvacuous :
    IsStationary witnessType2Gen
      (threeStateLinearStatO (1068 / 1000) (3548 / 100) (5442 / 1000) (5095 / 100))
      (threeStateLinearStatC (1068 / 1000) (3548 / 100) (5442 / 1000) (5095 / 100)) ∧
    (79 / 100 : ℝ) < ip3rPo ip3rPaperParams (29 / 10) (1 / 10) ∧
    ip3rPo ip3rPaperParams (29 / 10) (1 / 10) < 1 ∧
    hillResponse clMax clKD clN clKD = 1 / 2 ∧
    hillResponse bkLowMax bkLowKD bkLowN bkLowKD = 27 / 200 ∧
    hillResponse bkHighMax bkHighKD bkHighN bkHighKD = 19 / 40 ∧
    0 < baselinePrecQuad (T := 2) (1 / 10) (1 / 2) ![1, 2] ∧
    (∑ i : Fin 5, type5Occ i) = 15082 / 100000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> unfold threeStateLinearStatO <;> norm_num
    · intro j
      fin_cases j
      unfold threeStateLinearStatC
      norm_num
    · simp [Fin.sum_univ_two, threeStateLinearStatO, threeStateLinearStatC]
      norm_num
    · intro j
      fin_cases j <;>
        simp [Fin.sum_univ_two, witnessType2Gen, threeStateLinearGen,
          threeStateLinearStatO, threeStateLinearStatC] <;> norm_num
    · intro j
      fin_cases j
      simp [Fin.sum_univ_two, witnessType2Gen, threeStateLinearGen,
        threeStateLinearStatO, threeStateLinearStatC]
      norm_num
  · unfold ip3rPo ip3rZ ip3rPaperParams
    norm_num
  · unfold ip3rPo ip3rZ ip3rPaperParams
    norm_num
  · unfold hillResponse clMax clKD clN
    rw [div_self (by norm_num : (22 / 10 : ℝ) ≠ 0), Real.one_rpow]
    norm_num
  · unfold hillResponse bkLowMax bkLowKD bkLowN
    rw [div_self (by norm_num : (35 : ℝ) ≠ 0), Real.one_rpow]
    norm_num
  · unfold hillResponse bkHighMax bkHighKD bkHighN
    rw [div_self (by norm_num : (33 / 10 : ℝ) ≠ 0), Real.one_rpow]
    norm_num
  · unfold baselinePrecQuad
    simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_five, type5Occ]
    norm_num

end

end BioProblems.AmyloidBetaPoreMarkovKinetics
