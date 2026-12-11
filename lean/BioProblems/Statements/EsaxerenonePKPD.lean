import Mathlib

/-!
# Esaxerenone Phase I Non-Compartmental PK/PD: Clearance–Volume Identities, Steady-State Accumulation & Power-Model Dose Proportionality

Source: Kato M, Furuie H, Shimizu T, Miyazaki A, Kobayashi F, Ishizuka H (2018),
*Single- and multiple-dose escalation study to assess pharmacokinetics, pharmacodynamics and
safety of oral esaxerenone in healthy Japanese subjects*,
British Journal of Clinical Pharmacology 84(8):1821–1829
(`PMC6046505`, `PMID:29688582`, DOI `10.1111/bcp.13616`).

We formalize the core non-compartmental pharmacokinetic (NCA) and dose-proportionality equations
from Methods ("PK", "Statistical analysis") and Results ("PK", Table 1, once-daily dosing `τ = 24 h`):

1. **Terminal Half-Life, Clearance–Volume Identities & Table 1 Cohort Consistency Audit**
   (Methods PK & Table 1):
   - Terminal elimination half-life `t_{1/2} = ln(2) / λ_z`, apparent oral clearance
     `CL/F = D / AUC_∞` (at steady state `CL_ss/F = D / AUC_τ`), and apparent terminal volume
     of distribution `V_z/F = (CL/F) / λ_z = (CL/F) · t_{1/2} / ln(2)`.
   - Exact finite-cohort Cauchy–Schwarz consistency envelope linking cohort arithmetic means and
     standard deviations of `CL_ss/F`, `t_{1/2}`, and `V_z/F`.
   - **Published Table 1 Erratum Audit (50 mg cohort, `n = 8`)**: While the 10 mg, 20 mg, and
     100 mg cohorts in Table 1 satisfy the exact NCA Cauchy–Schwarz envelope, the 50 mg cohort
     reports `CL_ss/F = 4.81 ± 0.58 L/h` and `t_{1/2} = 22.4 ± 2.5 h`, which mathematically
     forces every consistent 8-subject cohort mean `V_z/F` into `(152, 159) L` (nominal `155.4 L`),
     refuting the printed `V_z/F = 283.6 L` in Table 1 (and `283.7 L` in the Abstract) even
     under worst-case rounding tolerances.

2. **Steady-State Accumulation Ratio, Monotonicity & Published `1.36–1.98` Regime**
   (Methods PK, Results PK, Table 1, once-daily `τ = 24 h`):
   - `R_ac(λ_z, τ) = 1 / (1 - exp(-λ_z · τ)) > 1`, superposition recurrence, finite-dose
     geometric sum `f_ss(N) · R_ac`, exact derivative `∂R_ac/∂λ_z < 0`, strict monotonicity in
     `λ_z`, `τ`, and `t_{1/2}`, and exact doubling threshold `R_ac = 2 ↔ t_{1/2} = τ`.
   - For the entire published single-dose half-life range `t_{1/2} ∈ [18.7, 22.9] h` with
     `τ = 24 h`, we prove `1.36 < R_ac < 1.98`, matching the reported observed multiple-dose
     accumulation range `R_obs ∈ [1.36, 1.98]`, together with `> 90%` steady-state attainment
     by end of Day 4 (`96 h`) and `> 99%` by Day 10 (`216 h`) across `[18.7, 25.1] h`.

3. **Power-Model Dose Proportionality & Gough–Smith Equivalence Criterion**
   (Results PK, 5–200 mg single dose & 10–100 mg multiple dose):
   - `Y(D) = α · D^β`: positivity, exact log-linearization, constant-elasticity derivative
     `D · Y'(D) = β · Y(D)`, dose-ratio scaling `Y(D₂)/Y(D₁) = (D₂/D₁)^β`, exact equivalence
     between `β = 1`, constant dose-normalized exposure `Y(D)/D`, and dose-independent apparent
     clearance `CL/F = 1 / α`, sub- and super-proportional monotonicity (`β < 1` vs. `β > 1`),
     and the exact log-transformed Gough–Smith bioequivalence interval on escalation ratio `r > 1`.
-/

namespace BioProblems.Statements.EsaxerenonePKPD

/-- Terminal elimination half-life `t_{1/2} = ln(2) / λ_z` (Kato et al. 2018, Methods PK & Table 1). -/
noncomputable def halfLife (lam : ℝ) : ℝ :=
  Real.log 2 / lam

/-- Terminal elimination rate constant `λ_z = ln(2) / t_{1/2}` (inverse of `halfLife`). -/
noncomputable def elimRate (tHalf : ℝ) : ℝ :=
  Real.log 2 / tHalf

/-- Apparent oral clearance `CL/F = D / AUC_∞` (single dose) or `CL_ss/F = D / AUC_τ`
(steady state, Kato et al. 2018, Methods PK & Table 1). -/
noncomputable def apparentClearance (D auc : ℝ) : ℝ :=
  D / auc

/-- Apparent volume of distribution during the terminal phase
`V_z/F = (CL/F) / λ_z = D / (λ_z · AUC)` (Kato et al. 2018, Methods PK & Table 1). -/
noncomputable def apparentVolume (D auc lam : ℝ) : ℝ :=
  apparentClearance D auc / lam

/-- Observed multiple-dose accumulation ratio `R_obs = AUC_τ(Day 10) / AUC_τ(Day 1)`
(Kato et al. 2018, Methods PK p. 1823 & Table 1 footnote). -/
noncomputable def observedAccumRatio (aucDay10 aucDay1 : ℝ) : ℝ :=
  aucDay10 / aucDay1

/-- Finite-cohort arithmetic mean `(1 / n) ∑ x_i` (Table 1 reports arithmetic mean and SD). -/
noncomputable def cohortMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Finite-cohort population variance `(1 / n) ∑ (x_i - x̄)²` (for `n ≥ 1`, bounded above by
both the population variance and the unbiased `n - 1` sample variance `s²`). -/
noncomputable def cohortVarPop {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i - cohortMean x) ^ 2) / (n : ℝ)

/-- Theoretical linear-PK steady-state accumulation ratio `R_ac(λ_z, τ) = 1 / (1 - exp(-λ_z · τ))`
for fixed dosing interval `τ` (`τ = 24 h` for once-daily oral esaxerenone, Table 1). -/
noncomputable def accumRatio (lam tau : ℝ) : ℝ :=
  1 / (1 - Real.exp (-lam * tau))

/-- Fraction of steady-state accumulation reached after `k` dosing intervals of length `τ`:
`f_ss(λ_z, τ, k) = 1 - exp(-λ_z · k · τ)`. -/
noncomputable def steadyStateFraction (lam tau : ℝ) (k : ℕ) : ℝ :=
  1 - Real.exp (-lam * (k : ℝ) * tau)

/-- Power-model dose-proportionality curve `Y(D) = α · D^β` for systemic exposure (`AUC_τ` or `C_max`)
across oral dose escalation (`5–200 mg` single dose; `10–100 mg` multiple dose). -/
noncomputable def powerModel (alpha beta D : ℝ) : ℝ :=
  alpha * D ^ beta

/-- Target 1: Terminal half-life duality & derivative, NCA clearance–volume identities and
dose-scaling invariance, exact Cauchy–Schwarz cohort-mean consistency envelope for
`V_z/F = (CL/F) · t_{1/2} / ln(2)`, and formal refutation of the Kato et al. (2018) Table 1
50 mg cohort `V_z/F = 283.6 L` (Abstract `283.7 L`) erratum. -/
def TargetNCAClearanceVolumeAndTable1Audit : Prop :=
  (∀ lam : ℝ, 0 < lam →
    0 < halfLife lam ∧
    elimRate (halfLife lam) = lam ∧
    HasDerivAt halfLife (-Real.log 2 / lam ^ 2) lam) ∧
  (∀ tHalf : ℝ, 0 < tHalf →
    0 < elimRate tHalf ∧ halfLife (elimRate tHalf) = tHalf) ∧
  (∀ lam1 lam2 : ℝ, 0 < lam1 → lam1 < lam2 → halfLife lam2 < halfLife lam1) ∧
  (∀ D auc lam : ℝ, 0 < D → 0 < auc → 0 < lam →
    0 < apparentClearance D auc ∧
    0 < apparentVolume D auc lam ∧
    apparentVolume D auc lam = apparentClearance D auc * halfLife lam / Real.log 2 ∧
    apparentVolume D auc lam * lam * auc = D ∧
    (∀ k : ℝ, 0 < k →
      apparentClearance (k * D) (k * auc) = apparentClearance D auc ∧
      apparentVolume (k * D) (k * auc) lam = apparentVolume D auc lam)) ∧
  (∀ {n : ℕ}, 0 < n → ∀ (cl tHalf : Fin n → ℝ) (sCl sT : ℝ),
    0 ≤ sCl → 0 ≤ sT →
    cohortVarPop cl ≤ sCl ^ 2 → cohortVarPop tHalf ≤ sT ^ 2 →
    |cohortMean (fun i => cl i * tHalf i / Real.log 2) -
      cohortMean cl * cohortMean tHalf / Real.log 2| ≤ sCl * sT / Real.log 2) ∧
  (∀ (cl tHalf : Fin 8 → ℝ),
    |cohortMean cl - 481 / 100| ≤ 5 / 1000 →
    cohortVarPop cl ≤ (585 / 1000) ^ 2 →
    |cohortMean tHalf - 224 / 10| ≤ 5 / 100 →
    cohortVarPop tHalf ≤ (255 / 100) ^ 2 →
    152 < cohortMean (fun i => cl i * tHalf i / Real.log 2) ∧
    cohortMean (fun i => cl i * tHalf i / Real.log 2) < 159 ∧
    cohortMean (fun i => cl i * tHalf i / Real.log 2) < 2836 / 10)

/-- Target 2: Steady-state accumulation ratio `R_ac > 1`, superposition recurrence & finite-dose
geometric sum, exact derivative and strict monotonicity in `λ_z`, `τ`, and `t_{1/2}`, exact
doubling threshold `R_ac = 2 ↔ t_{1/2} = τ`, strict inclusion of the published single-dose
`t_{1/2} ∈ [18.7, 22.9] h` regime inside the published `R_obs ∈ (1.36, 1.98)` range for
once-daily `τ = 24 h`, and Day 4 (`> 90%`) / Day 10 (`> 99%`) steady-state attainment across
`t_{1/2} ∈ [18.7, 25.1] h`. -/
def TargetSteadyStateAccumulationAndRegime : Prop :=
  (∀ lam tau : ℝ, 0 < lam → 0 < tau →
    1 < accumRatio lam tau ∧
    accumRatio lam tau = 1 + Real.exp (-lam * tau) * accumRatio lam tau ∧
    (∀ N : ℕ,
      (∑ k ∈ Finset.range N, Real.exp (-lam * (k : ℝ) * tau)) =
        steadyStateFraction lam tau N * accumRatio lam tau)) ∧
  (∀ lam tau : ℝ, 0 < lam → 0 < tau →
    HasDerivAt (fun l => accumRatio l tau)
      (-tau * Real.exp (-lam * tau) / (1 - Real.exp (-lam * tau)) ^ 2) lam) ∧
  (∀ lam1 lam2 tau : ℝ, 0 < lam1 → lam1 < lam2 → 0 < tau →
    accumRatio lam2 tau < accumRatio lam1 tau) ∧
  (∀ lam tau1 tau2 : ℝ, 0 < lam → 0 < tau1 → tau1 < tau2 →
    accumRatio lam tau2 < accumRatio lam tau1) ∧
  (∀ t1 t2 tau : ℝ, 0 < t1 → t1 < t2 → 0 < tau →
    accumRatio (elimRate t1) tau < accumRatio (elimRate t2) tau) ∧
  (∀ tHalf tau : ℝ, 0 < tHalf → 0 < tau →
    (accumRatio (elimRate tHalf) tau = 2 ↔ tHalf = tau) ∧
    (accumRatio (elimRate tHalf) tau < 2 ↔ tHalf < tau)) ∧
  (∀ tHalf : ℝ, 187 / 10 ≤ tHalf → tHalf ≤ 229 / 10 →
    136 / 100 < accumRatio (elimRate tHalf) 24 ∧
    accumRatio (elimRate tHalf) 24 < 198 / 100) ∧
  (∀ tHalf : ℝ, 187 / 10 ≤ tHalf → tHalf ≤ 251 / 10 →
    9 / 10 < steadyStateFraction (elimRate tHalf) 24 4 ∧
    99 / 100 < steadyStateFraction (elimRate tHalf) 24 9)

/-- Target 3: Power-model dose proportionality `Y(D) = α · D^β` — positivity, log-linearization,
constant-elasticity derivative, dose-ratio scaling, exact `β = 1` equivalence with dose-normalized
exposure constancy and dose-independent apparent clearance `CL/F = 1 / α`, sub- vs.
super-proportional clearance monotonicity, and exact Gough–Smith bioequivalence criterion on
escalation ratio `r > 1`. -/
def TargetPowerModelDoseProportionality : Prop :=
  (∀ alpha beta D : ℝ, 0 < alpha → 0 < D →
    0 < powerModel alpha beta D ∧
    Real.log (powerModel alpha beta D) = Real.log alpha + beta * Real.log D ∧
    HasDerivAt (fun d => powerModel alpha beta d) (beta * alpha * D ^ (beta - 1)) D ∧
    D * (beta * alpha * D ^ (beta - 1)) = beta * powerModel alpha beta D) ∧
  (∀ alpha beta D1 D2 : ℝ, 0 < alpha → 0 < D1 → 0 < D2 →
    powerModel alpha beta D2 / powerModel alpha beta D1 = (D2 / D1) ^ beta) ∧
  (∀ alpha beta D1 D2 : ℝ, 0 < alpha → 0 < D1 → 0 < D2 → D1 ≠ D2 →
    (powerModel alpha beta D1 / D1 = powerModel alpha beta D2 / D2 ↔ beta = 1) ∧
    (apparentClearance D1 (powerModel alpha beta D1) =
      apparentClearance D2 (powerModel alpha beta D2) ↔ beta = 1)) ∧
  (∀ alpha D : ℝ, 0 < alpha → 0 < D →
    apparentClearance D (powerModel alpha 1 D) = 1 / alpha) ∧
  (∀ alpha beta D1 D2 : ℝ, 0 < alpha → 0 < D1 → D1 < D2 → beta < 1 →
    powerModel alpha beta D2 / D2 < powerModel alpha beta D1 / D1 ∧
    apparentClearance D1 (powerModel alpha beta D1) <
      apparentClearance D2 (powerModel alpha beta D2)) ∧
  (∀ alpha beta D1 D2 : ℝ, 0 < alpha → 0 < D1 → D1 < D2 → 1 < beta →
    powerModel alpha beta D1 / D1 < powerModel alpha beta D2 / D2 ∧
    apparentClearance D2 (powerModel alpha beta D2) <
      apparentClearance D1 (powerModel alpha beta D1)) ∧
  (∀ r L U beta : ℝ, 1 < r → 0 < L → 0 < U →
    ((L ≤ r ^ (beta - 1) ∧ r ^ (beta - 1) ≤ U) ↔
      (1 + Real.log L / Real.log r ≤ beta ∧ beta ≤ 1 + Real.log U / Real.log r)))

/-- Non-vacuity witness grounded in Kato et al. (2018) Table 1 concrete parameters:
10 mg Day 1/Day 10 `AUC_τ` (`1722` and `2353 ng·h/mL`), exact once-daily doubling witness
`t_{1/2} = τ = 24 h`, 10-fold linear power-model scaling (`10 → 100 mg`), and a valid 8-subject
cohort matching Table 1's 50 mg `CL_ss/F = 4.81 L/h` and `t_{1/2} = 22.4 h` means. -/
theorem nonvacuous :
    observedAccumRatio 2353 1722 = 2353 / 1722 ∧
    apparentClearance 10000 2353 = 10000 / 2353 ∧
    accumRatio (elimRate 24) 24 = 2 ∧
    powerModel 200 1 100 / powerModel 200 1 10 = 10 ∧
    cohortMean (fun _ : Fin 8 => (481 / 100 : ℝ)) = 481 / 100 ∧
    cohortVarPop (fun _ : Fin 8 => (481 / 100 : ℝ)) = 0 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · unfold accumRatio elimRate
    have hmul : -(Real.log 2 / 24) * 24 = -Real.log 2 := by ring
    rw [hmul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · unfold powerModel
    rw [Real.rpow_one, Real.rpow_one]
    norm_num
  · unfold cohortMean
    simp
  · unfold cohortVarPop cohortMean
    simp

end BioProblems.Statements.EsaxerenonePKPD
