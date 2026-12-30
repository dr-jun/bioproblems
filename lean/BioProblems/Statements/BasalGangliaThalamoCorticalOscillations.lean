import Mathlib

/-!
# Dynamical Model for Basal Ganglia-Thalamo-Cortical Oscillatory Activity and Parkinson's Disease

Formal specification for Eva M. Navarro-López, Utku Çelikok, and Neslihan S. Şengör (2021),
*Cognitive Neurodynamics* 15(4):693–720 (DOI:10.1007/s11571-020-09653-y, PMC8286922,
PMID:34367369) and its official Electronic Supplementary Material
(`11571_2020_9653_MOESM1_ESM.pdf`, Eqs. `(1)–(32)`, Tables `1–10`).

Encodes:
1. **Dopamine Tonic/Phasic Switching Law, Exposure Integral & $D_1$-MSN Recursive Reset
   Decay (ESM Eqs. `(13)–(14)`, Table `2`, Main Sec. `3`)**: proves exact range invariance,
   post-stimulus ODE, half-life, right-continuity at stimulus offset `t_2`, and exact improper
   post-stimulus phasic exposure integral `phi_phasic / eta` for the shifted decay
   `phi_tonic + phi_phasic * exp(-eta * (t - t_2))`; audits the verbatim ESM Eq. `(13)`
   unshifted decay `exp(-eta * t)` erratum (strict downward jump discontinuity
   `phi_phasic * (1 - exp(-eta * t_2))` at `t = t_2` and `> 93%` instant amplitude/exposure
   loss at Main Sec. `3` `t_2 = 4 s`, Table `2` `eta = 0.7`); and proves geometric extinction
   and finite lifetime adaptation cap `d_0 / (L * phi)` of ESM Eq. `(14)`'s recursive `d(i)`
   overwrite.
2. **Unified Dopamine-Modulated 2D Izhikevich Normal Form, Striatal $D_1$/$D_2$ Quadratic
   Rheobase Law & Eq. `(12)` Sign Audit (ESM Eqs. `(1)`, `(12)`, `(15)–(18)`, Tables `1–5`)**:
   proves the completed-square steady-state current identity `I_ss(v) = I_rheo - k (v - v_SN)^2`,
   exact saddle-node bifurcation trichotomy, universal Type-I Andronov-Hopf exclusion on the
   resting branch whenever `b <= a * C` (verified for all seven 2D populations in Tables `1–5`),
   exact strictly convex quadratic dopamine-rheobase law
   `I_rheo(phi) = I_rheo(phi_*) + (g_DA^2 / k) (phi - phi_*)^2`, monotone `> 13x` dopamine
   suppression of $D_2$-MSNs (Eq. `(16)`), and the verbatim ESM Eq. `(12)` $D_1$-MSN sign
   paradox: interior minimum `phi_* = 22623 / 43400 ≈ 0.5213` causing a `+87.69 pA` (`> 37%`)
   DC rheobase rise from `phi = 0.52` to `phi = 0.98` (contradicting Main Fig. `2B` Right's
   claim of no rheobase change), resting hyperpolarization below `v_r = -75.9 mV` (contradicting
   Main Fig. `13`'s claim of resting depolarization), and sub-rheobase stability at Main Fig. `2A`'s
   `150 pA` and `250 pA` injections.
3. **3D Expanded Thalamocortical Relay Neuron: Coupled Recovery Subsystem, 3x3 Routh-Hurwitz
   Criterion, Genuine 3D Andronov-Hopf Bifurcation, Piecewise Bistability & Rebound Shift
   (ESM Eqs. `(27)–(31)`, Table `6`)**: proves global Hurwitz stability of the asymmetrically
   coupled `(u_1, u_2)` recovery matrix (`det = (83/80) a_Ca a_K > 0`), exact effective recovery
   conductance `b_eff = (76 b_Ca + 140 b_K) / 83`, exact 3x3 characteristic polynomial and
   Routh-Hurwitz stability theorem, existence of a genuine 3D Andronov-Hopf bifurcation point
   `v_H in (-54.38, -54.37)` strictly below the Region 3 saddle-node `v_SN = -36013/664` with
   exact factorization `(lam + c_2)(lam^2 + c_1)`, piecewise subthreshold bistability across
   `v_{b_K} = -55 mV`, and the hyperpolarized `u_1^* < 0` threshold-lowering / reset-raising
   rebound-bursting mechanism below `v_{b_Ca} = -65 mV`.
4. **Pallidal (GPe/GPi) & Subthalamic (STN) Piecewise Dynamics and Verbatim Errata Audit
   (ESM Eqs. `(19)–(26)`, Tables `3–5`, `7`)**: proves GPe/GPi shared basal rheobase
   `755161/160000 ≈ 4.72 pA` with `4x` capacitance time-scale separation, audits the verbatim
   ESM Eq. `(19)` GPe typo (`b = 0.25` instead of `k = 0.25`, locking `k = 6` and inflating
   rheobase by `> 18.99x` to `> 89.66 pA`), proves STN resting-branch saddle instability at
   `(v_r, 0)` with downward equilibrium shift to `-69.31 mV` and hyperpolarized rebound sag
   `> 2160 pA` under Eqs. `(24)–(25)` (contradicting copied GPe entries `k = b = 0.25` in
   Table `5`), and audits Table `7`'s `u_0 = b v_0` initialization offset `b v_r` (`+607.2 pA`
   for $D_1$-MSN and `+1155 pA` for $D_2$-MSN).
5. **Dopamine-Modulated Delayed STDP, Basal Ganglia Gating Drive Ratios & Network-Wiring
   Errata Audit (ESM Eqs. `(3)–(11)`, `(15)`, `(18)`, `(20)–(21)`, `(26)`, `(32)`, Tables `8–10`)**:
   proves the 6-fold dopaminergic STDP learning-rate range `omega(phi) = phi/100 + 0.002`,
   exact axonal-delay conservation law `t_firing(A->B) + t_firing(B->A) = t_dA + t_dB > 0`
   forbidding simultaneous reciprocal potentiation, clamped weight-interval invariance,
   direct/indirect/hyperdirect pathway gain ratios including Scenario 5's `4x` `GPi -> TC`
   PD resting-tremor reduction (`15:1` to `3.75:1`), and verbatim audit of three network-wiring
   errata: Table `9` vs Eqs. `(3),(15),(18)` double-negation sign reversal, 5 of 20 Table `9`/
   Table `10` synapse-count/probability arithmetic inconsistencies, and p. `4` vs p. `14`
   connection-matrix dimension transpose contradiction.
-/

namespace BioProblems.BasalGangliaThalamoCorticalOscillations

/-! ## Section 1: Dopamine switching function (ESM Eq. 13) and D1 reset decay (ESM Eq. 14) -/

/-- Corrected time-shifted dopamine switching function with smooth exponential decay
    `phi_tonic + phi_phasic * exp(-eta * (t - t_2))` after stimulus offset `t_2`. -/
noncomputable def phiCorrected (phiTonic phiPhasic eta t1 t2 t : ℝ) : ℝ :=
  if t < t1 then phiTonic
  else if t ≤ t2 then phiTonic + phiPhasic
  else phiTonic + phiPhasic * Real.exp (-eta * (t - t2))

/-- Verbatim printed ESM Eq. `(13)` dopamine switching function with unshifted
    `exp(-eta * t)` for `t > t_2`. -/
noncomputable def phiPrintedEq13 (phiTonic phiPhasic eta t1 t2 t : ℝ) : ℝ :=
  if t < t1 then phiTonic
  else if t ≤ t2 then phiTonic + phiPhasic
  else phiTonic + phiPhasic * Real.exp (-eta * t)

/-- Recursive $D_1$-MSN recovery-jump parameter `d_n = d_0 * (1 - L * phi)^n` after `n` spikes
    at constant dopamine occupancy `phi` (ESM Eq. `(14)`). -/
def d1ResetAfterSpikes (d0 L phi : ℝ) (n : ℕ) : ℝ :=
  d0 * (1 - L * phi) ^ n

/-! ## Section 2: Unified dopamine-modulated 2D Izhikevich model (ESM Eqs. 1, 12, 16, 22) -/

/-- Membrane-potential vector field `C * dv/dt` for the unified 2D dopamine-modulated
    Izhikevich neuron (`sDA = 0` for Cortex/GPe/GPi/STN, `+1` for $D_1$-MSN Eq. `(12)`,
    `-1` for $D_2$-MSN Eq. `(16)`). -/
def izhVField (k vr vt sDA gDA EDA phi I v u : ℝ) : ℝ :=
  k * (v - vr) * (v - vt) - u + I + 2 * sDA * phi * gDA * (v - EDA)

/-- Recovery-current vector field `du/dt = a * (b * (v - vr) - u)`. -/
def izhUField (a b vr v u : ℝ) : ℝ :=
  a * (b * (v - vr) - u)

/-- Steady-state current `I_ss(v)` required for equilibrium `(v, b * (v - vr))`. -/
def izhSteadyCurrent (k vr vt b sDA gDA EDA phi v : ℝ) : ℝ :=
  -k * (v - vr) * (v - vt) + b * (v - vr) - 2 * sDA * phi * gDA * (v - EDA)

/-- Exact saddle-node membrane potential `v_SN(phi)` where `dI_ss / dv = 0`. -/
noncomputable def izhSaddleNodeV (k vr vt b sDA gDA phi : ℝ) : ℝ :=
  (k * (vr + vt) + b - 2 * sDA * phi * gDA) / (2 * k)

/-- Exact saddle-node rheobase current `I_rheo(phi) = I_ss(v_SN(phi))`. -/
noncomputable def izhRheobase (k vr vt b sDA gDA EDA phi : ℝ) : ℝ :=
  izhSteadyCurrent k vr vt b sDA gDA EDA phi (izhSaddleNodeV k vr vt b sDA gDA phi)

/-- Dopamine occupancy `phi_*` minimizing the quadratic rheobase `I_rheo(phi)`. -/
noncomputable def izhOptimalPhi (k vr vt b sDA gDA EDA : ℝ) : ℝ :=
  sDA * (k * (vr + vt - 2 * EDA) + b) / (2 * gDA)

/-- Trace of the 2x2 Jacobian `J(v, u)` for the unified 2D Izhikevich model. -/
noncomputable def izhJacTrace (C k vr vt a sDA gDA phi v : ℝ) : ℝ :=
  (k * (2 * v - vr - vt) + 2 * sDA * phi * gDA) / C - a

/-- Determinant of the 2x2 Jacobian `J(v, u)` for the unified 2D Izhikevich model. -/
noncomputable def izhJacDet (C k vr vt a b sDA gDA phi v : ℝ) : ℝ :=
  -(a / C) * (k * (2 * v - vr - vt) + 2 * sDA * phi * gDA - b)

/-! ## Section 3: 3D Expanded Thalamocortical (TC) neuron (ESM Eqs. 27–31, Table 6) -/

/-- Exact quasi-steady-state `u_1^*(v)` for the coupled TC recovery subsystem (ESM Eq. `(27)`). -/
noncomputable def tcEquilU1 (vr bCa bK v : ℝ) : ℝ :=
  (80 * bCa + 60 * bK) / 83 * (v - vr)

/-- Exact quasi-steady-state `u_2^*(v)` for the coupled TC recovery subsystem (ESM Eq. `(27)`). -/
noncomputable def tcEquilU2 (vr bCa bK v : ℝ) : ℝ :=
  (80 * bK - 4 * bCa) / 83 * (v - vr)

/-- Exact effective recovery conductance `b_eff = (76 b_Ca + 140 b_K) / 83` (ESM Eq. `(27)`). -/
noncomputable def tcEffRecoverySlope (bCa bK : ℝ) : ℝ :=
  (76 * bCa + 140 * bK) / 83

/-- Steady-state current `I_ss^{TC}(v)` for the 3D TC neuron on a fixed `(k, b_Ca, b_K)` branch. -/
noncomputable def tcSteadyCurrent (k vr vt bCa bK v : ℝ) : ℝ :=
  -k * (v - vr) * (v - vt) + tcEffRecoverySlope bCa bK * (v - vr)

/-- Exact 3D TC saddle-node potential `v_SN` on a fixed `(k, b_Ca, b_K)` branch. -/
noncomputable def tcSaddleNodeV (k vr vt bCa bK : ℝ) : ℝ :=
  (k * (vr + vt) + tcEffRecoverySlope bCa bK) / (2 * k)

/-- Linearized voltage slope `alpha = k * (2 v - v_r - v_t) / C` for the 3D TC Jacobian. -/
noncomputable def tcAlpha (C k vr vt v : ℝ) : ℝ :=
  k * (2 * v - vr - vt) / C

/-- Quadratic coefficient `c_2 = -tr(J_TC)` of the 3D TC characteristic polynomial. -/
def tcCharC2 (aCa aK alpha : ℝ) : ℝ :=
  aCa + aK - alpha

/-- Linear coefficient `c_1` of the 3D TC characteristic polynomial. -/
noncomputable def tcCharC1 (C aCa aK bCa bK alpha : ℝ) : ℝ :=
  (83 / 80 : ℝ) * aCa * aK - alpha * (aCa + aK) + (aCa * bCa + aK * bK) / C

/-- Constant coefficient `c_0 = -det(J_TC)` of the 3D TC characteristic polynomial. -/
noncomputable def tcCharC0 (C aCa aK bCa bK alpha : ℝ) : ℝ :=
  (aCa * aK) / (80 * C) * (76 * bCa + 140 * bK - 83 * C * alpha)

/-- Second Routh-Hurwitz determinant `RH_2 = c_2 * c_1 - c_0` (vanishes at 3D Andronov-Hopf). -/
noncomputable def tcRouthHurwitz2 (C aCa aK bCa bK alpha : ℝ) : ℝ :=
  tcCharC2 aCa aK alpha * tcCharC1 C aCa aK bCa bK alpha - tcCharC0 C aCa aK bCa bK alpha

/-- Monic cubic characteristic polynomial `P(lam) = lam^3 + c_2 lam^2 + c_1 lam + c_0`. -/
noncomputable def tcCharPoly (C aCa aK bCa bK alpha lam : ℝ) : ℝ :=
  lam ^ 3 + tcCharC2 aCa aK alpha * lam ^ 2 + tcCharC1 C aCa aK bCa bK alpha * lam +
    tcCharC0 C aCa aK bCa bK alpha

/-! ## Section 4: Delayed dopamine-modulated STDP (ESM Eqs. 6–11, Sec. 2, Table 10) -/

/-- Dopamine-dependent STDP learning-rate factor `omega(phi) = phi / 100 + 0.002` (ESM p. 5, 14). -/
noncomputable def stdpOmega (phi : ℝ) : ℝ :=
  phi / 100 + 2 / 1000

/-- Delayed spike-timing difference `t_firing = (t_pre + t_d) - t_post` (ESM Fig. 1, pp. 4–5). -/
def stdpFiringLag (tPre td tPost : ℝ) : ℝ :=
  (tPre + td) - tPost

/-- Discrete STDP synaptic weight increment (ESM Eqs. `(6)–(8)`). -/
noncomputable def stdpDelta (tPre td tPost dt Jinc phi : ℝ) : ℝ :=
  let lag := stdpFiringLag tPre td tPost
  if |lag| > dt then 0
  else if lag ≤ 0 then Jinc * stdpOmega phi
  else -(Jinc * stdpOmega phi)

/-- Hard-clamped STDP synaptic update preserving `|s| <= s_max` (ESM p. 14). -/
noncomputable def stdpClampedUpdate (s ds sMax : ℝ) : ℝ :=
  max (-sMax) (min sMax (s + ds))

/-! ## Five Main Formal Statements -/

/-- Statement 1: Dopamine tonic/phasic switching function (ESM Eq. `(13)`), exact post-stimulus
    ODE, half-life, and improper exposure integral, verbatim Eq. `(13)` unshifted-decay
    discontinuity erratum audit, and ESM Eq. `(14)` $D_1$-MSN recursive reset decay and
    finite lifetime adaptation cap. -/
def StatementDopamineSwitchingAndD1ResetDecay : Prop :=
  (∀ phiTonic phiPhasic eta t1 t2 : ℝ,
    0 ≤ phiTonic → 0 ≤ phiPhasic → phiTonic + phiPhasic ≤ 1 →
    0 < eta → 0 ≤ t1 → t1 < t2 →
    (∀ t : ℝ, 0 ≤ t →
      phiTonic ≤ phiCorrected phiTonic phiPhasic eta t1 t2 t ∧
      phiCorrected phiTonic phiPhasic eta t1 t2 t ≤ phiTonic + phiPhasic ∧
      0 ≤ phiCorrected phiTonic phiPhasic eta t1 t2 t ∧
      phiCorrected phiTonic phiPhasic eta t1 t2 t ≤ 1) ∧
    Filter.Tendsto (phiCorrected phiTonic phiPhasic eta t1 t2)
      (nhdsWithin t2 (Set.Ioi t2)) (nhds (phiTonic + phiPhasic)) ∧
    phiCorrected phiTonic phiPhasic eta t1 t2 t2 = phiTonic + phiPhasic ∧
    (∀ t : ℝ, t2 < t →
      HasDerivAt (fun s => phiCorrected phiTonic phiPhasic eta t1 t2 s)
        (-eta * (phiCorrected phiTonic phiPhasic eta t1 t2 t - phiTonic)) t) ∧
    phiCorrected phiTonic phiPhasic eta t1 t2 (t2 + Real.log 2 / eta) =
      phiTonic + phiPhasic / 2 ∧
    ∫ t in Set.Ioi t2, (phiCorrected phiTonic phiPhasic eta t1 t2 t - phiTonic) =
      phiPhasic / eta) ∧
  (∀ phiTonic phiPhasic eta t1 t2 : ℝ,
    0 < phiPhasic → 0 < eta → 0 ≤ t1 → t1 < t2 →
    Filter.Tendsto (phiPrintedEq13 phiTonic phiPhasic eta t1 t2)
      (nhdsWithin t2 (Set.Ioi t2)) (nhds (phiTonic + phiPhasic * Real.exp (-eta * t2))) ∧
    phiPrintedEq13 phiTonic phiPhasic eta t1 t2 t2 -
      (phiTonic + phiPhasic * Real.exp (-eta * t2)) =
      phiPhasic * (1 - Real.exp (-eta * t2)) ∧
    0 < phiPhasic * (1 - Real.exp (-eta * t2)) ∧
    ∫ t in Set.Ioi t2, (phiPrintedEq13 phiTonic phiPhasic eta t1 t2 t - phiTonic) =
      (phiPhasic / eta) * Real.exp (-eta * t2)) ∧
  (Real.exp (-(7 / 10 : ℝ) * 4) < 7 / 100 ∧
   (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-(7 / 10 : ℝ) * 4) < 107 / 200 ∧
   (93 / 100 : ℝ) < 1 - Real.exp (-(7 / 10 : ℝ) * 4)) ∧
  (∀ d0 L phi : ℝ, 0 < d0 → 0 < L → L < 1 → 0 < phi → phi ≤ 1 →
    (∀ n : ℕ, 0 < d1ResetAfterSpikes d0 L phi n ∧
      d1ResetAfterSpikes d0 L phi (n + 1) < d1ResetAfterSpikes d0 L phi n) ∧
    Filter.Tendsto (d1ResetAfterSpikes d0 L phi) Filter.atTop (nhds 0) ∧
    (∀ N : ℕ, ∑ k ∈ Finset.range N, d1ResetAfterSpikes d0 L phi k =
      d0 * (1 - (1 - L * phi) ^ N) / (L * phi) ∧
      ∑ k ∈ Finset.range N, d1ResetAfterSpikes d0 L phi k < d0 / (L * phi))) ∧
  (d1ResetAfterSpikes 700 (831 / 1000) 1 5 < 1 / 10 ∧
   d1ResetAfterSpikes 700 (831 / 1000) (1 / 2) 10 < 4 ∧
   (700 : ℝ) / ((831 / 1000 : ℝ) * 1) < 843)

/-- Statement 2: Unified dopamine-modulated 2D Izhikevich normal form (ESM Eqs. `(1)`, `(12)`,
    `(15)–(18)`, Tables `1–5`): exact completed-square steady-state current and saddle-node
    bifurcation trichotomy, universal Type-I Andronov-Hopf exclusion for `b <= a * C`, exact
    strictly convex quadratic dopamine-rheobase law, monotone $D_2$-MSN suppression, and
    verbatim ESM Eq. `(12)` $D_1$-MSN sign paradox vs Main Fig. `2A`, Fig. `2B` Right, and
    Fig. `13`. -/
def StatementStriatalMSNDopamineBifurcationAndSignAudit : Prop :=
  (∀ C k vr vt a b sDA gDA EDA phi : ℝ, 0 < C → 0 < k → 0 < a →
    let vSN := izhSaddleNodeV k vr vt b sDA gDA phi
    let Irheo := izhRheobase k vr vt b sDA gDA EDA phi
    (∀ v : ℝ, izhSteadyCurrent k vr vt b sDA gDA EDA phi v = Irheo - k * (v - vSN) ^ 2) ∧
    (∀ I : ℝ, Irheo < I → ∀ v u : ℝ,
      ¬(izhVField k vr vt sDA gDA EDA phi I v u = 0 ∧ izhUField a b vr v u = 0)) ∧
    (∀ v u : ℝ,
      (izhVField k vr vt sDA gDA EDA phi Irheo v u = 0 ∧ izhUField a b vr v u = 0) ↔
        v = vSN ∧ u = b * (vSN - vr)) ∧
    izhJacDet C k vr vt a b sDA gDA phi vSN = 0 ∧
    (∀ I : ℝ, I < Irheo →
      let vMinus := vSN - Real.sqrt ((Irheo - I) / k)
      let vPlus := vSN + Real.sqrt ((Irheo - I) / k)
      vMinus < vSN ∧ vSN < vPlus ∧
      izhVField k vr vt sDA gDA EDA phi I vMinus (b * (vMinus - vr)) = 0 ∧
      izhUField a b vr vMinus (b * (vMinus - vr)) = 0 ∧
      izhVField k vr vt sDA gDA EDA phi I vPlus (b * (vPlus - vr)) = 0 ∧
      izhUField a b vr vPlus (b * (vPlus - vr)) = 0 ∧
      0 < izhJacDet C k vr vt a b sDA gDA phi vMinus ∧
      izhJacDet C k vr vt a b sDA gDA phi vPlus < 0 ∧
      (b ≤ a * C → izhJacTrace C k vr vt a sDA gDA phi vMinus < 0))) ∧
  (∀ k vr vt b sDA gDA EDA : ℝ, 0 < k → 0 < gDA → sDA ^ 2 = 1 →
    let phiStar := izhOptimalPhi k vr vt b sDA gDA EDA
    (∀ phi : ℝ, izhRheobase k vr vt b sDA gDA EDA phi =
      izhRheobase k vr vt b sDA gDA EDA phiStar + (gDA ^ 2 / k) * (phi - phiStar) ^ 2) ∧
    (∀ phi : ℝ, HasDerivAt (izhRheobase k vr vt b sDA gDA EDA)
      (-2 * sDA * gDA * (izhSaddleNodeV k vr vt b sDA gDA phi - EDA)) phi)) ∧
  ((1 / 10 : ℝ) < (1 / 100 : ℝ) * 125 ∧
   (1 / 10 : ℝ) < (1 / 2 : ℝ) * 100 ∧
   (-8 : ℝ) < (4 / 100 : ℝ) * 50 ∧
   (-15 : ℝ) < (5 / 100 : ℝ) * 30 ∧
   (1 / 4 : ℝ) < (1 : ℝ) * 200 ∧
   (1 / 4 : ℝ) < (1 : ℝ) * 50 ∧
   (-5 : ℝ) < (1 : ℝ) * 200) ∧
  (let phiStarD2 := izhOptimalPhi (11 / 10) (-77) (-441 / 10) (-15) (-1) (211 / 10) (-88)
   phiStarD2 = -(4539 / 4220) ∧
   (∀ p1 p2 : ℝ, 0 ≤ p1 → p1 < p2 →
     izhRheobase (11 / 10) (-77) (-441 / 10) (-15) (-1) (211 / 10) (-88) p1 <
       izhRheobase (11 / 10) (-77) (-441 / 10) (-15) (-1) (211 / 10) (-88) p2) ∧
   izhRheobase (11 / 10) (-77) (-441 / 10) (-15) (-1) (211 / 10) (-88) 0 = 4490161 / 44000 ∧
   664 < izhRheobase (11 / 10) (-77) (-441 / 10) (-15) (-1) (211 / 10) (-88) (52 / 100) ∧
   1377 < izhRheobase (11 / 10) (-77) (-441 / 10) (-15) (-1) (211 / 10) (-88) 1) ∧
  (let phiStarD1 := izhOptimalPhi (113 / 100) (-759 / 10) (-338 / 10) (-8) 1 (217 / 10) (-684 / 10)
   let IrD1 := izhRheobase (113 / 100) (-759 / 10) (-338 / 10) (-8) 1 (217 / 10) (-684 / 10)
   phiStarD1 = 22623 / 43400 ∧
   (52 / 100 : ℝ) < phiStarD1 ∧ phiStarD1 < 53 / 100 ∧
   (∀ p1 p2 : ℝ, phiStarD1 ≤ p1 → p1 < p2 → IrD1 p1 < IrD1 p2) ∧
   IrD1 (52 / 100) < 23324 / 100 ∧
   32092 / 100 < IrD1 (98 / 100) ∧
   IrD1 (98 / 100) - IrD1 (52 / 100) > 87 ∧
   IrD1 (52 / 100) / (1 + 52 / 100) < IrD1 (98 / 100) / (1 + 98 / 100) ∧
   IrD1 (98 / 100) / (1 + 98 / 100) < IrD1 1 / (1 + 1) ∧
   (∀ phi : ℝ, 0 < phi →
     izhSteadyCurrent (113 / 100) (-759 / 10) (-338 / 10) (-8) 1 (217 / 10) (-684 / 10) phi
       (-759 / 10) > 0 ∧
     izhSaddleNodeV (113 / 100) (-759 / 10) (-338 / 10) (-8) 1 (217 / 10) phi -
       Real.sqrt (IrD1 phi / (113 / 100)) < -759 / 10) ∧
   (150 : ℝ) < IrD1 (52 / 100) ∧
   (250 : ℝ) < izhRheobase (11 / 10) (-77) (-441 / 10) (-15) (-1) (211 / 10) (-88) (52 / 100))

/-- Statement 3: 3D expanded thalamocortical (TC) relay neuron (ESM Eqs. `(27)–(31)`, Table `6`):
    global Hurwitz stability and exact steady-state reduction of the asymmetrically coupled
    `(u_1, u_2)` recovery subsystem, exact 3x3 characteristic polynomial and Routh-Hurwitz
    stability theorem, existence of a genuine 3D Andronov-Hopf bifurcation point
    `v_H in (-54.38, -54.37)` below the Region 3 saddle-node, piecewise subthreshold
    bistability across `v_{b_K} = -55 mV`, and hyperpolarized rebound-bursting threshold/reset
    shift below `v_{b_Ca} = -65 mV`. -/
def StatementThalamocortical3DRouthHurwitzAndHopfBifurcation : Prop :=
  (∀ aCa aK vr bCa bK v : ℝ, 0 < aCa → 0 < aK →
    -(aCa + aK) < 0 ∧
    0 < (83 / 80 : ℝ) * aCa * aK ∧
    let u1 := tcEquilU1 vr bCa bK v
    let u2 := tcEquilU2 vr bCa bK v
    aCa * (bCa * (v - vr) - u1 + (3 / 4 : ℝ) * u2) = 0 ∧
    aK * (bK * (v - vr) - u2 - (1 / 20 : ℝ) * u1) = 0 ∧
    u1 + u2 = tcEffRecoverySlope bCa bK * (v - vr) ∧
    (∀ u1' u2' : ℝ,
      aCa * (bCa * (v - vr) - u1' + (3 / 4 : ℝ) * u2') = 0 →
      aK * (bK * (v - vr) - u2' - (1 / 20 : ℝ) * u1') = 0 →
      u1' = u1 ∧ u2' = u2)) ∧
  ((1 / 20 - 1 / 500 : ℝ) ^ 2 - (3 / 20 : ℝ) * (1 / 20) * (1 / 500) = 2289 / 1000000) ∧
  (∀ C aCa aK bCa bK alpha lam : ℝ, C ≠ 0 →
    let J : Matrix (Fin 3) (Fin 3) ℝ :=
      !![alpha, -(1 / C), -(1 / C);
         aCa * bCa, -aCa, (3 / 4 : ℝ) * aCa;
         aK * bK, -(1 / 20 : ℝ) * aK, -aK]
    Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J) =
      tcCharPoly C aCa aK bCa bK alpha lam) ∧
  (∀ c2 c1 c0 : ℝ, 0 < c2 → 0 < c1 → 0 < c0 → 0 < c2 * c1 - c0 →
    (∀ r : ℝ, r ^ 3 + c2 * r ^ 2 + c1 * r + c0 = 0 → r < 0) ∧
    (∀ r sigma omega : ℝ,
      (∀ x : ℝ, x ^ 3 + c2 * x ^ 2 + c1 * x + c0 =
        (x - r) * (x ^ 2 - 2 * sigma * x + (sigma ^ 2 + omega ^ 2))) →
      r < 0 ∧ sigma < 0)) ∧
  (let vSN3 := tcSaddleNodeV (8 / 5) (-61) (-48) 0 (1 / 2)
   vSN3 = -(36013 / 664) ∧
   ∃ vH : ℝ, -(5438 / 100 : ℝ) < vH ∧ vH < -(5437 / 100) ∧ vH < vSN3 ∧
     let alH := tcAlpha 200 (8 / 5) (-61) (-48) vH
     0 < tcCharC2 (1 / 20) (1 / 500) alH ∧
     0 < tcCharC1 200 (1 / 20) (1 / 500) 0 (1 / 2) alH ∧
     0 < tcCharC0 200 (1 / 20) (1 / 500) 0 (1 / 2) alH ∧
     tcRouthHurwitz2 200 (1 / 20) (1 / 500) 0 (1 / 2) alH = 0 ∧
     (∀ lam : ℝ, tcCharPoly 200 (1 / 20) (1 / 500) 0 (1 / 2) alH lam =
       (lam + tcCharC2 (1 / 20) (1 / 500) alH) *
         (lam ^ 2 + tcCharC1 200 (1 / 20) (1 / 500) 0 (1 / 2) alH))) ∧
  (∀ I : ℝ, 723 / 10 ≤ I → I ≤ 73 →
    (∃ v2 : ℝ, -61 < v2 ∧ v2 < -55 ∧
      tcSteadyCurrent (8 / 5) (-61) (-48) 0 25 v2 = I ∧
      let al2 := tcAlpha 200 (8 / 5) (-61) (-48) v2
      0 < tcCharC2 (1 / 20) (1 / 500) al2 ∧
      0 < tcCharC1 200 (1 / 20) (1 / 500) 0 25 al2 ∧
      0 < tcCharC0 200 (1 / 20) (1 / 500) 0 25 al2 ∧
      0 < tcRouthHurwitz2 200 (1 / 20) (1 / 500) 0 25 al2) ∧
    (∃ v3 : ℝ, -55 < v3 ∧ v3 < -(545 / 10) ∧
      tcSteadyCurrent (8 / 5) (-61) (-48) 0 (1 / 2) v3 = I ∧
      let al3 := tcAlpha 200 (8 / 5) (-61) (-48) v3
      0 < tcCharC2 (1 / 20) (1 / 500) al3 ∧
      0 < tcCharC1 200 (1 / 20) (1 / 500) 0 (1 / 2) al3 ∧
      0 < tcCharC0 200 (1 / 20) (1 / 500) 0 (1 / 2) al3 ∧
      0 < tcRouthHurwitz2 200 (1 / 20) (1 / 500) 0 (1 / 2) al3)) ∧
  (∀ v : ℝ, v < -65 →
    tcEquilU1 (-61) 45 25 v < 0 ∧
    (35 : ℝ) + (1 / 10 : ℝ) * tcEquilU1 (-61) 45 25 v < 35 ∧
    (-60 : ℝ) < (-60 : ℝ) - (1 / 10 : ℝ) * tcEquilU1 (-61) 45 25 v ∧
    tcEquilU1 (-61) 45 25 (-70) = -(45900 / 83))

/-- Statement 4: Pallidal (GPe/GPi) and Subthalamic (STN) piecewise dynamics and verbatim
    audit of ESM Eq. `(19)` GPe typo, Table `5` STN contradiction, and Table `7` initial-
    condition equilibrium offset (ESM Eqs. `(19)–(26)`, Tables `3–5`, `7`). -/
def StatementPallidalSTNPiecewiseBifurcationAndErrataAudit : Prop :=
  (izhSaddleNodeV (1 / 4) (-52) (-4431 / 100) (1 / 4) 0 0 0 = -(47655 / 1000) ∧
   izhRheobase (1 / 4) (-52) (-4431 / 100) (1 / 4) 0 0 0 0 = 755161 / 160000 ∧
   izhJacDet 50 (1 / 4) (-52) (-4431 / 100) 1 (1 / 4) 0 0 0 (-52) =
     4 * izhJacDet 200 (1 / 4) (-52) (-4431 / 100) 1 (1 / 4) 0 0 0 (-52) ∧
   0 < izhJacDet 200 (1 / 4) (-52) (-4431 / 100) 1 (1 / 4) 0 0 0 (-52)) ∧
  (let IrGPeGood := izhRheobase (1 / 4) (-52) (-4431 / 100) (1 / 4) 0 0 0 0
   let IrGPeStuck := izhRheobase 6 (-52) (-4431 / 100) (1 / 4) 0 0 0 0
   IrGPeStuck = 21520321 / 240000 ∧
   IrGPeGood < 472 / 100 ∧
   8966 / 100 < IrGPeStuck ∧
   1899 / 100 < IrGPeStuck / IrGPeGood) ∧
  (izhJacDet 200 (1 / 5) (-52) (-4431 / 100) 1 (-5) 0 0 0 (-52) < 0 ∧
   izhVField (1 / 5) (-52) (-4431 / 100) 0 0 0 0 0 (-6931 / 100) (-5 * (-6931 / 100 - (-52))) = 0 ∧
   izhUField 1 (-5) (-52) (-6931 / 100) (-5 * (-6931 / 100 - (-52))) = 0 ∧
   izhJacTrace 200 (1 / 5) (-52) (-4431 / 100) 1 0 0 0 (-6931 / 100) < 0 ∧
   0 < izhJacDet 200 (1 / 5) (-52) (-4431 / 100) 1 (-5) 0 0 0 (-6931 / 100) ∧
   izhRheobase (1 / 5) (-52) (-4431 / 100) (-5) 0 0 0 0 = 2996361 / 200000 ∧
   izhRheobase (1 / 5) (-52) (-4431 / 100) (-5) 0 0 0 0 ≠
     izhRheobase (1 / 4) (-52) (-4431 / 100) (1 / 4) 0 0 0 0 ∧
   (∀ v : ℝ, v < -70 → (120 : ℝ) * (v - (-52)) < -2160 ∧
     (-5422 / 100 : ℝ) + 216 / 10 < (-5422 / 100 : ℝ) - (1 / 100 : ℝ) * (120 * (v - (-52))))) ∧
  (∀ b vr v0 : ℝ, b * v0 - b * (v0 - vr) = b * vr ∧
    ((-8 : ℝ) * (-86) - (-8 : ℝ) * (-86 - (-759 / 10)) = 6072 / 10 ∧
     (-15 : ℝ) * (-86) - (-15 : ℝ) * (-86 - (-77)) = 1155))

/-- Statement 5: Dopamine-modulated delayed STDP (ESM Eqs. `(6)–(11)`, Table `10`), basal ganglia
    pathway gain ratios & PD resting-tremor reduction (Tables `8–9`, Main Sec. `3`), and verbatim
    audit of network-wiring errata: Table `9` vs Eqs. `(3),(15),(18)` double-negation sign
    reversal, Table `9` vs Table `10` synapse-count/probability mismatches (5 of 20 pathways),
    and p. `4` vs p. `14` matrix-orientation contradiction. -/
def StatementNetworkSTDPDelayAsymmetryAndWiringErrata : Prop :=
  ((∀ phi : ℝ, 0 ≤ phi → phi ≤ 1 →
      2 / 1000 ≤ stdpOmega phi ∧ stdpOmega phi ≤ 12 / 1000) ∧
   (∀ p1 p2 : ℝ, p1 < p2 → stdpOmega p1 < stdpOmega p2) ∧
   stdpOmega 1 / stdpOmega 0 = 6 ∧
   stdpOmega 0 < stdpOmega (1 / 2) ∧
   stdpOmega (1 / 2) < stdpOmega (9 / 10) ∧
   stdpOmega (9 / 10) < stdpOmega 1) ∧
  (∀ tA tB tdA tdB dt Jinc phi : ℝ,
    0 < tdA → 0 < tdB → 0 < dt → 0 < Jinc → 0 ≤ phi →
    stdpFiringLag tA tdA tB + stdpFiringLag tB tdB tA = tdA + tdB ∧
    ¬(0 < stdpDelta tA tdA tB dt Jinc phi ∧ 0 < stdpDelta tB tdB tA dt Jinc phi) ∧
    stdpDelta tA tdA tA dt Jinc phi ≤ 0 ∧
    (|tA - tB| < min tdA tdB →
      stdpDelta tA tdA tB dt Jinc phi ≤ 0 ∧ stdpDelta tB tdB tA dt Jinc phi ≤ 0)) ∧
  (∀ s ds sMax : ℝ, 0 < sMax → |stdpClampedUpdate s ds sMax| ≤ sMax) ∧
  (∀ tPre td tPost dt Jinc phi : ℝ, 0 < Jinc → 0 ≤ phi → phi ≤ 1 →
    |stdpDelta tPre td tPost dt Jinc phi| ≤ (3 / 250 : ℝ) * Jinc) ∧
  ((800 + 200 + 200 + 200 + 100 + 100 + 100 + 100 : ℕ) = 1800 ∧
   (800 : ℝ) / 200 = 4 ∧
   ((60 * 1200 : ℝ) / (40 * 400 : ℝ) = 9 / 2) ∧
   ((75 * 600 : ℝ) / (75 * 150 : ℝ) = 4) ∧
   ((75 * 600 : ℝ) / (40 * 75 : ℝ) = 15) ∧
   ((75 * 150 : ℝ) / (40 * 75 : ℝ) = 15 / 4)) ∧
  ((∀ r1 r2 Js : ℝ, 0 < r1 → 0 < r2 → Js < 0 → 0 < -(r1 * (r2 * Js))) ∧
   (∀ r1 r2 : ℝ, 0 < r1 → 0 < r2 →
     0 < -(r1 * (r2 * (-50))) ∧ 0 < -(r1 * (r2 * (-10))) ∧ 0 < -(r1 * (r2 * (-5))) ∧
     -(r1 * (r2 * 1200)) < 0 ∧ -(r1 * (r2 * 1100)) < 0 ∧ -(r1 * (r2 * 600)) < 0)) ∧
  (((100 : ℝ) ≠ (10 / 100 : ℝ) * 800) ∧
   ((35 : ℝ) ≠ (40 / 100 : ℝ) * 800 ∧ (35 : ℝ) ≠ (40 / 100 : ℝ) * 100) ∧
   ((100 : ℝ) ≠ (10 / 100 : ℝ) * 200 ∧ (100 : ℝ) ≠ (10 / 100 : ℝ) * 800) ∧
   ((30 : ℝ) ≠ (75 / 1000 : ℝ) * 200) ∧
   ((100 : ℝ) = (125 / 1000 : ℝ) * 800 ∧ (100 : ℝ) ≠ (125 / 1000 : ℝ) * 200) ∧
   ((80 : ℝ) = (40 / 100 : ℝ) * 200 ∧ (80 : ℝ) ≠ (40 / 100 : ℝ) * 800) ∧
   (∀ Npre Npost : ℕ, Npre ≠ Npost → (Npre, Npost) ≠ (Npost, Npre)))

theorem nonvacuous :
    ∃ (phiTonic phiPhasic eta t1 t2 : ℝ),
      0 < phiTonic ∧ 0 < phiPhasic ∧ phiTonic + phiPhasic ≤ 1 ∧
      0 < eta ∧ 0 ≤ t1 ∧ t1 < t2 ∧
      phiCorrected phiTonic phiPhasic eta t1 t2 t2 = 1 ∧
      izhOptimalPhi (113 / 100) (-759 / 10) (-338 / 10) (-8) 1 (217 / 10) (-684 / 10) =
        22623 / 43400 ∧
      tcEffRecoverySlope 0 (1 / 2) = 70 / 83 ∧
      stdpOmega 1 / stdpOmega 0 = 6 := by
  refine ⟨1 / 2, 1 / 2, 7 / 10, 2, 4, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · unfold phiCorrected; norm_num
  · unfold izhOptimalPhi; norm_num
  · unfold tcEffRecoverySlope; norm_num
  · unfold stdpOmega; norm_num

end BioProblems.BasalGangliaThalamoCorticalOscillations
