import Mathlib

/-!
# Quantitative Theory of Deep Brain Stimulation of the Subthalamic Nucleus for the Suppression of Pathological Rhythms in Parkinson's Disease

Formal specification for Eli J. Müller and Peter A. Robinson (2018),
*PLoS Computational Biology* 14(5): e1006217
(DOI:10.1371/journal.pcbi.1006217, PMC5993558, PMID:29813060).

Encodes:
1. Population sigmoidal firing-rate transfer function `S_a(V)` (Eqs. `(1)-(2)`),
   exact linearized gain formula `rho_a = (phi_a^(0)/sigma')(1 - phi_a^(0)/Q_a^max)`
   (Eqs. `(21)-(22)`), exact 2nd and 3rd derivatives, inflection symmetry and logistic
   threshold density normalization, and exact nonlinear wave-wave intermodulation
   identities generating the Figs. 7-8 combination frequencies `|f_stim ± f_beta|`,
   `2 f_beta - f_stim`, `2 f_stim - f_beta`, and `3 f_beta - 2 f_stim`.
2. Synaptodendritic operator `D_{alpha,beta}` Green's function (Eqs. `(6)-(7)`),
   spatially uniform axonal wave kernel `D_a` (Eqs. `(3)-(4)`), exact `C^1`-periodic
   steady-state somatic response to a periodic top-hat DBS pulse train (Eqs. `(23)-(24)`),
   exact DC voltage shift `Delta V_a = nu_{ax} phi_x^max t_width f_stim`, high-frequency
   harmonic attenuation `O(1/f_stim^2)`, frequency-amplitude invariance, and verbatim
   audit of the Fig. 2(a) pulse-width erratum (`t_width = 130 ms` at `f_stim = 130 Hz`
   contradicting the `~7 ms` quiescent period with `16`-fold overlap and `1000x` DC
   inflation relative to clinical `130 us`).
3. Exact bijective reduction of the 8-population corticothalamic-basal ganglia (CTBG)
   steady-state equations Eqs. `(8)-(15)` to Eqs. `(16)-(20)` and further onto a single
   scalar fixed-point equation in thalamic SRN rate `phi_s`, global existence of a
   strictly positive 8-population steady state under the Table 1 inhibitory sign structure
   and arbitrary DBS offsets, uniqueness of the coupled GPe-STN equilibrium, and audit
   of Table 1's omission of `Q_s^max`.
4. Exact quartic characteristic polynomial of the linearized GPe-STN-GPe feedback loop
   (`D_{alpha,beta}(s)(D_{alpha,beta}(s) - G_{p2p2}) - G_{p2,zeta} G_{zeta,p2} = 0`),
   complete Routh-Hurwitz & complex-root stability equivalence (`all Re(s) < 0 <-> K < K_crit`
   and `exists Re(s) > 0 <-> K_crit < K`), exact Hopf threshold
   `K_crit(alpha,beta,B) = ((alpha+beta)^2/(alpha*beta))(1 + B/2) + B^2/4`, exact beta
   oscillation frequency `omega_H = sqrt(alpha*beta*(1 + B/2))`, strict Hopf transversality,
   and Table 1 `~26 Hz` (`25 Hz < f_H < 26.2 Hz`) beta-band verification.
5. Coupled GPe-STN comparative statics under STN-DBS (`Delta V_zeta = -Delta V`,
   `Delta V_{p2} = +Delta V`): unconditional global suppression of STN firing rate `phi_zeta`,
   exact infinitesimal sensitivity formulas (`d phi_{p2}/d Delta V < 0 <-> nu_{p2,zeta} rho_zeta > 1`),
   sub-inflection loop-gain reduction `dK/d Delta V < 0`, and verbatim refutation of the
   Fig. 5(b) caption polarity sign-reversal erratum (`V_zeta = V_zeta + Delta V`,
   `V_{p1} = V_{p1} - Delta V`, `V_{p2} = V_{p2} - Delta V`), proving at Table 1 cortico-striatal
   drive that main-text polarity strictly stabilizes the GPe-STN loop (`K < K_crit`, all
   poles in left half-plane) whereas Fig. 5(b)'s reversed polarity pushes the exact nonlinear
   equilibrium across the Hopf bifurcation (`K > K_crit`, unstable beta pole `Re(s) > 0`).
-/

namespace BioProblems.ParkinsonSTNDBSQuantitativeTheory

/-- Population sigmoidal firing-rate transfer function `S_a[V]` (Eqs. `(1)-(2)`). -/
noncomputable def sigmoid (Qmax theta sigp V : ℝ) : ℝ :=
  Qmax / (1 + Real.exp (-(V - theta) / sigp))

/-- Linearized firing-rate gain `rho_a = (phi_a / sigma')(1 - phi_a / Q_a^max)` (Eq. `(22)`). -/
noncomputable def sigmoidGain (Qmax sigp phi : ℝ) : ℝ :=
  (phi / sigp) * (1 - phi / Qmax)

/-- Exact second derivative `S_a''(V)` of the logistic sigmoid (Eq. `(2)`). -/
noncomputable def sigmoidDeriv2 (Qmax theta sigp V : ℝ) : ℝ :=
  let q := sigmoid Qmax theta sigp V
  (q / sigp ^ 2) * (1 - q / Qmax) * (1 - 2 * q / Qmax)

/-- Exact third derivative `S_a'''(V)` of the logistic sigmoid (Eq. `(2)`). -/
noncomputable def sigmoidDeriv3 (Qmax theta sigp V : ℝ) : ℝ :=
  let q := sigmoid Qmax theta sigp V
  let p := q / Qmax
  (q / sigp ^ 3) * (1 - p) * (1 - 6 * p + 6 * p ^ 2)

/-- Logistic neural firing threshold probability density `f(V) = (d/dV)(S_a(V)/Q_a^max)`
    with mean `theta` and standard deviation `sigma' * pi / sqrt(3)` (Eq. `(2)`). -/
noncomputable def logisticPDF (theta sigp V : ℝ) : ℝ :=
  let p := sigmoid 1 theta sigp V
  (1 / sigp) * p * (1 - p)

/-- Normalized synaptodendritic impulse response (Green's function) of `D_{alpha,beta}`
    for `0 < alpha < beta` (Eqs. `(6)-(7)`). -/
noncomputable def synKernel (a b t : ℝ) : ℝ :=
  (a * b / (b - a)) * (Real.exp (-a * t) - Real.exp (-b * t))

/-- Exact peak latency `t_peak = ln(beta / alpha) / (beta - alpha)` of `synKernel`. -/
noncomputable def synPeakTime (a b : ℝ) : ℝ :=
  Real.log (b / a) / (b - a)

/-- Normalized spatially uniform (`nabla^2 = 0`) damped axonal wave kernel of `D_a`
    for damping rate `gamma > 0` (Eqs. `(3)-(4)`). -/
noncomputable def axonalKernel (g t : ℝ) : ℝ :=
  g ^ 2 * t * Real.exp (-g * t)

/-- Top-hat DBS stimulus pulse shape `R(t)` of width `w = t_width` (Eq. `(24)`). -/
noncomputable def topHat (w t : ℝ) : ℝ :=
  if 0 < t ∧ t < w then 1 else 0

/-- Exact `C^1`-periodic steady-state somatic response to a periodic top-hat DBS pulse train
    `D_{alpha,beta} V(t) = A` on the active pulse interval `t in [0, w]` (`A = nu_{ax} phi_x^max`,
    period `T = 1 / f_stim`, pulse width `w = t_width`, Eqs. `(6)-(7)`, `(23)-(24)`). -/
noncomputable def dbsPeriodicOn (a b T w A t : ℝ) : ℝ :=
  A * (1
    - (b / (b - a)) * ((1 - Real.exp (-a * (T - w))) / (1 - Real.exp (-a * T))) * Real.exp (-a * t)
    + (a / (b - a)) * ((1 - Real.exp (-b * (T - w))) / (1 - Real.exp (-b * T))) * Real.exp (-b * t))

/-- Exact `C^1`-periodic steady-state somatic response to a periodic top-hat DBS pulse train
    `D_{alpha,beta} V(t) = 0` on the quiescent interval `t in [w, T]`. -/
noncomputable def dbsPeriodicOff (a b T w A t : ℝ) : ℝ :=
  A * ((b / (b - a)) * ((Real.exp (a * w) - 1) / (1 - Real.exp (-a * T))) * Real.exp (-a * t)
    - (a / (b - a)) * ((Real.exp (b * w) - 1) / (1 - Real.exp (-b * T))) * Real.exp (-b * t))

/-- Exact time-averaged (DC) somatic voltage perturbation evoked by a periodic DBS pulse train:
    `Delta V_a = nu_{ax} phi_x^max t_width f_stim`. -/
def dbsMeanVoltage (nuAx phiMax w fStim : ℝ) : ℝ :=
  nuAx * phiMax * w * fStim

/-- Squared harmonic transfer magnitude `|H(i omega)|^2 = 1 / |D_{alpha,beta}(i omega)|^2`
    of the synaptodendritic filter Eq. `(7)`. -/
noncomputable def synTransferMagSq (a b omega : ℝ) : ℝ :=
  (a ^ 2 * b ^ 2) / ((a ^ 2 + omega ^ 2) * (b ^ 2 + omega ^ 2))

/-- Parameters of the 8-population spatially uniform CTBG steady-state equations Eqs. `(8)-(20)`
    (with cortical random connectivity `V_e = V_i, Q_e = Q_i` and optional DBS voltage offsets
    `dVz, dVp1, dVp2`). -/
structure CTBGParams where
  sigp : ℝ
  phi_n : ℝ
  Qe : ℝ
  Qr : ℝ
  Qs : ℝ
  Qd1 : ℝ
  Qd2 : ℝ
  Qp1 : ℝ
  Qp2 : ℝ
  Qz : ℝ
  the : ℝ
  thr : ℝ
  ths : ℝ
  thd1 : ℝ
  thd2 : ℝ
  thp1 : ℝ
  thp2 : ℝ
  thz : ℝ
  nu_ee : ℝ
  nu_ei : ℝ
  nu_es : ℝ
  nu_re : ℝ
  nu_rs : ℝ
  nu_se : ℝ
  nu_sr : ℝ
  nu_sp1 : ℝ
  nu_sn : ℝ
  nu_d1e : ℝ
  nu_d1s : ℝ
  nu_d1d1 : ℝ
  nu_d2e : ℝ
  nu_d2s : ℝ
  nu_d2d2 : ℝ
  nu_p1z : ℝ
  nu_p1d1 : ℝ
  nu_p1p2 : ℝ
  nu_p2z : ℝ
  nu_p2d2 : ℝ
  nu_p2p2 : ℝ
  nu_ze : ℝ
  nu_zp2 : ℝ
  dVz : ℝ
  dVp1 : ℝ
  dVp2 : ℝ

/-- Nominal Table 1 Parkinsonian CTBG parameters (with `Q_s^max` passed explicitly because
    Table 1 omits `Q_s^max`; Ref. [63] uses `Q_s^max = 300 s^-1`) and optional DBS offsets. -/
noncomputable def table1Params (QsVal dVzVal dVp1Val dVp2Val : ℝ) : CTBGParams :=
  { sigp := 33 / 10
    phi_n := 1
    Qe := 300
    Qr := 300
    Qs := QsVal
    Qd1 := 65
    Qd2 := 65
    Qp1 := 250
    Qp2 := 300
    Qz := 500
    the := 14
    thr := 13
    ths := 13
    thd1 := 19
    thd2 := 19
    thp1 := 10
    thp2 := 9
    thz := 10
    nu_ee := 6 / 5
    nu_ei := -(3 / 2)
    nu_es := 11 / 10
    nu_re := 1 / 10
    nu_rs := 1 / 10
    nu_se := 3 / 2
    nu_sr := -(1 / 10)
    nu_sp1 := -(1 / 5)
    nu_sn := 1 / 2
    nu_d1e := 1 / 10
    nu_d1s := 1
    nu_d1d1 := -(1 / 50)
    nu_d2e := 1 / 10
    nu_d2s := 1 / 10
    nu_d2d2 := -(1 / 50)
    nu_p1z := 1
    nu_p1d1 := -(1 / 5)
    nu_p1p2 := -(1 / 50)
    nu_p2z := 12 / 5
    nu_p2d2 := -(4 / 5)
    nu_p2p2 := -(1 / 5)
    nu_ze := 13 / 10
    nu_zp2 := -(1 / 5)
    dVz := dVzVal
    dVp1 := dVp1Val
    dVp2 := dVp2Val }

/-- Firing rates of the 8 distinct neural populations in Eqs. `(8)-(15)` (with `phi_i = phi_e`). -/
structure CTBGState where
  pe : ℝ
  pr : ℝ
  ps : ℝ
  pd1 : ℝ
  pd2 : ℝ
  pp1 : ℝ
  pp2 : ℝ
  pz : ℝ

/-- Full 8-population steady-state fixed-point system Eqs. `(8)-(15)` with `phi_a = S_a[V_a]`. -/
def IsCTBGSteadyState8 (P : CTBGParams) (st : CTBGState) : Prop :=
  st.pe = sigmoid P.Qe P.the P.sigp ((P.nu_ee + P.nu_ei) * st.pe + P.nu_es * st.ps) ∧
  st.pr = sigmoid P.Qr P.thr P.sigp (P.nu_re * st.pe + P.nu_rs * st.ps) ∧
  st.ps = sigmoid P.Qs P.ths P.sigp
    (P.nu_se * st.pe + P.nu_sr * st.pr + P.nu_sp1 * st.pp1 + P.nu_sn * P.phi_n) ∧
  st.pd1 = sigmoid P.Qd1 P.thd1 P.sigp (P.nu_d1e * st.pe + P.nu_d1s * st.ps + P.nu_d1d1 * st.pd1) ∧
  st.pd2 = sigmoid P.Qd2 P.thd2 P.sigp (P.nu_d2e * st.pe + P.nu_d2s * st.ps + P.nu_d2d2 * st.pd2) ∧
  st.pp1 = sigmoid P.Qp1 P.thp1 P.sigp
    (P.nu_p1z * st.pz + P.nu_p1d1 * st.pd1 + P.nu_p1p2 * st.pp2 + P.dVp1) ∧
  st.pp2 = sigmoid P.Qp2 P.thp2 P.sigp
    (P.nu_p2z * st.pz + P.nu_p2d2 * st.pd2 + P.nu_p2p2 * st.pp2 + P.dVp2) ∧
  st.pz = sigmoid P.Qz P.thz P.sigp (P.nu_ze * st.pe + P.nu_zp2 * st.pp2 + P.dVz)

/-- Reduced 5-equation steady-state root system Eqs. `(16)-(20)` obtained by substituting
    `phi_r`, `phi_zeta`, and `phi_{p1}` from Eqs. `(9)`, `(15)`, and `(13)`. -/
def IsCTBGSteadyState5 (P : CTBGParams) (pe ps pd1 pd2 pp2 : ℝ) : Prop :=
  let pr := sigmoid P.Qr P.thr P.sigp (P.nu_re * pe + P.nu_rs * ps)
  let pz := sigmoid P.Qz P.thz P.sigp (P.nu_ze * pe + P.nu_zp2 * pp2 + P.dVz)
  let pp1 := sigmoid P.Qp1 P.thp1 P.sigp
    (P.nu_p1z * pz + P.nu_p1d1 * pd1 + P.nu_p1p2 * pp2 + P.dVp1)
  pe - sigmoid P.Qe P.the P.sigp ((P.nu_ee + P.nu_ei) * pe + P.nu_es * ps) = 0 ∧
  ps - sigmoid P.Qs P.ths P.sigp
    (P.nu_se * pe + P.nu_sr * pr + P.nu_sp1 * pp1 + P.nu_sn * P.phi_n) = 0 ∧
  pd1 - sigmoid P.Qd1 P.thd1 P.sigp (P.nu_d1e * pe + P.nu_d1s * ps + P.nu_d1d1 * pd1) = 0 ∧
  pd2 - sigmoid P.Qd2 P.thd2 P.sigp (P.nu_d2e * pe + P.nu_d2s * ps + P.nu_d2d2 * pd2) = 0 ∧
  pp2 - sigmoid P.Qp2 P.thp2 P.sigp
    (P.nu_p2d2 * pd2 + P.nu_p2p2 * pp2 + P.nu_p2z * pz + P.dVp2) = 0

/-- Admissible sign & positivity conditions for the CTBG parameter set (satisfied by Table 1). -/
def CTBGAdmissible (P : CTBGParams) : Prop :=
  0 < P.sigp ∧
  0 < P.Qe ∧ 0 < P.Qr ∧ 0 < P.Qs ∧ 0 < P.Qd1 ∧ 0 < P.Qd2 ∧ 0 < P.Qp1 ∧ 0 < P.Qp2 ∧ 0 < P.Qz ∧
  P.nu_ee + P.nu_ei ≤ 0 ∧
  P.nu_d1d1 ≤ 0 ∧
  P.nu_d2d2 ≤ 0 ∧
  0 ≤ P.nu_p2z ∧
  P.nu_zp2 ≤ 0 ∧
  P.nu_p2p2 ≤ 0

/-- Quartic characteristic polynomial of the linearized GPe-STN-GPe feedback loop
    `(a*b)^2 * [D_{alpha,beta}(s) (D_{alpha,beta}(s) + B) + K] = 0`, where
    `B = -G_{p2p2} = -rho_{p2} nu_{p2p2} >= 0` and `K = -G_{p2,zeta} G_{zeta,p2} > 0`. -/
def gpeSTNCharPoly (a b B K : ℝ) (s : ℂ) : ℂ :=
  let D : ℂ := s ^ 2 + ((a + b : ℝ) : ℂ) * s + ((a * b : ℝ) : ℂ)
  D ^ 2 + ((B * a * b : ℝ) : ℂ) * D + ((K * a ^ 2 * b ^ 2 : ℝ) : ℂ)

/-- Complex derivative `d/ds gpeSTNCharPoly(a, b, B, K, s)` with respect to `s`. -/
def gpeSTNCharPolyDeriv (a b B : ℝ) (s : ℂ) : ℂ :=
  let D : ℂ := s ^ 2 + ((a + b : ℝ) : ℂ) * s + ((a * b : ℝ) : ℂ)
  (2 * D + ((B * a * b : ℝ) : ℂ)) * (2 * s + ((a + b : ℝ) : ℂ))

/-- Exact Routh-Hurwitz Hopf bifurcation threshold `K_crit(alpha, beta, B)` for the
    GPe-STN-GPe loop gain `K = -G_{p2,zeta} G_{zeta,p2}`. -/
noncomputable def gpeSTNHopfThreshold (a b B : ℝ) : ℝ :=
  ((a + b) ^ 2 / (a * b)) * (1 + B / 2) + B ^ 2 / 4

/-- Exact Hopf angular frequency `omega_H = sqrt(alpha * beta * (1 + B / 2))` of the
    GPe-STN-GPe beta oscillation at `K = K_crit`. -/
noncomputable def gpeSTNHopfOmega (a b B : ℝ) : ℝ :=
  Real.sqrt (a * b * (1 + B / 2))

/-- Coupled GPe-STN steady-state equations (Eqs. `(14)-(15)`, `(20)`) with cortico-striatal
    drives `I_zeta = nu_{zeta,e} phi_e`, `I_{p2} = nu_{p2,d2} phi_{d2}` and DBS somatic
    voltage perturbations `(dVz, dVp2)`. -/
def IsGPeSTNEq (Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 dVz dVp2 pz pp2 : ℝ) : Prop :=
  pz = sigmoid Qz thz sigp (Iz + nu_zp2 * pp2 + dVz) ∧
  pp2 = sigmoid Qp2 thp2 sigp (Ip2 + nu_p2z * pz + nu_p2p2 * pp2 + dVp2)

/-- Statement 1: Population sigmoid transfer function `S_a(V)` (Eqs. `(1)-(2)`), exact Eq. `(22)`
    gain formula `rho_a`, higher derivatives `S_a''` and `S_a'''`, logistic threshold density
    normalization, and exact quadratic, cubic, and fifth-order nonlinear wave-wave
    intermodulation identities explaining the Figs. 7-8 combination frequencies
    `|f_stim ± f_beta|`, `2 f_beta - f_stim`, `2 f_stim - f_beta`, and `3 f_beta - 2 f_stim`. -/
def StatementSigmoidGainAndNonlinearWaveMixing : Prop :=
  (∀ Qmax theta sigp : ℝ, 0 < Qmax → 0 < sigp →
    (∀ V : ℝ, 0 < sigmoid Qmax theta sigp V ∧ sigmoid Qmax theta sigp V < Qmax) ∧
    sigmoid Qmax theta sigp theta = Qmax / 2 ∧
    (∀ u : ℝ, sigmoid Qmax theta sigp (theta + u) + sigmoid Qmax theta sigp (theta - u) = Qmax) ∧
    (∀ V1 V2 : ℝ, V1 < V2 → sigmoid Qmax theta sigp V1 < sigmoid Qmax theta sigp V2)) ∧
  (∀ Qmax theta sigp V : ℝ, 0 < Qmax → 0 < sigp →
    HasDerivAt (sigmoid Qmax theta sigp) (sigmoidGain Qmax sigp (sigmoid Qmax theta sigp V)) V ∧
    HasDerivAt (fun v => sigmoidGain Qmax sigp (sigmoid Qmax theta sigp v))
      (sigmoidDeriv2 Qmax theta sigp V) V ∧
    HasDerivAt (sigmoidDeriv2 Qmax theta sigp) (sigmoidDeriv3 Qmax theta sigp V) V ∧
    0 < sigmoidGain Qmax sigp (sigmoid Qmax theta sigp V) ∧
    sigmoidGain Qmax sigp (sigmoid Qmax theta sigp V) ≤ Qmax / (4 * sigp) ∧
    (sigmoidGain Qmax sigp (sigmoid Qmax theta sigp V) = Qmax / (4 * sigp) ↔ V = theta) ∧
    (V < theta → 0 < sigmoidDeriv2 Qmax theta sigp V) ∧
    (theta < V → sigmoidDeriv2 Qmax theta sigp V < 0) ∧
    (sigmoid Qmax theta sigp V / Qmax < (3 - Real.sqrt 3) / 6 →
      0 < sigmoidDeriv3 Qmax theta sigp V)) ∧
  (∀ theta sigp : ℝ, 0 < sigp →
    (∀ V : ℝ, ∫ v in Set.Iic V, logisticPDF theta sigp v = sigmoid 1 theta sigp V) ∧
    ∫ v : ℝ, logisticPDF theta sigp v = 1) ∧
  (∀ A1 A2 x y : ℝ,
    (A1 * Real.cos x + A2 * Real.cos y) ^ 2 =
      (A1 ^ 2 + A2 ^ 2) / 2 + (A1 ^ 2 / 2) * Real.cos (2 * x) + (A2 ^ 2 / 2) * Real.cos (2 * y) +
        A1 * A2 * Real.cos (x + y) + A1 * A2 * Real.cos (x - y) ∧
    (A1 * Real.cos x + A2 * Real.cos y) ^ 3 =
      (3 * A1 ^ 3 / 4 + 3 * A1 * A2 ^ 2 / 2) * Real.cos x +
      (3 * A2 ^ 3 / 4 + 3 * A1 ^ 2 * A2 / 2) * Real.cos y +
      (A1 ^ 3 / 4) * Real.cos (3 * x) + (A2 ^ 3 / 4) * Real.cos (3 * y) +
      (3 * A1 ^ 2 * A2 / 4) * (Real.cos (2 * x + y) + Real.cos (2 * x - y)) +
      (3 * A1 * A2 ^ 2 / 4) * (Real.cos (2 * y + x) + Real.cos (2 * y - x)) ∧
    10 * (A1 * Real.cos x) ^ 3 * (A2 * Real.cos y) ^ 2 =
      (5 * A1 ^ 3 * A2 ^ 2 / 8) *
        (Real.cos (3 * x - 2 * y) + Real.cos (3 * x + 2 * y) + 2 * Real.cos (3 * x) +
          3 * Real.cos (x - 2 * y) + 3 * Real.cos (x + 2 * y) + 6 * Real.cos x))

/-- Statement 2: Synaptodendritic operator `D_{alpha,beta}` Green's function (Eqs. `(6)-(7)`),
    spatially uniform axonal kernel `D_a` (Eqs. `(3)-(4)`), exact `C^1`-periodic steady-state
    DBS pulse-train response (Eqs. `(23)-(24)`), high-frequency DC averaging & harmonic
    attenuation, and verbatim audit of the Fig. 2(a) `t_width = 130 ms` pulse-overlap erratum. -/
def StatementSynaptodendriticKernelAndDBSPulseTrain : Prop :=
  (∀ a b : ℝ, 0 < a → a < b →
    synKernel a b 0 = 0 ∧
    HasDerivAt (synKernel a b) (a * b) 0 ∧
    (∀ t : ℝ, 0 < t → 0 < synKernel a b t) ∧
    (∀ t : ℝ,
      let f' := fun u => (a * b / (b - a)) * (-a * Real.exp (-a * u) + b * Real.exp (-b * u))
      let f'' := fun u => (a * b / (b - a)) * (a ^ 2 * Real.exp (-a * u) - b ^ 2 * Real.exp (-b * u))
      HasDerivAt (synKernel a b) (f' t) t ∧
      HasDerivAt f' (f'' t) t ∧
      f'' t / (a * b) + (1 / a + 1 / b) * f' t + synKernel a b t = 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), synKernel a b t = 1) ∧
    (∫ t in Set.Ioi (0 : ℝ), t * synKernel a b t = 1 / a + 1 / b) ∧
    (∫ t in Set.Ioi (0 : ℝ), (synKernel a b t) ^ 2 = a * b / (2 * (a + b))) ∧
    0 < synPeakTime a b ∧
    HasDerivAt (synKernel a b) 0 (synPeakTime a b) ∧
    synKernel a b (synPeakTime a b) = a * Real.exp (-a * synPeakTime a b) ∧
    (∀ t : ℝ, 0 ≤ t → synKernel a b t ≤ synKernel a b (synPeakTime a b))) ∧
  ((1 / 130 : ℝ) < synPeakTime 50 200 ∧ synPeakTime 50 200 < 1 / 100) ∧
  (∀ g : ℝ, 0 < g →
    axonalKernel g 0 = 0 ∧
    HasDerivAt (axonalKernel g) (g ^ 2) 0 ∧
    (∀ t : ℝ,
      let g' := fun u => g ^ 2 * (1 - g * u) * Real.exp (-g * u)
      let g'' := fun u => g ^ 3 * (g * u - 2) * Real.exp (-g * u)
      HasDerivAt (axonalKernel g) (g' t) t ∧
      HasDerivAt g' (g'' t) t ∧
      g'' t / g ^ 2 + (2 / g) * g' t + axonalKernel g t = 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), axonalKernel g t = 1) ∧
    (∫ t in Set.Ioi (0 : ℝ), t * axonalKernel g t = 2 / g)) ∧
  (∀ a b T w A : ℝ, 0 < a → a < b → 0 < w → w < T →
    let Ca := (b / (b - a)) * ((1 - Real.exp (-a * (T - w))) / (1 - Real.exp (-a * T)))
    let Cb := (a / (b - a)) * ((1 - Real.exp (-b * (T - w))) / (1 - Real.exp (-b * T)))
    let Da := (b / (b - a)) * ((Real.exp (a * w) - 1) / (1 - Real.exp (-a * T)))
    let Db := (a / (b - a)) * ((Real.exp (b * w) - 1) / (1 - Real.exp (-b * T)))
    let v1' := fun t => A * (a * Ca * Real.exp (-a * t) - b * Cb * Real.exp (-b * t))
    let v1'' := fun t => A * (-a ^ 2 * Ca * Real.exp (-a * t) + b ^ 2 * Cb * Real.exp (-b * t))
    let v2' := fun t => A * (-a * Da * Real.exp (-a * t) + b * Db * Real.exp (-b * t))
    let v2'' := fun t => A * (a ^ 2 * Da * Real.exp (-a * t) - b ^ 2 * Db * Real.exp (-b * t))
    (∀ t : ℝ, HasDerivAt (dbsPeriodicOn a b T w A) (v1' t) t ∧
      HasDerivAt v1' (v1'' t) t ∧
      v1'' t / (a * b) + (1 / a + 1 / b) * v1' t + dbsPeriodicOn a b T w A t = A) ∧
    (∀ t : ℝ, HasDerivAt (dbsPeriodicOff a b T w A) (v2' t) t ∧
      HasDerivAt v2' (v2'' t) t ∧
      v2'' t / (a * b) + (1 / a + 1 / b) * v2' t + dbsPeriodicOff a b T w A t = 0) ∧
    dbsPeriodicOn a b T w A w = dbsPeriodicOff a b T w A w ∧
    v1' w = v2' w ∧
    dbsPeriodicOn a b T w A 0 = dbsPeriodicOff a b T w A T ∧
    v1' 0 = v2' T ∧
    ((∫ t in (0 : ℝ)..w, dbsPeriodicOn a b T w A t) +
      (∫ t in w..T, dbsPeriodicOff a b T w A t)) / T = A * (w / T)) ∧
  (∀ a b fStim : ℝ, 0 < a → 0 < b → 0 < fStim →
    ∀ n : ℕ, 1 ≤ n →
      let omega := 2 * Real.pi * (n : ℝ) * fStim
      synTransferMagSq a b omega < (a * b / omega ^ 2) ^ 2) ∧
  (∀ nuAx phiMax w fStim c : ℝ, c ≠ 0 →
    dbsMeanVoltage nuAx (phiMax / c) w (c * fStim) = dbsMeanVoltage nuAx phiMax w fStim) ∧
  (let fStim : ℝ := 130
   let T : ℝ := 1 / fStim
   let wExact : ℝ := 13 / 100000
   let wPrinted : ℝ := 13 / 100
   wExact < T ∧
   (756 / 100000 : ℝ) < T - wExact ∧ T - wExact < 757 / 100000 ∧
   (1 : ℝ) < wPrinted * fStim ∧
   wPrinted * fStim = 169 / 10 ∧
   (∀ t : ℝ, ∃ S : Finset ℤ, S.card = 16 ∧ ∀ j ∈ S, topHat wPrinted (t - (j : ℝ) * T) = 1) ∧
   (∀ nuAx phiMax : ℝ,
     dbsMeanVoltage nuAx phiMax wPrinted fStim =
       1000 * dbsMeanVoltage nuAx phiMax wExact fStim))

/-- Statement 3: Exact bijective equivalence of the 8-population CTBG steady-state system
    Eqs. `(8)-(15)` and reduced 5-equation system Eqs. `(16)-(20)`, uniqueness of each
    inhibitory self-feedback and coupled GPe-STN sub-equilibrium, global existence of a
    strictly positive 8-population steady state under Table 1's sign structure and arbitrary
    DBS offsets, and audit of Table 1's omission of `Q_s^max`. -/
def StatementCTBGSteadyStateExactReductionAndExistence : Prop :=
  (∀ P : CTBGParams,
    (∀ st : CTBGState, IsCTBGSteadyState8 P st →
      IsCTBGSteadyState5 P st.pe st.ps st.pd1 st.pd2 st.pp2) ∧
    (∀ pe ps pd1 pd2 pp2 : ℝ, IsCTBGSteadyState5 P pe ps pd1 pd2 pp2 →
      ∃! st : CTBGState, st.pe = pe ∧ st.ps = ps ∧ st.pd1 = pd1 ∧ st.pd2 = pd2 ∧ st.pp2 = pp2 ∧
        IsCTBGSteadyState8 P st)) ∧
  (∀ P : CTBGParams, CTBGAdmissible P →
    (∀ ps : ℝ, ∃! pe : ℝ,
      pe = sigmoid P.Qe P.the P.sigp ((P.nu_ee + P.nu_ei) * pe + P.nu_es * ps)) ∧
    (∀ pe ps : ℝ, ∃! pd1 : ℝ,
      pd1 = sigmoid P.Qd1 P.thd1 P.sigp (P.nu_d1e * pe + P.nu_d1s * ps + P.nu_d1d1 * pd1)) ∧
    (∀ pe ps : ℝ, ∃! pd2 : ℝ,
      pd2 = sigmoid P.Qd2 P.thd2 P.sigp (P.nu_d2e * pe + P.nu_d2s * ps + P.nu_d2d2 * pd2)) ∧
    (∀ pe pd2 : ℝ, ∃! p : ℝ × ℝ,
      IsGPeSTNEq P.Qz P.Qp2 P.thz P.thp2 P.sigp P.nu_p2z P.nu_zp2 P.nu_p2p2
        (P.nu_ze * pe) (P.nu_p2d2 * pd2) P.dVz P.dVp2 p.1 p.2) ∧
    (∃ st : CTBGState, IsCTBGSteadyState8 P st ∧
      0 < st.pe ∧ st.pe < P.Qe ∧
      0 < st.pr ∧ st.pr < P.Qr ∧
      0 < st.ps ∧ st.ps < P.Qs ∧
      0 < st.pd1 ∧ st.pd1 < P.Qd1 ∧
      0 < st.pd2 ∧ st.pd2 < P.Qd2 ∧
      0 < st.pp1 ∧ st.pp1 < P.Qp1 ∧
      0 < st.pp2 ∧ st.pp2 < P.Qp2 ∧
      0 < st.pz ∧ st.pz < P.Qz)) ∧
  (∀ QsVal dVzVal dVp1Val dVp2Val : ℝ, 0 < QsVal →
    CTBGAdmissible (table1Params QsVal dVzVal dVp1Val dVp2Val)) ∧
  (∀ Qs1 Qs2 ths sigp Vs : ℝ, 0 < Qs1 → 0 < Qs2 → 0 < sigp → Qs1 ≠ Qs2 →
    sigmoid Qs1 ths sigp Vs ≠ sigmoid Qs2 ths sigp Vs ∧
    sigmoid Qs2 ths sigp Vs / sigmoid Qs1 ths sigp Vs = Qs2 / Qs1)

/-- Statement 4: Exact quartic characteristic polynomial, Routh-Hurwitz minors, necessary and
    sufficient complex-root Hopf stability equivalence (`all Re(s) < 0 <-> K < K_crit` and
    `exists Re(s) > 0 <-> K_crit < K`), exact Hopf factorization and transversality, and
    Table 1 `~26 Hz` (`25 Hz < f_H < 26.2 Hz`) beta-band frequency verification for the
    GPe-STN-GPe feedback loop. -/
def StatementGPeSTNHopfBifurcationAndBetaFrequency : Prop :=
  (∀ a b B K : ℝ, 0 < a → 0 < b → 0 ≤ B → 0 < K →
    let c3 := 2 * (a + b)
    let c2 := a ^ 2 + b ^ 2 + (B + 4) * a * b
    let c1 := a * b * (B + 2) * (a + b)
    let c0 := a ^ 2 * b ^ 2 * (B + K + 1)
    let H2 := c3 * c2 - c1
    let H3 := c1 * H2 - c3 ^ 2 * c0
    (∀ s : ℂ, gpeSTNCharPoly a b B K s =
      s ^ 4 + (c3 : ℂ) * s ^ 3 + (c2 : ℂ) * s ^ 2 + (c1 : ℂ) * s + (c0 : ℂ)) ∧
    0 < c3 ∧ 0 < c2 ∧ 0 < c1 ∧ 0 < c0 ∧ 0 < H2 ∧
    H3 = 4 * a ^ 2 * b ^ 2 * (a + b) ^ 2 * (gpeSTNHopfThreshold a b B - K) ∧
    gpeSTNHopfThreshold a b B =
      (B * a + 2 * a + 2 * b) * (B * b + 2 * a + 2 * b) / (4 * a * b) ∧
    (2 + B / 2) ^ 2 ≤ gpeSTNHopfThreshold a b B) ∧
  (∀ a b B1 B2 : ℝ, 0 < a → 0 < b → 0 ≤ B1 → B1 < B2 →
    gpeSTNHopfThreshold a b B1 < gpeSTNHopfThreshold a b B2 ∧
    gpeSTNHopfOmega a b B1 < gpeSTNHopfOmega a b B2) ∧
  (∀ a b B K : ℝ, 0 < a → 0 < b → 0 ≤ B → 0 < K →
    ((∀ s : ℂ, gpeSTNCharPoly a b B K s = 0 → s.re < 0) ↔ K < gpeSTNHopfThreshold a b B) ∧
    ((∃ s : ℂ, gpeSTNCharPoly a b B K s = 0 ∧ 0 < s.re) ↔ gpeSTNHopfThreshold a b B < K)) ∧
  (∀ a b B : ℝ, 0 < a → 0 < b → 0 ≤ B →
    let wH := gpeSTNHopfOmega a b B
    let Kc := gpeSTNHopfThreshold a b B
    (∀ s : ℂ, gpeSTNCharPoly a b B Kc s =
      (s ^ 2 + ((wH ^ 2 : ℝ) : ℂ)) *
        (s ^ 2 + ((2 * (a + b) : ℝ) : ℂ) * s +
          ((a ^ 2 + b ^ 2 + (3 + B / 2) * a * b : ℝ) : ℂ))) ∧
    gpeSTNCharPoly a b B Kc (Complex.I * (wH : ℂ)) = 0 ∧
    gpeSTNCharPoly a b B Kc (-(Complex.I * (wH : ℂ))) = 0 ∧
    (gpeSTNCharPolyDeriv a b B (Complex.I * (wH : ℂ))).re = -2 * a * b * (B + 2) * (a + b) ∧
    (gpeSTNCharPolyDeriv a b B (Complex.I * (wH : ℂ))).re < 0) ∧
  (∀ B : ℝ, 16 / 5 ≤ B → B ≤ 67 / 20 →
    (25 : ℝ) < gpeSTNHopfOmega 50 200 B / (2 * Real.pi) ∧
    gpeSTNHopfOmega 50 200 B / (2 * Real.pi) < 262 / 10 ∧
    (188 / 10 : ℝ) < gpeSTNHopfThreshold 50 200 B ∧
    gpeSTNHopfThreshold 50 200 B < 196 / 10)

/-- Statement 5: Coupled GPe-STN comparative statics under STN-DBS (`Delta V_zeta = -Delta V`,
    `Delta V_{p2} = +Delta V`): unconditional global suppression of STN firing rate, exact
    infinitesimal sensitivity formulas (`d phi_{p2}/d Delta V < 0 <-> nu_{p2,zeta} rho_zeta > 1`),
    sub-inflection loop-gain reduction `dK/d Delta V < 0`, and verbatim refutation of the
    Fig. 5(b) caption polarity sign-reversal erratum at Table 1 cortico-striatal drive
    (`I_zeta = 10.6 mV`, `I_{p2} = -0.24 mV`, `|Delta V| = 2 mV`). -/
def StatementDBSSuppressionComparativeStaticsAndFig5bErratum : Prop :=
  (∀ Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 dV1 dV2 pz1 pp21 pz2 pp22 : ℝ,
    0 < Qz → 0 < Qp2 → 0 < sigp → 0 < nu_p2z → nu_zp2 < 0 → nu_p2p2 ≤ 0 →
    IsGPeSTNEq Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 (-dV1) dV1 pz1 pp21 →
    IsGPeSTNEq Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 (-dV2) dV2 pz2 pp22 →
    dV1 < dV2 → pz2 < pz1) ∧
  (∀ Qz Qp2 sigp nu_p2z nu_zp2 nu_p2p2 pz pp2 : ℝ,
    0 < Qz → 0 < Qp2 → 0 < sigp → 0 < nu_p2z → nu_zp2 < 0 → nu_p2p2 ≤ 0 →
    0 < pz → pz < Qz → 0 < pp2 → pp2 < Qp2 →
    let rz := sigmoidGain Qz sigp pz
    let rp2 := sigmoidGain Qp2 sigp pp2
    let B := -(rp2 * nu_p2p2)
    let K := -(rp2 * nu_p2z * rz * nu_zp2)
    let det := 1 + B + K
    let dPz := -(rz * (1 + B - nu_zp2 * rp2)) / det
    let dPp2 := (rp2 * (1 - nu_p2z * rz)) / det
    let dRz := ((1 - 2 * pz / Qz) / sigp) * dPz
    let dRp2 := ((1 - 2 * pp2 / Qp2) / sigp) * dPp2
    let dK := -(nu_p2z * nu_zp2) * (dRp2 * rz + rp2 * dRz)
    1 < det ∧
    dPz - (rz * nu_zp2) * dPp2 = -rz ∧
    -(rp2 * nu_p2z) * dPz + (1 - rp2 * nu_p2p2) * dPp2 = rp2 ∧
    dPz < 0 ∧
    (dPp2 < 0 ↔ 1 < nu_p2z * rz) ∧
    (pz < Qz / 2 → pp2 < Qp2 / 2 → 1 < nu_p2z * rz → dK < 0)) ∧
  (∀ Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 dV pz0 pp20 pzMain pp2Main pzFig5b pp2Fig5b : ℝ,
    0 < Qz → 0 < Qp2 → 0 < sigp → 0 < nu_p2z → nu_zp2 < 0 → nu_p2p2 ≤ 0 → 0 < dV →
    IsGPeSTNEq Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 0 0 pz0 pp20 →
    IsGPeSTNEq Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 (-dV) dV pzMain pp2Main →
    IsGPeSTNEq Qz Qp2 thz thp2 sigp nu_p2z nu_zp2 nu_p2p2 Iz Ip2 dV (-dV) pzFig5b pp2Fig5b →
    pzMain < pz0 ∧ pz0 < pzFig5b) ∧
  (∃ pzMain pp2Main pzFig5b pp2Fig5b : ℝ,
    IsGPeSTNEq 500 300 10 9 (33 / 10) (12 / 5) (-(1 / 5)) (-(1 / 5)) (53 / 5) (-(6 / 25))
      (-2) 2 pzMain pp2Main ∧
    IsGPeSTNEq 500 300 10 9 (33 / 10) (12 / 5) (-(1 / 5)) (-(1 / 5)) (53 / 5) (-(6 / 25))
      2 (-2) pzFig5b pp2Fig5b ∧
    pzMain < pzFig5b ∧ pp2Main < pp2Fig5b ∧
    (let rzM := sigmoidGain 500 (33 / 10) pzMain
     let rp2M := sigmoidGain 300 (33 / 10) pp2Main
     let BM := (1 / 5 : ℝ) * rp2M
     let KM := (12 / 25 : ℝ) * rp2M * rzM
     KM < gpeSTNHopfThreshold 50 200 BM ∧
     ∀ s : ℂ, gpeSTNCharPoly 50 200 BM KM s = 0 → s.re < 0) ∧
    (let rzF := sigmoidGain 500 (33 / 10) pzFig5b
     let rp2F := sigmoidGain 300 (33 / 10) pp2Fig5b
     let BF := (1 / 5 : ℝ) * rp2F
     let KF := (12 / 25 : ℝ) * rp2F * rzF
     gpeSTNHopfThreshold 50 200 BF < KF ∧
     ∃ s : ℂ, gpeSTNCharPoly 50 200 BF KF s = 0 ∧ 0 < s.re))

theorem nonvacuous :
    ∃ (a b B K : ℝ),
      0 < a ∧ a < b ∧ 0 < B ∧ 0 < K ∧
      CTBGAdmissible (table1Params 300 (-2) 2 2) ∧
      dbsMeanVoltage (-6 / 5) 100 (13 / 100000) 130 = -(1014 / 500) ∧
      gpeSTNHopfThreshold a b B = 1881 / 100 ∧
      K < gpeSTNHopfThreshold a b B := by
  refine ⟨50, 200, 16 / 5, 18, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_⟩
  · unfold CTBGAdmissible table1Params; norm_num
  · unfold dbsMeanVoltage; norm_num
  · unfold gpeSTNHopfThreshold; norm_num
  · unfold gpeSTNHopfThreshold; norm_num

end BioProblems.ParkinsonSTNDBSQuantitativeTheory
