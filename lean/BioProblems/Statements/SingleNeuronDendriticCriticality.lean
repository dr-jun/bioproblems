import Mathlib

/-!
# Single-Neuron Criticality Optimizes Analog Dendritic Computation

Formal specification for Leonardo L. Gollo, Osame Kinouchi, and Mauro Copelli (2013),
*Scientific Reports* 3(1):3222 (DOI:10.1038/srep03222), arXiv:1304.4676
(`PhysRevStyleScientificReportsPaperCriticalNeuron.tex`).

Encodes:
1. Homogeneous and heterogeneous two-site returning probability infinite geometric series,
   necessary non-stereotyped criticality criterion, and Purkinje proximal-distal asymmetry
   (`L347`, `L947-L1007`, Eqs. `(ReturningP)-(s3)`, `(ReturningPab)-(s3ab)`).
2. Generalized Excitable-Wave (GEW) mean-field dynamics, active-state aggregation, binomial
   master-equation equivalence, simplex invariance, and exact sharp `2G + 1`-step active
   extinction for deterministic spikes `p_delta = 1` (`L429-L433`, `L925-L928`, `L1042-L1072`,
   `L1120-L1165`).
3. Verbatim audit of two published Methods errata: Eq. `(PG(1))` (`L1074-L1076`, omitting
   the `i = 0` factor `p_h` on `P_t^G(;0;)`) and Eq. `(P1g0)` (`L1154`, printing `P^g_t(1)`
   instead of `P^0_t(1)`), with exact discrepancies and probability-violation counterexamples.
4. Exact linearized homogeneous GEW bulk Bloch-mode Jacobian `M(r)`, pinch/saddle-point
   critical coupling curve `p_{lambda,c}^{GEW}(k, beta, p_delta)`, exact strictly positive
   eigenvector `M(r_*) v_* = v_*`, and monotonicity in `p_delta` (`L425-L455`, `L1120-L1165`,
   Fig. 2c).
5. Exact saturation firing rate `F_max = (1 + 3 p_delta)^{-1}`, uncoupled response curve
   `F_0(h)` with universal baseline dynamic-range confinement `10 < Delta_0 < 20` dB, and
   Stevens power-law dynamic-range amplification `Delta_pow(m) = (10 log_10 9) / m`
   (`L290`, `L300`, `L502-L506`, `L532`, `L570-L578`, `L822`).
-/

namespace BioProblems.SingleNeuronDendriticCriticality

/-- Infinite geometric series factor `S_1^{a,b}` for prolonged active state of site A
    while pivot site B stays active (Eq. `(s1ab)`, `L999`). -/
noncomputable def seriesS1Het (pda pdb : ℝ) : ℝ :=
  1 / (1 - (1 - pda) * (1 - pdb))

/-- Infinite geometric series factor `S_2^{a,b}` for prolonged refractory state of site A
    while pivot site B stays active (Eq. `(s2ab)`, `L1000`). -/
noncomputable def seriesS2Het (pg pdb : ℝ) : ℝ :=
  1 / (1 - (1 - pg) * (1 - pdb))

/-- Infinite geometric series factor `S_3^{a,b}` for prolonged quiescent state of site A
    while pivot site B stays active (Eq. `(s3ab)`, `L1001`). -/
noncomputable def seriesS3Het (pl pdb : ℝ) : ℝ :=
  1 / (1 - (1 - pl) * (1 - pdb))

/-- Heterogeneous two-site returning probability `R^{a,b}` (Eq. `(ReturningPab)`, `L994-L995`). -/
noncomputable def returningProbHet (pl pda pdb pg : ℝ) : ℝ :=
  pda * pg * (1 - pdb) * pl ^ 2 *
    seriesS1Het pda pdb * seriesS2Het pg pdb * seriesS3Het pl pdb

/-- Homogeneous two-site returning probability `R` (Eq. `(ReturningP)`, `L978`). -/
noncomputable def returningProb (pl pd pg : ℝ) : ℝ :=
  returningProbHet pl pd pd pg

/-- Layer-dependent spike-exit probability `p_delta^g = 1 - 0.9 * (g / G) * alpha` (`L347`). -/
noncomputable def layerSpikeExit (alpha : ℝ) (g G : ℕ) : ℝ :=
  1 - (9 / 10 : ℝ) * (g : ℝ) / (G : ℝ) * alpha

/-- State of the Generalized Excitable-Wave (GEW) mean-field approximation (`L1120-L1165`)
    across root layer `g = 0` (`p0, p1, p2`) and layers `g >= 1` (`q0, q1A, q1B, q1C, q2`). -/
structure GEWState where
  p0 : ℝ
  p1 : ℝ
  p2 : ℝ
  q0 : ℕ → ℝ
  q1A : ℕ → ℝ
  q1B : ℕ → ℝ
  q1C : ℕ → ℝ
  q2 : ℕ → ℝ

/-- Total active probability `P^g(1)` at layer `g` (`L1147-L1148`, `L1154`). -/
def GEWState.activeAt (s : GEWState) (g : ℕ) : ℝ :=
  if g = 0 then s.p1 else s.q1A g + s.q1B g + s.q1C g

/-- Simplex membership for a GEW state on a Cayley tree of depth `G` (`L1057`, `L1147-L1163`). -/
def GEWInSimplex (G : ℕ) (s : GEWState) : Prop :=
  0 ≤ s.p0 ∧ 0 ≤ s.p1 ∧ 0 ≤ s.p2 ∧ s.p0 + s.p1 + s.p2 = 1 ∧
  ∀ g : ℕ, 1 ≤ g → g ≤ G →
    0 ≤ s.q0 g ∧ 0 ≤ s.q1A g ∧ 0 ≤ s.q1B g ∧ 0 ≤ s.q1C g ∧ 0 ≤ s.q2 g ∧
    s.q0 g + (s.q1A g + s.q1B g + s.q1C g) + s.q2 g = 1

/-- Proximal layer `g = 0` excitation probability `Lambda^0(t)` (`L1157-L1160`). -/
def gewLambda0 (k : ℕ) (ph pl : ℝ) (s : GEWState) : ℝ :=
  1 - (1 - ph) * (1 - pl * (s.q1A 1 + s.q1B 1)) ^ (k + 1)

/-- Forward-wave excitation probability `Lambda_B^g(t)` (`L1141-L1142`, `L1149` with `Lambda_B^G = 0`). -/
def gewLambdaB (G k : ℕ) (pl : ℝ) (s : GEWState) (g : ℕ) : ℝ :=
  if g < G then 1 - (1 - pl * (s.q1A (g + 1) + s.q1B (g + 1))) ^ k else 0

/-- Backward-wave excitation probability `Lambda_C^g(t)` (`L1144-L1145`, `L1150-L1155`). -/
def gewLambdaC (beta pl : ℝ) (s : GEWState) (g : ℕ) : ℝ :=
  if g = 1 then beta * pl * s.p1 else beta * pl * (s.q1A (g - 1) + s.q1C (g - 1))

/-- One discrete time step of the GEW mean-field map (`L1054-L1057`, `L1120-L1160`). -/
def gewStep (G k : ℕ) (ph pl beta pg : ℝ) (pd : ℕ → ℝ) (s : GEWState) : GEWState :=
  let lam0 := gewLambda0 k ph pl s
  let p1' := s.p0 * lam0 + (1 - pd 0) * s.p1
  let p2' := pd 0 * s.p1 + (1 - pg) * s.p2
  let p0' := 1 - p1' - p2'
  let q1A' : ℕ → ℝ := fun g =>
    s.q0 g * ph + (1 - pd g) * (s.q1A g + (1 - pd g) * (s.q1B g + s.q1C g))
  let q1B' : ℕ → ℝ := fun g =>
    s.q0 g * (1 - ph) * gewLambdaB G k pl s g + pd g * (1 - pd g) * s.q1B g
  let q1C' : ℕ → ℝ := fun g =>
    s.q0 g * (1 - ph) * (1 - gewLambdaB G k pl s g) * gewLambdaC beta pl s g +
      pd g * (1 - pd g) * s.q1C g
  let q2' : ℕ → ℝ := fun g =>
    pd g * (s.q1A g + s.q1B g + s.q1C g) + (1 - pg) * s.q2 g
  let q0' : ℕ → ℝ := fun g =>
    1 - (q1A' g + q1B' g + q1C' g) - q2' g
  { p0 := p0', p1 := p1', p2 := p2',
    q0 := q0', q1A := q1A', q1B := q1B', q1C := q1C', q2 := q2' }

/-- Exact binomial inclusion-exclusion master equation Eq. `(P(1))` (`L1042-L1052`)
    evaluated under the EW factorization `P(;0;1^(i)) = p0 * B^i`, `P(1;0;1^(i)) = p0 * C * B^i`. -/
def masterEqInteriorEW (k : ℕ) (ph pl beta pd p0 p1 B C : ℝ) : ℝ :=
  p0 - (1 - ph) *
    (∑ i ∈ Finset.range (k + 1),
      (pl ^ i * (Nat.choose k i : ℝ) * (-1 : ℝ) ^ i * (p0 * B ^ i) -
       beta * pl ^ (i + 1) * (Nat.choose k i : ℝ) * (-1 : ℝ) ^ i * (p0 * C * B ^ i))) +
    (1 - pd) * p1

/-- Exact binomial inclusion-exclusion root master equation Eq. `(P0(1))` (`L1065-L1072`)
    evaluated under the EW factorization `P^0(;0;1^(i)) = p0 * B1^i`. -/
def masterEqRootEW (k : ℕ) (ph pl pd p0 p1 B1 : ℝ) : ℝ :=
  p0 - (1 - ph) *
    (∑ i ∈ Finset.range (k + 2),
      pl ^ i * (Nat.choose (k + 1) i : ℝ) * (-1 : ℝ) ^ i * (p0 * B1 ^ i)) +
    (1 - pd) * p1

/-- Exact distal-layer (`g = G`, `k = 0`) master equation derived from Eq. `(P(1))`. -/
def masterPGExact (ph pl beta pd p0 p1 p10 : ℝ) : ℝ :=
  ph * p0 + (1 - ph) * (beta * pl * p10) + (1 - pd) * p1

/-- Verbatim printed Eq. `(PG(1))` at `L1074-L1076`, missing the `-(1 - p_h) P_t^G(;0;)` term. -/
def masterPGPrintedL1074 (ph pl beta pd p0 p1 p10 : ℝ) : ℝ :=
  p0 + (1 - ph) * (beta * pl * p10) + (1 - pd) * p1

/-- Corrected proximal GEW active update (`L1154` with `P^0_t(1)` instead of `P^g_t(1)`). -/
def gewP0Exact (lam0 pd0 p0 p1_0 : ℝ) : ℝ :=
  p0 * lam0 + (1 - pd0) * p1_0

/-- Verbatim printed Eq. `(P1g0)` at `L1154`, with stray layer index `P^g_t(1)`. -/
def gewP0PrintedL1154 (lam0 pd0 p0 p1_g : ℝ) : ℝ :=
  p0 * lam0 + (1 - pd0) * p1_g

/-- Persistence denominator `D(p_delta) = 1 - p_delta (1 - p_delta)` of the linearized GEW map. -/
def gewPersistenceDenom (pd : ℝ) : ℝ :=
  1 - pd * (1 - pd)

/-- Effective GEW bidirectional-loop fraction `eta(p_delta) = (1 - p_delta)^2 / D(p_delta)`. -/
noncomputable def gewLoopFraction (pd : ℝ) : ℝ :=
  (1 - pd) ^ 2 / gewPersistenceDenom pd

/-- Exact bulk critical coupling `p_{lambda,c}^{GEW}(k, beta, p_delta)` of the homogeneous
    GEW mean-field map (`L1120-L1165`, Fig. 2c). -/
noncomputable def gewBulkCriticalCoupling (k beta pd : ℝ) : ℝ :=
  pd / (Real.sqrt (beta * k) * (1 + gewLoopFraction pd))

/-- Linearized homogeneous GEW Bloch-mode Jacobian `M(r)` for spatial profile `r^g (a, b, c)`
    around the absorbing quiescent state at `p_h = 0` (`L1120-L1145`). -/
noncomputable def gewBulkLinearMat (k beta pl pd r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - pd, (1 - pd) ^ 2, (1 - pd) ^ 2;
     k * pl * r, k * pl * r + pd * (1 - pd), 0;
     beta * pl / r, 0, beta * pl / r + pd * (1 - pd)]

/-- Explicit strictly positive critical eigenvector `v_* = [2 (1 - p_delta)^2 / p_delta, 1, 1]^T`. -/
noncomputable def gewBulkCriticalVec (pd : ℝ) : Fin 3 → ℝ :=
  ![2 * (1 - pd) ^ 2 / pd, 1, 1]

/-- General saturation firing rate `F_max(p_delta, p_gamma)` at `p_h = 1` (`L504-L505`). -/
noncomputable def saturationRateGeneral (pd pg : ℝ) : ℝ :=
  pg / (pg + (1 + pg) * pd)

/-- Paper's saturation firing rate `F_max = (1 + 3 p_delta)^{-1}` at `p_gamma = 1/2` (`L300`, `L505`). -/
noncomputable def saturationRate (pd : ℝ) : ℝ :=
  (1 + 3 * pd)⁻¹

/-- Poisson external input activation probability `p_h = 1 - exp(-h)` for `delta t = 1` ms (`L290`). -/
noncomputable def poissonInputProb (h : ℝ) : ℝ :=
  1 - Real.exp (-h)

/-- Exact stationary uncoupled (`p_lambda = 0`, `p_gamma = 1/2`) response curve `F_0(h; p_delta)`. -/
noncomputable def uncoupledResponse (pd h : ℝ) : ℝ :=
  poissonInputProb h / (pd + (1 + 2 * pd) * poissonInputProb h)

/-- Exact 10%-saturation external rate `h_{0.1}(p_delta)` for the uncoupled branchlet. -/
noncomputable def uncoupledH01 (pd : ℝ) : ℝ :=
  Real.log ((9 + 28 * pd) / (9 + 27 * pd))

/-- Exact 90%-saturation external rate `h_{0.9}(p_delta)` for the uncoupled branchlet. -/
noncomputable def uncoupledH09 (pd : ℝ) : ℝ :=
  Real.log ((1 + 12 * pd) / (1 + 3 * pd))

/-- Dynamic range `Delta = 10 log_10 (h_{0.9} / h_{0.1})` in decibels (Eq. `(Delta)`, `L575`). -/
noncomputable def dynamicRangeDB (h01 h09 : ℝ) : ℝ :=
  10 * Real.logb 10 (h09 / h01)

/-- Statement 1: Exact infinite-geometric-series derivation of `R` and `R^{a,b}` (`L947-L1007`),
    necessary non-stereotyped criticality criterion `R = 0 <-> p_delta = 1`, upper bound
    `R < p_lambda / 2`, strict monotonicity in `p_delta` and `p_lambda`, and Purkinje
    proximal-distal directional asymmetry `R^{a,b} > R^{b,a}` (`L347`, `L993-L1007`). -/
def StatementReturningProbabilitySeriesAndAsymmetry : Prop :=
  (∀ pl pda pdb pg : ℝ,
    0 < pl → pl ≤ 1 → 0 < pda → pda ≤ 1 → 0 < pdb → pdb ≤ 1 → 0 < pg → pg ≤ 1 →
    pda * pg * (1 - pdb) * pl ^ 2 *
      (∑' n1 : ℕ, ((1 - pda) * (1 - pdb)) ^ n1) *
      (∑' n2 : ℕ, ((1 - pg) * (1 - pdb)) ^ n2) *
      (∑' n3 : ℕ, ((1 - pl) * (1 - pdb)) ^ n3) =
      returningProbHet pl pda pdb pg) ∧
  (∀ pl pd pg : ℝ,
    0 < pl → pl ≤ 1 → 0 < pd → pd ≤ 1 → 0 < pg → pg ≤ 1 →
    returningProb pl pd pg =
      pg * (1 - pd) * pl ^ 2 /
        ((2 - pd) * (pg + pd - pg * pd) * (pl + pd - pl * pd)) ∧
    (returningProb pl pd pg = 0 ↔ pd = 1) ∧
    (pd < 1 → 0 < returningProb pl pd pg ∧ returningProb pl pd pg < pl / 2)) ∧
  (∀ pl pd1 pd2 pg : ℝ,
    0 < pl → pl ≤ 1 → 0 < pd1 → pd1 < pd2 → pd2 ≤ 1 → 0 < pg → pg ≤ 1 →
    returningProb pl pd2 pg < returningProb pl pd1 pg) ∧
  (∀ pl1 pl2 pd pg : ℝ,
    0 < pl1 → pl1 < pl2 → pl2 ≤ 1 → 0 < pd → pd < 1 → 0 < pg → pg ≤ 1 →
    returningProb pl1 pd pg < returningProb pl2 pd pg) ∧
  (∀ pl pda pdb pg : ℝ,
    0 < pl → pl ≤ 1 → 0 < pdb → pdb < pda → pda ≤ 1 → 0 < pg → pg ≤ 1 →
    returningProbHet pl pdb pda pg < returningProbHet pl pda pdb pg) ∧
  (∀ (alpha pl pg : ℝ) (g G : ℕ),
    0 < alpha → alpha ≤ 1 → 0 < pl → pl ≤ 1 → 0 < pg → pg ≤ 1 → 1 ≤ g → g ≤ G →
    layerSpikeExit alpha 0 G = 1 ∧
    (1 / 10 : ℝ) ≤ layerSpikeExit alpha g G ∧ layerSpikeExit alpha g G < 1 ∧
    0 < returningProbHet pl (layerSpikeExit alpha 0 G) (layerSpikeExit alpha g G) pg ∧
    returningProbHet pl (layerSpikeExit alpha g G) (layerSpikeExit alpha 0 G) pg = 0)

/-- Statement 2: Exact aggregation of GEW Eqs. `(P1A)-(P1C)`, binomial equivalence with
    master Eqs. `(P(1))` and `(P0(1))`, simplex invariance, and exact sharp `2G + 1`-step
    global active extinction at `p_delta = 1, p_h = 0` (`L925-L928`, `L1042-L1072`, `L1120-L1165`). -/
def StatementGEWConservationAndFiniteExtinction : Prop :=
  (∀ (k : ℕ) (ph pl beta pd p0 p1 B C : ℝ),
    masterEqInteriorEW k ph pl beta pd p0 p1 B C =
      p0 * (1 - (1 - ph) * (1 - beta * pl * C) * (1 - pl * B) ^ k) + (1 - pd) * p1 ∧
    masterEqRootEW k ph pl pd p0 p1 B =
      p0 * (1 - (1 - ph) * (1 - pl * B) ^ (k + 1)) + (1 - pd) * p1) ∧
  (∀ (G k : ℕ) (ph pl beta pg : ℝ) (pd : ℕ → ℝ) (s : GEWState),
    1 ≤ G →
    0 ≤ ph → ph ≤ 1 → 0 ≤ pl → pl ≤ 1 → 0 ≤ beta → beta ≤ 1 →
    0 ≤ pg → pg ≤ 1 → (∀ g, 0 ≤ pd g ∧ pd g ≤ 1) →
    GEWInSimplex G s →
    GEWInSimplex G (gewStep G k ph pl beta pg pd s) ∧
    (∀ g, 1 ≤ g → g ≤ G →
      (gewStep G k ph pl beta pg pd s).activeAt g =
        s.q0 g * (1 - (1 - ph) * (1 - gewLambdaB G k pl s g) * (1 - gewLambdaC beta pl s g)) +
          (1 - pd g) * s.activeAt g)) ∧
  (∀ (G k : ℕ) (pl beta pg : ℝ) (s : GEWState),
    1 ≤ G →
    (∀ t g, 2 * G + 1 ≤ t → g ≤ G →
      ((gewStep G k 0 pl beta pg (fun _ => 1))^[t] s).activeAt g = 0)) ∧
  (∀ (G k : ℕ), 1 ≤ G → 1 ≤ k →
    ∃ s0 : GEWState,
      GEWInSimplex G s0 ∧
      0 < ((gewStep G k 0 (1 / 2) 1 (1 / 2) (fun _ => 1))^[2 * G] s0).activeAt G ∧
      ∀ g, g ≤ G → ((gewStep G k 0 (1 / 2) 1 (1 / 2) (fun _ => 1))^[2 * G + 1] s0).activeAt g = 0)

/-- Statement 3: Formal verbatim audit of the two published Methods errata:
    Eq. `(PG(1))` at `L1074-L1076` (missing `-(1 - p_h) P_t^G(;0;)`) and
    Eq. `(P1g0)` at `L1154` (stray index `P^g_t(1)` instead of `P^0_t(1)`). -/
def StatementMasterEqErrataAudit : Prop :=
  (∀ ph pl beta pd p0 p1 p10 : ℝ,
    masterPGExact ph pl beta pd p0 p1 p10 =
      p0 - (1 - ph) * (p0 - beta * pl * p10) + (1 - pd) * p1 ∧
    masterPGPrintedL1074 ph pl beta pd p0 p1 p10 - masterPGExact ph pl beta pd p0 p1 p10 =
      (1 - ph) * p0) ∧
  (∀ ph pl beta pd p0 p1 p10 : ℝ,
    0 ≤ ph → ph ≤ 1 → 0 ≤ pl → pl ≤ 1 → 0 ≤ beta → beta ≤ 1 → 0 ≤ pd → pd ≤ 1 →
    0 ≤ p0 → 0 ≤ p1 → p0 + p1 ≤ 1 → 0 ≤ p10 → p10 ≤ p0 →
    0 ≤ masterPGExact ph pl beta pd p0 p1 p10 ∧ masterPGExact ph pl beta pd p0 p1 p10 ≤ 1) ∧
  (masterPGExact 0 (1 / 2) 1 (1 / 2) 1 0 0 = 0 ∧
   masterPGPrintedL1074 0 (1 / 2) 1 (1 / 2) 1 0 0 = 1 ∧
   masterPGExact 0 (1 / 2) 1 (1 / 2) 1 0 (1 / 2) = 1 / 4 ∧
   masterPGPrintedL1074 0 (1 / 2) 1 (1 / 2) 1 0 (1 / 2) = 5 / 4) ∧
  (∀ lam0 pd0 pg p0 p1_0 p2_0 p1_g : ℝ,
    gewP0PrintedL1154 lam0 pd0 p0 p1_g - gewP0Exact lam0 pd0 p0 p1_0 =
      (1 - pd0) * (p1_g - p1_0) ∧
    (p0 + p1_0 + p2_0 = 1 →
      1 - gewP0Exact lam0 pd0 p0 p1_0 - (pd0 * p1_0 + (1 - pg) * p2_0) =
        (1 - lam0) * p0 + pg * p2_0)) ∧
  (gewP0Exact 1 (1 / 2) 1 0 = 1 ∧ gewP0PrintedL1154 1 (1 / 2) 1 (1 / 2) = 5 / 4)

/-- Statement 4: Exact linearized homogeneous GEW bulk Bloch-mode Jacobian `M(r)` at `p_h = 0`,
    exact characteristic determinant factorization, pinch/double-root critical coupling curve
    `p_{lambda,c}^{GEW}(k, beta, p_delta)`, exact strictly positive eigenvector `M(r_*) v_* = v_*`,
    subcritical/supercritical entrywise comparison, and strict monotonicity in `p_delta`
    (`L425-L455`, `L1120-L1165`, Fig. 2c). -/
def StatementGEWBulkCriticalThreshold : Prop :=
  (∀ k beta pl pd r : ℝ, 0 < pd → r ≠ 0 →
    let D := gewPersistenceDenom pd
    let eta := gewLoopFraction pd
    (1 - gewBulkLinearMat k beta pl pd r).det =
      -(D ^ 2 * pd / r) *
        ((k * pl / pd) * r ^ 2 - (1 + (1 - eta ^ 2) * beta * k * pl ^ 2 / pd ^ 2) * r +
          beta * pl / pd)) ∧
  (∀ k beta pd : ℝ, 0 < k → 0 < beta → 0 < pd → pd ≤ 1 →
    let plc := gewBulkCriticalCoupling k beta pd
    let rStar := Real.sqrt (beta / k)
    let D := gewPersistenceDenom pd
    0 < plc ∧
    (∀ r : ℝ, r ≠ 0 →
      (1 - gewBulkLinearMat k beta plc pd r).det = -(D ^ 2 * k * plc / r) * (r - rStar) ^ 2) ∧
    (gewBulkLinearMat k beta plc pd rStar).mulVec (gewBulkCriticalVec pd) =
      gewBulkCriticalVec pd ∧
    (pd < 1 → ∀ i : Fin 3, 0 < gewBulkCriticalVec pd i)) ∧
  (∀ k beta pl pd : ℝ, 0 < k → 0 < beta → 0 < pd → pd ≤ 1 →
    let plc := gewBulkCriticalCoupling k beta pd
    let rStar := Real.sqrt (beta / k)
    let v := gewBulkCriticalVec pd
    (pl < plc →
      (gewBulkLinearMat k beta pl pd rStar).mulVec v 0 = v 0 ∧
      (gewBulkLinearMat k beta pl pd rStar).mulVec v 1 < v 1 ∧
      (gewBulkLinearMat k beta pl pd rStar).mulVec v 2 < v 2) ∧
    (plc < pl →
      (gewBulkLinearMat k beta pl pd rStar).mulVec v 0 = v 0 ∧
      v 1 < (gewBulkLinearMat k beta pl pd rStar).mulVec v 1 ∧
      v 2 < (gewBulkLinearMat k beta pl pd rStar).mulVec v 2)) ∧
  (∀ k beta pd1 pd2 : ℝ, 0 < k → 0 < beta → 0 < pd1 → pd1 < pd2 → pd2 ≤ 1 →
    gewBulkCriticalCoupling k beta pd1 < gewBulkCriticalCoupling k beta pd2)

/-- Statement 5: Exact saturation stationary distribution and `F_max = (1 + 3 p_delta)^{-1}`
    (`L300`, `L504-L505`), exact uncoupled (`p_lambda = 0`) response function `F_0(h)` and
    closed-form thresholds `h_{0.1}, h_{0.9}` with universal baseline dynamic-range confinement
    `10 < Delta_0(p_delta) < 20` dB, and Stevens power-law dynamic-range scaling
    `Delta_pow(m) = (10 log_10 9) / m` (`L532`, `L575`, `L822`). -/
def StatementSaturationFiringRateAndDynamicRange : Prop :=
  (∀ pd pg : ℝ, 0 < pd → 0 < pg →
    let p1 := saturationRateGeneral pd pg
    let p0 := pd * p1
    let p2 := (pd / pg) * p1
    0 < p0 ∧ 0 < p1 ∧ 0 < p2 ∧ p0 + p1 + p2 = 1 ∧
    p0 + (1 - pd) * p1 = p1 ∧
    pd * p1 + (1 - pg) * p2 = p2 ∧
    saturationRateGeneral pd (1 / 2) = saturationRate pd ∧
    saturationRate pd = pd⁻¹ / (pd⁻¹ + 3)) ∧
  (∀ pd h : ℝ, 0 < pd → 0 < h →
    let f := uncoupledResponse pd h
    let ph := poissonInputProb h
    0 < f ∧ f < saturationRate pd ∧
    (1 - f - 2 * pd * f) * ph + (1 - pd) * f = f) ∧
  (∀ pd : ℝ, 0 < pd →
    0 < uncoupledH01 pd ∧ uncoupledH01 pd < uncoupledH09 pd ∧
    uncoupledResponse pd (uncoupledH01 pd) = (1 / 10 : ℝ) * saturationRate pd ∧
    uncoupledResponse pd (uncoupledH09 pd) = (9 / 10 : ℝ) * saturationRate pd ∧
    10 < dynamicRangeDB (uncoupledH01 pd) (uncoupledH09 pd) ∧
    dynamicRangeDB (uncoupledH01 pd) (uncoupledH09 pd) < 20) ∧
  (∀ c m hSat : ℝ, 0 < c → 0 < m → 0 < hSat →
    let h01 := (1 / 10 : ℝ) ^ m⁻¹ * hSat
    let h09 := (9 / 10 : ℝ) ^ m⁻¹ * hSat
    c * h01 ^ m = (1 / 10 : ℝ) * (c * hSat ^ m) ∧
    c * h09 ^ m = (9 / 10 : ℝ) * (c * hSat ^ m) ∧
    dynamicRangeDB h01 h09 = 10 * Real.logb 10 9 / m) ∧
  (∀ m1 m2 : ℝ, 0 < m1 → m1 < m2 →
    10 * Real.logb 10 9 / m2 < 10 * Real.logb 10 9 / m1)

theorem nonvacuous :
    ∃ pd : ℝ, 0 < pd ∧ pd < 1 ∧
      returningProb 1 pd (1 / 2) = 2 / 9 ∧
      saturationRate pd = 2 / 5 ∧
      masterPGPrintedL1074 0 (1 / 2) 1 pd 1 0 (1 / 2) = 5 / 4 := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · unfold returningProb returningProbHet seriesS1Het seriesS2Het seriesS3Het
    norm_num
  · unfold saturationRate
    norm_num
  · unfold masterPGPrintedL1074
    norm_num

end BioProblems.SingleNeuronDendriticCriticality
