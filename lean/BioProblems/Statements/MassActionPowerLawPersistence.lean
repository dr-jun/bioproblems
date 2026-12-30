import Mathlib

/-!
# Persistence and Permanence of Mass-Action and Power-Law Dynamical Systems

Formal specification for Gheorghe Craciun, Fedor Nazarov, and Casian Pantea (2013),
*SIAM Journal on Applied Mathematics* 73(1):305-329 (DOI:10.1137/100812355, arXiv:1010.3050).

Encodes:
1. 2D real-exponent mass-action / power-law networks, v-essential subnetworks and supports
   (Def. 4.2, L586-L598), endotactic and lower-endotactic parallel-sweep tests (Def. 4.3,
   eq. (4), L608-L616, L1277), weak reversibility implying endotacticity (Lemma 4.2, L804-L809),
   and verbatim audits of the collinear-segment claim in Prop. 4.1 (L688) and strict-interior
   claim in Lemma 4.2 (L808).
2. Dominant-monomial Lemma 5.1 (L1111-L1129), full Theorem 5.2 boundary inward-drift inequality
   (eq. (13)/(15), L1161-L1185), and formal counterexample + repair of two major verbatim published
   errata: (i) L1090 negative exponent s_{0.5} vs positive r_{0.5} in polygon vertex A_1, and
   (ii) L1138-L1144 incomplete minimization over V U {+-i, +-j} instead of all polygon side
   normals +- (1, r_i), +- (1, s_j), +-i, +-j.
3. Exact real-exponent monomial domination across Regions I, II, III of Theorem 5.2 (L1190-L1266)
   and Theorem 5.4 permanence subgradient convex combination and finite-time entry argument
   (L1284-L1314), with audit of the L1312 Phi(0) vs Phi(c(0)) typo.
4. Section 7 biomedical/biochemical networks: Thomas uricase substrate-inhibition model
   (L1486-L1494, Fig. 8(a)) — endotactic yet not weakly reversible, trapping box and uniform
   rate bounds; Savageau power-law S-system (L1508-L1522, Fig. 8(b)) — endotactic with exact
   unique positive steady state; and Lotka-Volterra predator-prey system (L1594-L1599, Fig. 8(c))
   — neither endotactic nor lower-endotactic, with exact Hamiltonian identity and kappa-variable
   destabilizing energy-pumping rate law.
5. Theorem 6.1 (3-species Global Attractor Conjecture, L1345-L1480) — 3D-to-2D projection
   preserving weak reversibility and endotacticity, exact projected rate containment
   kappa * z^{P_Z} in (eta, 1/eta) (eq. (21), L1375, L1479), active-projection trichotomy
   (L1467-L1479), and Section 7.4 GAC Examples (a) and (b) (L1605-L1620): full stoichiometric
   rank 3 (deficiency 0), codimension-2 z-axis boundary equilibria, exact positive complex-balanced
   equilibria, and strict Horn-Jackson free-energy Lyapunov dissipation for Example (b).
-/

namespace BioProblems.MassActionPowerLawPersistence

/-- A 2D reaction arrow P -> P' in real exponent space, unifying integer mass-action complexes
    (Def. 2.1, L190) and generalized power-law / S-system sources (Section 7.2, L1495-L1505). -/
structure Reaction2D where
  src : ℝ × ℝ
  tgt : ℝ × ℝ

/-- Reaction vector P' - P (L196). -/
def Reaction2D.vec (r : Reaction2D) : ℝ × ℝ :=
  (r.tgt.1 - r.src.1, r.tgt.2 - r.src.2)

/-- Standard Euclidean inner product in R^2. -/
def dot2 (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Standard Euclidean norm in R^2 (used in Lemma 5.1, L1120). -/
noncomputable def norm2 (u : ℝ × ℝ) : ℝ :=
  Real.sqrt (u.1 ^ 2 + u.2 ^ 2)

/-- Generalized monomial c^P = x^m * y^n on R_{>0}^2 (L221, L554, L1499). -/
noncomputable def mon2 (c p : ℝ × ℝ) : ℝ :=
  c.1 ^ p.1 * c.2 ^ p.2

/-- v-essential reaction predicate: (P' - P) · v != 0 (Def. 4.2(ii), L594). -/
def isEssential2 (r : Reaction2D) (v : ℝ × ℝ) : Prop :=
  dot2 r.vec v ≠ 0

/-- Parallel sweep test for direction v (Def. 4.3, eq. (4), L608-L616). -/
def PassesSweep (R : List Reaction2D) (v : ℝ × ℝ) : Prop :=
  ∀ r0 ∈ R, isEssential2 r0 v →
    (∀ r ∈ R, isEssential2 r v → dot2 r0.src v ≤ dot2 r.src v) →
    ∀ r1 ∈ R, dot2 r1.src v = dot2 r0.src v → 0 ≤ dot2 r1.vec v

/-- Endotactic 2D reaction network (Def. 4.3, L608-L614). -/
def IsEndotactic (R : List Reaction2D) : Prop :=
  ∀ v : ℝ × ℝ, v ≠ (0, 0) → PassesSweep R v

/-- Lower-endotactic 2D reaction network (Section 5.1, L1277-L1280). -/
def IsLowerEndotactic (R : List Reaction2D) : Prop :=
  ∀ v : ℝ × ℝ, v ≠ (0, 0) → 0 ≤ v.1 → 0 ≤ v.2 → PassesSweep R v

/-- Directed reachability in the 2D reaction graph (Def. 2.5, L216). -/
def Reachable2D (R : List Reaction2D) : (ℝ × ℝ) → (ℝ × ℝ) → Prop :=
  Relation.ReflTransGen (fun p q => ∃ r ∈ R, r.src = p ∧ r.tgt = q)

/-- Weakly reversible 2D reaction network (Def. 2.5, L216). -/
def IsWeaklyReversible (R : List Reaction2D) : Prop :=
  ∀ r ∈ R, Reachable2D R r.tgt r.src

/-- Sum of Euclidean lengths of all reaction vectors in R (L1120). -/
noncomputable def reactionNormSum (R : List Reaction2D) : ℝ :=
  (R.map (fun r => norm2 r.vec)).sum

/-- Exact Lemma 5.1 threshold delta(R, r0, v, eta) (L1120). -/
noncomputable def lemma51Delta (R : List Reaction2D) (r0 : Reaction2D) (v : ℝ × ℝ) (eta : ℝ) : ℝ :=
  eta ^ 2 * dot2 r0.vec v / (norm2 v * reactionNormSum R)

/-- Directional drift (sum_{P -> P' in R} kappa_{P->P'} c^P (P' - P)) · v (L225, L1161). -/
noncomputable def driftDot (R : List Reaction2D) (kappa : Reaction2D → ℝ) (c v : ℝ × ℝ) : ℝ :=
  (R.map (fun r => kappa r * mon2 c r.src * dot2 r.vec v)).sum

/-- Collinear 2-reaction endotactic network refuting the literal L688 segment claim:
    0 -> 2X, X -> 0 (sources Q_1 = (0,0), Q_2 = (1,0), target (2,0) outside segment [Q_1, Q_2]). -/
def collinearEndotacticNet : List Reaction2D :=
  [⟨(0, 0), (2, 0)⟩, ⟨(1, 0), (0, 0)⟩]

/-- Weakly reversible network with parallel reaction refuting the literal L808 strict-interior
    claim: 0 <-> Y, 0 <-> X; at v = (1, 0), reaction 0 -> Y lies on esupp^v with dot = 0. -/
def parallelWRNet : List Reaction2D :=
  [⟨(0, 0), (0, 1)⟩, ⟨(0, 1), (0, 0)⟩, ⟨(0, 0), (1, 0)⟩, ⟨(1, 0), (0, 0)⟩]

/-- 4-reaction endotactic network on rectangle [0, 10] x [0, 1] demonstrating the L1138-L1144
    incomplete-minimization erratum: 0 -> X, 10X -> 10X + Y, 10X + Y -> 9X + Y, Y -> 0. -/
def diagErratumNet : List Reaction2D :=
  [⟨(0, 0), (1, 0)⟩, ⟨(10, 0), (10, 1)⟩, ⟨(10, 1), (9, 1)⟩, ⟨(0, 1), (0, 0)⟩]

/-- Thomas uricase substrate-inhibition network (Section 7.1, L1488, Fig. 8(a)). -/
def thomasNet : List Reaction2D :=
  [⟨(0, 0), (1, 0)⟩, ⟨(1, 0), (0, 0)⟩, ⟨(0, 0), (0, 1)⟩,
   ⟨(0, 1), (0, 0)⟩, ⟨(1, 1), (0, 1)⟩, ⟨(1, 1), (1, 0)⟩]

/-- Thomas inhibition rate function T(u) = rho / (1 + u + K u^2) (L1493). -/
noncomputable def thomasRate (rho K u : ℝ) : ℝ :=
  rho / (1 + u + K * u ^ 2)

/-- Thomas ODE right-hand side (eq. (27), L1488). -/
noncomputable def thomasRHS (a b alpha rho K u v : ℝ) : ℝ × ℝ :=
  (a - u - thomasRate rho K u * u * v, alpha * (b - v) - thomasRate rho K u * u * v)

/-- Savageau metabolic/genetic power-law S-system network (Section 7.2, eq. (29), L1508-L1513, Fig. 8(b)). -/
noncomputable def sSystemNet : List Reaction2D :=
  [⟨(-1, 3 / 2), (1, 3 / 2 - Real.sqrt 5)⟩,
   ⟨(0, 4 / 5), (-1, 4 / 5)⟩,
   ⟨(0, -2), (0, -1)⟩]

/-- Exact S-system ODE right-hand side (eq. (29), L1508-L1510). -/
noncomputable def sSystemRHS (x y : ℝ) : ℝ × ℝ :=
  (2 * x ^ (-1 : ℝ) * y ^ (3 / 2 : ℝ) - y ^ (4 / 5 : ℝ),
   y ^ (-2 : ℝ) - Real.sqrt 5 * x ^ (-1 : ℝ) * y ^ (3 / 2 : ℝ))

/-- Classical 2-species Lotka-Volterra predator-prey network (Section 7.3, eq. (31), L1595-L1598). -/
def lotkaVolterraNet : List Reaction2D :=
  [⟨(1, 0), (2, 0)⟩, ⟨(1, 1), (0, 2)⟩, ⟨(0, 1), (0, 0)⟩]

/-- A 3D reaction arrow P -> P' in R^3 (Section 6, Theorem 6.1, L1345-L1480). -/
structure Reaction3D where
  src : ℝ × ℝ × ℝ
  tgt : ℝ × ℝ × ℝ

/-- 3D reaction vector P' - P. -/
def Reaction3D.vec (r : Reaction3D) : ℝ × ℝ × ℝ :=
  (r.tgt.1 - r.src.1, r.tgt.2.1 - r.src.2.1, r.tgt.2.2 - r.src.2.2)

/-- Projection pi_{xy} onto the (X, Y) plane (L1356-L1380). -/
def projXY (r : Reaction3D) : Reaction2D :=
  ⟨(r.src.1, r.src.2.1), (r.tgt.1, r.tgt.2.1)⟩

/-- Directed reachability in a 3D reaction network. -/
def Reachable3D (R : List Reaction3D) : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop :=
  Relation.ReflTransGen (fun p q => ∃ r ∈ R, r.src = p ∧ r.tgt = q)

/-- Weakly reversible 3D reaction network. -/
def IsWeaklyReversible3D (R : List Reaction3D) : Prop :=
  ∀ r ∈ R, Reachable3D R r.tgt r.src

/-- Section 7.4 GAC Example (a): A <-> B <-> A+B <-> A+C (L1605-L1620). -/
def gacExANet3D : List Reaction3D :=
  [⟨(1, 0, 0), (0, 1, 0)⟩, ⟨(0, 1, 0), (1, 0, 0)⟩,
   ⟨(0, 1, 0), (1, 1, 0)⟩, ⟨(1, 1, 0), (0, 1, 0)⟩,
   ⟨(1, 1, 0), (1, 0, 1)⟩, ⟨(1, 0, 1), (1, 1, 0)⟩]

/-- Section 7.4 GAC Example (b): A -> B -> 2A -> A and A+B <-> A+C (L1605-L1620). -/
def gacExBNet3D : List Reaction3D :=
  [⟨(1, 0, 0), (0, 1, 0)⟩, ⟨(0, 1, 0), (2, 0, 0)⟩, ⟨(2, 0, 0), (1, 0, 0)⟩,
   ⟨(1, 1, 0), (1, 0, 1)⟩, ⟨(1, 0, 1), (1, 1, 0)⟩]

/-- Mass-action ODE right-hand side for GAC Example (a) (L1605-L1620). -/
def gacExARHS (k1 km1 k2 km2 k3 km3 x y z : ℝ) : ℝ × ℝ × ℝ :=
  (-k1 * x + km1 * y + k2 * y - km2 * x * y,
   k1 * x - km1 * y - k3 * x * y + km3 * x * z,
   k3 * x * y - km3 * x * z)

/-- Mass-action ODE right-hand side for GAC Example (b) (L1605-L1620). -/
def gacExBRHS (k1 k2 k3 k4 k5 x y z : ℝ) : ℝ × ℝ × ℝ :=
  (-k1 * x + 2 * k2 * y - k3 * x ^ 2,
   k1 * x - k2 * y - k4 * x * y + k5 * x * z,
   k4 * x * y - k5 * x * z)

/-- Horn-Jackson free-energy Lyapunov dissipation rate dV/dt for GAC Example (b)
    with complex-balanced equilibrium (xs, ys, zs). -/
noncomputable def gacExBLyapunovDeriv (k1 k2 k3 k4 k5 xs ys zs x y z : ℝ) : ℝ :=
  let rhs := gacExBRHS k1 k2 k3 k4 k5 x y z
  Real.log (x / xs) * rhs.1 + Real.log (y / ys) * rhs.2.1 + Real.log (z / zs) * rhs.2.2

/-- Statement 1: Weakly reversible networks are endotactic (Lemma 4.2, L804-L809),
    every endotactic network is lower-endotactic (L1277), and formal audit of
    the L688 collinear-segment erratum and L808 strict-interior erratum. -/
def StatementEndotacticWeaklyReversibleAndCollinearAudit : Prop :=
  (∀ R : List Reaction2D, IsWeaklyReversible R → IsEndotactic R) ∧
  (∀ R : List Reaction2D, IsEndotactic R → IsLowerEndotactic R) ∧
  (IsEndotactic collinearEndotacticNet ∧
    ¬ (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (2 : ℝ) = (1 - t) * 0 + t * 1)) ∧
  (IsWeaklyReversible parallelWRNet ∧ IsEndotactic parallelWRNet ∧
    dot2 (⟨(0, 0), (0, 1)⟩ : Reaction2D).vec (1, 0) = 0)

/-- Statement 2: Exact dominant-monomial Lemma 5.1 (L1111-L1129), Theorem 5.2 boundary
    inward-drift inequality (L1161-L1185), and formal counterexample + repair of
    published errata L1090 (vertex A_1 exponent s_{0.5} vs r_{0.5}) and L1138-L1144
    (incomplete minimization of delta over V U {+-i, +-j}). -/
def StatementDominantMonomialAndPolygonErrataAudit : Prop :=
  (∀ (R : List Reaction2D) (r0 : Reaction2D) (v c : ℝ × ℝ) (eta : ℝ)
      (kappa : Reaction2D → ℝ) (pred : Reaction2D → Bool),
    r0 ∈ R → pred r0 = false →
    0 < eta → eta < 1 →
    0 < c.1 → 0 < c.2 →
    0 < dot2 r0.vec v →
    (∀ r ∈ R, eta < kappa r ∧ kappa r < 1 / eta) →
    (∀ r ∈ R.filter pred, mon2 c r.src < lemma51Delta R r0 v eta * mon2 c r0.src) →
    0 < lemma51Delta R r0 v eta ∧ lemma51Delta R r0 v eta < 1 ∧
    0 < kappa r0 * mon2 c r0.src * dot2 r0.vec v +
      ((R.filter pred).map (fun r => kappa r * mon2 c r.src * dot2 r.vec v)).sum) ∧
  (∀ (R : List Reaction2D) (r0 : Reaction2D) (v c : ℝ × ℝ) (eta : ℝ)
      (kappa : Reaction2D → ℝ),
    R.Nodup → PassesSweep R v → r0 ∈ R → isEssential2 r0 v →
    (∀ r ∈ R, isEssential2 r v → dot2 r0.src v ≤ dot2 r.src v) →
    0 < eta → eta < 1 → 0 < c.1 → 0 < c.2 →
    (∀ r ∈ R, eta < kappa r ∧ kappa r < 1 / eta) →
    (∀ r ∈ R, isEssential2 r v → dot2 r0.src v < dot2 r.src v →
      mon2 c r.src < lemma51Delta R r0 v eta * mon2 c r0.src) →
    0 < driftDot R kappa c v) ∧
  (∀ s05 xi alpha : ℝ, s05 < 0 → 0 < alpha → alpha < xi → xi < 1 →
    1 < alpha ^ s05 ∧ xi < alpha ^ s05) ∧
  (∀ r05 xi : ℝ, 0 < r05 → 0 < xi → xi < 1 →
    ∃ alpha0 : ℝ, 0 < alpha0 ∧
      ∀ alpha : ℝ, 0 < alpha → alpha < alpha0 → 0 < alpha ∧ alpha < xi ∧ alpha ^ r05 < xi) ∧
  (IsEndotactic diagErratumNet ∧
    reactionNormSum diagErratumNet = 4 ∧
    lemma51Delta diagErratumNet ⟨(0, 0), (1, 0)⟩ (1, 0) (1 / 2) = 1 / 16 ∧
    lemma51Delta diagErratumNet ⟨(0, 0), (1, 0)⟩ (1, 10) (1 / 2) < 1 / 16 ∧
    let cBad : ℝ × ℝ := (1 / 10, 1 / 20)
    let kBad : Reaction2D → ℝ := fun r =>
      if r.src = (0, 0) then 3 / 5 else if r.src = (0, 1) then 9 / 5 else 1
    (∀ r ∈ diagErratumNet, (1 / 2 : ℝ) < kBad r ∧ kBad r < 2) ∧
    (∀ r ∈ diagErratumNet, r.src ≠ (0, 0) →
      mon2 cBad r.src < (1 / 16 : ℝ) * mon2 cBad (0, 0)) ∧
    driftDot diagErratumNet kBad cBad (1, 10) < -(1 / 4 : ℝ))

/-- Statement 3: Real-exponent monomial domination across Regions I, II, III of Theorem 5.2
    (L1190-L1266) and Theorem 5.4 permanence subgradient convex-combination lower bound
    and finite-time entry contradiction (L1284-L1314). -/
def StatementMonomialDominationAndPermanenceLyapunov : Prop :=
  (∀ delta delta' x y m0 n0 m n rNext : ℝ,
    0 < delta → delta < 1 → 0 < delta' →
    0 < x → x < 1 → 0 < y →
    n < n0 → rNext ≤ (m - m0) / (n0 - n) →
    delta' ≤ delta ^ (1 / (n0 - n)) →
    (1 / delta') * x ^ rNext < y →
    mon2 (x, y) (m, n) < delta * mon2 (x, y) (m0, n0)) ∧
  (∀ delta delta' xi x y m0 n0 m n : ℝ,
    0 < delta → delta < 1 → 0 < delta' →
    0 < x → x < xi → 0 < y → y < xi → xi < 1 →
    ((m0 < m ∧ n0 < n ∧ delta' ≤ delta ^ (1 / (n - n0)) ∧
        y < delta' * x ^ ((m - m0) / (n0 - n))) ∨
     (m = m0 ∧ n0 < n ∧ xi < delta ^ (1 / (n - n0))) ∨
     (m0 < m ∧ n = n0 ∧ xi < delta ^ (1 / (m - m0)))) →
    mon2 (x, y) (m, n) < delta * mon2 (x, y) (m0, n0)) ∧
  (∀ delta delta' x y m0 n0 m n rPrev : ℝ,
    0 < delta → delta < 1 → 0 < delta' →
    0 < x → x < 1 → 0 < y →
    n0 < n → (m - m0) / (n0 - n) ≤ rPrev →
    delta' ≤ delta ^ (1 / (n - n0)) →
    y < delta' * x ^ rPrev →
    mon2 (x, y) (m, n) < delta * mon2 (x, y) (m0, n0)) ∧
  (∀ g1 g2 v : ℝ × ℝ, ∀ zeta a : ℝ,
    zeta < dot2 g1 v → zeta < dot2 g2 v → 0 ≤ a → a ≤ 1 →
    zeta < dot2 (a * g1.1 + (1 - a) * g2.1, a * g1.2 + (1 - a) * g2.2) v) ∧
  (∀ phi : ℝ → ℝ, ∀ alpha1 alpha0 zeta : ℝ,
    alpha1 < alpha0 → 0 < zeta →
    alpha1 ≤ phi 0 → phi 0 ≤ alpha0 →
    (∀ t : ℝ, 0 < t → ∃ s : ℝ, zeta ≤ s ∧ phi t - phi 0 = s * t) →
    ∃ t : ℝ, 0 < t ∧ alpha0 < phi t)

/-- Statement 4: Section 7 biomedical/biochemical networks — Thomas uricase inhibition model
    (L1486-L1494), Savageau power-law S-system with exact positive equilibrium (L1508-L1522),
    and Lotka-Volterra non-endotacticity + kappa-variable Hamiltonian pumping (L1594-L1599). -/
def StatementBiomedicalNetworksThomasSSystemAndLotkaVolterra : Prop :=
  (IsEndotactic thomasNet ∧ ¬ IsWeaklyReversible thomasNet) ∧
  (∀ a b alpha rho K U u v : ℝ,
    0 < a → 0 < b → 0 < alpha → 0 < rho → 0 < K → 0 < U →
    0 ≤ u → u ≤ U → 0 ≤ v →
    rho / (1 + U + K * U ^ 2) ≤ thomasRate rho K u ∧ thomasRate rho K u ≤ rho ∧
    (a ≤ u → (thomasRHS a b alpha rho K u v).1 ≤ 0) ∧
    (b ≤ v → (thomasRHS a b alpha rho K u v).2 ≤ 0)) ∧
  (IsEndotactic sSystemNet ∧
    let yStar : ℝ := (2 / Real.sqrt 5) ^ (5 / 14 : ℝ)
    let xStar : ℝ := 2 * (2 / Real.sqrt 5) ^ (1 / 4 : ℝ)
    0 < xStar ∧ 0 < yStar ∧ sSystemRHS xStar yStar = (0, 0)) ∧
  (¬ IsLowerEndotactic lotkaVolterraNet ∧ ¬ IsEndotactic lotkaVolterraNet) ∧
  (∀ x y k1 k2 k3 : ℝ, 0 < x → 0 < y →
    (1 - 1 / x) * (k1 * x - k2 * x * y) + (1 - 1 / y) * (k2 * x * y - k3 * y) =
      (k1 - k2) * (x - 1) + (k2 - k3) * (y - 1)) ∧
  (∀ eta x y : ℝ, 0 < eta → eta < 1 → 0 < x → 0 < y → (x, y) ≠ (1, 1) →
    let dk := (1 - eta) / 2
    let k1 := if 1 ≤ x then 1 + dk else 1 - dk
    let k3 := if 1 ≤ y then 1 - dk else 1 + dk
    eta < k1 ∧ k1 < 1 / eta ∧ eta < k3 ∧ k3 < 1 / eta ∧
    (1 - 1 / x) * (k1 * x - x * y) + (1 - 1 / y) * (x * y - k3 * y) =
      dk * (|x - 1| + |y - 1|) ∧
    0 < dk * (|x - 1| + |y - 1|))

/-- Statement 5: Theorem 6.1 (3-species Global Attractor Conjecture, L1345-L1480) projection
    preservation, projected rate bounds (eq. (21), L1375, L1479), active-projection trichotomy,
    and Section 7.4 GAC Examples (a) and (b) (deficiency 0, codimension-2 z-axis boundary
    equilibria, exact complex-balanced positive equilibria, and strict Lyapunov dissipation). -/
def StatementThreeSpeciesGACProjectionAndExamples : Prop :=
  (∀ R : List Reaction3D, IsWeaklyReversible3D R →
    IsWeaklyReversible (R.map projXY) ∧ IsEndotactic (R.map projXY)) ∧
  (∀ eps kMin k z : ℝ, ∀ sMax p : ℕ,
    0 < eps → eps < 1 → 0 < kMin → kMin ≤ 1 →
    1 ≤ sMax → p ≤ sMax →
    kMin ≤ k → k ≤ 1 / kMin → eps < z → z < 1 / eps →
    let eta := kMin * eps ^ sMax
    0 < eta ∧ eta < 1 ∧ eta < k * z ^ p ∧ k * z ^ p < 1 / eta) ∧
  (∀ eps x y z : ℝ, 3 * eps < x + y + z → eps < x ∨ eps < y ∨ eps < z) ∧
  (∀ u v w : ℝ,
    ∃ c1 c2 c3 : ℝ,
      c1 * (-1) + c2 * 1 + c3 * 0 = u ∧
      c1 * 1 + c2 * 0 + c3 * (-1) = v ∧
      c1 * 0 + c2 * 0 + c3 * 1 = w) ∧
  (∀ k1 km1 k2 km2 k3 km3 : ℝ,
    0 < k1 → 0 < km1 → 0 < k2 → 0 < km2 → 0 < k3 → 0 < km3 →
    let xs := k2 / km2
    let ys := (k1 / km1) * xs
    let zs := (k3 / km3) * ys
    0 < xs ∧ 0 < ys ∧ 0 < zs ∧
    gacExARHS k1 km1 k2 km2 k3 km3 xs ys zs = (0, 0, 0) ∧
    (∀ z : ℝ, gacExARHS k1 km1 k2 km2 k3 km3 0 0 z = (0, 0, 0))) ∧
  (IsWeaklyReversible3D gacExBNet3D ∧
    (⟨(0, 1, 0), (1, 0, 0)⟩ : Reaction3D) ∉ gacExBNet3D) ∧
  (∀ k1 k2 k3 k4 k5 : ℝ,
    0 < k1 → 0 < k2 → 0 < k3 → 0 < k4 → 0 < k5 →
    let xs := k1 / k3
    let ys := k1 ^ 2 / (k2 * k3)
    let zs := k4 * k1 ^ 2 / (k5 * k2 * k3)
    0 < xs ∧ 0 < ys ∧ 0 < zs ∧
    gacExBRHS k1 k2 k3 k4 k5 xs ys zs = (0, 0, 0) ∧
    (∀ z : ℝ, gacExBRHS k1 k2 k3 k4 k5 0 0 z = (0, 0, 0)) ∧
    (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      gacExBLyapunovDeriv k1 k2 k3 k4 k5 xs ys zs x y z ≤ 0 ∧
      (gacExBLyapunovDeriv k1 k2 k3 k4 k5 xs ys zs x y z = 0 ↔
        x = xs ∧ y = ys ∧ z = zs)))

theorem nonvacuous :
    ∃ a b alpha rho K : ℝ,
      0 < a ∧ 0 < b ∧ 0 < alpha ∧ 0 < rho ∧ 0 < K ∧
      thomasRate rho K 1 = rho / (2 + K) := by
  refine ⟨1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold thomasRate
  norm_num

end BioProblems.MassActionPowerLawPersistence
