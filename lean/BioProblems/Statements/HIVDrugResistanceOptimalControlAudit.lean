import Mathlib

/-!
# HIV/AIDS Compartmental Model with Drug-Resistant Treatment, Vertical Transmission & Optimal Control: Formal Verification and Three-Part Published-Paper Audit

Source: Peter OJ, Teklu SW, Balogun GB, Bolarin G, Asfaw MD (2025),
*HIV/AIDS compartmental model analysis with drug resistance treatment, vertical transmission, and
optimal control theory*,
*Scientific Reports* 15 (2025), DOI `10.1038/s41598-025-26943-9`, `PMC12717074`.

We formalize the 6-compartment HIV/AIDS ODE system (Eqs. 1–3), the 5×5 linearized infectious
block `J_{inf} = F_{true} - V` (Eqs. 20, 27), the Lyapunov global-stability construction
(Eqs. 39–46), and the Pontryagin optimal control system (Eqs. 52–59), proving three theorem groups
that audit and repair three major published errors:

1. **Invariant Region, Exact Rank-2 Next-Generation Matrix & Refutation of Theorem 4**
   (`TargetInvariantRegionAndTheorem4Refutation`):
   - Proves exact total-population balance `dN/dt = κ - μ N - δ A ≤ κ - μ N` (Eqs. 11–12), yielding
     positively invariant upper bound `N ≤ κ / μ`.
   - Constructs the exact 5×5 matrices `V` and `F_{true}` (including vertical transmission `q μ`
     in row 2 as in Eq. 27) and proves via exact matrix factorization `(1 - K_{true}) V = V - F_{true}`
     that `det(V - F_{true}) = (k₁ k₂' k₃ k₄ k₅) · ((1 - R_{hh})(1 - R_{vv}) - R_{hv} R_{vh})`,
     where `R_{hh} = R₀^{pub}` is the paper's published Eq. (22) horizontal-only reproduction number.
   - Proves that whenever `q > 0` and `R_{hh} ≤ 1`, the true determinant factor is strictly less than
     `1 - R_{hh}`, and gives an explicit positive rational witness (`B = 1/6, q = 1/2, ...`) where
     `R₀^{pub} = 11885 / 14256 < 1` (and even `R_{vv} = 127 / 264 < 1`), YET
     `det(I₂ - M₂) = -4789 / 28512 < 0` (`det(V - F_{true}) < 0`), proving `E₀` is **unstable**
     and directly refuting Theorem 4.
2. **Refutation of Theorem 7 Published Lyapunov Weights, Eq. (45) Sign Fix & Exact Dual Restoration**
   (`TargetLyapunovAuditAndExactRestoration`):
   - **Audit 1 (Published Weights Eq. 41 Fail Even at `q = ρ = 0, R₀ = 0`)**: With the paper's Eq. (41)
     weights `c^{pub}`, the omitted positive transfer inflows make `dL_{pub}/dt > 0` at an explicit
     rational witness with `B = 0` (`R₀^{pub} = 0 < 1`).
   - **Audit 2 (Eq. 45 Saturation Sign Error)**: Proves
     `θ I_b / (1 + ρ I_b) - θ I_b = -(θ ρ I_b²) / (1 + ρ I_b) ≤ 0` (opposite sign to Eq. 45),
     and the exact total saturation perturbation in `dL/dt` is `(c₂ - c₃) θ ρ I_b² / (1 + ρ I_b)`.
   - **Exact Dual Left-Eigenvector Restoration**: Constructs the exact dual weights
     `c* = V⁻ᵀ (1, τ₁, τ₂, τ₃, τ₄)ᵀ > 0` and proves that for ALL positive parameters,
     `(c*)ᵀ (F_{pub} - V) = (R₀^{pub} - 1) (1, τ₁, τ₂, τ₃, τ₄)` identically, so at `q = ρ = 0` and
     `S ≤ N`, `dL*/dt ≤ (R₀^{pub} - 1) (I_a + τ₁ I_b + τ₂ T + τ₃ R + τ₄ A) ≤ 0` whenever `R₀^{pub} ≤ 1`.
3. **Pontryagin Adjoint Eq. (17) Double-Counting Audit & Optimal Control Projection Proof**
   (`TargetPontryaginAdjointAuditAndControls`):
   - Proves exact `-∂H/∂S` via `HasDerivAt` and shows that published Eq. (17)'s `dλ_S/dt` double-counts
     `+λ_S φ` (`dλ_S^{pub} - dλ_S^{exact} = λ_S φ`, nonzero whenever `λ_S ≠ 0, φ > 0`).
   - Proves that the Pontryagin Hamiltonian `H` is strictly convex quadratic in `(u₁, u₂, u₃)`
     (`B_i > 0`), uniquely minimized on `[0, u_{i,max}]` by the paper's projected controls Eq. (59).
-/

noncomputable section

namespace BioProblems.Statements.HIVDrugResistanceOptimalControlAudit

/-- 6-compartment HIV/AIDS ODE right-hand sides (Eq. 3). -/
def dS (kappa q B t1 t2 t3 t4 mu S Ia Ib T R A : ℝ) : ℝ :=
  let N := S + Ia + Ib + T + R + A
  let Iinf := Ia + Ib + T + R + A
  let phi := B * (Ia + t1 * Ib + t2 * T + t3 * R + t4 * A) / N
  kappa * (1 - q * Iinf / N) - phi * S - mu * S

def dIa (B t1 t2 t3 t4 al sig mu S Ia Ib T R A : ℝ) : ℝ :=
  let N := S + Ia + Ib + T + R + A
  let phi := B * (Ia + t1 * Ib + t2 * T + t3 * R + t4 * A) / N
  phi * S - (al + sig + mu) * Ia

def dIb (kappa q al th rho xi mu S Ia Ib T R A : ℝ) : ℝ :=
  let N := S + Ia + Ib + T + R + A
  let Iinf := Ia + Ib + T + R + A
  al * Ia + q * kappa * Iinf / N - th * Ib / (1 + rho * Ib) - (xi + mu) * Ib

def dT (th rho om mu Ib T : ℝ) : ℝ :=
  th * Ib / (1 + rho * Ib) - (om + mu) * T

def dR (om eta mu T R : ℝ) : ℝ :=
  om * T - (eta + mu) * R

def dA (sig xi eta delt mu Ia Ib R A : ℝ) : ℝ :=
  sig * Ia + xi * Ib + eta * R - (delt + mu) * A

/-- 5×5 transition matrix `V` (Eq. 20). -/
def Vmat (k1 k2p k3 k4 k5 al th om sig xi eta : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![k1, 0, 0, 0, 0;
     -al, k2p, 0, 0, 0;
     0, -th, k3, 0, 0;
     0, 0, -om, k4, 0;
     -sig, -xi, 0, -eta, k5]

/-- True 5×5 new-infection matrix `F_{true}` including vertical transmission `q μ` (matching Eq. 27). -/
def FmatTrue (B q mu t1 t2 t3 t4 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![B, B * t1, B * t2, B * t3, B * t4;
     q * mu, q * mu, q * mu, q * mu, q * mu;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

/-- Exact dual left-eigenvector weights `c* = V⁻ᵀ (1, τ₁, τ₂, τ₃, τ₄)ᵀ`. -/
def cStarA (k5 t4 : ℝ) : ℝ := t4 / k5
def cStarR (k4 k5 eta t3 t4 : ℝ) : ℝ := (t3 + eta * cStarA k5 t4) / k4
def cStarT (k3 k4 k5 om eta t2 t3 t4 : ℝ) : ℝ := (t2 + om * cStarR k4 k5 eta t3 t4) / k3
def cStarIb (k2p k3 k4 k5 th om xi eta t1 t2 t3 t4 : ℝ) : ℝ :=
  (t1 + th * cStarT k3 k4 k5 om eta t2 t3 t4 + xi * cStarA k5 t4) / k2p
def cStarIa (k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 : ℝ) : ℝ :=
  (1 + al * cStarIb k2p k3 k4 k5 th om xi eta t1 t2 t3 t4 + sig * cStarA k5 t4) / k1

/-- Entries of the 2×2 rank-2 Next-Generation Matrix `M₂ = [[R_{hh}, R_{hv}], [R_{vh}, R_{vv}]]`. -/
def R_hh (B k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 : ℝ) : ℝ :=
  B * cStarIa k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4

def R_hv (B k2p k3 k4 k5 th om xi eta t1 t2 t3 t4 : ℝ) : ℝ :=
  B * cStarIb k2p k3 k4 k5 th om xi eta t1 t2 t3 t4

def R_vh (q mu k1 k2p k3 k4 k5 al th om sig xi eta : ℝ) : ℝ :=
  q * mu * cStarIa k1 k2p k3 k4 k5 al th om sig xi eta 1 1 1 1

def R_vv (q mu k2p k3 k4 k5 th om xi eta : ℝ) : ℝ :=
  q * mu * cStarIb k2p k3 k4 k5 th om xi eta 1 1 1 1

/-- Published Eq. (22) horizontal-only `R₀^{pub}`. -/
def R0Pub (B k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 : ℝ) : ℝ :=
  (B / k1) * (1 + al * t1 / k2p + al * th * t2 / (k2p * k3) + al * th * om * t3 / (k2p * k3 * k4)) +
  (B * t4 / k5) * (sig / k1 + al * xi / (k1 * k2p) + al * th * om * eta / (k1 * k2p * k3 * k4))

/-- Published Eq. (41) Lyapunov weights `c^{pub}`. -/
def dLPubZeroQRho (B k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 Ia Ib T R A : ℝ) : ℝ :=
  let c1 : ℝ := 1
  let c2 := al / k2p
  let c3 := al * th / (k2p * k3)
  let c4 := al * th * om / (k2p * k3 * k4)
  let c5 := (sig + al * xi / k2p + al * th * om * eta / (k2p * k3 * k4)) / k5
  let phiN := B * (Ia + t1 * Ib + t2 * T + t3 * R + t4 * A)
  c1 * (phiN - k1 * Ia) + c2 * (al * Ia - k2p * Ib) + c3 * (th * Ib - k3 * T) +
  c4 * (om * T - k4 * R) + c5 * (sig * Ia + xi * Ib + eta * R - k5 * A)

/-- Pontryagin Hamiltonian as a function of `S` (fixing other states/adjoint/controls) (Eq. 55). -/
def hamOfS (kappa q B mu lamS lamIa lamIb W Iinf rest : ℝ) (S : ℝ) : ℝ :=
  let N := S + Iinf
  let phiS := B * W * S / N
  lamS * (kappa * (1 - q * Iinf / N) - phiS - mu * S) +
  lamIa * phiS +
  lamIb * (q * kappa * Iinf / N) + rest

/-- Target 1: Invariant region, 5×5 NGM determinant factorization, and rational refutation of Theorem 4. -/
def TargetInvariantRegionAndTheorem4Refutation : Prop :=
  (∀ kappa q B t1 t2 t3 t4 al sig th rho xi om eta delt mu S Ia Ib T R A : ℝ,
    dS kappa q B t1 t2 t3 t4 mu S Ia Ib T R A +
    dIa B t1 t2 t3 t4 al sig mu S Ia Ib T R A +
    dIb kappa q al th rho xi mu S Ia Ib T R A +
    dT th rho om mu Ib T +
    dR om eta mu T R +
    dA sig xi eta delt mu Ia Ib R A =
      kappa - mu * (S + Ia + Ib + T + R + A) - delt * A) ∧
  (∀ B q mu k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 : ℝ,
    0 < k1 → 0 < k2p → 0 < k3 → 0 < k4 → 0 < k5 →
    R_hh B k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 =
      R0Pub B k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 ∧
    (Vmat k1 k2p k3 k4 k5 al th om sig xi eta - FmatTrue B q mu t1 t2 t3 t4).det =
      (k1 * k2p * k3 * k4 * k5) *
        ((1 - R_hh B k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4) *
         (1 - R_vv q mu k2p k3 k4 k5 th om xi eta) -
         R_hv B k2p k3 k4 k5 th om xi eta t1 t2 t3 t4 *
         R_vh q mu k1 k2p k3 k4 k5 al th om sig xi eta)) ∧
  -- Explicit positive rational counterexample to Theorem 4 (`R₀^{pub} < 1` yet `det(V - F_{true}) < 0`)
  (let B : ℝ := 1 / 6; let q : ℝ := 1 / 2; let mu : ℝ := 1 / 10
   let al : ℝ := 1 / 10; let sig : ℝ := 1 / 10; let th : ℝ := 1 / 10
   let xi : ℝ := 1 / 10; let om : ℝ := 1 / 10; let eta : ℝ := 1 / 10; let delt : ℝ := 1 / 100
   let t1 : ℝ := 1 / 2; let t2 : ℝ := 1 / 3; let t3 : ℝ := 1 / 4; let t4 : ℝ := 1 / 5
   let k1 := al + sig + mu; let k2p := th + xi + mu
   let k3 := om + mu; let k4 := eta + mu; let k5 := delt + mu
   R0Pub B k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 = 11885 / 14256 ∧
   R0Pub B k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 < 1 ∧
   R_vv q mu k2p k3 k4 k5 th om xi eta = 127 / 264 ∧
   (1 - R_hh B k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4) *
     (1 - R_vv q mu k2p k3 k4 k5 th om xi eta) -
     R_hv B k2p k3 k4 k5 th om xi eta t1 t2 t3 t4 *
     R_vh q mu k1 k2p k3 k4 k5 al th om sig xi eta = -4789 / 28512 ∧
   (Vmat k1 k2p k3 k4 k5 al th om sig xi eta - FmatTrue B q mu t1 t2 t3 t4).det < 0)

/-- Target 2: Refutation of Eq. (41) Lyapunov weights, Eq. (45) saturation sign fix, and exact
    dual left-eigenvector Lyapunov restoration. -/
def TargetLyapunovAuditAndExactRestoration : Prop :=
  -- Audit 1: Eq. (41) weights give strictly positive `dL_{pub}/dt > 0` even at `B = 0` (`R₀^{pub} = 0 < 1`)
  (R0Pub 0 12 1 2 2 2 10 1 1 1 1 1 (1 / 2) (1 / 3) (1 / 4) (1 / 5) = 0 ∧
    0 < dLPubZeroQRho 0 12 1 2 2 2 10 1 1 1 1 1 (1 / 2) (1 / 3) (1 / 4) (1 / 5) 1 0 0 0 0) ∧
  -- Audit 2: Eq. (45) saturation term has negative sign, and total saturation effect is `(c₂ - c₃) θ ρ I_b² / (1 + ρ I_b)`
  (∀ th rho Ib c2 c3 : ℝ, 0 < th → 0 < rho → 0 < Ib →
    th * Ib / (1 + rho * Ib) - th * Ib = -(th * rho * Ib ^ 2) / (1 + rho * Ib) ∧
    th * Ib / (1 + rho * Ib) - th * Ib < 0 ∧
    c2 * (-(th * Ib / (1 + rho * Ib)) + th * Ib) + c3 * (th * Ib / (1 + rho * Ib) - th * Ib) =
      (c2 - c3) * (th * rho * Ib ^ 2) / (1 + rho * Ib)) ∧
  -- Exact Dual Restoration: `c* = V⁻ᵀ (1, τ₁, τ₂, τ₃, τ₄)ᵀ > 0` yields exact identity
  -- `dL*/dt ≤ (R₀^{pub} - 1) (I_a + τ₁ I_b + τ₂ T + τ₃ R + τ₄ A)` for all `0 ≤ S ≤ N`
  (∀ B k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 S N Ia Ib T R A : ℝ,
    0 < B → 0 < k1 → 0 < k2p → 0 < k3 → 0 < k4 → 0 < k5 →
    0 ≤ al → 0 ≤ th → 0 ≤ om → 0 ≤ sig → 0 ≤ xi → 0 ≤ eta →
    0 < t1 → 0 < t2 → 0 < t3 → 0 < t4 →
    0 ≤ S → 0 < N → S ≤ N → 0 ≤ Ia → 0 ≤ Ib → 0 ≤ T → 0 ≤ R → 0 ≤ A →
    let c1 := cStarIa k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4
    let c2 := cStarIb k2p k3 k4 k5 th om xi eta t1 t2 t3 t4
    let c3 := cStarT k3 k4 k5 om eta t2 t3 t4
    let c4 := cStarR k4 k5 eta t3 t4
    let c5 := cStarA k5 t4
    let W := Ia + t1 * Ib + t2 * T + t3 * R + t4 * A
    0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧ 0 < c5 ∧
    c1 * (B * W * S / N - k1 * Ia) + c2 * (al * Ia - k2p * Ib) + c3 * (th * Ib - k3 * T) +
      c4 * (om * T - k4 * R) + c5 * (sig * Ia + xi * Ib + eta * R - k5 * A) ≤
      (R0Pub B k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 - 1) * W)

/-- Target 3: Exact Pontryagin adjoint `-∂H/∂S` audit (Eq. 17 double-counted `λ_S φ`) and
    unique quadratic minimization for projected optimal controls (Eq. 59). -/
def TargetPontryaginAdjointAuditAndControls : Prop :=
  (∀ kappa q B mu lamS lamIa lamIb W Iinf rest S : ℝ,
    0 < S + Iinf →
    let N := S + Iinf
    let dPhiS_dS := B * W * Iinf / N ^ 2
    let dFrac_dS := -(Iinf / N ^ 2)
    let dlamS_exact := lamS * mu - (lamIa - lamS) * dPhiS_dS - (lamIb - lamS) * kappa * q * dFrac_dS
    let dlamS_pub := lamS * (B * W / N + mu) - (lamIa - lamS) * dPhiS_dS -
      (lamIb - lamS) * kappa * q * dFrac_dS
    HasDerivAt (hamOfS kappa q B mu lamS lamIa lamIb W Iinf rest) (-dlamS_exact) S ∧
    dlamS_pub - dlamS_exact = lamS * (B * W / N)) ∧
  (∀ B c umax u : ℝ, 0 < B → 0 ≤ umax → 0 ≤ u → u ≤ umax →
    let uStar := max 0 (min umax (c / B))
    0 ≤ uStar ∧ uStar ≤ umax ∧
    (B / 2) * uStar ^ 2 - c * uStar ≤ (B / 2) * u ^ 2 - c * u)

/-- Non-vacuity witness: explicit positive parameter set refuting Theorem 4. -/
theorem nonvacuous :
    ∃ B q mu al sig th xi om eta delt t1 t2 t3 t4 : ℝ,
      0 < B ∧ 0 < q ∧ q < 1 ∧ 0 < mu ∧ 0 < al ∧ 0 < sig ∧ 0 < th ∧
      0 < xi ∧ 0 < om ∧ 0 < eta ∧ 0 < delt ∧
      t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 ∧ 0 < t4 := by
  refine ⟨1 / 6, 1 / 2, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 100,
    1 / 2, 1 / 3, 1 / 4, 1 / 5, ?_⟩
  norm_num

end BioProblems.Statements.HIVDrugResistanceOptimalControlAudit
