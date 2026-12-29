import Mathlib

/-!
# Dynamics and Stochastic Resonance in a Mathematical Model of Bistable Phosphorylation and Nuclear Size Control

Formal specification for Bai, Touboul, and Fai (2026),
arXiv:2603.25518 (math.DS, q-bio.CB).
Encodes the 7-ODE bistable phosphorylation and nucleocytoplasmic volume-growth model
(Eq. odeexp2, L221-L229), exact cytoplasm and nucleus protein-density invariant manifolds
(L172, L176, L221-L225), exact quotient-rule N/C ratio ODE and steady-state formula
(L186, L226-L228), exact range and midpoint matching of piecewise-linear f_sca1 (L209)
and smooth Hill f_sca2 (L213), bistable phosphorylation propensity bounds and fast-QSSA
fraction (L202, L247), and the 2D cargo-sum conservation and positive cytoplasmic growth
criterion (L221-L222, L228).
-/

namespace BioProblems.BistablePhosphorylationStochasticResonance

/-- Model kinetic and osmotic scaling parameters (L172-L231). -/
structure NCParams where
  kvn : ℝ
  kvcy : ℝ
  knt : ℝ
  Acyto : ℝ
  An : ℝ
  Kc : ℝ
  tau : ℝ
  hkvn : 0 < kvn
  hkvcy : 0 < kvcy
  hknt : 0 < knt
  hAcyto : 0 < Acyto
  hAn : 0 < An
  hKc : 0 < Kc
  htau : 0 < tau

/-- Piecewise-linear scaling function f_sca1 (Eq. fsca1, L209). -/
noncomputable def fSca1 (cnop Kc : ℝ) : ℝ :=
  Kc * max (1 / 8) (5 / 4 - 4 * cnop / Kc)

/-- Smooth Hill scaling function f_sca2 (Eq. fsca2, L213). -/
noncomputable def fSca2 (cnop Kc : ℝ) (m : ℕ) : ℝ :=
  Kc * (5 / 4 - (9 / 8) * ((cnop / Kc) ^ m / ((cnop / Kc) ^ m + (9 / 64) ^ m)))

/-- Bistable phosphorylation propensity f_p (Eq. fp, L202). -/
noncomputable def propFp (cno cnop fsca tau : ℝ) (m : ℕ) : ℝ :=
  (1 / tau) * ((cno + cnop) ^ (m + 1) / ((cno + cnop) ^ m + fsca ^ m))

/-- Dephosphorylation propensity f_dp (Eq. fdp, L205). -/
noncomputable def propFdp (cnop tau : ℝ) : ℝ :=
  (1 / tau) * cnop

/-- Fast-phosphorylation quasi-steady fraction (L247). -/
noncomputable def qssaFraction (cno cnop fsca : ℝ) (m : ℕ) : ℝ :=
  (cno + cnop) ^ m / ((cno + cnop) ^ m + fsca ^ m)

/-- Right-hand sides of the 7-ODE system Eq. (odeexp2) (L221-L228). -/
def rhsCno (p : NCParams) (cno cnop fp fdp : ℝ) : ℝ :=
  p.kvn - fp + fdp - cno * p.Acyto * (p.kvn + p.kvcy - p.knt * cnop)

def rhsCnop (p : NCParams) (cnop fp fdp : ℝ) : ℝ :=
  fp - fdp - p.knt * cnop - cnop * p.Acyto * (p.kvn + p.kvcy - p.knt * cnop)

noncomputable def rhsCni (p : NCParams) (cnop cni phiNC : ℝ) : ℝ :=
  (1 / phiNC) * p.knt * cnop * (1 - p.An * cni)

def rhsCcy (p : NCParams) (cnop ccy : ℝ) : ℝ :=
  p.kvcy - ccy * p.Acyto * (p.kvn + p.kvcy - p.knt * cnop)

def rhsPhiNC (p : NCParams) (cnop phiNC : ℝ) : ℝ :=
  p.An * p.knt * cnop - p.Acyto * (p.kvn + p.kvcy - p.knt * cnop) * phiNC

/-- Statement 1: Exact cytoplasm and nucleus density invariant manifolds (L172, L176, L221-L225). -/
def StatementDensityInvariantManifolds : Prop :=
  ∀ (p : NCParams) (cno cnop ccy cni phiNC fp fdp : ℝ),
    rhsCno p cno cnop fp fdp + rhsCnop p cnop fp fdp + rhsCcy p cnop ccy =
      (p.kvn + p.kvcy - p.knt * cnop) * (1 - p.Acyto * (cno + cnop + ccy)) ∧
    (p.Acyto * (cno + cnop + ccy) = 1 →
      rhsCno p cno cnop fp fdp + rhsCnop p cnop fp fdp + rhsCcy p cnop ccy = 0) ∧
    (p.An * cni = 1 → rhsCni p cnop cni phiNC = 0)

/-- Statement 2: Exact quotient-rule derivation of dPhi_NCyto/dt from (dV_n/dt, dV_cyto/dt)
    and unique positive steady-state N/C ratio (L186, L226-L228). -/
def StatementNCRatioQuotientAndSteadyState : Prop :=
  (∀ (p : NCParams) (cnop Vn Vcyto : ℝ), Vcyto ≠ 0 →
    let dVn := p.An * p.knt * cnop * Vcyto
    let dVcyto := p.Acyto * (p.kvn + p.kvcy - p.knt * cnop) * Vcyto
    (dVn * Vcyto - Vn * dVcyto) / Vcyto ^ 2 = rhsPhiNC p cnop (Vn / Vcyto)) ∧
  (∀ (p : NCParams) (cnop phiNC : ℝ),
    0 < cnop → p.knt * cnop < p.kvn + p.kvcy →
    let phiStar := (p.An * p.knt * cnop) / (p.Acyto * (p.kvn + p.kvcy - p.knt * cnop))
    0 < phiStar ∧ (rhsPhiNC p cnop phiNC = 0 ↔ phiNC = phiStar))

/-- Statement 3: Exact bounds, kink location 9*Kc/32, monotonicity of f_sca1 (L209),
    and strict range plus exact midpoint matching at 9*Kc/64 of smooth Hill f_sca2 (L213). -/
def StatementScalingFunctionBounds : Prop :=
  (∀ cnop Kc : ℝ, 0 < Kc → 0 ≤ cnop →
    Kc / 8 ≤ fSca1 cnop Kc ∧
    fSca1 cnop Kc ≤ 5 * Kc / 4 ∧
    (fSca1 cnop Kc = Kc / 8 ↔ 9 * Kc / 32 ≤ cnop) ∧
    fSca1 (9 * Kc / 64) Kc = 11 * Kc / 16) ∧
  (∀ (cnop Kc : ℝ) (m : ℕ), 0 < Kc → 0 ≤ cnop → 1 ≤ m →
    Kc / 8 < fSca2 cnop Kc m ∧
    fSca2 cnop Kc m ≤ 5 * Kc / 4 ∧
    fSca2 0 Kc m = 5 * Kc / 4 ∧
    fSca2 (9 * Kc / 64) Kc m = 11 * Kc / 16)

/-- Statement 4: Bistable phosphorylation propensity bounds 0 <= f_p < (c_no + c_nop)/tau
    and exact fast-QSSA fraction equivalence f_p = f_dp <-> c_nop/(c_no+c_nop) = r_qssa (L202, L247). -/
def StatementPhosphorylationAndQSSA : Prop :=
  ∀ (cno cnop fsca tau : ℝ) (m : ℕ),
    0 ≤ cno → 0 ≤ cnop → 0 < cno + cnop → 0 < fsca → 0 < tau →
    0 < propFp cno cnop fsca tau m ∧
    propFp cno cnop fsca tau m < (cno + cnop) / tau ∧
    0 < qssaFraction cno cnop fsca m ∧
    qssaFraction cno cnop fsca m < 1 ∧
    (propFp cno cnop fsca tau m = propFdp cnop tau ↔
      cnop / (cno + cnop) = qssaFraction cno cnop fsca m)

/-- Statement 5: Exact cancellation of f_p and f_dp in the 2D cargo-sum ODE and guaranteed
    positive cytoplasmic volume growth at any physically admissible steady state (L221-L222, L228). -/
def Statement2DCargoSumAndPositiveGrowth : Prop :=
  (∀ (p : NCParams) (cno cnop fp fdp : ℝ),
    rhsCno p cno cnop fp fdp + rhsCnop p cnop fp fdp =
      p.kvn - p.knt * cnop - (cno + cnop) * p.Acyto * (p.kvn + p.kvcy - p.knt * cnop)) ∧
  (∀ (p : NCParams) (cno cnop fp fdp : ℝ),
    rhsCno p cno cnop fp fdp + rhsCnop p cnop fp fdp = 0 →
    p.Acyto * (cno + cnop) < 1 →
    0 < p.kvn + p.kvcy - p.knt * cnop)

theorem nonvacuous : ∃ p : NCParams, fSca1 (9 * p.Kc / 64) p.Kc = 11 * p.Kc / 16 := by
  refine ⟨⟨1, 1, 1 / 10, 1, 1, 1, 1 / 100, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  unfold fSca1
  norm_num

end BioProblems.BistablePhosphorylationStochasticResonance
