import Mathlib

/-!
# Niche-Controlled Proliferation of Leukemic Stem Cells: Dynamical Equivalence and Published Audit

Source: Harnisch C, Uschner F, Roeder I, Glauche I, Fassoni AC (2026),
*Niche-Controlled Proliferation of Leukemic Stem Cells: Insights from Integrative Modeling Approaches*,
*Bulletin of Mathematical Biology* (2026), DOI `10.1007/s11538-026-01786-1`, `PMC13789009`.

We formalize all three AML/HSC bone-marrow niche competition ODE models in Harnisch et al. (2026) —
the quiescence-independent Hoffmann model (Eqs. 1–2, 8–16), the quiescence-dependent Reduced Pedersen
model (Eqs. 3–7, 17–23), and the Unified Combined Proliferation model (Eqs. 25, A1–A6) — proving
their exact dynamical equivalence, global Dulac–Bendixson exclusion of oscillations, and a two-part
published-equation audit:

1. **Monoclonal Equilibria, Jacobians & Routh–Hurwitz Stability for Hoffmann and Reduced Pedersen**
   (`TargetMonoclonalEquivalenceAndStability`):
   - **Hoffmann (Eqs. 8–12)**: with `α = (p_A - d_A - c) / p_A < 1`, `E₀ = (0, 0)` is LAS for `α < 0`
     and a saddle for `α > 0`; for `0 < α < 1`, the positive equilibrium `E_C = (N_Q*, α K_A)` exists
     uniquely and satisfies `c₁ = -tr(J_C) > 0` and `c₀ = det(J_C) > 0` (LAS).
   - **Reduced Pedersen (Eqs. 17–21)**: with `α = (p_A t_{AQ} - d_A - c) / (p_A t_{AQ}) < 1`,
     `E₀ = (0, 0)` is LAS for `α < 0` and a saddle for `α > 0`; for `0 < α < 1`,
     `E_C = (α K_Q, t_{QA} α K_Q / (t_{AQ} (1 - α)))` satisfies `c₁ > 0` and `c₀ > 0` (LAS).
2. **Two-Clone Competitive Exclusion Equivalence & Published Typo Audit (Eqs. 18, 20, 29)**
   (`TargetTwoCloneCompetitiveExclusionAndAudit`):
   - In BOTH the two-clone Hoffmann model (Eqs. 1–2) and the two-clone Reduced Pedersen model
     (Eq. 27), the leukemic invasion Jacobian block `B_n` at the normal-dominance equilibrium `E_n`
     satisfies Routh–Hurwitz stability (`det B_n > 0 ∧ -tr B_n > 0`) **if and only if** `α_n > α_l`
     (establishing exact dynamical equivalence of competitive exclusion across both mechanisms).
   - **Audit 1 (Hoffmann Eqs. 18 & 20)**: The published matrix `B_n` and trace `d₁` print `(1 - α₁)`
     instead of `(1 - α_n)`, producing discrepancy
     `K_Q t_{AQ,l} t_{QA,n} (α₁ - α_n) / (α_n K_A t_{AQ,n} + (1 - α_n) K_Q t_{QA,n})`.
   - **Audit 2 (Reduced Pedersen Eq. 29)**: The published trace prints
     `d₁^{pub} = t_{QA,l} + t_{AQ,l} (1 - α_n + p_{A,n} (1 - α_l))` with `p_{A,n}` instead of `p_{A,l}`,
     producing exact discrepancy `d₁^{exact} - d₁^{pub} = t_{AQ,l} (1 - α_l) (p_{A,l} - p_{A,n})`,
     which is nonzero whenever normal and leukemic proliferation rates differ (`p_{A,l} ≠ p_{A,n}`).
3. **Unified Combined Proliferation Model: Unique Positive Equilibrium & Dulac–Bendixson Theorem**
   (`TargetUnifiedModelEquilibriumAndDulac`):
   - For Eq. (25) with `α = p_A + t_{AQ} p_Q - (d_A + c)` and `κ = t_{AQ} K_A - t_{QA} K_Q`, the
     equilibrium quadratic `u(N_A) = b₂ N_A² + b₁ N_A + b₀` (Eqs. A2–A3) satisfies
     `u(0) = α K_A² K_Q t_{QA}` and `u(K_A) = -K_A³ t_{AQ} (d_A + c) < 0`.
   - Whenever `α > 0`, regardless of the sign of `κ` (`κ > 0`, `κ = 0`, or `κ < 0`), there exists a
     **unique** positive equilibrium coordinate `N_A* ∈ (0, K_A)` solving `u(N_A*) = 0`, and its paired
     quiescent coordinate `N_Q* = t_{AQ} K_A K_Q N_A* / (t_{QA} K_A K_Q + κ N_A*)` lies in `(0, K_Q)`
     and satisfies both ODEs `Ṅ_Q = 0, Ṅ_A = 0`.
   - With Dulac multiplier `φ(N_Q, N_A) = 1 / (N_Q N_A)` (Appendix A, Eq. 40), the divergence
     `∇ · (φ X) = -p_A / (K_A N_Q) - (p_Q + 1) t_{QA} / N_A² - t_{AQ} / N_Q²` is **strictly negative**
     throughout the entire open positive quadrant `N_Q > 0, N_A > 0`, ruling out all periodic orbits.
-/

noncomputable section

namespace BioProblems.Statements.LeukemicStemCellNicheEquivalence

/-- Hoffmann monoclonal ODE (Eq. 8). -/
def fQHoff (tAQ tQA KQ KA NQ NA : ℝ) : ℝ :=
  tAQ * (1 - NQ / KQ) * NA - tQA * (1 - NA / KA) * NQ

def fAHoff (tAQ tQA KQ KA pA dA c NQ NA : ℝ) : ℝ :=
  -fQHoff tAQ tQA KQ KA NQ NA + (pA * (1 - NA / KA) - dA - c) * NA

/-- Reduced Pedersen monoclonal ODE (Eq. 17). -/
def fQPed (tAQ tQA KQ NQ NA : ℝ) : ℝ :=
  tAQ * (1 - NQ / KQ) * NA - tQA * NQ

def fAPed (tAQ tQA KQ pA dA c NQ NA : ℝ) : ℝ :=
  -fQPed tAQ tQA KQ NQ NA + pA * tQA * NQ - (dA + c) * NA

/-- Unified combined-proliferation ODE (Eq. 25). -/
def fQUni (tAQ tQA KQ KA NQ NA : ℝ) : ℝ :=
  tAQ * (1 - NQ / KQ) * NA - tQA * (1 - NA / KA) * NQ

def fAUni (tAQ tQA KQ KA pA pQ dA c NQ NA : ℝ) : ℝ :=
  -fQUni tAQ tQA KQ KA NQ NA + (pA * NA + pQ * tQA * NQ) * (1 - NA / KA) - (dA + c) * NA

/-- Unified equilibrium quadratic `u(N_A) = b₂ N_A² + b₁ N_A + b₀` (Eqs. A2–A3). -/
def uniQuad (tAQ tQA KQ KA pA pQ dA c NA : ℝ) : ℝ :=
  let al := pA + tAQ * pQ - (dA + c)
  let kap := tAQ * KA - tQA * KQ
  let b2 := -kap * pA
  let b1 := (kap * (al + pA) - KA * tAQ * (pA + tAQ * pQ)) * KA
  let b0 := al * KA ^ 2 * KQ * tQA
  b2 * NA ^ 2 + b1 * NA + b0

/-- Exact vs published `d₁` for Hoffmann Eq. (20) and Reduced Pedersen Eq. (29). -/
def d1HoffExact (KQ KA tAQn tQAn tAQl tQAl pAl aln all_ : ℝ) : ℝ :=
  (1 - aln) * tQAl +
  KQ * tAQl * tQAn * (1 - aln) / (aln * KA * tAQn + (1 - aln) * KQ * tQAn) +
  pAl * (aln - all_)

def d1HoffPub (KQ KA tAQn tQAn tAQl tQAl pAl aln all_ al1 : ℝ) : ℝ :=
  (1 - aln) * tQAl +
  KQ * tAQl * tQAn * (1 - al1) / (aln * KA * tAQn + (1 - aln) * KQ * tQAn) +
  pAl * (aln - all_)

def d1PedExact (tAQl tQAl pAl aln all_ : ℝ) : ℝ :=
  tQAl + tAQl * (1 - aln + pAl * (1 - all_))

def d1PedPub (tAQl tQAl pAn aln all_ : ℝ) : ℝ :=
  tQAl + tAQl * (1 - aln + pAn * (1 - all_))

/-- Target 1: Monoclonal equilibrium & Routh–Hurwitz stability for Hoffmann and Reduced Pedersen. -/
def TargetMonoclonalEquivalenceAndStability : Prop :=
  (∀ tAQ tQA KQ KA pA dA c : ℝ,
    0 < tAQ → 0 < tQA → 0 < KQ → 0 < KA → 0 < pA → 0 < dA + c →
    let al := (pA - dA - c) / pA
    al < 1 ∧
    -- `E_0` Jacobian (Eq. 11): `tr = -(tQA + tAQ) + pA * al`, `det = -tQA * pA * al`
    ((-tQA) * (pA * al - tAQ) - tAQ * tQA = -tQA * pA * al) ∧
    (al < 0 → -(tQA + tAQ) + pA * al < 0 ∧ 0 < -tQA * pA * al) ∧
    (0 < al → -tQA * pA * al < 0) ∧
    -- `E_C` equilibrium & Jacobian (Eqs. 10, 12) when `0 < al`
    (0 < al →
      let NA := al * KA
      let NQ := KQ / (1 + (tQA / tAQ) * (KQ / KA) * ((1 - al) / al))
      let den := al * KA * tAQ + (1 - al) * KQ * tQA
      let j11 := -((1 - al) * tQA + al * KA * tAQ / KQ)
      let j12 := KQ * tAQ * tQA / den
      let j21 := (1 - al) * tQA + al * KA * tAQ / KQ
      let j22 := -pA * al - KQ * tAQ * tQA / den
      0 < NQ ∧ NQ < KQ ∧ 0 < NA ∧ NA < KA ∧
      fQHoff tAQ tQA KQ KA NQ NA = 0 ∧
      fAHoff tAQ tQA KQ KA pA dA c NQ NA = 0 ∧
      0 < -(j11 + j22) ∧
      j11 * j22 - j12 * j21 = (al * KA * tAQ / KQ + (1 - al) * tQA) * pA * al ∧
      0 < j11 * j22 - j12 * j21)) ∧
  (∀ tAQ tQA KQ pA dA c : ℝ,
    0 < tAQ → 0 < tQA → 0 < KQ → 0 < pA → 0 < dA + c →
    let al := (pA * tAQ - dA - c) / (pA * tAQ)
    al < 1 ∧
    ((-tQA) * (-(tAQ + dA + c)) - tAQ * (tQA * (1 + pA)) = -pA * tQA * tAQ * al) ∧
    (al < 0 → -(tQA + tAQ + dA + c) < 0 ∧ 0 < -pA * tQA * tAQ * al) ∧
    (0 < al → -pA * tQA * tAQ * al < 0) ∧
    (0 < al →
      let NQ := al * KQ
      let NA := tQA * al * KQ / (tAQ * (1 - al))
      let j11 := -tQA / (1 - al)
      let j12 := tAQ * (1 - al)
      let j21 := tQA * (pA + 1 / (1 - al))
      let j22 := -tAQ * (1 + pA) * (1 - al)
      0 < NQ ∧ NQ < KQ ∧ 0 < NA ∧
      fQPed tAQ tQA KQ NQ NA = 0 ∧
      fAPed tAQ tQA KQ pA dA c NQ NA = 0 ∧
      0 < -(j11 + j22) ∧
      j11 * j22 - j12 * j21 = pA * tAQ * tQA * al ∧
      0 < j11 * j22 - j12 * j21))

/-- Target 2: Two-clone competitive exclusion (`E_n` LAS ↔ `α_n > α_l`) & audit of Eqs. (18), (20), (29). -/
def TargetTwoCloneCompetitiveExclusionAndAudit : Prop :=
  (∀ KQ KA tAQn tQAn tAQl tQAl pAl aln all_ al1 : ℝ,
    0 < KQ → 0 < KA → 0 < tAQn → 0 < tQAn → 0 < tAQl → 0 < tQAl → 0 < pAl →
    0 < aln → aln < 1 → all_ < 1 →
    let den := aln * KA * tAQn + (1 - aln) * KQ * tQAn
    let b11 := -(1 - aln) * tQAl
    let b12 := KQ * tAQl * tQAn * (1 - aln) / den
    let b21 := (1 - aln) * tQAl
    let b22 := -KQ * tAQl * tQAn * (1 - aln) / den - pAl * (aln - all_)
    b11 * b22 - b12 * b21 = (1 - aln) * tQAl * pAl * (aln - all_) ∧
    -(b11 + b22) = d1HoffExact KQ KA tAQn tQAn tAQl tQAl pAl aln all_ ∧
    ((0 < b11 * b22 - b12 * b21 ∧ 0 < -(b11 + b22)) ↔ all_ < aln) ∧
    d1HoffExact KQ KA tAQn tQAn tAQl tQAl pAl aln all_ -
      d1HoffPub KQ KA tAQn tQAn tAQl tQAl pAl aln all_ al1 =
      KQ * tAQl * tQAn * (al1 - aln) / den) ∧
  (∀ tAQl tQAl pAn pAl aln all_ : ℝ,
    0 < tAQl → 0 < tQAl → 0 < pAn → 0 < pAl → 0 < aln → aln < 1 → all_ < 1 →
    let b11 := -tQAl
    let b12 := tAQl * (1 - aln)
    let b21 := tQAl * (1 + pAl)
    let b22 := -tAQl * (1 - aln + pAl * (1 - all_))
    b11 * b22 - b12 * b21 = tQAl * tAQl * pAl * (aln - all_) ∧
    -(b11 + b22) = d1PedExact tAQl tQAl pAl aln all_ ∧
    ((0 < b11 * b22 - b12 * b21 ∧ 0 < -(b11 + b22)) ↔ all_ < aln) ∧
    d1PedExact tAQl tQAl pAl aln all_ - d1PedPub tAQl tQAl pAn aln all_ =
      tAQl * (1 - all_) * (pAl - pAn))

/-- Target 3: Unified Model unique positive equilibrium (`α > 0`) and Dulac–Bendixson exclusion
    of periodic orbits (Eq. 25, Appendix A). -/
def TargetUnifiedModelEquilibriumAndDulac : Prop :=
  (∀ tAQ tQA KQ KA pA pQ dA c : ℝ,
    0 < tAQ → 0 < tQA → 0 < KQ → 0 < KA → 0 < pA → 0 ≤ pQ → 0 < dA + c →
    let al := pA + tAQ * pQ - (dA + c)
    uniQuad tAQ tQA KQ KA pA pQ dA c 0 = al * KA ^ 2 * KQ * tQA ∧
    uniQuad tAQ tQA KQ KA pA pQ dA c KA = -KA ^ 3 * tAQ * (dA + c) ∧
    (0 < al →
      ∃! NA : ℝ, 0 < NA ∧ NA < KA ∧ uniQuad tAQ tQA KQ KA pA pQ dA c NA = 0 ∧
        let NQ := tAQ * KA * KQ * NA / (tQA * KA * KQ + (tAQ * KA - tQA * KQ) * NA)
        0 < NQ ∧ NQ < KQ ∧
        fQUni tAQ tQA KQ KA NQ NA = 0 ∧
        fAUni tAQ tQA KQ KA pA pQ dA c NQ NA = 0)) ∧
  (∀ tAQ tQA KQ KA pA pQ dA c NQ NA : ℝ,
    0 < tAQ → 0 < tQA → 0 < KQ → 0 < KA → 0 < pA → 0 ≤ pQ → 0 < NQ → 0 < NA →
    HasDerivAt (fun x => fQUni tAQ tQA KQ KA x NA / (x * NA))
      (-tAQ / NQ ^ 2) NQ ∧
    HasDerivAt (fun y => fAUni tAQ tQA KQ KA pA pQ dA c NQ y / (NQ * y))
      (-pA / (KA * NQ) - (pQ + 1) * tQA / NA ^ 2) NA ∧
    -tAQ / NQ ^ 2 + (-pA / (KA * NQ) - (pQ + 1) * tQA / NA ^ 2) < 0)

/-- Non-vacuity witness: biological AML/HSC niche parameters with distinct normal vs leukemic
    proliferation rates (`p_{A,l} > p_{A,n}`). -/
theorem nonvacuous :
    ∃ KQ KA tAQ tQA pAn pAl pQ dA c : ℝ,
      0 < KQ ∧ 0 < KA ∧ 0 < tAQ ∧ 0 < tQA ∧ 0 < pAn ∧ 0 < pAl ∧ 0 < pQ ∧ 0 < dA + c ∧
      pAn ≠ pAl ∧ dA + c < pAn ∧ dA + c < pAl := by
  refine ⟨1000, 1000, 1 / 10, 1 / 20, 1 / 2, 1, 1 / 5, 1 / 10, 1 / 10, ?_⟩
  norm_num

/- PMC13789009, (1)–(2), (25), combined proliferation and discussion
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13789009.1/PMC13789009.1.xml -/

/-- Shared capacities one, variable order Q1,A1,Q2,A2. -/
noncomputable def pairedField (q a r b : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let x := 1-a-b
  let y := 1-q-r
  let f := 4*y*a-x*q
  let g := 4*y*b-16*x*r
  (f, -f+x*(2*a+q/4)-5*a/3, g, -g+x*(b+8*r)-5*b/3)

theorem paired_example : pairedField 0 0 0 0 = (0,0,0,0) := by
  norm_num [pairedField]

end BioProblems.Statements.LeukemicStemCellNicheEquivalence
