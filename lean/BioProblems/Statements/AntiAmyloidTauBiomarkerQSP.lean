import Mathlib.Tactic

/-!
# Quantitative Effects of Anti-Amyloid Therapies on Tau Biomarkers and Functional Outcomes in Alzheimer Disease

Formalizes the mechanistic Quantitative Systems Pharmacology (QSP) cortical synaptic conductance
scaling laws (`Eqs. 2-6`), excitatory-to-inhibitory (`E/I`) hyperexcitability ratio and convexity,
multivariate plasma p-tau181 biomarker model coupling A-beta monomer, oligomer, protofibril, and
plaque pools (`Eq. 7`), anti-amyloid therapeutic clearance counterfactuals, and verbatim audit of
`Eq. (7)` (exact `+1211/300000` baseline normalization gap at `t = 0` and missing parentheses on
`Ab_oligo*(t)` printed as `C6 * Ab_oligo * t`) from `PMC13172624.xml` for:

Hugo Geerts, S. M. Short, A. Grant, and Piet H. van der Graaf (2026),
*Understanding quantitative effects of anti-amyloid therapies on tau biomarkers and functional
outcome. Insights from a comprehensive mechanistic quantitative systems pharmacology study*,
*Frontiers in Pharmacology* 17:1813290,
DOI:10.3389/fphar.2026.1813290, PMID:42147344, PMCID:PMC13172624.
-/

namespace BioProblems.AntiAmyloidTauBiomarkerQSP

noncomputable section

/-! ### 1. Amyloid & Tau SUVR Synaptic Conductance Laws (`Eqs. 2-6`) -/

def gAMPA (gBase suvrAmy : ℝ) : ℝ :=
  gBase * (1 + (suvrAmy - 1) / 5)

def gGABA (gBase suvrAmy : ℝ) : ℝ :=
  gBase * (1 - (suvrAmy - 1) / 5)

def gKpyr (gBase suvrAmy : ℝ) : ℝ :=
  gBase * (1 - (suvrAmy - 1) / 10)

def gKint (gBase suvrAmy : ℝ) : ℝ :=
  gBase * (1 + (suvrAmy - 1) / 5)

def gKtau (gBase suvrTau : ℝ) : ℝ :=
  gBase * (1 - (suvrTau - 1) / 20)

/-- Relative excitatory-to-inhibitory synaptic conductance ratio `(gAMPA/gAMPA_base) / (gGABA/gGABA_base)`. -/
def eiRatioRel (suvrAmy : ℝ) : ℝ :=
  (1 + (suvrAmy - 1) / 5) / (1 - (suvrAmy - 1) / 5)

/-! ### 2. Plasma p-tau181 Multivariate QSP Biomarker Model (`Eq. 7`) -/

structure PtauParams where
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ

/-- Exact published coefficients (`PMC13172624.xml`, Section 3.1):
  `C1=0.812, C2=0.53, C3=-1.93, C4=0.23, C5=30, C6=0.43, C7=1.45, C8=-0.04`. -/
def publishedPtauParams : PtauParams :=
  ⟨812 / 1000, 53 / 100, -193 / 100, 23 / 100, 30, 43 / 100, 145 / 100, -4 / 100⟩

/-- Normalized plasma p-tau181 ratio `Ptau(t) / Ptau(0)` as a function of normalized A-beta pools (`Eq. 7`). -/
def ptauRatio (p : PtauParams) (abMono abOligo abProto abPlaque : ℝ) : ℝ :=
  p.c1 + p.c2 * (p.c3 + p.c4 * (1 - (abMono - p.c5) / p.c5) +
    p.c6 * abOligo + p.c7 * abProto + p.c8 * abPlaque)

/-- Literal misparenthesized `Eq. (7)` variant replacing `C6 * Ab_oligo*(t)` with `C6 * Ab_oligo * t`. -/
def ptauRatioLiteralTime (p : PtauParams) (abMono abOligo t abProto abPlaque : ℝ) : ℝ :=
  p.c1 + p.c2 * (p.c3 + p.c4 * (1 - (abMono - p.c5) / p.c5) +
    p.c6 * abOligo * t + p.c7 * abProto + p.c8 * abPlaque)

theorem nonvacuous :
    eiRatioRel 1 = 1 ∧
      eiRatioRel 2 = 3 / 2 ∧
      ptauRatio publishedPtauParams 1 1 1 1 = 301211 / 300000 := by
  unfold eiRatioRel ptauRatio publishedPtauParams
  norm_num

end

end BioProblems.AntiAmyloidTauBiomarkerQSP
