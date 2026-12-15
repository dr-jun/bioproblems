import Mathlib

/-!
# Psoriatic Keratinocyte 88-Node Boolean Signaling Network: Global Attractor Dichotomy,
# `FLG` Contradiction Erratum & Therapeutic Intervention Theorems

Source: Tsirvouli E, Ashcroft F, Johansen B, Kuiper M (2021), *Logical and experimental modeling
of cytokine and eicosanoid signaling in psoriatic keratinocytes*, iScience 24(12):103451
(`PMC8633970`, `PMID:34877506`, DOI `10.1016/j.isci.2021.103451`; official GINsim model
`psoKC_model.zginml` / `regulatoryGraph.ginml`, BioModels `MODEL2109300001`).

We formalize the **exact full 88-node Boolean regulatory network** (`PsoKCState` and synchronous
update map `step : PsoKCState → PsoKCState`) directly from the published `regulatoryGraph.ginml`
file (9 external receptor input nodes + 79 internal signaling, transcriptional, eicosanoid, and
phenotypic marker nodes) and prove three global structural and therapeutic theorems:

1. **Exact Global Fixed-Point Dichotomy across All 88 Nodes & All 512 Receptor Inputs**
   (`TargetGlobalFixedPointDichotomy`):
   The 88-node network contains a single feedback strongly connected component
   `{IKBKB, NFKBIA, NFKB, TNFAIP3}` whose upstream IKK trigger collapses identically to
   `IL17R || TNFRSF1A`. For any 9-receptor input configuration `inp`, a fixed point
   `step s = s` with `inputsOf s = inp` exists **if and only if**
   `fixedPointCondition inp := inp.VDR || !prkacaRule inp || inp.IL17R || inp.TNFRSF1A`.
   Whenever it exists, the fixed point is **unique** (`s = canonicalState inp (nfkbFixedValue inp)`)
   (488 of 512 input states). Conversely, on the exact complementary 24 input states
   (`!VDR ∧ ((EP2 || EP4) ∧ !EP3) ∧ !IL17R ∧ !TNFRSF1A`), the network admits **zero** fixed points
   due to permanent negative-feedback oscillation `NFKB → TNFAIP3 ⊣ IKBKB → NFKB`.
2. **Exact Steady-State Collapse Identities & Published `FLG` Contradiction Erratum**
   (`TargetSteadyStateCollapseAndFLGErratum`):
   At every fixed point `s` of the full 88-node model, `EGFR = EP2 || IL17R || !VDR` forces
   `STAT3 = !VDR`, `ERK1_2 = !VDR`, `CCND1 = !VDR`, `CCL20 = !VDR`, `S100A8 = !VDR`,
   `S100A9 = !VDR`, and `CXCL3 = !VDR` identically independent of cytokine inputs. Furthermore,
   because `STAT1 = IFNGR && !VDR` requires `VDR = false` whereas
   `FLG = STAT1 && !ERK1_2 && !P38 && !IL22R && VDR` requires `STAT1 = true ∧ VDR = true`,
   the terminal barrier differentiation marker **`FLG` is identically `false` at every fixed point**
   of the published model (a structural modeling contradiction).
3. **Exact Therapeutic Control Theorems (`VDR`, `EP2/EP4/EP3` Prostaglandin Axis & Th17/TNF Pathology)**
   (`TargetTherapeuticInterventions`):
   - **Vitamin D (`VDR = true`) Universal Homeostatic Rescue**: Guarantees a unique fixed point
     with `NFKB = false`, `STAT3 = false`, `STAT1 = false`, `CCND1 = false` (anti-proliferative),
     `CDKN1A = true`, `KRT1 = true` (differentiation restored), `CFLAR = false`, `CASP8 = true`,
     `IL36 = false`, `CCL20 = false`, `DEFB4A = false`, `IL23 = false`, `HBEGF = false`,
     and `EP4_g = false`.
   - **Prostaglandin/PKA Blockade (`(!EP2 && !EP4) || EP3`)**: Forces `PRKACA = false`,
     guaranteeing a unique fixed point with complete shutdown of `NFKB`, `CFLAR`, `IL36`, `CREB1`,
     `DEFB4A`, `HBEGF`, `IL23`, `CSF3`, and `EP4_g`.
   - **Psoriatic Th17/TNF + Prostaglandin Pathological Attractor**
     (`!VDR ∧ ((EP2 || EP4) ∧ !EP3) ∧ (IL17R || TNFRSF1A)`): Guarantees a unique pathological
     fixed point with sustained `NFKB = true`, `CFLAR = true`, `CASP8 = false` (apoptosis block),
     `CCND1 = true`, `IL36 = true`, `IL23 = true`, `IL8 = true`, `IL6 = true`, `cPLA2a = true`,
     `AA = true`, `COX2 = true`, `PGE2 = true`, `PGI2 = true`, and `EP4_g = true`.
-/

namespace BioProblems.Statements.PsoriaticKeratinocyteBooleanNetwork

/-- The 9 external receptor inputs of the `psoKC_model` Boolean network. -/
structure Inputs where
  TNFRSF1A : Bool
  IFNGR : Bool
  IL17R : Bool
  IL22R : Bool
  EP2 : Bool
  EP4 : Bool
  VDR : Bool
  EP1 : Bool
  EP3 : Bool
  deriving DecidableEq

/-- Full 88-node Boolean state of the published `psoKC_model.ginml` psoriatic keratinocyte
network (Tsirvouli et al., *iScience* 2021). -/
structure PsoKCState where
  TNFRSF1A : Bool
  TRAF6 : Bool
  TAK1 : Bool
  IKBKB : Bool
  NFKBIA : Bool
  NFKBIZ : Bool
  IKBKG : Bool
  NFKB : Bool
  TNFAIP3 : Bool
  P38 : Bool
  ERK1_2 : Bool
  JNK : Bool
  MNK1 : Bool
  PIK3R1 : Bool
  PDPK1 : Bool
  AKT : Bool
  PRKCA : Bool
  AP1 : Bool
  CREB1 : Bool
  PLCG1 : Bool
  PRKACA : Bool
  RIPK1 : Bool
  TRADD : Bool
  TRAF2 : Bool
  FADD : Bool
  CASP8 : Bool
  CFLAR : Bool
  IL8 : Bool
  IL6 : Bool
  BAD : Bool
  BCL2 : Bool
  CDKN1A : Bool
  CCND1 : Bool
  IFNGR : Bool
  STAT1 : Bool
  IL36 : Bool
  IL17R : Bool
  CEBP : Bool
  IL19 : Bool
  IL22R : Bool
  STAT3 : Bool
  SOCS3 : Bool
  SOCS1 : Bool
  SIRT1 : Bool
  AA : Bool
  cPLA2a : Bool
  COX2 : Bool
  PGE2 : Bool
  EP2 : Bool
  EP4 : Bool
  PGI2 : Bool
  EGR1 : Bool
  ALOX5 : Bool
  LTB4 : Bool
  SP1 : Bool
  ALOX12 : Bool
  HETE12 : Bool
  PPARD : Bool
  TRAF3IP2 : Bool
  KRT1 : Bool
  FLG : Bool
  CALML5 : Bool
  CXCL3 : Bool
  IFNG : Bool
  IL12 : Bool
  TNFa : Bool
  IL1B : Bool
  CCL2 : Bool
  CCL5 : Bool
  CCL20 : Bool
  CXCL1 : Bool
  CXCL2 : Bool
  CXCL5 : Bool
  EGFR : Bool
  VDR : Bool
  EP2_g : Bool
  EP4_g : Bool
  S100A7 : Bool
  S100A8 : Bool
  S100A9 : Bool
  DEFB4A : Bool
  HBEGF : Bool
  CSF3 : Bool
  CCL7 : Bool
  FOXO3 : Bool
  IL23 : Bool
  EP1 : Bool
  EP3 : Bool
  deriving DecidableEq

/-- Extract the 9 external receptor inputs from a full 88-node state. -/
def inputsOf (s : PsoKCState) : Inputs :=
  { TNFRSF1A := s.TNFRSF1A
    IFNGR := s.IFNGR
    IL17R := s.IL17R
    IL22R := s.IL22R
    EP2 := s.EP2
    EP4 := s.EP4
    VDR := s.VDR
    EP1 := s.EP1
    EP3 := s.EP3 }

/-- Exact synchronous Boolean update map `step : PsoKCState → PsoKCState` encoding all 88 logical
rules verbatim from `psoKC_model.zginml` (`GINsim-data/regulatoryGraph.ginml`). -/
def step (s : PsoKCState) : PsoKCState :=
  { TNFRSF1A := s.TNFRSF1A
    TRAF6 := s.TRAF3IP2
    TAK1 := s.TRAF6
    IKBKB := (s.TAK1 && s.IKBKG) || (s.AKT && s.IKBKG) || (s.TRAF2 && s.RIPK1) || !s.TNFAIP3
    NFKBIA := (!s.IKBKB && s.NFKB) || s.VDR
    NFKBIZ := s.IL17R
    IKBKG := s.TRAF6 && s.TAK1
    NFKB := s.IKBKB && !s.NFKBIA && s.PRKACA
    TNFAIP3 := s.NFKB
    P38 := s.PRKCA || s.IL22R || s.IFNGR || s.TAK1 || s.SOCS1 || s.SOCS3
    ERK1_2 := (s.TAK1 || s.RIPK1 || s.IL22R || s.SOCS1 || s.SOCS3 || s.EGFR) && !s.VDR
    JNK := s.TAK1 || s.SOCS3 || s.IL22R
    MNK1 := s.P38
    PIK3R1 := s.IL22R || s.EP4 || s.EGFR
    PDPK1 := s.PIK3R1
    AKT := s.PDPK1 || s.SOCS1 || s.SOCS3
    PRKCA := s.PDPK1 || s.PLCG1
    AP1 := s.P38 || s.ERK1_2 || s.JNK || s.AKT
    CREB1 := (s.ERK1_2 && s.AKT && s.PRKACA) || (s.P38 && s.AKT && s.PRKACA)
    PLCG1 := s.IFNGR || s.VDR || s.EP3 || s.EP1
    PRKACA := (s.EP2 || s.EP4) && !s.EP3
    RIPK1 := s.FADD
    TRADD := s.TNFRSF1A
    TRAF2 := s.TRADD
    FADD := s.TRADD
    CASP8 := !s.CFLAR && !s.ERK1_2
    CFLAR := s.NFKB
    IL8 := (s.STAT3 && s.NFKB) || s.CREB1
    IL6 := s.CREB1 || s.NFKB || s.STAT3
    BAD := !s.AKT || !s.ERK1_2
    BCL2 := (s.STAT3 || s.NFKB) && !s.BAD
    CDKN1A := s.CEBP || s.STAT1 || s.VDR
    CCND1 := (s.STAT3 || s.NFKB) && !s.VDR
    IFNGR := s.IFNGR
    STAT1 := s.IFNGR && !s.VDR
    IL36 := s.NFKB
    IL17R := s.IL17R
    CEBP := s.TRAF3IP2
    IL19 := s.STAT3 && s.NFKBIZ
    IL22R := s.IL22R
    STAT3 := (s.IL17R || s.EGFR || s.IL22R || !s.SIRT1) && !s.VDR
    SOCS3 := s.STAT3
    SOCS1 := s.STAT1
    SIRT1 := !s.STAT1
    AA := s.cPLA2a
    cPLA2a := (s.ERK1_2 || s.P38 || s.JNK || s.MNK1 || s.NFKB) && s.PRKCA
    COX2 := s.NFKB || s.CEBP
    PGE2 := s.COX2 && s.AA
    EP2 := s.EP2
    EP4 := s.EP4
    PGI2 := s.COX2 && s.AA
    EGR1 := s.ERK1_2 && !s.VDR
    ALOX5 := s.EGR1 && s.SP1
    LTB4 := s.AA && s.ALOX5
    SP1 := s.IFNGR
    ALOX12 := s.SP1
    HETE12 := s.ALOX12 && s.AA
    PPARD := s.HETE12 || s.PGI2
    TRAF3IP2 := s.IL17R
    KRT1 := !s.IL22R || s.VDR
    FLG := s.STAT1 && !s.ERK1_2 && !s.P38 && !s.IL22R && s.VDR
    CALML5 := !s.IL22R
    CXCL3 := s.STAT3
    IFNG := s.STAT1
    IL12 := s.STAT1
    TNFa := s.CREB1 || s.EGR1 || s.NFKB
    IL1B := s.NFKB || s.STAT1
    CCL2 := s.NFKB || s.STAT1
    CCL5 := s.NFKB || s.STAT1
    CCL20 := s.STAT3
    CXCL1 := s.NFKB || s.STAT3 || s.CEBP
    CXCL2 := s.NFKB
    CXCL5 := s.STAT3 || s.CEBP
    EGFR := (s.EP2 || s.IL17R) || !s.VDR
    VDR := s.VDR
    EP2_g := !s.STAT3 || s.SP1
    EP4_g := s.NFKB && s.STAT3
    S100A7 := s.AP1
    S100A8 := s.STAT3
    S100A9 := s.STAT3
    DEFB4A := s.NFKB && s.NFKBIZ
    HBEGF := s.NFKB
    CSF3 := s.NFKB && s.NFKBIZ
    CCL7 := s.SP1
    FOXO3 := !s.AKT
    IL23 := s.NFKB
    EP1 := s.EP1
    EP3 := s.EP3 }

/-- A steady state (point attractor) of the 88-node Boolean network. -/
def IsFixedPoint (s : PsoKCState) : Prop :=
  step s = s

/-- Prostaglandin-activated PKA catalytic subunit `PRKACA = (EP2 || EP4) && !EP3`. -/
def prkacaRule (inp : Inputs) : Bool :=
  (inp.EP2 || inp.EP4) && !inp.EP3

/-- Exact necessary and sufficient condition for existence (and uniqueness) of an 88-node fixed
point: `VDR || !PRKACA || IL17R || TNFRSF1A`. -/
def fixedPointCondition (inp : Inputs) : Bool :=
  inp.VDR || !prkacaRule inp || inp.IL17R || inp.TNFRSF1A

/-- Closed-form steady-state NF-κB value when `fixedPointCondition inp = true`. -/
def nfkbFixedValue (inp : Inputs) : Bool :=
  !inp.VDR && prkacaRule inp && (inp.IL17R || inp.TNFRSF1A)

/-- Closed-form topological construction of all 88 nodes from `(inp, nfkb)` (when a fixed point
exists, setting `nfkb := nfkbFixedValue inp` yields the unique 88-node steady state). -/
def canonicalState (inp : Inputs) (nfkb : Bool) : PsoKCState :=
  let traf3ip2 := inp.IL17R
  let traf6 := traf3ip2
  let tak1 := traf6
  let ikbkg := traf6 && tak1
  let nfkbiz := inp.IL17R
  let cebp := traf3ip2
  let tradd := inp.TNFRSF1A
  let traf2 := tradd
  let fadd := tradd
  let ripk1 := fadd
  let prkaca := prkacaRule inp
  let plcg1 := inp.IFNGR || inp.VDR || inp.EP3 || inp.EP1
  let egfr := (inp.EP2 || inp.IL17R) || !inp.VDR
  let stat1 := inp.IFNGR && !inp.VDR
  let sirt1 := !stat1
  let stat3 := (inp.IL17R || egfr || inp.IL22R || !sirt1) && !inp.VDR
  let socs1 := stat1
  let socs3 := stat3
  let pik3r1 := inp.IL22R || inp.EP4 || egfr
  let pdpk1 := pik3r1
  let akt := pdpk1 || socs1 || socs3
  let prkca := pdpk1 || plcg1
  let p38 := prkca || inp.IL22R || inp.IFNGR || tak1 || socs1 || socs3
  let erk1_2 := (tak1 || ripk1 || inp.IL22R || socs1 || socs3 || egfr) && !inp.VDR
  let jnk := tak1 || socs3 || inp.IL22R
  let mnk1 := p38
  let ap1 := p38 || erk1_2 || jnk || akt
  let creb1 := (erk1_2 && akt && prkaca) || (p38 && akt && prkaca)
  let tnfaip3 := nfkb
  let ikbkb := (tak1 && ikbkg) || (akt && ikbkg) || (traf2 && ripk1) || !tnfaip3
  let nfkbia := (!ikbkb && nfkb) || inp.VDR
  let cflar := nfkb
  let casp8 := !cflar && !erk1_2
  let bad := !akt || !erk1_2
  let bcl2 := (stat3 || nfkb) && !bad
  let cpla2a := (erk1_2 || p38 || jnk || mnk1 || nfkb) && prkca
  let aa := cpla2a
  let cox2 := nfkb || cebp
  let pge2 := cox2 && aa
  let pgi2 := cox2 && aa
  let egr1 := erk1_2 && !inp.VDR
  let sp1 := inp.IFNGR
  let alox5 := egr1 && sp1
  let ltb4 := aa && alox5
  let alox12 := sp1
  let hete12 := alox12 && aa
  let ppard := hete12 || pgi2
  { TNFRSF1A := inp.TNFRSF1A
    TRAF6 := traf6
    TAK1 := tak1
    IKBKB := ikbkb
    NFKBIA := nfkbia
    NFKBIZ := nfkbiz
    IKBKG := ikbkg
    NFKB := nfkb
    TNFAIP3 := tnfaip3
    P38 := p38
    ERK1_2 := erk1_2
    JNK := jnk
    MNK1 := mnk1
    PIK3R1 := pik3r1
    PDPK1 := pdpk1
    AKT := akt
    PRKCA := prkca
    AP1 := ap1
    CREB1 := creb1
    PLCG1 := plcg1
    PRKACA := prkaca
    RIPK1 := ripk1
    TRADD := tradd
    TRAF2 := traf2
    FADD := fadd
    CASP8 := casp8
    CFLAR := cflar
    IL8 := (stat3 && nfkb) || creb1
    IL6 := creb1 || nfkb || stat3
    BAD := bad
    BCL2 := bcl2
    CDKN1A := cebp || stat1 || inp.VDR
    CCND1 := (stat3 || nfkb) && !inp.VDR
    IFNGR := inp.IFNGR
    STAT1 := stat1
    IL36 := nfkb
    IL17R := inp.IL17R
    CEBP := cebp
    IL19 := stat3 && nfkbiz
    IL22R := inp.IL22R
    STAT3 := stat3
    SOCS3 := socs3
    SOCS1 := socs1
    SIRT1 := sirt1
    AA := aa
    cPLA2a := cpla2a
    COX2 := cox2
    PGE2 := pge2
    EP2 := inp.EP2
    EP4 := inp.EP4
    PGI2 := pgi2
    EGR1 := egr1
    ALOX5 := alox5
    LTB4 := ltb4
    SP1 := sp1
    ALOX12 := alox12
    HETE12 := hete12
    PPARD := ppard
    TRAF3IP2 := traf3ip2
    KRT1 := !inp.IL22R || inp.VDR
    FLG := stat1 && !erk1_2 && !p38 && !inp.IL22R && inp.VDR
    CALML5 := !inp.IL22R
    CXCL3 := stat3
    IFNG := stat1
    IL12 := stat1
    TNFa := creb1 || egr1 || nfkb
    IL1B := nfkb || stat1
    CCL2 := nfkb || stat1
    CCL5 := nfkb || stat1
    CCL20 := stat3
    CXCL1 := nfkb || stat3 || cebp
    CXCL2 := nfkb
    CXCL5 := stat3 || cebp
    EGFR := egfr
    VDR := inp.VDR
    EP2_g := !stat3 || sp1
    EP4_g := nfkb && stat3
    S100A7 := ap1
    S100A8 := stat3
    S100A9 := stat3
    DEFB4A := nfkb && nfkbiz
    HBEGF := nfkb
    CSF3 := nfkb && nfkbiz
    CCL7 := sp1
    FOXO3 := !akt
    IL23 := nfkb
    EP1 := inp.EP1
    EP3 := inp.EP3 }

/-- Target 1: Complete global fixed-point dichotomy over all 88 nodes and all 512 input states.
A fixed point exists iff `fixedPointCondition inp = true`, in which case it is unique and equals
`canonicalState inp (nfkbFixedValue inp)`. When `fixedPointCondition inp = false`, no fixed point
exists (the NF-κB/TNFAIP3/IKBKB negative-feedback loop oscillates permanently). -/
def TargetGlobalFixedPointDichotomy : Prop :=
  (∀ inp : Inputs,
    (∃ s : PsoKCState, inputsOf s = inp ∧ IsFixedPoint s) ↔ fixedPointCondition inp = true) ∧
  (∀ (inp : Inputs) (s : PsoKCState),
    inputsOf s = inp → IsFixedPoint s →
    s = canonicalState inp (nfkbFixedValue inp)) ∧
  (∀ inp : Inputs, fixedPointCondition inp = true →
    inputsOf (canonicalState inp (nfkbFixedValue inp)) = inp ∧
    IsFixedPoint (canonicalState inp (nfkbFixedValue inp)))

/-- Target 2: Exact steady-state collapse identities (`STAT3 = ERK1_2 = CCND1 = CCL20 = S100A8 =
S100A9 = CXCL3 = !VDR`) and formal proof of the published `FLG = false` contradiction erratum. -/
def TargetSteadyStateCollapseAndFLGErratum : Prop :=
  ∀ s : PsoKCState, IsFixedPoint s →
    s.STAT3 = !s.VDR ∧
    s.ERK1_2 = !s.VDR ∧
    s.CCND1 = !s.VDR ∧
    s.CCL20 = !s.VDR ∧
    s.S100A8 = !s.VDR ∧
    s.S100A9 = !s.VDR ∧
    s.CXCL3 = !s.VDR ∧
    s.FLG = false

/-- Target 3: Exact therapeutic control theorems for Vitamin D (`VDR`), prostaglandin/PKA blockade
(`PRKACA = false`), and the sustained Th17/TNF + prostaglandin psoriatic pathology attractor. -/
def TargetTherapeuticInterventions : Prop :=
  (∀ (inp : Inputs), inp.VDR = true →
    let s := canonicalState inp (nfkbFixedValue inp)
    IsFixedPoint s ∧
    s.NFKB = false ∧ s.STAT3 = false ∧ s.STAT1 = false ∧
    s.CCND1 = false ∧ s.CDKN1A = true ∧ s.KRT1 = true ∧
    s.CFLAR = false ∧ s.CASP8 = true ∧ s.IL36 = false ∧
    s.CCL20 = false ∧ s.DEFB4A = false ∧ s.IL23 = false ∧
    s.HBEGF = false ∧ s.EP4_g = false) ∧
  (∀ (inp : Inputs), prkacaRule inp = false →
    let s := canonicalState inp (nfkbFixedValue inp)
    IsFixedPoint s ∧
    s.PRKACA = false ∧ s.NFKB = false ∧ s.CFLAR = false ∧
    s.IL36 = false ∧ s.CREB1 = false ∧ s.DEFB4A = false ∧
    s.HBEGF = false ∧ s.IL23 = false ∧ s.CSF3 = false ∧
    s.EP4_g = false) ∧
  (∀ (inp : Inputs), inp.VDR = false → prkacaRule inp = true →
    (inp.IL17R = true ∨ inp.TNFRSF1A = true) →
    let s := canonicalState inp (nfkbFixedValue inp)
    IsFixedPoint s ∧
    s.NFKB = true ∧ s.CFLAR = true ∧ s.CASP8 = false ∧
    s.CCND1 = true ∧ s.IL36 = true ∧ s.IL23 = true ∧
    s.IL8 = true ∧ s.IL6 = true ∧ s.cPLA2a = true ∧
    s.AA = true ∧ s.COX2 = true ∧ s.PGE2 = true ∧
    s.PGI2 = true ∧ s.EP4_g = true)

/-- Non-vacuity witness instantiating three biologically distinct receptor regimes from
Tsirvouli et al. (2021): (a) psoriatic Th17/TNF + EP4 stimulation (`fixedPointCondition = true`,
`NFKB = true`), (b) Vitamin D rescue (`VDR = true`, `NFKB = false`), and (c) pure EP4-driven
oscillatory regime without IL-17/TNF (`fixedPointCondition = false`, zero fixed points). -/
theorem nonvacuous :
    let inpPso : Inputs :=
      { TNFRSF1A := true, IFNGR := false, IL17R := true, IL22R := true
        EP2 := false, EP4 := true, VDR := false, EP1 := false, EP3 := false }
    let inpVDR : Inputs := { inpPso with VDR := true }
    let inpOsc : Inputs :=
      { TNFRSF1A := false, IFNGR := false, IL17R := false, IL22R := false
        EP2 := false, EP4 := true, VDR := false, EP1 := false, EP3 := false }
    fixedPointCondition inpPso = true ∧ nfkbFixedValue inpPso = true ∧
    fixedPointCondition inpVDR = true ∧ nfkbFixedValue inpVDR = false ∧
    fixedPointCondition inpOsc = false := by
  decide

end BioProblems.Statements.PsoriaticKeratinocyteBooleanNetwork
