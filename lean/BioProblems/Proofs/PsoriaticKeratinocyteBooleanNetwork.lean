import BioProblems.Statements.PsoriaticKeratinocyteBooleanNetwork

/-!
# Verified Proofs: Psoriatic Keratinocyte 88-Node Boolean Signaling Network

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.PsoriaticKeratinocyteBooleanNetwork` for Tsirvouli et al. (2021),
*iScience* 24(12):103451 (`PMC8633970`, official GINsim model `psoKC_model.zginml`).
-/

namespace BioProblems.Proofs.PsoriaticKeratinocyteBooleanNetwork

open BioProblems.Statements.PsoriaticKeratinocyteBooleanNetwork

private lemma nfkb_core_eq (vdr il17 tnf prk akt : Bool)
    (hcond : (vdr || !prk || il17 || tnf) = true) :
    let nfkb := !vdr && prk && (il17 || tnf)
    let ikbkb := (il17 && (il17 && il17)) || (akt && (il17 && il17)) || (tnf && tnf) || !nfkb
    let nfkbia := (!ikbkb && nfkb) || vdr
    (ikbkb && !nfkbia && prk) = nfkb := by
  cases vdr <;> cases il17 <;> cases tnf <;> cases prk <;> cases akt <;> simp_all

private lemma canonicalState_isFixedPoint (inp : Inputs)
    (hcond : fixedPointCondition inp = true) :
    IsFixedPoint (canonicalState inp (nfkbFixedValue inp)) := by
  unfold IsFixedPoint step canonicalState
  dsimp only
  congr 1
  unfold nfkbFixedValue
  have hc : (inp.VDR || !prkacaRule inp || inp.IL17R || inp.TNFRSF1A) = true := hcond
  exact nfkb_core_eq inp.VDR inp.IL17R inp.TNFRSF1A (prkacaRule inp)
    ((inp.IL22R || inp.EP4 || ((inp.EP2 || inp.IL17R) || !inp.VDR)) ||
      (inp.IFNGR && !inp.VDR) ||
      ((inp.IL17R || ((inp.EP2 || inp.IL17R) || !inp.VDR) || inp.IL22R || !(!(inp.IFNGR && !inp.VDR))) && !inp.VDR))
    hc

private lemma nfkb_fixed_implies (vdr il17 tnf prk akt nfkb : Bool)
    (h : (((il17 && (il17 && il17)) || (akt && (il17 && il17)) || (tnf && tnf) || !nfkb) &&
      !((!((il17 && (il17 && il17)) || (akt && (il17 && il17)) || (tnf && tnf) || !nfkb) && nfkb) || vdr) &&
      prk) = nfkb) :
    (vdr || !prk || il17 || tnf) = true ∧ nfkb = (!vdr && prk && (il17 || tnf)) := by
  cases vdr <;> cases il17 <;> cases tnf <;> cases prk <;> cases akt <;> cases nfkb <;> simp_all

private lemma eq_of_fields (a b : PsoKCState)
    (h1 : a.TNFRSF1A = b.TNFRSF1A) (h2 : a.TRAF6 = b.TRAF6) (h3 : a.TAK1 = b.TAK1)
    (h4 : a.IKBKB = b.IKBKB) (h5 : a.NFKBIA = b.NFKBIA) (h6 : a.NFKBIZ = b.NFKBIZ)
    (h7 : a.IKBKG = b.IKBKG) (h8 : a.NFKB = b.NFKB) (h9 : a.TNFAIP3 = b.TNFAIP3)
    (h10 : a.P38 = b.P38) (h11 : a.ERK1_2 = b.ERK1_2) (h12 : a.JNK = b.JNK)
    (h13 : a.MNK1 = b.MNK1) (h14 : a.PIK3R1 = b.PIK3R1) (h15 : a.PDPK1 = b.PDPK1)
    (h16 : a.AKT = b.AKT) (h17 : a.PRKCA = b.PRKCA) (h18 : a.AP1 = b.AP1)
    (h19 : a.CREB1 = b.CREB1) (h20 : a.PLCG1 = b.PLCG1) (h21 : a.PRKACA = b.PRKACA)
    (h22 : a.RIPK1 = b.RIPK1) (h23 : a.TRADD = b.TRADD) (h24 : a.TRAF2 = b.TRAF2)
    (h25 : a.FADD = b.FADD) (h26 : a.CASP8 = b.CASP8) (h27 : a.CFLAR = b.CFLAR)
    (h28 : a.IL8 = b.IL8) (h29 : a.IL6 = b.IL6) (h30 : a.BAD = b.BAD)
    (h31 : a.BCL2 = b.BCL2) (h32 : a.CDKN1A = b.CDKN1A) (h33 : a.CCND1 = b.CCND1)
    (h34 : a.IFNGR = b.IFNGR) (h35 : a.STAT1 = b.STAT1) (h36 : a.IL36 = b.IL36)
    (h37 : a.IL17R = b.IL17R) (h38 : a.CEBP = b.CEBP) (h39 : a.IL19 = b.IL19)
    (h40 : a.IL22R = b.IL22R) (h41 : a.STAT3 = b.STAT3) (h42 : a.SOCS3 = b.SOCS3)
    (h43 : a.SOCS1 = b.SOCS1) (h44 : a.SIRT1 = b.SIRT1) (h45 : a.AA = b.AA)
    (h46 : a.cPLA2a = b.cPLA2a) (h47 : a.COX2 = b.COX2) (h48 : a.PGE2 = b.PGE2)
    (h49 : a.EP2 = b.EP2) (h50 : a.EP4 = b.EP4) (h51 : a.PGI2 = b.PGI2)
    (h52 : a.EGR1 = b.EGR1) (h53 : a.ALOX5 = b.ALOX5) (h54 : a.LTB4 = b.LTB4)
    (h55 : a.SP1 = b.SP1) (h56 : a.ALOX12 = b.ALOX12) (h57 : a.HETE12 = b.HETE12)
    (h58 : a.PPARD = b.PPARD) (h59 : a.TRAF3IP2 = b.TRAF3IP2) (h60 : a.KRT1 = b.KRT1)
    (h61 : a.FLG = b.FLG) (h62 : a.CALML5 = b.CALML5) (h63 : a.CXCL3 = b.CXCL3)
    (h64 : a.IFNG = b.IFNG) (h65 : a.IL12 = b.IL12) (h66 : a.TNFa = b.TNFa)
    (h67 : a.IL1B = b.IL1B) (h68 : a.CCL2 = b.CCL2) (h69 : a.CCL5 = b.CCL5)
    (h70 : a.CCL20 = b.CCL20) (h71 : a.CXCL1 = b.CXCL1) (h72 : a.CXCL2 = b.CXCL2)
    (h73 : a.CXCL5 = b.CXCL5) (h74 : a.EGFR = b.EGFR) (h75 : a.VDR = b.VDR)
    (h76 : a.EP2_g = b.EP2_g) (h77 : a.EP4_g = b.EP4_g) (h78 : a.S100A7 = b.S100A7)
    (h79 : a.S100A8 = b.S100A8) (h80 : a.S100A9 = b.S100A9) (h81 : a.DEFB4A = b.DEFB4A)
    (h82 : a.HBEGF = b.HBEGF) (h83 : a.CSF3 = b.CSF3) (h84 : a.CCL7 = b.CCL7)
    (h85 : a.FOXO3 = b.FOXO3) (h86 : a.IL23 = b.IL23) (h87 : a.EP1 = b.EP1)
    (h88 : a.EP3 = b.EP3) : a = b := by
  cases a
  cases b
  simp only [PsoKCState.mk.injEq] at *
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57,
    h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76,
    h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88⟩

private lemma fixedPoint_eq_canonical (s : PsoKCState) (hfp : IsFixedPoint s) :
    fixedPointCondition (inputsOf s) = true ∧
    s = canonicalState (inputsOf s) (nfkbFixedValue (inputsOf s)) := by
  let inp := inputsOf s
  let c := canonicalState inp (nfkbFixedValue inp)
  -- Express every field of `s` directly equal to the corresponding field of `c` in topological order
  have hTNFRSF1A : s.TNFRSF1A = c.TNFRSF1A := rfl
  have hIFNGR : s.IFNGR = c.IFNGR := rfl
  have hIL17R : s.IL17R = c.IL17R := rfl
  have hIL22R : s.IL22R = c.IL22R := rfl
  have hEP2 : s.EP2 = c.EP2 := rfl
  have hEP4 : s.EP4 = c.EP4 := rfl
  have hVDR : s.VDR = c.VDR := rfl
  have hEP1 : s.EP1 = c.EP1 := rfl
  have hEP3 : s.EP3 = c.EP3 := rfl
  have hTRAF3IP2 : s.TRAF3IP2 = c.TRAF3IP2 := (congrArg PsoKCState.TRAF3IP2 hfp).symm
  have hTRAF6 : s.TRAF6 = c.TRAF6 := (congrArg PsoKCState.TRAF6 hfp).symm.trans hTRAF3IP2
  have hTAK1 : s.TAK1 = c.TAK1 := (congrArg PsoKCState.TAK1 hfp).symm.trans hTRAF6
  have hIKBKG : s.IKBKG = c.IKBKG := by
    rw [(congrArg PsoKCState.IKBKG hfp).symm]; dsimp only [step]; rw [hTRAF6, hTAK1]; rfl
  have hNFKBIZ : s.NFKBIZ = c.NFKBIZ := (congrArg PsoKCState.NFKBIZ hfp).symm
  have hCEBP : s.CEBP = c.CEBP := (congrArg PsoKCState.CEBP hfp).symm.trans hTRAF3IP2
  have hTRADD : s.TRADD = c.TRADD := (congrArg PsoKCState.TRADD hfp).symm
  have hTRAF2 : s.TRAF2 = c.TRAF2 := (congrArg PsoKCState.TRAF2 hfp).symm.trans hTRADD
  have hFADD : s.FADD = c.FADD := (congrArg PsoKCState.FADD hfp).symm.trans hTRADD
  have hRIPK1 : s.RIPK1 = c.RIPK1 := (congrArg PsoKCState.RIPK1 hfp).symm.trans hFADD
  have hPRKACA : s.PRKACA = c.PRKACA := (congrArg PsoKCState.PRKACA hfp).symm
  have hPLCG1 : s.PLCG1 = c.PLCG1 := (congrArg PsoKCState.PLCG1 hfp).symm
  have hEGFR : s.EGFR = c.EGFR := (congrArg PsoKCState.EGFR hfp).symm
  have hSTAT1 : s.STAT1 = c.STAT1 := (congrArg PsoKCState.STAT1 hfp).symm
  have hSIRT1 : s.SIRT1 = c.SIRT1 := by
    rw [(congrArg PsoKCState.SIRT1 hfp).symm]; dsimp only [step]; rw [hSTAT1]; rfl
  have hSTAT3 : s.STAT3 = c.STAT3 := by
    rw [(congrArg PsoKCState.STAT3 hfp).symm]; dsimp only [step]; rw [hEGFR, hSIRT1]; rfl
  have hSOCS1 : s.SOCS1 = c.SOCS1 := (congrArg PsoKCState.SOCS1 hfp).symm.trans hSTAT1
  have hSOCS3 : s.SOCS3 = c.SOCS3 := (congrArg PsoKCState.SOCS3 hfp).symm.trans hSTAT3
  have hPIK3R1 : s.PIK3R1 = c.PIK3R1 := by
    rw [(congrArg PsoKCState.PIK3R1 hfp).symm]; dsimp only [step]; rw [hEGFR]; rfl
  have hPDPK1 : s.PDPK1 = c.PDPK1 := (congrArg PsoKCState.PDPK1 hfp).symm.trans hPIK3R1
  have hAKT : s.AKT = c.AKT := by
    rw [(congrArg PsoKCState.AKT hfp).symm]; dsimp only [step]; rw [hPDPK1, hSOCS1, hSOCS3]; rfl
  have hPRKCA : s.PRKCA = c.PRKCA := by
    rw [(congrArg PsoKCState.PRKCA hfp).symm]; dsimp only [step]; rw [hPDPK1, hPLCG1]; rfl
  have hP38 : s.P38 = c.P38 := by
    rw [(congrArg PsoKCState.P38 hfp).symm]; dsimp only [step]; rw [hPRKCA, hTAK1, hSOCS1, hSOCS3]; rfl
  have hERK1_2 : s.ERK1_2 = c.ERK1_2 := by
    rw [(congrArg PsoKCState.ERK1_2 hfp).symm]; dsimp only [step]
    rw [hTAK1, hRIPK1, hSOCS1, hSOCS3, hEGFR]; rfl
  have hJNK : s.JNK = c.JNK := by
    rw [(congrArg PsoKCState.JNK hfp).symm]; dsimp only [step]; rw [hTAK1, hSOCS3]; rfl
  have hMNK1 : s.MNK1 = c.MNK1 := (congrArg PsoKCState.MNK1 hfp).symm.trans hP38
  have hAP1 : s.AP1 = c.AP1 := by
    rw [(congrArg PsoKCState.AP1 hfp).symm]; dsimp only [step]; rw [hP38, hERK1_2, hJNK, hAKT]; rfl
  have hCREB1 : s.CREB1 = c.CREB1 := by
    rw [(congrArg PsoKCState.CREB1 hfp).symm]; dsimp only [step]; rw [hERK1_2, hP38, hAKT, hPRKACA]; rfl
  -- Solve the 4-node NF-κB feedback SCC
  have hTNFAIP3_s : s.TNFAIP3 = s.NFKB := (congrArg PsoKCState.TNFAIP3 hfp).symm
  have hIKBKB_s : s.IKBKB = ((s.TAK1 && s.IKBKG) || (s.AKT && s.IKBKG) || (s.TRAF2 && s.RIPK1) || !s.TNFAIP3) :=
    (congrArg PsoKCState.IKBKB hfp).symm
  have hNFKBIA_s : s.NFKBIA = ((!s.IKBKB && s.NFKB) || s.VDR) := (congrArg PsoKCState.NFKBIA hfp).symm
  have hNFKB_raw : (s.IKBKB && !s.NFKBIA && s.PRKACA) = s.NFKB := congrArg PsoKCState.NFKB hfp
  rw [hNFKBIA_s, hIKBKB_s, hTAK1, hIKBKG, hTRAF2, hRIPK1, hTNFAIP3_s, hPRKACA] at hNFKB_raw
  obtain ⟨hcond, hNFKB⟩ :=
    nfkb_fixed_implies s.VDR s.IL17R s.TNFRSF1A (prkacaRule inp) s.AKT s.NFKB hNFKB_raw
  have hNFKB_c : s.NFKB = c.NFKB := hNFKB
  have hTNFAIP3 : s.TNFAIP3 = c.TNFAIP3 := hTNFAIP3_s.trans hNFKB_c
  have hIKBKB : s.IKBKB = c.IKBKB := by
    rw [hIKBKB_s, hTAK1, hIKBKG, hAKT, hTRAF2, hRIPK1, hTNFAIP3]; rfl
  have hNFKBIA : s.NFKBIA = c.NFKBIA := by
    rw [hNFKBIA_s, hIKBKB, hNFKB_c]; rfl
  -- Remaining downstream nodes
  have hCFLAR : s.CFLAR = c.CFLAR := (congrArg PsoKCState.CFLAR hfp).symm.trans hNFKB_c
  have hCASP8 : s.CASP8 = c.CASP8 := by
    rw [(congrArg PsoKCState.CASP8 hfp).symm]; dsimp only [step]; rw [hCFLAR, hERK1_2]; rfl
  have hIL8 : s.IL8 = c.IL8 := by
    rw [(congrArg PsoKCState.IL8 hfp).symm]; dsimp only [step]; rw [hSTAT3, hNFKB_c, hCREB1]; rfl
  have hIL6 : s.IL6 = c.IL6 := by
    rw [(congrArg PsoKCState.IL6 hfp).symm]; dsimp only [step]; rw [hCREB1, hNFKB_c, hSTAT3]; rfl
  have hBAD : s.BAD = c.BAD := by
    rw [(congrArg PsoKCState.BAD hfp).symm]; dsimp only [step]; rw [hAKT, hERK1_2]; rfl
  have hBCL2 : s.BCL2 = c.BCL2 := by
    rw [(congrArg PsoKCState.BCL2 hfp).symm]; dsimp only [step]; rw [hSTAT3, hNFKB_c, hBAD]; rfl
  have hCDKN1A : s.CDKN1A = c.CDKN1A := by
    rw [(congrArg PsoKCState.CDKN1A hfp).symm]; dsimp only [step]; rw [hCEBP, hSTAT1]; rfl
  have hCCND1 : s.CCND1 = c.CCND1 := by
    rw [(congrArg PsoKCState.CCND1 hfp).symm]; dsimp only [step]; rw [hSTAT3, hNFKB_c]; rfl
  have hIL36 : s.IL36 = c.IL36 := (congrArg PsoKCState.IL36 hfp).symm.trans hNFKB_c
  have hIL19 : s.IL19 = c.IL19 := by
    rw [(congrArg PsoKCState.IL19 hfp).symm]; dsimp only [step]; rw [hSTAT3, hNFKBIZ]; rfl
  have hcPLA2a : s.cPLA2a = c.cPLA2a := by
    rw [(congrArg PsoKCState.cPLA2a hfp).symm]; dsimp only [step]
    rw [hERK1_2, hP38, hJNK, hMNK1, hNFKB_c, hPRKCA]; rfl
  have hAA : s.AA = c.AA := (congrArg PsoKCState.AA hfp).symm.trans hcPLA2a
  have hCOX2 : s.COX2 = c.COX2 := by
    rw [(congrArg PsoKCState.COX2 hfp).symm]; dsimp only [step]; rw [hNFKB_c, hCEBP]; rfl
  have hPGE2 : s.PGE2 = c.PGE2 := by
    rw [(congrArg PsoKCState.PGE2 hfp).symm]; dsimp only [step]; rw [hCOX2, hAA]; rfl
  have hPGI2 : s.PGI2 = c.PGI2 := by
    rw [(congrArg PsoKCState.PGI2 hfp).symm]; dsimp only [step]; rw [hCOX2, hAA]; rfl
  have hEGR1 : s.EGR1 = c.EGR1 := by
    rw [(congrArg PsoKCState.EGR1 hfp).symm]; dsimp only [step]; rw [hERK1_2]; rfl
  have hSP1 : s.SP1 = c.SP1 := (congrArg PsoKCState.SP1 hfp).symm
  have hALOX5 : s.ALOX5 = c.ALOX5 := by
    rw [(congrArg PsoKCState.ALOX5 hfp).symm]; dsimp only [step]; rw [hEGR1, hSP1]; rfl
  have hLTB4 : s.LTB4 = c.LTB4 := by
    rw [(congrArg PsoKCState.LTB4 hfp).symm]; dsimp only [step]; rw [hAA, hALOX5]; rfl
  have hALOX12 : s.ALOX12 = c.ALOX12 := (congrArg PsoKCState.ALOX12 hfp).symm.trans hSP1
  have hHETE12 : s.HETE12 = c.HETE12 := by
    rw [(congrArg PsoKCState.HETE12 hfp).symm]; dsimp only [step]; rw [hALOX12, hAA]; rfl
  have hPPARD : s.PPARD = c.PPARD := by
    rw [(congrArg PsoKCState.PPARD hfp).symm]; dsimp only [step]; rw [hHETE12, hPGI2]; rfl
  have hKRT1 : s.KRT1 = c.KRT1 := (congrArg PsoKCState.KRT1 hfp).symm
  have hFLG : s.FLG = c.FLG := by
    rw [(congrArg PsoKCState.FLG hfp).symm]; dsimp only [step]; rw [hSTAT1, hERK1_2, hP38]; rfl
  have hCALML5 : s.CALML5 = c.CALML5 := (congrArg PsoKCState.CALML5 hfp).symm
  have hCXCL3 : s.CXCL3 = c.CXCL3 := (congrArg PsoKCState.CXCL3 hfp).symm.trans hSTAT3
  have hIFNG : s.IFNG = c.IFNG := (congrArg PsoKCState.IFNG hfp).symm.trans hSTAT1
  have hIL12 : s.IL12 = c.IL12 := (congrArg PsoKCState.IL12 hfp).symm.trans hSTAT1
  have hTNFa : s.TNFa = c.TNFa := by
    rw [(congrArg PsoKCState.TNFa hfp).symm]; dsimp only [step]; rw [hCREB1, hEGR1, hNFKB_c]; rfl
  have hIL1B : s.IL1B = c.IL1B := by
    rw [(congrArg PsoKCState.IL1B hfp).symm]; dsimp only [step]; rw [hNFKB_c, hSTAT1]; rfl
  have hCCL2 : s.CCL2 = c.CCL2 := by
    rw [(congrArg PsoKCState.CCL2 hfp).symm]; dsimp only [step]; rw [hNFKB_c, hSTAT1]; rfl
  have hCCL5 : s.CCL5 = c.CCL5 := by
    rw [(congrArg PsoKCState.CCL5 hfp).symm]; dsimp only [step]; rw [hNFKB_c, hSTAT1]; rfl
  have hCCL20 : s.CCL20 = c.CCL20 := (congrArg PsoKCState.CCL20 hfp).symm.trans hSTAT3
  have hCXCL1 : s.CXCL1 = c.CXCL1 := by
    rw [(congrArg PsoKCState.CXCL1 hfp).symm]; dsimp only [step]; rw [hNFKB_c, hSTAT3, hCEBP]; rfl
  have hCXCL2 : s.CXCL2 = c.CXCL2 := (congrArg PsoKCState.CXCL2 hfp).symm.trans hNFKB_c
  have hCXCL5 : s.CXCL5 = c.CXCL5 := by
    rw [(congrArg PsoKCState.CXCL5 hfp).symm]; dsimp only [step]; rw [hSTAT3, hCEBP]; rfl
  have hEP2_g : s.EP2_g = c.EP2_g := by
    rw [(congrArg PsoKCState.EP2_g hfp).symm]; dsimp only [step]; rw [hSTAT3, hSP1]; rfl
  have hEP4_g : s.EP4_g = c.EP4_g := by
    rw [(congrArg PsoKCState.EP4_g hfp).symm]; dsimp only [step]; rw [hNFKB_c, hSTAT3]; rfl
  have hS100A7 : s.S100A7 = c.S100A7 := (congrArg PsoKCState.S100A7 hfp).symm.trans hAP1
  have hS100A8 : s.S100A8 = c.S100A8 := (congrArg PsoKCState.S100A8 hfp).symm.trans hSTAT3
  have hS100A9 : s.S100A9 = c.S100A9 := (congrArg PsoKCState.S100A9 hfp).symm.trans hSTAT3
  have hDEFB4A : s.DEFB4A = c.DEFB4A := by
    rw [(congrArg PsoKCState.DEFB4A hfp).symm]; dsimp only [step]; rw [hNFKB_c, hNFKBIZ]; rfl
  have hHBEGF : s.HBEGF = c.HBEGF := (congrArg PsoKCState.HBEGF hfp).symm.trans hNFKB_c
  have hCSF3 : s.CSF3 = c.CSF3 := by
    rw [(congrArg PsoKCState.CSF3 hfp).symm]; dsimp only [step]; rw [hNFKB_c, hNFKBIZ]; rfl
  have hCCL7 : s.CCL7 = c.CCL7 := (congrArg PsoKCState.CCL7 hfp).symm.trans hSP1
  have hFOXO3 : s.FOXO3 = c.FOXO3 := by
    rw [(congrArg PsoKCState.FOXO3 hfp).symm]; dsimp only [step]; rw [hAKT]; rfl
  have hIL23 : s.IL23 = c.IL23 := (congrArg PsoKCState.IL23 hfp).symm.trans hNFKB_c
  refine ⟨hcond, ?_⟩
  exact eq_of_fields s c hTNFRSF1A hTRAF6 hTAK1 hIKBKB hNFKBIA hNFKBIZ hIKBKG hNFKB_c hTNFAIP3
    hP38 hERK1_2 hJNK hMNK1 hPIK3R1 hPDPK1 hAKT hPRKCA hAP1 hCREB1 hPLCG1 hPRKACA
    hRIPK1 hTRADD hTRAF2 hFADD hCASP8 hCFLAR hIL8 hIL6 hBAD hBCL2 hCDKN1A hCCND1
    hIFNGR hSTAT1 hIL36 hIL17R hCEBP hIL19 hIL22R hSTAT3 hSOCS3 hSOCS1 hSIRT1 hAA
    hcPLA2a hCOX2 hPGE2 hEP2 hEP4 hPGI2 hEGR1 hALOX5 hLTB4 hSP1 hALOX12 hHETE12
    hPPARD hTRAF3IP2 hKRT1 hFLG hCALML5 hCXCL3 hIFNG hIL12 hTNFa hIL1B hCCL2
    hCCL5 hCCL20 hCXCL1 hCXCL2 hCXCL5 hEGFR hVDR hEP2_g hEP4_g hS100A7 hS100A8
    hS100A9 hDEFB4A hHBEGF hCSF3 hCCL7 hFOXO3 hIL23 hEP1 hEP3

/-- Proof of Target 1: Complete global fixed-point dichotomy over all 88 nodes & all 512 inputs. -/
theorem solution_global_fixed_point_dichotomy : TargetGlobalFixedPointDichotomy := by
  refine ⟨?_, ?_, ?_⟩
  · intro inp
    constructor
    · rintro ⟨s, hinp, hfp⟩
      have h := (fixedPoint_eq_canonical s hfp).1
      rwa [hinp] at h
    · intro hcond
      refine ⟨canonicalState inp (nfkbFixedValue inp), rfl, canonicalState_isFixedPoint inp hcond⟩
  · intro inp s hinp hfp
    have h := (fixedPoint_eq_canonical s hfp).2
    rwa [hinp] at h
  · intro inp hcond
    exact ⟨rfl, canonicalState_isFixedPoint inp hcond⟩

/-- Proof of Target 2: Exact steady-state collapse identities and `FLG = false` erratum. -/
theorem solution_steady_state_collapse_and_flg_erratum : TargetSteadyStateCollapseAndFLGErratum := by
  intro s hfp
  have hEGFR : s.EGFR = ((s.EP2 || s.IL17R) || !s.VDR) := (congrArg PsoKCState.EGFR hfp).symm
  have hSTAT1 : s.STAT1 = (s.IFNGR && !s.VDR) := (congrArg PsoKCState.STAT1 hfp).symm
  have hSTAT3 : s.STAT3 = ((s.IL17R || s.EGFR || s.IL22R || !s.SIRT1) && !s.VDR) :=
    (congrArg PsoKCState.STAT3 hfp).symm
  have hERK : s.ERK1_2 = ((s.TAK1 || s.RIPK1 || s.IL22R || s.SOCS1 || s.SOCS3 || s.EGFR) && !s.VDR) :=
    (congrArg PsoKCState.ERK1_2 hfp).symm
  have hCCND1 : s.CCND1 = ((s.STAT3 || s.NFKB) && !s.VDR) := (congrArg PsoKCState.CCND1 hfp).symm
  have hCCL20 : s.CCL20 = s.STAT3 := (congrArg PsoKCState.CCL20 hfp).symm
  have hS100A8 : s.S100A8 = s.STAT3 := (congrArg PsoKCState.S100A8 hfp).symm
  have hS100A9 : s.S100A9 = s.STAT3 := (congrArg PsoKCState.S100A9 hfp).symm
  have hCXCL3 : s.CXCL3 = s.STAT3 := (congrArg PsoKCState.CXCL3 hfp).symm
  have hFLG : s.FLG = (s.STAT1 && !s.ERK1_2 && !s.P38 && !s.IL22R && s.VDR) :=
    (congrArg PsoKCState.FLG hfp).symm
  have hSTAT3_eq : s.STAT3 = !s.VDR := by
    rw [hSTAT3, hEGFR]
    cases s.VDR <;> simp
  have hERK_eq : s.ERK1_2 = !s.VDR := by
    rw [hERK, hEGFR]
    cases s.VDR <;> simp
  have hCCND1_eq : s.CCND1 = !s.VDR := by
    rw [hCCND1, hSTAT3_eq]
    cases s.VDR <;> simp
  have hFLG_eq : s.FLG = false := by
    rw [hFLG, hSTAT1]
    cases s.VDR <;> simp
  exact ⟨hSTAT3_eq, hERK_eq, hCCND1_eq,
    hCCL20.trans hSTAT3_eq, hS100A8.trans hSTAT3_eq,
    hS100A9.trans hSTAT3_eq, hCXCL3.trans hSTAT3_eq, hFLG_eq⟩

/-- Proof of Target 3: Exact therapeutic interventions (`VDR`, `EP2/EP4/EP3` blockade, and
sustained Th17/TNF + prostaglandin psoriatic attractor). -/
theorem solution_therapeutic_interventions : TargetTherapeuticInterventions := by
  refine ⟨?_, ?_, ?_⟩
  · intro inp hVDR
    have hcond : fixedPointCondition inp = true := by
      simp [fixedPointCondition, hVDR]
    have hfp := canonicalState_isFixedPoint inp hcond
    refine ⟨hfp, ?_⟩
    simp [canonicalState, nfkbFixedValue, hVDR]
  · intro inp hPRK
    have hcond : fixedPointCondition inp = true := by
      simp [fixedPointCondition, hPRK]
    have hfp := canonicalState_isFixedPoint inp hcond
    refine ⟨hfp, ?_⟩
    simp [canonicalState, nfkbFixedValue, hPRK]
  · intro inp hVDR hPRK hCyt
    have hcond : fixedPointCondition inp = true := by
      rcases hCyt with h | h <;> simp [fixedPointCondition, h]
    have hfp := canonicalState_isFixedPoint inp hcond
    refine ⟨hfp, ?_⟩
    rcases hCyt with h | h <;> simp [canonicalState, nfkbFixedValue, hVDR, hPRK, h]

end BioProblems.Proofs.PsoriaticKeratinocyteBooleanNetwork
