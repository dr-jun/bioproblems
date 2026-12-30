import BioProblems.Statements.AstrocyteIP3CalciumDynamics

/-!
# Proofs for Mathematical Investigation of IP3-Dependent Calcium Dynamics in Astrocytes

Complete machine-checked Lean 4 proofs for G. Handy, M. Taheri, J. A. White, and
A. Borisyuk (2017), *Journal of Computational Neuroscience* 42:257–273
(DOI:10.1007/s10827-017-0640-1, PMID:28353176, PMC5756620).
-/

namespace BioProblems.AstrocyteIP3CalciumDynamics

/-! ### Section 0: Core Analytical, Derivative, and Kinetic Helpers -/

private lemma hasDerivAt_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hfg : ∀ t, f t = g t) (hd : f' = g') :
    HasDerivAt g g' x := by
  have h1 : f = g := funext hfg
  rw [← h1, ← hd]
  exact h

private lemma q2Fn_pos {P : AstroParams} (hP : P.Valid) {p : ℝ} (hp : 0 ≤ p) :
    0 < q2Fn P p := by
  unfold q2Fn
  have hd1 := hP.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd2 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd3 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  positivity

private lemma mInf_nonneg {P : AstroParams} (hP : P.Valid) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ mInf P p := by
  unfold mInf
  have hd1 := hP.2.2.2.2.2.2.2.2.2.2.2.2.1
  positivity

private lemma mInf_pos {P : AstroParams} (hP : P.Valid) {p : ℝ} (hp : 0 < p) :
    0 < mInf P p := by
  unfold mInf
  have hd1 := hP.2.2.2.2.2.2.2.2.2.2.2.2.1
  positivity

private lemma mInf_strictMono {P : AstroParams} (hP : P.Valid) {p1 p2 : ℝ}
    (hp1 : 0 ≤ p1) (hlt : p1 < p2) : mInf P p1 < mInf P p2 := by
  unfold mInf
  have hd1 := hP.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma nInf_nonneg {P : AstroParams} (hP : P.Valid) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ nInf P c := by
  unfold nInf
  have hd5 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  positivity

private lemma nInf_pos {P : AstroParams} (hP : P.Valid) {c : ℝ} (hc : 0 < c) :
    0 < nInf P c := by
  unfold nInf
  have hd5 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  positivity

private lemma nInf_strictMono {P : AstroParams} (hP : P.Valid) {c1 c2 : ℝ}
    (hc1 : 0 ≤ c1) (hlt : c1 < c2) : nInf P c1 < nInf P c2 := by
  unfold nInf
  have hd5 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma q2Fn_strictMono {P : AstroParams} (hP : P.Valid) (hd13 : P.d1 < P.d3)
    {p1 p2 : ℝ} (hp1 : 0 ≤ p1) (hlt : p1 < p2) : q2Fn P p1 < q2Fn P p2 := by
  unfold q2Fn
  have hd2 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd3 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have h1 : (p1 + P.d1) * (p2 + P.d3) < (p2 + P.d1) * (p1 + P.d3) := by nlinarith
  have h2 := mul_lt_mul_of_pos_left h1 hd2
  linarith

private lemma hInf_pos {P : AstroParams} (hP : P.Valid) {c p : ℝ}
    (hc : 0 ≤ c) (hp : 0 ≤ p) : 0 < hInf P c p := by
  unfold hInf
  have hq := q2Fn_pos hP hp
  positivity

private lemma hInf_strictMono_p {P : AstroParams} (hP : P.Valid) (hd13 : P.d1 < P.d3)
    {c p1 p2 : ℝ} (hc : 0 < c) (hp1 : 0 ≤ p1) (hlt : p1 < p2) :
    hInf P c p1 < hInf P c p2 := by
  unfold hInf
  have hq1 := q2Fn_pos hP hp1
  have hq2 := q2Fn_pos hP (le_trans hp1 (le_of_lt hlt))
  have hqlt := q2Fn_strictMono hP hd13 hp1 hlt
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma tauH_pos {P : AstroParams} (hP : P.Valid) {c p : ℝ}
    (hc : 0 ≤ c) (hp : 0 ≤ p) : 0 < tauH P c p := by
  unfold tauH
  have ha2 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hq := q2Fn_pos hP hp
  positivity

private lemma rhsH_eq {P : AstroParams} (hP : P.Valid) {c p h : ℝ}
    (hc : 0 ≤ c) (hp : 0 ≤ p) :
    rhsH P p c h = P.a2 * (q2Fn P p - (q2Fn P p + c) * h) := by
  unfold rhsH hInf tauH
  have hq := q2Fn_pos hP hp
  have ha2 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hden : q2Fn P p + c ≠ 0 := by linarith
  field_simp [hden, ne_of_gt ha2]

private lemma gIP3R_nonneg {P : AstroParams} (hP : P.Valid) {c p h : ℝ}
    (hc : 0 ≤ c) (hp : 0 ≤ p) (hh : 0 ≤ h) : 0 ≤ gIP3R P c p h := by
  unfold gIP3R
  have hv := hP.2.1
  have hm := mInf_nonneg hP hp
  have hn := nInf_nonneg hP hc
  positivity

private lemma jSERCA_zero {P : AstroParams} (hP : P.Valid) : jSERCA P 0 = 0 := by
  unfold jSERCA
  rw [Real.zero_rpow (by norm_num : (7 / 4 : ℝ) ≠ 0)]
  have _hk := hP.2.2.2.2.2.2.1
  simp

private lemma jSERCA_nonneg {P : AstroParams} (hP : P.Valid) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ jSERCA P c := by
  unfold jSERCA
  have hv := hP.2.2.2.2.2.1
  have hk := hP.2.2.2.2.2.2.1
  have hc74 : 0 ≤ c ^ (7 / 4 : ℝ) := Real.rpow_nonneg hc _
  have hk74 : 0 < P.kSERCA ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hk _
  positivity

private lemma jSERCA_pos {P : AstroParams} (hP : P.Valid) (hv : 0 < P.vSERCA)
    {c : ℝ} (hc : 0 < c) : 0 < jSERCA P c := by
  unfold jSERCA
  have hk := hP.2.2.2.2.2.2.1
  have hc74 : 0 < c ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hc _
  have hk74 : 0 < P.kSERCA ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hk _
  positivity

private lemma jSERCA_lt_vSERCA {P : AstroParams} (hP : P.Valid) (hv : 0 < P.vSERCA)
    {c : ℝ} (hc : 0 ≤ c) : jSERCA P c < P.vSERCA := by
  unfold jSERCA
  have hk := hP.2.2.2.2.2.2.1
  have hc74 : 0 ≤ c ^ (7 / 4 : ℝ) := Real.rpow_nonneg hc _
  have hk74 : 0 < P.kSERCA ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hk _
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

private lemma jSERCA_strictMono {P : AstroParams} (hP : P.Valid) (hv : 0 < P.vSERCA)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hlt : c1 < c2) : jSERCA P c1 < jSERCA P c2 := by
  unfold jSERCA
  have hk := hP.2.2.2.2.2.2.1
  have hk74 : 0 < P.kSERCA ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hk _
  have h1 : 0 ≤ c1 ^ (7 / 4 : ℝ) := Real.rpow_nonneg hc1 _
  have h2 : 0 ≤ c2 ^ (7 / 4 : ℝ) := Real.rpow_nonneg (le_trans hc1 (le_of_lt hlt)) _
  have hpow : c1 ^ (7 / 4 : ℝ) < c2 ^ (7 / 4 : ℝ) :=
    Real.rpow_lt_rpow hc1 hlt (by norm_num)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hcore : c1 ^ (7 / 4 : ℝ) * (c2 ^ (7 / 4 : ℝ) + P.kSERCA ^ (7 / 4 : ℝ)) <
      c2 ^ (7 / 4 : ℝ) * (c1 ^ (7 / 4 : ℝ) + P.kSERCA ^ (7 / 4 : ℝ)) := by nlinarith
  have hscaled := mul_lt_mul_of_pos_left hcore hv
  linarith

private lemma jSERCA_at_kSERCA {P : AstroParams} (hP : P.Valid) :
    jSERCA P P.kSERCA = P.vSERCA / 2 := by
  unfold jSERCA
  have hk := hP.2.2.2.2.2.2.1
  have hk74 : 0 < P.kSERCA ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hk _
  have hne : P.kSERCA ^ (7 / 4 : ℝ) ≠ 0 := ne_of_gt hk74
  field_simp [hne]
  ring

private lemma jSERCA_continuousOn {P : AstroParams} (hP : P.Valid) :
    ContinuousOn (jSERCA P) (Set.Ici 0) := by
  unfold jSERCA
  have hk := hP.2.2.2.2.2.2.1
  have hk74 : 0 < P.kSERCA ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hk _
  have hrpow : ContinuousOn (fun c : ℝ => c ^ (7 / 4 : ℝ)) (Set.Ici 0) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 7 / 4)).continuousOn
  refine ((continuousOn_const.mul hrpow).div (hrpow.add continuousOn_const) ?_)
  intro c hc
  have h0 : 0 ≤ c ^ (7 / 4 : ℝ) := Real.rpow_nonneg hc _
  linarith

private lemma hasDerivAt_jSERCA {P : AstroParams} (hP : P.Valid) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (jSERCA P) (jSERCADeriv P c) c := by
  have hk := hP.2.2.2.2.2.2.1
  have hc74 : 0 < c ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hc _
  have hk74 : 0 < P.kSERCA ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hk _
  have hden : c ^ (7 / 4 : ℝ) + P.kSERCA ^ (7 / 4 : ℝ) ≠ 0 := by linarith
  have hp : HasDerivAt (fun t : ℝ => t ^ (7 / 4 : ℝ)) ((7 / 4 : ℝ) * c ^ (3 / 4 : ℝ)) c := by
    have h := Real.hasDerivAt_rpow_const (p := (7 / 4 : ℝ)) (Or.inl (ne_of_gt hc))
    have hexp : (7 / 4 : ℝ) - 1 = 3 / 4 := by norm_num
    rw [hexp] at h
    exact h
  have hnum : HasDerivAt (fun t : ℝ => P.vSERCA * t ^ (7 / 4 : ℝ))
      (P.vSERCA * ((7 / 4 : ℝ) * c ^ (3 / 4 : ℝ))) c := hp.const_mul P.vSERCA
  have hbot : HasDerivAt (fun t : ℝ => t ^ (7 / 4 : ℝ) + P.kSERCA ^ (7 / 4 : ℝ))
      ((7 / 4 : ℝ) * c ^ (3 / 4 : ℝ)) c :=
    hasDerivAt_eq (hp.add (hasDerivAt_const c (P.kSERCA ^ (7 / 4 : ℝ)))) (fun _ => rfl) (by ring)
  refine hasDerivAt_eq (hnum.div hbot hden) (fun _ => rfl) ?_
  unfold jSERCADeriv
  ring

private lemma jSERCADeriv_nonneg {P : AstroParams} (hP : P.Valid) {c : ℝ} (hc : 0 < c) :
    0 ≤ jSERCADeriv P c := by
  unfold jSERCADeriv
  have hv := hP.2.2.2.2.2.1
  have hk := hP.2.2.2.2.2.2.1
  have hc34 : 0 < c ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hc _
  have hk74 : 0 < P.kSERCA ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hk _
  positivity

private lemma jPMCA_nonneg {P : AstroParams} (hP : P.Valid) (c : ℝ) :
    0 ≤ jPMCA P c := by
  unfold jPMCA
  have hv := hP.2.2.2.2.2.2.2.1
  have hk := hP.2.2.2.2.2.2.2.2.1
  positivity

private lemma jPMCA_strictMono_of_pos {P : AstroParams} (hP : P.Valid)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hlt : c1 < c2) : jPMCA P c1 ≤ jPMCA P c2 := by
  unfold jPMCA
  have hv := hP.2.2.2.2.2.2.2.1
  have hk := hP.2.2.2.2.2.2.2.2.1
  have h1 : 0 < c1 ^ 2 + P.kPMCA ^ 2 := by positivity
  have h2 : 0 < c2 ^ 2 + P.kPMCA ^ 2 := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have hsq : c1 ^ 2 < c2 ^ 2 := by nlinarith
  have hcore : c1 ^ 2 * (c2 ^ 2 + P.kPMCA ^ 2) ≤ c2 ^ 2 * (c1 ^ 2 + P.kPMCA ^ 2) := by
    have hk2 : 0 < P.kPMCA ^ 2 := sq_pos_of_pos hk
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hcore hv
  linarith

private lemma jPMCA_continuous {P : AstroParams} (hP : P.Valid) : Continuous (jPMCA P) := by
  unfold jPMCA
  have hk := hP.2.2.2.2.2.2.2.2.1
  refine (continuous_const.mul (continuous_pow 2)).div
    ((continuous_pow 2).add continuous_const) ?_
  intro c
  positivity

private lemma hasDerivAt_jPMCA {P : AstroParams} (hP : P.Valid) (c : ℝ) :
    HasDerivAt (jPMCA P) (jPMCADeriv P c) c := by
  have hk := hP.2.2.2.2.2.2.2.2.1
  have hden : c ^ 2 + P.kPMCA ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * c) c :=
    hasDerivAt_eq (hasDerivAt_pow 2 c) (fun _ => rfl) (by ring)
  have hnum : HasDerivAt (fun t : ℝ => P.vPMCA * t ^ 2) (P.vPMCA * (2 * c)) c :=
    hsq.const_mul P.vPMCA
  have hbot : HasDerivAt (fun t : ℝ => t ^ 2 + P.kPMCA ^ 2) (2 * c) c :=
    hasDerivAt_eq (hsq.add (hasDerivAt_const c (P.kPMCA ^ 2))) (fun _ => rfl) (by ring)
  refine hasDerivAt_eq (hnum.div hbot hden) (fun _ => rfl) ?_
  unfold jPMCADeriv
  ring

private lemma jPMCADeriv_nonneg {P : AstroParams} (hP : P.Valid) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ jPMCADeriv P c := by
  unfold jPMCADeriv
  have hv := hP.2.2.2.2.2.2.2.1
  have hk := hP.2.2.2.2.2.2.2.2.1
  positivity

private lemma phiPM_continuous {P : AstroParams} (hP : P.Valid) : Continuous (phiPM P) := by
  unfold phiPM
  exact ((continuous_const.mul continuous_id).add (jPMCA_continuous hP)).sub continuous_const

private lemma phiPM_strictMono {P : AstroParams} (hP : P.Valid) :
    StrictMonoOn (phiPM P) (Set.Ici 0) := by
  intro c1 hc1 c2 _ hlt
  unfold phiPM
  have hk := hP.2.2.2.2.1
  have hpmca := jPMCA_strictMono_of_pos hP hc1 hlt
  nlinarith

private lemma hasDerivAt_phiPM {P : AstroParams} (hP : P.Valid) (c : ℝ) :
    HasDerivAt (phiPM P) (phiPMDeriv P c) c := by
  have h1 : HasDerivAt (fun t : ℝ => P.kOut * t) P.kOut c :=
    hasDerivAt_eq ((hasDerivAt_id c).const_mul P.kOut) (fun _ => rfl) (by ring)
  have h2 := h1.add (hasDerivAt_jPMCA hP c)
  refine hasDerivAt_eq (h2.sub (hasDerivAt_const c P.vIn)) (fun _ => rfl) ?_
  unfold phiPMDeriv
  ring

private lemma phiPMDeriv_pos {P : AstroParams} (hP : P.Valid) {c : ℝ} (hc : 0 ≤ c) :
    0 < phiPMDeriv P c := by
  unfold phiPMDeriv
  have hk := hP.2.2.2.2.1
  have hj := jPMCADeriv_nonneg hP hc
  linarith

private lemma jSOC_nonneg {n : ℕ} {P : AstroParams} (hP : P.Valid) {cER : ℝ} (hE : 0 ≤ cER) :
    0 ≤ jSOC n P cER := by
  unfold jSOC
  have hv := hP.2.2.2.2.2.2.2.2.2.1
  have hk := hP.2.2.2.2.2.2.2.2.2.2.1
  positivity

private lemma jSOC_pos {n : ℕ} {P : AstroParams} (hP : P.Valid) (hv : 0 < P.vSOC)
    {cER : ℝ} (hE : 0 ≤ cER) : 0 < jSOC n P cER := by
  unfold jSOC
  have hk := hP.2.2.2.2.2.2.2.2.2.2.1
  positivity

private lemma jSOC_le_vSOC {n : ℕ} {P : AstroParams} (hP : P.Valid) {cER : ℝ} (hE : 0 ≤ cER) :
    jSOC n P cER ≤ P.vSOC := by
  unfold jSOC
  have hv := hP.2.2.2.2.2.2.2.2.2.1
  have hk := hP.2.2.2.2.2.2.2.2.2.2.1
  have hden : 0 < P.kSOC ^ n + cER ^ n := by positivity
  rw [div_le_iff₀ hden]
  have hcn : 0 ≤ cER ^ n := by positivity
  nlinarith

private lemma jSOC_lt_vSOC {n : ℕ} {P : AstroParams} (hP : P.Valid)
    (hv : 0 < P.vSOC) {cER : ℝ} (hE : 0 < cER) : jSOC n P cER < P.vSOC := by
  unfold jSOC
  have hk := hP.2.2.2.2.2.2.2.2.2.2.1
  have hden : 0 < P.kSOC ^ n + cER ^ n := by positivity
  rw [div_lt_iff₀ hden]
  have hcn : 0 < cER ^ n := pow_pos hE n
  nlinarith

private lemma jSOC_at_kSOC {n : ℕ} {P : AstroParams} (hP : P.Valid) :
    jSOC n P P.kSOC = P.vSOC / 2 := by
  unfold jSOC
  have hk := hP.2.2.2.2.2.2.2.2.2.2.1
  have hne : P.kSOC ^ n ≠ 0 := ne_of_gt (pow_pos hk n)
  field_simp [hne]
  ring

private lemma jSOC_strictAnti {n : ℕ} {P : AstroParams} (hP : P.Valid) (hn : 0 < n)
    (hv : 0 < P.vSOC) : StrictAntiOn (jSOC n P) (Set.Ici 0) := by
  intro x hx y hy hlt
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  unfold jSOC
  have hk := hP.2.2.2.2.2.2.2.2.2.2.1
  have h1 : 0 < P.kSOC ^ n + x ^ n := by positivity
  have h2 : 0 < P.kSOC ^ n + y ^ n := by positivity
  rw [div_lt_div_iff₀ h2 h1]
  have hpow : x ^ n < y ^ n := pow_lt_pow_left₀ hlt hx0 (Nat.ne_of_gt hn)
  have hvk : 0 < P.vSOC * P.kSOC ^ n := mul_pos hv (pow_pos hk n)
  have hadd : P.kSOC ^ n + x ^ n < P.kSOC ^ n + y ^ n := by linarith
  exact mul_lt_mul_of_pos_left hadd hvk

private lemma jSOCDeriv_nonpos {n : ℕ} {P : AstroParams} (hP : P.Valid)
    {cER : ℝ} (hE : 0 ≤ cER) : jSOCDeriv n P cER ≤ 0 := by
  unfold jSOCDeriv
  have hv := hP.2.2.2.2.2.2.2.2.2.1
  have hk := hP.2.2.2.2.2.2.2.2.2.2.1
  have hnum : 0 ≤ (n : ℝ) * P.vSOC * P.kSOC ^ n * cER ^ (n - 1) := by positivity
  have hden : 0 < (P.kSOC ^ n + cER ^ n) ^ 2 := by positivity
  rw [div_nonpos_iff]
  right
  exact ⟨by linarith, le_of_lt hden⟩

private lemma jSOCDeriv_neg {n : ℕ} {P : AstroParams} (hP : P.Valid) (hn : 0 < n)
    (hv : 0 < P.vSOC) {cER : ℝ} (hE : 0 < cER) : jSOCDeriv n P cER < 0 := by
  unfold jSOCDeriv
  have hk := hP.2.2.2.2.2.2.2.2.2.2.1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum : 0 < (n : ℝ) * P.vSOC * P.kSOC ^ n * cER ^ (n - 1) := by positivity
  have hden : 0 < (P.kSOC ^ n + cER ^ n) ^ 2 := by positivity
  rw [div_neg_iff]
  right
  exact ⟨by linarith, hden⟩

private lemma psiER_pos {n : ℕ} {P : AstroParams} (hP : P.Valid) {c : ℝ}
    (hphi : 0 < phiPM P c) (hphilt : phiPM P c < P.vSOC) : 0 < psiER n P c := by
  unfold psiER
  have hk := hP.2.2.2.2.2.2.2.2.2.2.1
  have hratio : 0 < P.vSOC / phiPM P c - 1 := by
    rw [sub_pos, one_lt_div hphi]
    exact hphilt
  have hrp : 0 < (P.vSOC / phiPM P c - 1) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hratio _
  positivity

private lemma psiER_pow {n : ℕ} {P : AstroParams} (hn : 0 < n) {c : ℝ}
    (hphi : 0 < phiPM P c) (hphilt : phiPM P c < P.vSOC) :
    psiER n P c ^ n = P.kSOC ^ n * (P.vSOC / phiPM P c - 1) := by
  unfold psiER
  have hratio : 0 < P.vSOC / phiPM P c - 1 := by
    rw [sub_pos, one_lt_div hphi]
    exact hphilt
  rw [mul_pow]
  congr 1
  rw [← Real.rpow_natCast ((P.vSOC / phiPM P c - 1) ^ (1 / (n : ℝ))) n,
    ← Real.rpow_mul (le_of_lt hratio)]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [one_div_mul_cancel hnR, Real.rpow_one]

private lemma jSOC_psiER {n : ℕ} {P : AstroParams} (hP : P.Valid) (hn : 0 < n) {c : ℝ}
    (hphi : 0 < phiPM P c) (hphilt : phiPM P c < P.vSOC) :
    jSOC n P (psiER n P c) = phiPM P c := by
  unfold jSOC
  rw [psiER_pow hn hphi hphilt]
  have hk := hP.2.2.2.2.2.2.2.2.2.2.1
  have hkn : P.kSOC ^ n ≠ 0 := ne_of_gt (pow_pos hk n)
  have hv : P.vSOC ≠ 0 := ne_of_gt (lt_trans hphi hphilt)
  have hp : phiPM P c ≠ 0 := ne_of_gt hphi
  field_simp [hkn, hv, hp]
  ring

private lemma psiER_eq_of_jSOC {n : ℕ} {P : AstroParams} (hP : P.Valid) (hn : 0 < n)
    (hv : 0 < P.vSOC) {c cER : ℝ} (hE : 0 < cER) (heq : jSOC n P cER = phiPM P c) :
    cER = psiER n P c := by
  have hphi : 0 < phiPM P c := heq ▸ jSOC_pos hP hv (le_of_lt hE)
  have hphilt : phiPM P c < P.vSOC := heq ▸ jSOC_lt_vSOC hP hv hE
  have hj := jSOC_psiER hP hn hphi hphilt
  have hpsi : 0 < psiER n P c := psiER_pos hP hphi hphilt
  have hanti := jSOC_strictAnti hP hn hv
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti (le_of_lt hE) (le_of_lt hpsi) hlt
    linarith
  · have := hanti (le_of_lt hpsi) (le_of_lt hE) hgt
    linarith

private lemma psiER_strictAnti {n : ℕ} {P : AstroParams} (hP : P.Valid) (hn : 0 < n)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hlt : c1 < c2)
    (hphi1 : 0 < phiPM P c1) (hphi2 : phiPM P c2 < P.vSOC) :
    psiER n P c2 < psiER n P c1 := by
  unfold psiER
  have hk := hP.2.2.2.2.2.2.2.2.2.2.1
  have hphilt : phiPM P c1 < phiPM P c2 :=
    phiPM_strictMono hP hc1 (le_trans hc1 (le_of_lt hlt)) hlt
  have hphi2pos : 0 < phiPM P c2 := lt_trans hphi1 hphilt
  have hv : 0 < P.vSOC := lt_trans hphi2pos hphi2
  have hr2 : 0 < P.vSOC / phiPM P c2 - 1 := by
    rw [sub_pos, one_lt_div hphi2pos]
    exact hphi2
  have hdiv : P.vSOC / phiPM P c2 < P.vSOC / phiPM P c1 :=
    div_lt_div_of_pos_left hv hphi1 hphilt
  have hnR : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hrpow : (P.vSOC / phiPM P c2 - 1) ^ (1 / (n : ℝ)) <
      (P.vSOC / phiPM P c1 - 1) ^ (1 / (n : ℝ)) :=
    Real.rpow_lt_rpow (le_of_lt hr2) (by linarith) hnR
  exact mul_lt_mul_of_pos_left hrpow hk

private lemma psiER_continuousOn {n : ℕ} {P : AstroParams} (hP : P.Valid)
    {a b : ℝ} (ha : 0 ≤ a) (hphiA : 0 < phiPM P a) :
    ContinuousOn (psiER n P) (Set.Icc a b) := by
  unfold psiER
  have hnR : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hinner : ContinuousOn (fun c : ℝ => P.vSOC / phiPM P c - 1) (Set.Icc a b) := by
    refine (continuousOn_const.div (phiPM_continuous hP).continuousOn ?_).sub continuousOn_const
    intro c hc
    have hphi : 0 < phiPM P c := by
      rcases eq_or_lt_of_le hc.1 with rfl | hlt
      · exact hphiA
      · exact lt_trans hphiA (phiPM_strictMono hP ha (le_trans ha hc.1) hlt)
    exact ne_of_gt hphi
  exact continuousOn_const.mul ((Real.continuous_rpow_const hnR).comp_continuousOn hinner)

private lemma fEq_continuousOn {n : ℕ} {P : AstroParams} (hP : P.Valid)
    {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hphiA : 0 < phiPM P a) :
    ContinuousOn (fEq n P p) (Set.Icc a b) := by
  unfold fEq jERNet jIP3R gIP3R jERLeak mInf nInf hInf
  have hd5 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq := q2Fn_pos hP hp
  have hpsi := psiER_continuousOn (n := n) (b := b) hP ha hphiA
  have hnC : ContinuousOn (fun c : ℝ => c / (c + P.d5)) (Set.Icc a b) := by
    refine continuousOn_id.div (continuousOn_id.add continuousOn_const) ?_
    intro c hc; linarith [hc.1]
  have hhC : ContinuousOn (fun c : ℝ => q2Fn P p / (q2Fn P p + c)) (Set.Icc a b) := by
    refine continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_
    intro c hc; linarith [hc.1]
  have hgC : ContinuousOn
      (fun c : ℝ => P.vIP3R * (p / (p + P.d1)) ^ 3 * (c / (c + P.d5)) ^ 3 *
        (q2Fn P p / (q2Fn P p + c)) ^ 3) (Set.Icc a b) :=
    ((continuousOn_const.mul (hnC.pow 3)).mul (hhC.pow 3))
  have hserca : ContinuousOn (jSERCA P) (Set.Icc a b) :=
    (jSERCA_continuousOn hP).mono (fun c hc => le_trans ha hc.1)
  exact ((hgC.mul (hpsi.sub continuousOn_id)).add
    (continuousOn_const.mul (hpsi.sub continuousOn_id))).sub hserca

private lemma hasDerivAt_psiER {n : ℕ} {P : AstroParams} (hP : P.Valid) (hn : 0 < n)
    {c : ℝ} (hphi : 0 < phiPM P c) (hphilt : phiPM P c < P.vSOC) :
    HasDerivAt (psiER n P) (phiPMDeriv P c / jSOCDeriv n P (psiER n P c)) c := by
  have hk := hP.2.2.2.2.2.2.2.2.2.2.1
  have hv : 0 < P.vSOC := lt_trans hphi hphilt
  have hratio : 0 < P.vSOC / phiPM P c - 1 := by
    rw [sub_pos, one_lt_div hphi]
    exact hphilt
  have hphi_d := hasDerivAt_phiPM hP c
  have hdiv_d : HasDerivAt (fun t : ℝ => P.vSOC / phiPM P t - 1)
      (-(P.vSOC * phiPMDeriv P c) / phiPM P c ^ 2) c := by
    have h1 := (hasDerivAt_const c P.vSOC).div hphi_d (ne_of_gt hphi)
    refine hasDerivAt_eq (h1.sub (hasDerivAt_const c (1 : ℝ))) (fun _ => rfl) ?_
    ring
  have hrp_d := (Real.hasDerivAt_rpow_const (p := (1 / (n : ℝ)))
    (Or.inl (ne_of_gt hratio))).comp c hdiv_d
  have hfull := hrp_d.const_mul P.kSOC
  refine hasDerivAt_eq hfull (fun _ => rfl) ?_
  set cER := psiER n P c
  have hcER_pos : 0 < cER := psiER_pos hP hphi hphilt
  have hpow : cER ^ n = P.kSOC ^ n * (P.vSOC / phiPM P c - 1) := psiER_pow hn hphi hphilt
  have hphi_eq : phiPM P c = jSOC n P cER := (jSOC_psiER hP hn hphi hphilt).symm
  have h1 : (P.vSOC / phiPM P c - 1) ^ (1 / (n : ℝ) - 1) =
      (cER / P.kSOC) / (P.vSOC / phiPM P c - 1) := by
    rw [Real.rpow_sub hratio, Real.rpow_one]
    have hcER_def : cER / P.kSOC = (P.vSOC / phiPM P c - 1) ^ (1 / (n : ℝ)) := by
      dsimp only [cER, psiER]
      field_simp [ne_of_gt hk]
    rw [hcER_def]
  rw [h1]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hcER_split : cER ^ n = cER * cER ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  have hratio_eq : P.vSOC / phiPM P c - 1 = cER ^ n / P.kSOC ^ n := by
    have hkn : P.kSOC ^ n ≠ 0 := ne_of_gt (pow_pos hk n)
    rw [eq_div_iff hkn]
    linarith [hpow]
  rw [hratio_eq, hphi_eq]
  unfold jSOC jSOCDeriv
  have hkn : P.kSOC ^ n ≠ 0 := ne_of_gt (pow_pos hk n)
  have hcERn : cER ^ n ≠ 0 := ne_of_gt (pow_pos hcER_pos n)
  have hcERm : cER ^ (n - 1) ≠ 0 := ne_of_gt (pow_pos hcER_pos (n - 1))
  have hden : P.kSOC ^ n + cER ^ n ≠ 0 := by positivity
  field_simp [ne_of_gt hk, ne_of_gt hv, hnR, hkn, hcERn, hcERm, hden, ne_of_gt hcER_pos]
  rw [hcER_split]
  ring

private lemma hasDerivAt_fEq {n : ℕ} {P : AstroParams} (hP : P.Valid) (hn : 0 < n)
    {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c) (hphi : 0 < phiPM P c) (hphilt : phiPM P c < P.vSOC) :
    let cER := psiER n P c
    let ac := equilAc P p c cER
    let aE := equilAE P p c
    let ah := equilAh P p c cER
    let bE := jSOCDeriv n P cER
    HasDerivAt (fEq n P p)
      (ac + ah * (-(q2Fn P p / (q2Fn P p + c) ^ 2)) + aE * (phiPMDeriv P c / bE)) c := by
  have hd5 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq := q2Fn_pos hP hp
  have hn_d : HasDerivAt (nInf P) (P.d5 / (c + P.d5) ^ 2) c := by
    have hbot : HasDerivAt (fun t => t + P.d5) 1 c :=
      hasDerivAt_eq ((hasDerivAt_id c).add (hasDerivAt_const c P.d5)) (fun _ => rfl) (by ring)
    have h := (hasDerivAt_id c).div hbot (by linarith)
    refine hasDerivAt_eq h (fun _ => rfl) ?_
    simp [id]
  have hh_d : HasDerivAt (fun t => hInf P t p) (-(q2Fn P p / (q2Fn P p + c) ^ 2)) c := by
    have hbot : HasDerivAt (fun t => q2Fn P p + t) 1 c :=
      hasDerivAt_eq ((hasDerivAt_const c (q2Fn P p)).add (hasDerivAt_id c)) (fun _ => rfl) (by ring)
    have h := (hasDerivAt_const c (q2Fn P p)).div hbot (by linarith)
    refine hasDerivAt_eq h (fun _ => rfl) ?_
    ring
  have hn3_d : HasDerivAt (fun t => nInf P t ^ 3)
      (3 * nInf P c ^ 2 * (P.d5 / (c + P.d5) ^ 2)) c :=
    hasDerivAt_eq ((hasDerivAt_pow 3 (nInf P c)).comp c hn_d) (fun _ => rfl) (by ring)
  have hh3_d : HasDerivAt (fun t => hInf P t p ^ 3)
      (3 * hInf P c p ^ 2 * (-(q2Fn P p / (q2Fn P p + c) ^ 2))) c :=
    hasDerivAt_eq ((hasDerivAt_pow 3 (hInf P c p)).comp c hh_d) (fun _ => rfl) (by ring)
  have hg_d : HasDerivAt (fun t => gIP3R P t p (hInf P t p))
      (P.vIP3R * mInf P p ^ 3 *
        (3 * nInf P c ^ 2 * (P.d5 / (c + P.d5) ^ 2) * hInf P c p ^ 3 +
          nInf P c ^ 3 * (3 * hInf P c p ^ 2 * (-(q2Fn P p / (q2Fn P p + c) ^ 2))))) c := by
    have hprod := hn3_d.mul hh3_d
    refine hasDerivAt_eq (hprod.const_mul (P.vIP3R * mInf P p ^ 3))
      (fun t => by simp only [Pi.mul_apply]; unfold gIP3R; ring) ?_
    ring
  have hpsi_d := hasDerivAt_psiER hP hn hphi hphilt
  have hdiff_d : HasDerivAt (fun t => psiER n P t - t)
      (phiPMDeriv P c / jSOCDeriv n P (psiER n P c) - 1) c :=
    hasDerivAt_eq (hpsi_d.sub (hasDerivAt_id c)) (fun _ => rfl) (by ring)
  have htot_g : HasDerivAt (fun t => (gIP3R P t p (hInf P t p) + P.vERLeak) * (psiER n P t - t))
      ((P.vIP3R * mInf P p ^ 3 *
        (3 * nInf P c ^ 2 * (P.d5 / (c + P.d5) ^ 2) * hInf P c p ^ 3 +
          nInf P c ^ 3 * (3 * hInf P c p ^ 2 * (-(q2Fn P p / (q2Fn P p + c) ^ 2))))) *
          (psiER n P c - c) +
        (gIP3R P c p (hInf P c p) + P.vERLeak) *
          (phiPMDeriv P c / jSOCDeriv n P (psiER n P c) - 1)) c := by
    have h1 : HasDerivAt (fun t => gIP3R P t p (hInf P t p) + P.vERLeak)
        (P.vIP3R * mInf P p ^ 3 *
          (3 * nInf P c ^ 2 * (P.d5 / (c + P.d5) ^ 2) * hInf P c p ^ 3 +
            nInf P c ^ 3 * (3 * hInf P c p ^ 2 * (-(q2Fn P p / (q2Fn P p + c) ^ 2))))) c :=
      hasDerivAt_eq (hg_d.add (hasDerivAt_const c P.vERLeak)) (fun _ => rfl) (by ring)
    exact hasDerivAt_eq (h1.mul hdiff_d) (fun _ => rfl) (by ring)
  have hserca_d := hasDerivAt_jSERCA hP hc
  refine hasDerivAt_eq (htot_g.sub hserca_d)
    (fun t => by simp only [Pi.sub_apply]; unfold fEq jERNet jIP3R jERLeak; ring) ?_
  unfold equilAc equilAE equilAh
  ring

private lemma existsUnique_phiPM_zero {P : AstroParams} (hP : P.Valid) :
    ∃! cMin : ℝ, 0 ≤ cMin ∧ phiPM P cMin = 0 := by
  have hk := hP.2.2.2.2.1
  have hvIn := hP.2.2.2.1
  have h0 : phiPM P 0 ≤ 0 := by
    unfold phiPM jPMCA; simp; linarith
  have hhi : 0 ≤ phiPM P (P.vIn / P.kOut) := by
    unfold phiPM
    have h1 : P.kOut * (P.vIn / P.kOut) = P.vIn := mul_div_cancel₀ P.vIn (ne_of_gt hk)
    rw [h1]
    linarith [jPMCA_nonneg hP (P.vIn / P.kOut)]
  have hb : 0 ≤ P.vIn / P.kOut := div_nonneg hvIn (le_of_lt hk)
  have hivt := intermediate_value_Icc hb (phiPM_continuous hP).continuousOn
  obtain ⟨cMin, hcMin, heq⟩ := hivt ⟨h0, hhi⟩
  refine ⟨cMin, ⟨hcMin.1, heq⟩, ?_⟩
  intro y ⟨hy0, hyeq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := phiPM_strictMono hP hy0 hcMin.1 hlt
    linarith
  · have := phiPM_strictMono hP hcMin.1 hy0 hgt
    linarith

private lemma existsUnique_phiPM_vSOC {P : AstroParams} (hP : P.Valid) (hvSOC : 0 < P.vSOC) :
    ∃! cMax : ℝ, 0 < cMax ∧ phiPM P cMax = P.vSOC := by
  have hk := hP.2.2.2.2.1
  have hvIn := hP.2.2.2.1
  have h0 : phiPM P 0 ≤ 0 := by
    unfold phiPM jPMCA; simp; linarith
  have hhi : P.vSOC ≤ phiPM P ((P.vIn + P.vSOC) / P.kOut) := by
    unfold phiPM
    have h1 : P.kOut * ((P.vIn + P.vSOC) / P.kOut) = P.vIn + P.vSOC :=
      mul_div_cancel₀ _ (ne_of_gt hk)
    rw [h1]
    linarith [jPMCA_nonneg hP ((P.vIn + P.vSOC) / P.kOut)]
  have hb : 0 ≤ (P.vIn + P.vSOC) / P.kOut := by positivity
  have hivt := intermediate_value_Icc hb (phiPM_continuous hP).continuousOn
  obtain ⟨cMax, hcMax, heq⟩ := hivt ⟨by linarith, hhi⟩
  have hcMax_pos : 0 < cMax := by
    rcases eq_or_lt_of_le hcMax.1 with hzero | hpos
    · rw [← hzero] at heq; linarith
    · exact hpos
  refine ⟨cMax, ⟨hcMax_pos, heq⟩, ?_⟩
  intro y ⟨hy0, hyeq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := phiPM_strictMono hP (le_of_lt hy0) (le_of_lt hcMax_pos) hlt
    linarith
  · have := phiPM_strictMono hP (le_of_lt hcMax_pos) (le_of_lt hy0) hgt
    linarith

/-! ### Theorem 1: Coordinate Equivalence, Positive Invariance & Basal Equilibrium -/

theorem solution_coordinate_equivalence_invariance_and_basal_equilibrium :
    StatementCoordinateEquivalencePositiveInvarianceAndBasalEquilibrium := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- (a) Exact coordinate equivalence and FD1 J_partial identity
  · intro n P p c ctot cER h hP
    have hgam : P.gamma ≠ 0 := ne_of_gt hP.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold cEROf ctotOf; field_simp [hgam]; ring
    · unfold cEROf ctotOf; field_simp [hgam]; ring
    · unfold rhsCtot rhsC rhsCER; ring
    · unfold rhsC jPartial jPM; ring
  -- (b) Positive invariance of {c >= 0, c_ER >= 0, h in [0, 1]} and global dissipativity
  · intro n P p c cER h hP hp hc hE hh0 _hh1
    have hgam : P.gamma ≠ 0 := ne_of_gt hP.1
    have hcoord : ∀ x, cEROf P x (ctotOf P x cER) = cER := by
      intro x; unfold cEROf ctotOf; field_simp [hgam]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold rhsC jERNet jIP3R gIP3R nInf jERLeak jPM jECSAdd jPMCA
      rw [hcoord 0, jSERCA_zero hP]
      have hleak : 0 ≤ P.vERLeak * cER := mul_nonneg (le_of_lt hP.2.2.1) hE
      have hvIn := hP.2.2.2.1
      have hdel := hP.2.2.2.2.2.2.2.2.2.2.2.1
      have hsoc := jSOC_nonneg (n := n) hP hE
      have h1 : P.vIP3R * mInf P p ^ 3 * ((0 : ℝ) / (0 + P.d5)) ^ 3 * h ^ 3 * (cER - 0) = 0 := by simp
      have h2 : P.vPMCA * (0 : ℝ) ^ 2 / ((0 : ℝ) ^ 2 + P.kPMCA ^ 2) = 0 := by simp
      rw [h1, h2]
      have hpm : 0 ≤ P.delta * (P.vIn - P.kOut * 0 - 0 + jSOC n P cER) := by
        apply mul_nonneg (le_of_lt hdel); linarith
      linarith
    · unfold rhsCER jERNet jIP3R jERLeak
      have hgam_pos := hP.1
      have hg := gIP3R_nonneg hP hc hp hh0
      have hleak := hP.2.2.1
      have hserca := jSERCA_nonneg hP hc
      have hsum : 0 ≤ gIP3R P c p h * c + P.vERLeak * c + jSERCA P c := by
        have h1 : 0 ≤ gIP3R P c p h * c := mul_nonneg hg hc
        have h2 : 0 ≤ P.vERLeak * c := mul_nonneg (le_of_lt hleak) hc
        linarith
      have hrew : -P.gamma * (gIP3R P c p h * (0 - c) + P.vERLeak * (0 - c) - jSERCA P c) =
          P.gamma * (gIP3R P c p h * c + P.vERLeak * c + jSERCA P c) := by ring
      rw [hrew]
      exact mul_nonneg (le_of_lt hgam_pos) hsum
    · rw [rhsH_eq hP hc hp]
      have ha2 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hq := q2Fn_pos hP hp
      nlinarith
    · rw [rhsH_eq hP hc hp]
      have ha2 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      nlinarith
    · unfold rhsCtot jPM jECSAdd
      rw [hcoord c]
      have hdel := hP.2.2.2.2.2.2.2.2.2.2.2.1
      have hpmca := jPMCA_nonneg hP c
      have hsoc := jSOC_le_vSOC (n := n) hP hE
      nlinarith
  -- (c) Phase III Thapsigargin + zero extracellular Ca2+ washout
  · intro n P c cER hP hvIn hvSOC hvSERCA hc _hE
    have hgam : P.gamma ≠ 0 := ne_of_gt hP.1
    have hcoord : cEROf P c (ctotOf P c cER) = cER := by
      unfold cEROf ctotOf; field_simp [hgam]; ring
    have hdel := hP.2.2.2.2.2.2.2.2.2.2.2.1
    have hkout := hP.2.2.2.2.1
    have hpmca := jPMCA_nonneg hP c
    have hrhs_ctot : rhsCtot n P c (ctotOf P c cER) = -P.delta * (P.kOut * c + jPMCA P c) := by
      unfold rhsCtot jPM jECSAdd jSOC
      rw [hcoord, hvIn, hvSOC]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hrhs_ctot]; nlinarith
    · intro hcpos
      rw [hrhs_ctot]
      have h1 : 0 < P.kOut * c + jPMCA P c := by linarith [mul_pos hkout hcpos]
      nlinarith
    · constructor
      · intro ⟨h1, h2⟩
        have hc0 : c = 0 := by
          rcases eq_or_lt_of_le hc with h0 | hpos
          · exact h0.symm
          · exfalso
            rw [hrhs_ctot] at h2
            have hkc : 0 < P.kOut * c + jPMCA P c := by linarith [mul_pos hkout hpos]
            nlinarith
        subst hc0
        have hleak := hP.2.2.1
        have h1' : P.vERLeak * cER = 0 := by
          unfold rhsC jERNet jIP3R gIP3R mInf jERLeak jSERCA at h1
          rw [hcoord, hvSERCA] at h1
          have hr2 : P.delta * jPM n P 0 cER = 0 := by
            unfold rhsCtot at h2; rw [hcoord] at h2; exact h2
          rw [hr2] at h1
          have hzero1 : P.vIP3R * ((0 : ℝ) / (0 + P.d1)) ^ 3 * nInf P 0 ^ 3 * 1 ^ 3 * (cER - 0) = 0 := by simp
          have hzero2 : (0 : ℝ) * (0 : ℝ) ^ (7 / 4 : ℝ) / ((0 : ℝ) ^ (7 / 4 : ℝ) + P.kSERCA ^ (7 / 4 : ℝ)) = 0 := by simp
          rw [hzero1, hzero2] at h1
          linarith
        exact ⟨rfl, (mul_eq_zero.mp h1').resolve_left (ne_of_gt hleak)⟩
      · rintro ⟨rfl, rfl⟩
        constructor
        · unfold rhsC jERNet jIP3R gIP3R mInf jERLeak jSERCA jPM jECSAdd jPMCA jSOC
          rw [hcoord, hvIn, hvSOC, hvSERCA]
          simp
        · rw [hrhs_ctot]; unfold jPMCA; simp
  -- (d) Exact equilibrium invariance, universal bracket & existence for all p >= 0
  · intro n P p hP hn hvSOC hvSERCA hp
    have hgam : P.gamma ≠ 0 := ne_of_gt hP.1
    have hdel := hP.2.2.2.2.2.2.2.2.2.2.2.1
    have hcoord : ∀ c cER, cEROf P c (ctotOf P c cER) = cER := by
      intro c cER; unfold cEROf ctotOf; field_simp [hgam]; ring
    have heq_iff : ∀ c cER h : ℝ, 0 ≤ c → 0 ≤ cER →
        ((rhsC n P p c (ctotOf P c cER) h = 0 ∧
          rhsCtot n P c (ctotOf P c cER) = 0 ∧
          rhsH P p c h = 0) ↔
         (h = hInf P c p ∧
          jSOC n P cER = phiPM P c ∧
          (gIP3R P c p h + P.vERLeak) * (cER - c) = jSERCA P c)) := by
      intro c cER h hc _
      have htau := tauH_pos hP hc hp
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hh : h = hInf P c p := by
          unfold rhsH at h3
          have := (div_eq_zero_iff.mp h3).resolve_right (ne_of_gt htau)
          linarith
        have hpm0 : jPM n P c cER = 0 := by
          unfold rhsCtot at h2; rw [hcoord] at h2
          exact (mul_eq_zero.mp h2).resolve_left (ne_of_gt hdel)
        have hsoc : jSOC n P cER = phiPM P c := by
          unfold jPM jECSAdd at hpm0; unfold phiPM; linarith
        have her : (gIP3R P c p h + P.vERLeak) * (cER - c) = jSERCA P c := by
          unfold rhsC jERNet jIP3R jERLeak at h1
          rw [hcoord, hpm0] at h1
          linarith
        exact ⟨hh, hsoc, her⟩
      · rintro ⟨hh, hsoc, her⟩
        have hpm0 : jPM n P c cER = 0 := by
          unfold jPM jECSAdd; unfold phiPM at hsoc; linarith
        refine ⟨?_, ?_, ?_⟩
        · unfold rhsC jERNet jIP3R jERLeak
          rw [hcoord, hpm0]; linarith
        · unfold rhsCtot; rw [hcoord, hpm0]; ring
        · unfold rhsH; rw [hh]; simp
    refine ⟨existsUnique_phiPM_zero hP, existsUnique_phiPM_vSOC hP hvSOC, heq_iff, ?_⟩
    intro cMin cMax hcMin0 hphiMin hcMaxPos hphiMax
    have hcMinMax : cMin < cMax := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · linarith
      · have := phiPM_strictMono hP (le_of_lt hcMaxPos) hcMin0 hgt
        linarith
    refine ⟨hcMinMax, ?_, ?_⟩
    · intro c cER h hc hE h1 h2 h3
      obtain ⟨hh, hsoc, her⟩ := (heq_iff c cER h hc hE).mp ⟨h1, h2, h3⟩
      have hcpos : 0 < c := by
        rcases eq_or_lt_of_le hc with rfl | hpos
        · exfalso
          rw [jSERCA_zero hP] at her
          have hg0 : gIP3R P 0 p h = 0 := by
            unfold gIP3R nInf; simp
          rw [hg0, zero_add, sub_zero] at her
          have hE0 : cER = 0 := (mul_eq_zero.mp her).resolve_left (ne_of_gt hP.2.2.1)
          rw [hE0] at hsoc
          have hsoc0 : jSOC n P 0 = P.vSOC := by
            unfold jSOC
            rw [zero_pow (Nat.ne_of_gt hn), add_zero]
            have hkn : P.kSOC ^ n ≠ 0 := ne_of_gt (pow_pos hP.2.2.2.2.2.2.2.2.2.2.1 n)
            field_simp [hkn]
          have hphi0 : phiPM P 0 ≤ 0 := by
            unfold phiPM jPMCA; simp; linarith [hP.2.2.2.1]
          linarith
        · exact hpos
      have hh0 : 0 ≤ h := hh ▸ le_of_lt (hInf_pos hP hc hp)
      have hgpos : 0 < gIP3R P c p h + P.vERLeak :=
        add_pos_of_nonneg_of_pos (gIP3R_nonneg hP hc hp hh0) hP.2.2.1
      have hsercapos : 0 < jSERCA P c := jSERCA_pos hP hvSERCA hcpos
      have hcERgt : c < cER := by
        have hdiff : 0 < cER - c := by nlinarith
        linarith
      have hEpos : 0 < cER := lt_trans hcpos hcERgt
      have hphipos : 0 < phiPM P c := hsoc ▸ jSOC_pos hP hvSOC hE
      have hphilt : phiPM P c < P.vSOC := hsoc ▸ jSOC_lt_vSOC hP hvSOC hEpos
      have hgtMin : cMin < c := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith
        · have := phiPM_strictMono hP hc hcMin0 hlt; linarith
      have hltMax : c < cMax := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith
        · have := phiPM_strictMono hP (le_of_lt hcMaxPos) hc hgt; linarith
      have hpsi : cER = psiER n P c := psiER_eq_of_jSOC hP hn hvSOC hEpos hsoc
      have hjpart : jPartial P c cER p h = -(P.delta * jSOC n P cER) := by
        have hsplit : rhsC n P p c (ctotOf P c cER) h =
            jPartial P c cER p h + P.delta * jSOC n P cER := by
          unfold rhsC jPartial jPM; rw [hcoord]; ring
        linarith
      exact ⟨hgtMin, hltMax, hcERgt, hpsi, hjpart⟩
    · -- Existence of equilibrium cStar in (cMin, cMax) via pure IVT on [cLo, cHi]
      set m := (cMin + cMax) / 2
      have hm_gt : cMin < m := by dsimp only [m]; linarith
      have hm_lt : m < cMax := by dsimp only [m]; linarith
      have hm_pos : 0 < m := by dsimp only [m]; linarith
      have hphim_lt : phiPM P m < P.vSOC := by
        have := phiPM_strictMono hP (le_of_lt hm_pos) (le_of_lt hcMaxPos) hm_lt; linarith
      set M := cMax + P.vSERCA / P.vERLeak + 1
      have hM_gt_cMax : cMax < M := by
        have : 0 < P.vSERCA / P.vERLeak := div_pos hvSERCA hP.2.2.1
        linarith
      have hM_pos : 0 < M := lt_trans hcMaxPos hM_gt_cMax
      have hM_gt_m : m < M := lt_trans hm_lt hM_gt_cMax
      set yLo := jSOC n P M
      set yHi := max (phiPM P m) (jSOC n P m)
      have hyLo_pos : 0 < yLo := jSOC_pos hP hvSOC (le_of_lt hM_pos)
      have hyLo_lt_jm : yLo < jSOC n P m :=
        jSOC_strictAnti hP hn hvSOC (le_of_lt hm_pos) (le_of_lt hM_pos) hM_gt_m
      have hyLo_lt_yHi : yLo < yHi := lt_of_lt_of_le hyLo_lt_jm (le_max_right _ _)
      have hyHi_lt_vSOC : yHi < P.vSOC :=
        max_lt hphim_lt (jSOC_lt_vSOC hP hvSOC hm_pos)
      have hivt_lo := intermediate_value_Icc (le_of_lt hcMinMax) (phiPM_continuous hP).continuousOn
      obtain ⟨cLo, hcLo_mem, hphiLo⟩ :=
        hivt_lo (show yLo ∈ Set.Icc (phiPM P cMin) (phiPM P cMax) from ⟨by linarith, by linarith⟩)
      have hivt_hi := intermediate_value_Icc (le_of_lt hm_lt) (phiPM_continuous hP).continuousOn
      obtain ⟨cHi, hcHi_mem, hphiHi⟩ :=
        hivt_hi (show yHi ∈ Set.Icc (phiPM P m) (phiPM P cMax) from
          ⟨le_max_left _ _, le_of_lt (hphiMax ▸ hyHi_lt_vSOC)⟩)
      have hcLo_gt_min : cMin < cLo := by
        rcases eq_or_lt_of_le hcLo_mem.1 with rfl | hlt
        · linarith
        · exact hlt
      have hcLo_pos : 0 < cLo := lt_of_le_of_lt hcMin0 hcLo_gt_min
      have hcHi_pos : 0 < cHi := lt_of_lt_of_le hm_pos hcHi_mem.1
      have hcHi_lt_max : cHi < cMax := by
        rcases eq_or_lt_of_le hcHi_mem.2 with rfl | hlt
        · linarith
        · exact hlt
      have hcLo_lt_cHi : cLo < cHi := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith
        · have := phiPM_strictMono hP (le_of_lt hcHi_pos) (le_of_lt hcLo_pos) hgt
          linarith
      have hpsiLo : psiER n P cLo = M :=
        (psiER_eq_of_jSOC hP hn hvSOC hM_pos hphiLo.symm).symm
      have hfLo_pos : 0 < fEq n P p cLo := by
        unfold fEq jERNet jIP3R jERLeak
        rw [hpsiLo]
        have hg_nn := gIP3R_nonneg hP (le_of_lt hcLo_pos) hp
          (le_of_lt (hInf_pos hP (le_of_lt hcLo_pos) hp))
        have hdiff_gt : P.vSERCA / P.vERLeak < M - cLo := by
          have : cLo ≤ cMax := hcLo_mem.2
          dsimp only [M]; linarith
        have hleak_gt : P.vSERCA < P.vERLeak * (M - cLo) := by
          have h1 := mul_lt_mul_of_pos_left hdiff_gt hP.2.2.1
          rwa [mul_div_cancel₀ P.vSERCA (ne_of_gt hP.2.2.1)] at h1
        have hserca_lt := jSERCA_lt_vSERCA hP hvSERCA (le_of_lt hcLo_pos)
        have hdiff_pos : 0 < M - cLo := lt_trans (div_pos hvSERCA hP.2.2.1) hdiff_gt
        nlinarith
      have hpsiHi_le : psiER n P cHi ≤ cHi := by
        have hpsiHi_pos := psiER_pos (n := n) hP (by linarith) (by linarith)
        have hj_eq : jSOC n P (psiER n P cHi) = phiPM P cHi :=
          jSOC_psiER hP hn (by linarith) (by linarith)
        have hle_m : psiER n P cHi ≤ m := by
          by_contra hgt; push Not at hgt
          have := jSOC_strictAnti hP hn hvSOC (le_of_lt hm_pos) (le_of_lt hpsiHi_pos) hgt
          have : jSOC n P m ≤ yHi := le_max_right _ _
          linarith
        exact le_trans hle_m hcHi_mem.1
      have hfHi_neg : fEq n P p cHi < 0 := by
        unfold fEq jERNet jIP3R jERLeak
        have hg_nn := gIP3R_nonneg hP (le_of_lt hcHi_pos) hp
          (le_of_lt (hInf_pos hP (le_of_lt hcHi_pos) hp))
        have hserca_pos := jSERCA_pos hP hvSERCA hcHi_pos
        have hleak := hP.2.2.1
        nlinarith
      have hcont := fEq_continuousOn (n := n) (b := cHi) hP hp (le_of_lt hcLo_pos) (by linarith)
      have hivt_f := intermediate_value_Icc' (le_of_lt hcLo_lt_cHi) hcont
      obtain ⟨cStar, hcStar_mem, hfStar⟩ := hivt_f ⟨le_of_lt hfHi_neg, le_of_lt hfLo_pos⟩
      have hcStar_gt : cMin < cStar := lt_of_lt_of_le hcLo_gt_min hcStar_mem.1
      have hcStar_lt : cStar < cMax := lt_of_le_of_lt hcStar_mem.2 hcHi_lt_max
      have hcStar_pos : 0 < cStar := lt_of_le_of_lt hcMin0 hcStar_gt
      have hphiS_pos : 0 < phiPM P cStar := by
        have := phiPM_strictMono hP hcMin0 (le_of_lt hcStar_pos) hcStar_gt; linarith
      have hphiS_lt : phiPM P cStar < P.vSOC := by
        have := phiPM_strictMono hP (le_of_lt hcStar_pos) (le_of_lt hcMaxPos) hcStar_lt; linarith
      have hpsiS_pos : 0 < psiER n P cStar := psiER_pos hP hphiS_pos hphiS_lt
      have hEqStar : (gIP3R P cStar p (hInf P cStar p) + P.vERLeak) * (psiER n P cStar - cStar) =
          jSERCA P cStar := by
        unfold fEq jERNet jIP3R jERLeak at hfStar; linarith
      have hgS_pos : 0 < gIP3R P cStar p (hInf P cStar p) + P.vERLeak :=
        add_pos_of_nonneg_of_pos
          (gIP3R_nonneg hP (le_of_lt hcStar_pos) hp
            (le_of_lt (hInf_pos hP (le_of_lt hcStar_pos) hp)))
          hP.2.2.1
      have hcER_gt : cStar < psiER n P cStar := by
        have hserca_s := jSERCA_pos hP hvSERCA hcStar_pos
        nlinarith
      have hsys := (heq_iff cStar (psiER n P cStar) (hInf P cStar p)
        (le_of_lt hcStar_pos) (le_of_lt hpsiS_pos)).mpr
        ⟨rfl, jSOC_psiER hP hn hphiS_pos hphiS_lt, hEqStar⟩
      exact ⟨cStar, hcStar_gt, hcStar_lt, hcER_gt, hsys.1, hsys.2.1, hsys.2.2⟩
  -- (e) Strict uniqueness of basal resting equilibrium (p = 0)
  · intro n P hP hn hvSOC hvSERCA
    obtain ⟨cMin, ⟨hcMin0, hphiMin⟩, _⟩ := existsUnique_phiPM_zero hP
    obtain ⟨cMax, ⟨hcMaxPos, hphiMax⟩, _⟩ := existsUnique_phiPM_vSOC hP hvSOC
    have hcMinMax : cMin < cMax := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · linarith
      · have := phiPM_strictMono hP (le_of_lt hcMaxPos) hcMin0 hgt; linarith
    set m := (cMin + cMax) / 2
    have hm_lt : m < cMax := by dsimp only [m]; linarith
    have hm_pos : 0 < m := by dsimp only [m]; linarith
    have hphim_lt : phiPM P m < P.vSOC := by
      have := phiPM_strictMono hP (le_of_lt hm_pos) (le_of_lt hcMaxPos) hm_lt; linarith
    set M := cMax + P.vSERCA / P.vERLeak + 1
    have hM_gt_cMax : cMax < M := by have := div_pos hvSERCA hP.2.2.1; linarith
    have hM_pos : 0 < M := lt_trans hcMaxPos hM_gt_cMax
    have hM_gt_m : m < M := lt_trans hm_lt hM_gt_cMax
    set yLo := jSOC n P M
    set yHi := max (phiPM P m) (jSOC n P m)
    have hyLo_pos : 0 < yLo := jSOC_pos hP hvSOC (le_of_lt hM_pos)
    have hyLo_lt_yHi : yLo < yHi :=
      lt_of_lt_of_le (jSOC_strictAnti hP hn hvSOC (le_of_lt hm_pos) (le_of_lt hM_pos) hM_gt_m)
        (le_max_right _ _)
    have hyHi_lt_vSOC : yHi < P.vSOC := max_lt hphim_lt (jSOC_lt_vSOC hP hvSOC hm_pos)
    obtain ⟨cLo, hcLo_mem, hphiLo⟩ :=
      intermediate_value_Icc (le_of_lt hcMinMax) (phiPM_continuous hP).continuousOn
        (show yLo ∈ Set.Icc (phiPM P cMin) (phiPM P cMax) from ⟨by linarith, by linarith⟩)
    obtain ⟨cHi, hcHi_mem, hphiHi⟩ :=
      intermediate_value_Icc (le_of_lt hm_lt) (phiPM_continuous hP).continuousOn
        (show yHi ∈ Set.Icc (phiPM P m) (phiPM P cMax) from
          ⟨le_max_left _ _, le_of_lt (hphiMax ▸ hyHi_lt_vSOC)⟩)
    have hcLo_pos : 0 < cLo := by
      rcases eq_or_lt_of_le hcLo_mem.1 with rfl | hlt
      · linarith
      · exact lt_of_le_of_lt hcMin0 hlt
    have hcHi_pos : 0 < cHi := lt_of_lt_of_le hm_pos hcHi_mem.1
    have hcLo_lt_cHi : cLo < cHi := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · linarith
      · have := phiPM_strictMono hP (le_of_lt hcHi_pos) (le_of_lt hcLo_pos) hgt; linarith
    have hfLo_pos : 0 < fEq n P 0 cLo := by
      have hpsiLo : psiER n P cLo = M := (psiER_eq_of_jSOC hP hn hvSOC hM_pos hphiLo.symm).symm
      unfold fEq jERNet jIP3R gIP3R mInf jERLeak
      rw [hpsiLo]; simp only [zero_div, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul, zero_add]
      have hdiff : P.vSERCA / P.vERLeak < M - cLo := by
        have : cLo ≤ cMax := hcLo_mem.2; dsimp only [M]; linarith
      have h1 := mul_lt_mul_of_pos_left hdiff hP.2.2.1
      rw [mul_div_cancel₀ P.vSERCA (ne_of_gt hP.2.2.1)] at h1
      linarith [jSERCA_lt_vSERCA hP hvSERCA (le_of_lt hcLo_pos)]
    have hfHi_neg : fEq n P 0 cHi < 0 := by
      have hpsiHi_le : psiER n P cHi ≤ cHi := by
        have hpsiHi_pos := psiER_pos (n := n) hP (by linarith) (by linarith)
        have hj_eq := jSOC_psiER hP hn (c := cHi) (by linarith) (by linarith)
        have hle_m : psiER n P cHi ≤ m := by
          by_contra hgt; push Not at hgt
          have := jSOC_strictAnti hP hn hvSOC (le_of_lt hm_pos) (le_of_lt hpsiHi_pos) hgt
          have : jSOC n P m ≤ yHi := le_max_right _ _
          linarith
        exact le_trans hle_m hcHi_mem.1
      unfold fEq jERNet jIP3R gIP3R mInf jERLeak
      simp only [zero_div, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul, zero_add]
      have hserca_pos := jSERCA_pos hP hvSERCA hcHi_pos
      have hleak := hP.2.2.1
      nlinarith
    obtain ⟨cStar, hcStar_mem, hfStar⟩ :=
      intermediate_value_Icc' (le_of_lt hcLo_lt_cHi)
        (fEq_continuousOn (n := n) hP le_rfl (le_of_lt hcLo_pos) (by linarith))
        ⟨le_of_lt hfHi_neg, le_of_lt hfLo_pos⟩
    have hcStar_pos : 0 < cStar := lt_of_lt_of_le hcLo_pos hcStar_mem.1
    have hphiS_pos : 0 < phiPM P cStar := by
      rcases eq_or_lt_of_le hcStar_mem.1 with rfl | hlt
      · linarith
      · exact lt_trans (by linarith) (phiPM_strictMono hP (le_of_lt hcLo_pos) (le_of_lt hcStar_pos) hlt)
    have hphiS_lt : phiPM P cStar < P.vSOC := by
      rcases eq_or_lt_of_le hcStar_mem.2 with rfl | hlt
      · linarith
      · exact lt_trans (phiPM_strictMono hP (le_of_lt hcStar_pos) (le_of_lt hcHi_pos) hlt) (by linarith)
    refine ⟨cStar, ⟨hcStar_pos, hphiS_pos, hphiS_lt, hfStar⟩, ?_⟩
    intro y ⟨hy_pos, hphiY_pos, hphiY_lt, hfY⟩
    have hf0_eq : ∀ c, fEq n P 0 c = P.vERLeak * (psiER n P c - c) - jSERCA P c := by
      intro c; unfold fEq jERNet jIP3R gIP3R mInf jERLeak; simp
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpsi := psiER_strictAnti hP hn (le_of_lt hy_pos) hlt hphiY_pos hphiS_lt
      have hser := jSERCA_strictMono hP hvSERCA (le_of_lt hy_pos) hlt
      rw [hf0_eq] at hfY hfStar
      have hleak := hP.2.2.1
      have hmul := mul_lt_mul_of_pos_left (show psiER n P cStar - cStar < psiER n P y - y by linarith) hleak
      linarith
    · have hpsi := psiER_strictAnti hP hn (le_of_lt hcStar_pos) hgt hphiS_pos hphiY_lt
      have hser := jSERCA_strictMono hP hvSERCA (le_of_lt hcStar_pos) hgt
      rw [hf0_eq] at hfY hfStar
      have hleak := hP.2.2.1
      have hmul := mul_lt_mul_of_pos_left (show psiER n P y - y < psiER n P cStar - cStar by linarith) hleak
      linarith

/-! ### Theorem 2: Exact 3D Jacobian Saddle-Node Reduction, Resting Stability & FD7 Audit -/

theorem solution_jacobian_saddle_node_reduction_and_resting_stability :
    StatementJacobianSaddleNodeReductionAndRestingStability := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- (a) Symbolic 3x3 Jacobian similarity, trace, determinant, characteristic polynomial
  · intro gamma delta ac aE ah bc bE nc nh lam hgam
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp [coordTransform, coordTransformInv, Matrix.mul_apply, Fin.sum_univ_three];
         try field_simp [hgam])
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp [coordTransform, coordTransformInv, Matrix.mul_apply, Fin.sum_univ_three];
         try field_simp [hgam]; try ring)
    · simp [coordTransform, Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [coordTransform, coordTransformInv, jacCtot, jacCER, Matrix.mul_apply,
          Fin.sum_univ_three] <;>
        field_simp [hgam] <;> ring
    · simp [jacCtot, charC2, Matrix.trace_fin_three]; ring
    · simp [jacCER, charC2, Matrix.trace_fin_three]; ring
    · simp [jacCtot, charC0, Matrix.det_fin_three]; ring
    · simp [jacCER, charC0, Matrix.det_fin_three]; ring
    · simp [jacCER, charC2, charC1, charC0, Matrix.det_fin_three]; ring
  -- (b) Exact saddle-node determinant identity (v_SOC > 0) and det < 0 (v_SOC = 0)
  · intro n P p c hP hn hp hc
    constructor
    · intro hvSOC hphi hphilt
      have hderiv := hasDerivAt_fEq hP hn hp hc hphi hphilt
      have hq := q2Fn_pos hP hp
      have hcER_pos := psiER_pos (n := n) hP hphi hphilt
      have hbE_neg : jSOCDeriv n P (psiER n P c) < 0 := jSOCDeriv_neg hP hn hvSOC hcER_pos
      have ha2 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hnh_neg : -P.a2 * (q2Fn P p + c) < 0 := by nlinarith
      have hdet :
          (jacCtot P.gamma P.delta
            (equilAc P p c (psiER n P c)) (equilAE P p c) (equilAh P p c (psiER n P c))
            (-phiPMDeriv P c) (jSOCDeriv n P (psiER n P c))
            (-P.a2 * hInf P c p) (-P.a2 * (q2Fn P p + c))).det =
          P.gamma * P.delta * jSOCDeriv n P (psiER n P c) * (-P.a2 * (q2Fn P p + c)) *
            (equilAc P p c (psiER n P c) +
              equilAh P p c (psiER n P c) * (-(q2Fn P p / (q2Fn P p + c) ^ 2)) +
              equilAE P p c * (phiPMDeriv P c / jSOCDeriv n P (psiER n P c))) := by
        simp [jacCtot, Matrix.det_fin_three, hInf]
        have hden1 : q2Fn P p + c ≠ 0 := by linarith
        have hden2 : jSOCDeriv n P (psiER n P c) ≠ 0 := ne_of_lt hbE_neg
        field_simp [hden1, hden2]
        ring
      refine ⟨hderiv, hdet, ?_⟩
      rw [hdet]
      have hpref : P.gamma * P.delta * jSOCDeriv n P (psiER n P c) *
          (-P.a2 * (q2Fn P p + c)) ≠ 0 := by
        have hgam := hP.1
        have hdel := hP.2.2.2.2.2.2.2.2.2.2.2.1
        have h1 : 0 < P.gamma * P.delta := mul_pos hgam hdel
        have h2 : 0 < jSOCDeriv n P (psiER n P c) * (-P.a2 * (q2Fn P p + c)) :=
          mul_pos_of_neg_of_neg hbE_neg hnh_neg
        have h3 : 0 < (P.gamma * P.delta) *
            (jSOCDeriv n P (psiER n P c) * (-P.a2 * (q2Fn P p + c))) := mul_pos h1 h2
        exact ne_of_gt (by linarith)
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hpref, fun h => by rw [h, mul_zero]⟩
    · intro cER
      have hdet :
          (jacCtot P.gamma P.delta (equilAc P p c cER) (equilAE P p c) (equilAh P p c cER)
            (-phiPMDeriv P c) 0 (-P.a2 * hInf P c p) (-P.a2 * (q2Fn P p + c))).det =
          -(P.gamma * P.delta * P.a2 * (q2Fn P p + c) * phiPMDeriv P c * equilAE P p c) := by
        simp [jacCtot, Matrix.det_fin_three]; ring
      refine ⟨hdet, ?_⟩
      rw [hdet]
      have hgam := hP.1
      have hdel := hP.2.2.2.2.2.2.2.2.2.2.2.1
      have ha2 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hq := q2Fn_pos hP hp
      have hphi' := phiPMDeriv_pos hP (le_of_lt hc)
      have haE : 0 < equilAE P p c := by
        unfold equilAE
        exact add_pos_of_nonneg_of_pos
          (gIP3R_nonneg hP (le_of_lt hc) hp (le_of_lt (hInf_pos hP (le_of_lt hc) hp))) hP.2.2.1
      have hprod : 0 < P.gamma * P.delta * P.a2 * (q2Fn P p + c) * phiPMDeriv P c * equilAE P p c := by
        positivity
      linarith
  -- (c) Unconditional resting-state (p = 0) Routh-Hurwitz stability
  · intro n P c cER hP _ hc hE
    dsimp only
    have hm0 : mInf P 0 = 0 := by unfold mInf; simp
    have hah0 : equilAh P 0 c cER = 0 := by unfold equilAh; rw [hm0]; simp
    have haE_eq : equilAE P 0 c = P.vERLeak := by unfold equilAE gIP3R; rw [hm0]; simp
    have hac_eq : equilAc P 0 c cER = -P.vERLeak - jSERCADeriv P c := by
      unfold equilAc gIP3R; rw [hm0]; simp
    have hgam := hP.1
    have hdel := hP.2.2.2.2.2.2.2.2.2.2.2.1
    have hleak := hP.2.2.1
    have ha2 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hq0 := q2Fn_pos hP le_rfl
    have hphi' := phiPMDeriv_pos hP (le_of_lt hc)
    have hserca' := jSERCADeriv_nonneg hP hc
    have hbE_np := jSOCDeriv_nonpos (n := n) hP hE
    set A := -(equilAc P 0 c cER + P.delta * (-phiPMDeriv P c) - P.gamma * equilAE P 0 c)
    set B := P.gamma * P.delta *
      (equilAc P 0 c cER * jSOCDeriv n P cER - equilAE P 0 c * (-phiPMDeriv P c))
    set D := P.a2 * (q2Fn P 0 + c)
    have hA_pos : 0 < A := by
      dsimp only [A]; rw [hac_eq, haE_eq]; nlinarith
    have hB_pos : 0 < B := by
      dsimp only [B]; rw [hac_eq, haE_eq]
      have h1 : 0 ≤ (-P.vERLeak - jSERCADeriv P c) * jSOCDeriv n P cER := by nlinarith
      have h2 : 0 < P.vERLeak * phiPMDeriv P c := mul_pos hleak hphi'
      nlinarith [mul_pos hgam hdel]
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hnh_eq : -P.a2 * (q2Fn P 0 + c) = -D := by dsimp only [D]; ring
    have hc2_eq : charC2 P.gamma P.delta (equilAc P 0 c cER) (equilAE P 0 c)
        (-phiPMDeriv P c) (-D) = A + D := by
      unfold charC2; dsimp only [A]; ring
    have hc1_eq : charC1 P.gamma P.delta (equilAc P 0 c cER) (equilAE P 0 c)
        (equilAh P 0 c cER) (-phiPMDeriv P c) (jSOCDeriv n P cER)
        (-P.a2 * hInf P c 0) (-D) = B + A * D := by
      unfold charC1; rw [hah0]; dsimp only [A, B]; ring
    have hc0_eq : charC0 P.gamma P.delta (equilAc P 0 c cER) (equilAE P 0 c)
        (equilAh P 0 c cER) (-phiPMDeriv P c) (jSOCDeriv n P cER)
        (-P.a2 * hInf P c 0) (-D) = B * D := by
      unfold charC0; rw [hah0]; dsimp only [B]; ring
    have hH2_eq : routhH2 P.gamma P.delta (equilAc P 0 c cER) (equilAE P 0 c)
        (equilAh P 0 c cER) (-phiPMDeriv P c) (jSOCDeriv n P cER)
        (-P.a2 * hInf P c 0) (-D) = A * (B + A * D + D ^ 2) := by
      unfold routhH2; rw [hc2_eq, hc1_eq, hc0_eq]; ring
    rw [hnh_eq, hc2_eq, hc1_eq, hc0_eq, hH2_eq]
    exact ⟨hah0, by linarith, by nlinarith, by positivity,
      mul_pos hA_pos (by nlinarith [sq_pos_of_pos hD_pos])⟩
  -- (d) Audit of Verbatim Appendix FD7 Erratum (omission of h^3)
  · intro P p c cER h gamma delta ac aE bc bE nc nh lam hP
    constructor
    · simp [jacCER, Matrix.det_fin_three]; ring
    · intro hp hc hcER hh0 hh1
      unfold jIP3R gIP3R jIP3RVerbatim
      have hv := hP.2.1
      have hm := mInf_pos hP hp
      have hn := nInf_pos hP hc
      have hh3 : h ^ 3 < 1 := by
        have h1 : h ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ hh1 (le_of_lt hh0) (by norm_num)
        simpa using h1
      have hpos : 0 < P.vIP3R * mInf P p ^ 3 * nInf P c ^ 3 * (cER - c) := by
        have : 0 < cER - c := by linarith
        positivity
      nlinarith

/-! ### Theorem 3: Complete SOC Block (`v_SOC = 0`) Cubic Erratum & High-IP3 Hopf Audit -/

private lemma rpow_fourth_bounds {x lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi)
    (h1 : lo ^ 4 < x) (h2 : x < hi ^ 4) :
    lo ^ 7 < x ^ (7 / 4 : ℝ) ∧ x ^ (7 / 4 : ℝ) < hi ^ 7 ∧ lo ^ 3 < x ^ (3 / 4 : ℝ) := by
  have hx : 0 < x := lt_trans (pow_pos hlo 4) h1
  refine ⟨?_, ?_, ?_⟩
  · have hlt := Real.rpow_lt_rpow (le_of_lt (pow_pos hlo 4)) h1 (by norm_num : (0 : ℝ) < 7 / 4)
    have heq : (lo ^ 4) ^ (7 / 4 : ℝ) = lo ^ 7 := by
      rw [← Real.rpow_natCast lo 4, ← Real.rpow_mul (le_of_lt hlo)]
      norm_num
    rwa [heq] at hlt
  · have hlt := Real.rpow_lt_rpow (le_of_lt hx) h2 (by norm_num : (0 : ℝ) < 7 / 4)
    have heq : (hi ^ 4) ^ (7 / 4 : ℝ) = hi ^ 7 := by
      rw [← Real.rpow_natCast hi 4, ← Real.rpow_mul (le_of_lt hhi)]
      norm_num
    rwa [heq] at hlt
  · have hlt := Real.rpow_lt_rpow (le_of_lt (pow_pos hlo 4)) h1 (by norm_num : (0 : ℝ) < 3 / 4)
    have heq : (lo ^ 4) ^ (3 / 4 : ℝ) = lo ^ 3 := by
      rw [← Real.rpow_natCast lo 4, ← Real.rpow_mul (le_of_lt hlo)]
      norm_num
    rwa [heq] at hlt

private lemma socZero_factored_trace {P : AstroParams} (hP : P.Valid) {c0 p : ℝ}
    (hc0 : 0 < c0) (hp : 0 ≤ p) :
    let g := gIP3R P c0 p (hInf P c0 p);
    -(socZeroC2 P c0 p) =
      (jSERCA P c0 / c0) *
        ((3 * P.d5 / (c0 + P.d5)) * (g / (g + P.vERLeak)) -
          (7 / 4 : ℝ) * P.kSERCA ^ (7 / 4 : ℝ) / (c0 ^ (7 / 4 : ℝ) + P.kSERCA ^ (7 / 4 : ℝ))) -
      (g + P.vERLeak) * (P.gamma + 1) -
      P.delta * phiPMDeriv P c0 -
      P.a2 * (q2Fn P p + c0) := by
  dsimp only
  unfold socZeroC2 charC2 equilAc equilAE socZeroCER jSERCA jSERCADeriv gIP3R nInf
  have hd5 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hleak := hP.2.2.1
  have hk := hP.2.2.2.2.2.2.1
  have hgnn : 0 ≤ P.vIP3R * mInf P p ^ 3 * (c0 / (c0 + P.d5)) ^ 3 * hInf P c0 p ^ 3 :=
    gIP3R_nonneg hP (le_of_lt hc0) hp (le_of_lt (hInf_pos hP (le_of_lt hc0) hp))
  have hgden : P.vIP3R * mInf P p ^ 3 * (c0 / (c0 + P.d5)) ^ 3 * hInf P c0 p ^ 3 + P.vERLeak ≠ 0 := by
    linarith
  have hc0_split : c0 ^ (7 / 4 : ℝ) = c0 * c0 ^ (3 / 4 : ℝ) := by
    have h1 : (7 / 4 : ℝ) = 1 + 3 / 4 := by norm_num
    rw [h1, Real.rpow_add hc0, Real.rpow_one]
  have hsden : c0 ^ (7 / 4 : ℝ) + P.kSERCA ^ (7 / 4 : ℝ) ≠ 0 := by
    have h1 := Real.rpow_pos_of_pos hc0 (7 / 4 : ℝ)
    have h2 := Real.rpow_pos_of_pos hk (7 / 4 : ℝ)
    linarith
  have hcd5 : c0 + P.d5 ≠ 0 := by linarith
  have hc0ne : c0 ≠ 0 := ne_of_gt hc0
  field_simp [hgden, hsden, hcd5, hc0ne]
  rw [hc0_split]
  ring

private lemma socZeroCubic_continuous (P : AstroParams) : Continuous (socZeroCubic P) := by
  unfold socZeroCubic
  fun_prop

private lemma socZeroC2_continuousOn {P : AstroParams} (hP : P.Valid) {c0 : ℝ} (hc0 : 0 < c0) :
    ContinuousOn (socZeroC2 P c0) (Set.Ici 0) := by
  have hd1 := hP.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd3 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hleak := hP.2.2.1
  have hmC : ContinuousOn (mInf P) (Set.Ici 0) := by
    unfold mInf
    refine continuousOn_id.div (continuousOn_id.add continuousOn_const) ?_
    intro p hp; linarith [Set.mem_Ici.mp hp]
  have hqC : ContinuousOn (q2Fn P) (Set.Ici 0) := by
    unfold q2Fn
    refine (continuousOn_const.mul (continuousOn_id.add continuousOn_const)).div
      (continuousOn_id.add continuousOn_const) ?_
    intro p hp; linarith [Set.mem_Ici.mp hp]
  have hhC : ContinuousOn (fun p => hInf P c0 p) (Set.Ici 0) := by
    unfold hInf
    refine hqC.div (hqC.add continuousOn_const) ?_
    intro p hp; linarith [q2Fn_pos hP (Set.mem_Ici.mp hp)]
  have hgC : ContinuousOn (fun p => gIP3R P c0 p (hInf P c0 p)) (Set.Ici 0) := by
    unfold gIP3R
    exact ((continuousOn_const.mul (hmC.pow 3)).mul continuousOn_const).mul (hhC.pow 3)
  have hcerC : ContinuousOn (socZeroCER P c0) (Set.Ici 0) := by
    unfold socZeroCER
    refine continuousOn_const.add (continuousOn_const.div (hgC.add continuousOn_const) ?_)
    intro p hp
    have := gIP3R_nonneg hP (le_of_lt hc0) (Set.mem_Ici.mp hp)
      (le_of_lt (hInf_pos hP (le_of_lt hc0) (Set.mem_Ici.mp hp)))
    linarith
  have hacC : ContinuousOn (fun p => equilAc P p c0 (socZeroCER P c0 p)) (Set.Ici 0) := by
    unfold equilAc
    exact (((((continuousOn_const.mul (hmC.pow 3)).mul continuousOn_const).mul
      continuousOn_const).mul (hhC.pow 3)).mul (hcerC.sub continuousOn_const)).sub
      (hgC.add continuousOn_const) |>.sub continuousOn_const
  have haEC : ContinuousOn (fun p => equilAE P p c0) (Set.Ici 0) :=
    hgC.add continuousOn_const
  unfold socZeroC2 charC2
  exact (((hacC.add continuousOn_const).sub (continuousOn_const.mul haEC)).add
    (continuousOn_const.mul (hqC.add continuousOn_const))).neg

private lemma socZeroH2_continuousOn {P : AstroParams} (hP : P.Valid) {c0 : ℝ} (hc0 : 0 < c0) :
    ContinuousOn (socZeroH2 P c0) (Set.Ici 0) := by
  have hd1 := hP.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd3 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hleak := hP.2.2.1
  have hmC : ContinuousOn (mInf P) (Set.Ici 0) := by
    unfold mInf
    refine continuousOn_id.div (continuousOn_id.add continuousOn_const) ?_
    intro p hp; linarith [Set.mem_Ici.mp hp]
  have hqC : ContinuousOn (q2Fn P) (Set.Ici 0) := by
    unfold q2Fn
    refine (continuousOn_const.mul (continuousOn_id.add continuousOn_const)).div
      (continuousOn_id.add continuousOn_const) ?_
    intro p hp; linarith [Set.mem_Ici.mp hp]
  have hhC : ContinuousOn (fun p => hInf P c0 p) (Set.Ici 0) := by
    unfold hInf
    refine hqC.div (hqC.add continuousOn_const) ?_
    intro p hp; linarith [q2Fn_pos hP (Set.mem_Ici.mp hp)]
  have hgC : ContinuousOn (fun p => gIP3R P c0 p (hInf P c0 p)) (Set.Ici 0) := by
    unfold gIP3R
    exact ((continuousOn_const.mul (hmC.pow 3)).mul continuousOn_const).mul (hhC.pow 3)
  have hcerC : ContinuousOn (socZeroCER P c0) (Set.Ici 0) := by
    unfold socZeroCER
    refine continuousOn_const.add (continuousOn_const.div (hgC.add continuousOn_const) ?_)
    intro p hp
    have := gIP3R_nonneg hP (le_of_lt hc0) (Set.mem_Ici.mp hp)
      (le_of_lt (hInf_pos hP (le_of_lt hc0) (Set.mem_Ici.mp hp)))
    linarith
  have hacC : ContinuousOn (fun p => equilAc P p c0 (socZeroCER P c0 p)) (Set.Ici 0) := by
    unfold equilAc
    exact (((((continuousOn_const.mul (hmC.pow 3)).mul continuousOn_const).mul
      continuousOn_const).mul (hhC.pow 3)).mul (hcerC.sub continuousOn_const)).sub
      (hgC.add continuousOn_const) |>.sub continuousOn_const
  have haEC : ContinuousOn (fun p => equilAE P p c0) (Set.Ici 0) :=
    hgC.add continuousOn_const
  have hahC : ContinuousOn (fun p => equilAh P p c0 (socZeroCER P c0 p)) (Set.Ici 0) := by
    unfold equilAh
    exact (((continuousOn_const.mul (hmC.pow 3)).mul continuousOn_const).mul
      (hhC.pow 2)).mul (hcerC.sub continuousOn_const)
  have hnhC : ContinuousOn (fun p => -P.a2 * (q2Fn P p + c0)) (Set.Ici 0) :=
    continuousOn_const.mul (hqC.add continuousOn_const)
  have hncC : ContinuousOn (fun p => -P.a2 * hInf P c0 p) (Set.Ici 0) :=
    continuousOn_const.mul hhC
  have hc2C : ContinuousOn (socZeroC2 P c0) (Set.Ici 0) := socZeroC2_continuousOn hP hc0
  have hc1C : ContinuousOn (socZeroC1 P c0) (Set.Ici 0) := by
    unfold socZeroC1 charC1
    exact ((continuousOn_const.mul
      ((hacC.mul continuousOn_const).sub (haEC.mul continuousOn_const))).add
      (((hacC.add continuousOn_const).sub (continuousOn_const.mul haEC)).mul hnhC)).sub
      (hahC.mul hncC)
  have hc0C : ContinuousOn (socZeroC0 P c0) (Set.Ici 0) := by
    unfold socZeroC0 charC0
    exact continuousOn_const.mul
      (((haEC.neg.mul continuousOn_const).mul hnhC).add
        (continuousOn_const.mul ((hacC.mul hnhC).sub (hahC.mul hncC))))
  unfold socZeroH2 routhH2
  exact (hc2C.mul hc1C).sub hc0C

private lemma table1NoSOC_g100_bounds {c0 : ℝ}
    (hc0_lo_s : (3956 / 100000 : ℝ) < c0) (hc0_hi_s : c0 < (3961 / 100000 : ℝ)) :
    (104 / 100 : ℝ) < q2Fn table1NoSOC 100 ∧
    q2Fn table1NoSOC 100 < (105 / 100 : ℝ) ∧
    (673 / 100000 : ℝ) < gIP3R table1NoSOC c0 100 (hInf table1NoSOC c0 100) ∧
    gIP3R table1NoSOC c0 100 (hInf table1NoSOC c0 100) < (69 / 10000 : ℝ) := by
  have hP : table1NoSOC.Valid := nonvacuous.2.1
  have hc0pos : 0 < c0 := by linarith only [hc0_lo_s]
  have hq_lo : (104 / 100 : ℝ) < q2Fn table1NoSOC 100 := by
    unfold q2Fn table1NoSOC table1Params; norm_num
  have hq_hi : q2Fn table1NoSOC 100 < (105 / 100 : ℝ) := by
    unfold q2Fn table1NoSOC table1Params; norm_num
  have hm_lo : (998 / 1000 : ℝ) < mInf table1NoSOC 100 := by
    unfold mInf table1NoSOC table1Params; norm_num
  have hm_hi : mInf table1NoSOC 100 < 1 := by
    unfold mInf table1NoSOC table1Params; norm_num
  have hn_lo : (3245 / 10000 : ℝ) < nInf table1NoSOC c0 := by
    have h1 : (3245 / 10000 : ℝ) < nInf table1NoSOC (3956 / 100000) := by
      unfold nInf table1NoSOC table1Params; norm_num
    exact lt_trans h1 (nInf_strictMono hP (by norm_num) hc0_lo_s)
  have hn_hi : nInf table1NoSOC c0 < (325 / 1000 : ℝ) := by
    have h1 : nInf table1NoSOC (3961 / 100000) < (325 / 1000 : ℝ) := by
      unfold nInf table1NoSOC table1Params; norm_num
    exact lt_trans (nInf_strictMono hP (le_of_lt hc0pos) hc0_hi_s) h1
  have hh_lo : (963 / 1000 : ℝ) < hInf table1NoSOC c0 100 := by
    unfold hInf
    exact (lt_div_iff₀ (by linarith only [hq_lo, hc0pos])).mpr (by linarith only [hq_lo, hc0_hi_s])
  have hh_hi : hInf table1NoSOC c0 100 < (964 / 1000 : ℝ) := by
    unfold hInf
    exact (div_lt_iff₀ (by linarith only [hq_lo, hc0pos])).mpr (by linarith only [hq_hi, hc0_lo_s])
  have hg_lo : (673 / 100000 : ℝ) < gIP3R table1NoSOC c0 100 (hInf table1NoSOC c0 100) := by
    unfold gIP3R
    have hv : table1NoSOC.vIP3R = 222 / 1000 := rfl
    rw [hv]
    have hm3 : (998 / 1000 : ℝ) ^ 3 < mInf table1NoSOC 100 ^ 3 :=
      pow_lt_pow_left₀ hm_lo (by norm_num) (by norm_num)
    have hn3 : (3245 / 10000 : ℝ) ^ 3 < nInf table1NoSOC c0 ^ 3 :=
      pow_lt_pow_left₀ hn_lo (by norm_num) (by norm_num)
    have hh3 : (963 / 1000 : ℝ) ^ 3 < hInf table1NoSOC c0 100 ^ 3 :=
      pow_lt_pow_left₀ hh_lo (by norm_num) (by norm_num)
    have hp1 : (998 / 1000 : ℝ) ^ 3 * (3245 / 10000 : ℝ) ^ 3 <
        mInf table1NoSOC 100 ^ 3 * nInf table1NoSOC c0 ^ 3 :=
      mul_lt_mul'' hm3 hn3 (by positivity) (by positivity)
    have hp2 : (998 / 1000 : ℝ) ^ 3 * (3245 / 10000 : ℝ) ^ 3 * (963 / 1000 : ℝ) ^ 3 <
        mInf table1NoSOC 100 ^ 3 * nInf table1NoSOC c0 ^ 3 * hInf table1NoSOC c0 100 ^ 3 :=
      mul_lt_mul'' hp1 hh3 (by positivity) (by positivity)
    have hp3 := mul_lt_mul_of_pos_left hp2 (by norm_num : (0 : ℝ) < 222 / 1000)
    have hnum : (673 / 100000 : ℝ) <
        (222 / 1000 : ℝ) * ((998 / 1000 : ℝ) ^ 3 * (3245 / 10000 : ℝ) ^ 3 * (963 / 1000 : ℝ) ^ 3) := by
      norm_num
    linarith only [hp3, hnum]
  have hg_hi : gIP3R table1NoSOC c0 100 (hInf table1NoSOC c0 100) < (69 / 10000 : ℝ) := by
    unfold gIP3R
    have hv : table1NoSOC.vIP3R = 222 / 1000 := rfl
    rw [hv]
    have hm3 : mInf table1NoSOC 100 ^ 3 < 1 := by
      have := pow_lt_pow_left₀ hm_hi (by linarith only [hm_lo]) (by norm_num : 3 ≠ 0); simpa using this
    have hn3 : nInf table1NoSOC c0 ^ 3 < (325 / 1000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hn_hi (by linarith only [hn_lo]) (by norm_num)
    have hh3 : hInf table1NoSOC c0 100 ^ 3 < (964 / 1000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hh_hi (by linarith only [hh_lo]) (by norm_num)
    have hp1 : mInf table1NoSOC 100 ^ 3 * nInf table1NoSOC c0 ^ 3 < 1 * (325 / 1000 : ℝ) ^ 3 :=
      mul_lt_mul'' hm3 hn3 (by positivity) (by positivity)
    have hp2 : mInf table1NoSOC 100 ^ 3 * nInf table1NoSOC c0 ^ 3 * hInf table1NoSOC c0 100 ^ 3 <
        1 * (325 / 1000 : ℝ) ^ 3 * (964 / 1000 : ℝ) ^ 3 :=
      mul_lt_mul'' hp1 hh3 (by positivity) (by positivity)
    have hp3 := mul_lt_mul_of_pos_left hp2 (by norm_num : (0 : ℝ) < 222 / 1000)
    have hnum : (222 / 1000 : ℝ) * (1 * (325 / 1000 : ℝ) ^ 3 * (964 / 1000 : ℝ) ^ 3) <
        (69 / 10000 : ℝ) := by norm_num
    linarith only [hp3, hnum]
  exact ⟨hq_lo, hq_hi, hg_lo, hg_hi⟩

private lemma table1NoSOC_c2_100_neg {c0 : ℝ}
    (hc0_lo : (223 / 500 : ℝ) ^ 4 < c0) (hc0_hi : c0 < (4461 / 10000 : ℝ) ^ 4) :
    socZeroC2 table1NoSOC c0 100 < 0 := by
  have hP : table1NoSOC.Valid := nonvacuous.2.1
  have hc0pos : 0 < c0 := lt_trans (by positivity) hc0_lo
  have htr := socZero_factored_trace hP hc0pos (by norm_num : (0 : ℝ) ≤ 100)
  dsimp only at htr
  obtain ⟨hc7_lo', hc7_hi', hc3_lo'⟩ :=
    rpow_fourth_bounds (by norm_num : (0 : ℝ) < 223 / 500)
      (by norm_num : (0 : ℝ) < 4461 / 10000) hc0_lo hc0_hi
  obtain ⟨_, hk7_hi', _⟩ :=
    rpow_fourth_bounds (by norm_num : (0 : ℝ) < 562 / 1000)
      (by norm_num : (0 : ℝ) < 5624 / 10000)
      (by norm_num : (562 / 1000 : ℝ) ^ 4 < 1 / 10)
      (by norm_num : (1 / 10 : ℝ) < (5624 / 10000 : ℝ) ^ 4)
  have hc0_lo_s : (3956 / 100000 : ℝ) < c0 := lt_trans (by norm_num) hc0_lo
  have hc0_hi_s : c0 < (3961 / 100000 : ℝ) := lt_trans hc0_hi (by norm_num)
  have hc7_lo : (351 / 100000 : ℝ) < c0 ^ (7 / 4 : ℝ) := lt_trans (by norm_num) hc7_lo'
  have hc7_hi : c0 ^ (7 / 4 : ℝ) < (352 / 100000 : ℝ) := lt_trans hc7_hi' (by norm_num)
  have hc3_lo : (887 / 10000 : ℝ) < c0 ^ (3 / 4 : ℝ) := lt_trans (by norm_num) hc3_lo'
  have hk_eq : table1NoSOC.kSERCA = 1 / 10 := rfl
  have hk7_hi : (1 / 10 : ℝ) ^ (7 / 4 : ℝ) < (178 / 10000 : ℝ) := lt_trans hk7_hi' (by norm_num)
  obtain ⟨_, hq_hi, hg_lo, hg_hi⟩ := table1NoSOC_g100_bounds hc0_lo_s hc0_hi_s
  set g := gIP3R table1NoSOC c0 100 (hInf table1NoSOC c0 100)
  have hg_frac_lo : (673 / 100000 : ℝ) / (673 / 100000 + table1NoSOC.vERLeak) <
      g / (g + table1NoSOC.vERLeak) := by
    have hleak : table1NoSOC.vERLeak = 2 / 1000 := rfl
    rw [hleak, div_lt_div_iff₀ (by norm_num) (by linarith only [hg_lo])]
    nlinarith only [hg_lo]
  have hd5_frac_lo : 3 * table1NoSOC.d5 / (3961 / 100000 + table1NoSOC.d5) <
      3 * table1NoSOC.d5 / (c0 + table1NoSOC.d5) := by
    have hd5 : table1NoSOC.d5 = 8234 / 100000 := rfl
    rw [hd5]
    exact div_lt_div_of_pos_left (by norm_num) (by linarith only [hc0pos]) (by linarith only [hc0_hi_s])
  have hk_frac_hi :
      (7 / 4 : ℝ) * table1NoSOC.kSERCA ^ (7 / 4 : ℝ) /
        (c0 ^ (7 / 4 : ℝ) + table1NoSOC.kSERCA ^ (7 / 4 : ℝ)) <
      (7 / 4 : ℝ) * (178 / 10000 : ℝ) / (351 / 100000 + 178 / 10000) := by
    rw [hk_eq]
    have h1 : 0 < c0 ^ (7 / 4 : ℝ) + (1 / 10 : ℝ) ^ (7 / 4 : ℝ) :=
      add_pos (Real.rpow_pos_of_pos hc0pos _) (Real.rpow_pos_of_pos (by norm_num) _)
    have h2 : (0 : ℝ) < 351 / 100000 + 178 / 10000 := by norm_num
    rw [div_lt_div_iff₀ h1 h2]
    have hmul : (1 / 10 : ℝ) ^ (7 / 4 : ℝ) * (351 / 100000 : ℝ) <
        (178 / 10000 : ℝ) * c0 ^ (7 / 4 : ℝ) :=
      mul_lt_mul'' hk7_hi hc7_lo (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    linarith only [hmul]
  have hf_d5 : table1NoSOC.d5 = 8234 / 100000 := rfl
  have hf_leak : table1NoSOC.vERLeak = 2 / 1000 := rfl
  have hf_serca : table1NoSOC.vSERCA = 9 / 10 := rfl
  have hf_gam : table1NoSOC.gamma = 54054 / 10000 := rfl
  have hf_del : table1NoSOC.delta = 2 / 10 := rfl
  have hf_kout : table1NoSOC.kOut = 12 / 10 := rfl
  have hf_vpmca : table1NoSOC.vPMCA = 10 := rfl
  have hf_kpmca : table1NoSOC.kPMCA = 25 / 10 := rfl
  have hf_a2 : table1NoSOC.a2 = 4 / 100 := rfl
  set brLo : ℝ :=
    (3 * (8234 / 100000 : ℝ) / (3961 / 100000 + 8234 / 100000)) *
      ((673 / 100000 : ℝ) / (673 / 100000 + 2 / 1000)) -
      (7 / 4 : ℝ) * (178 / 10000 : ℝ) / (351 / 100000 + 178 / 10000)
  have hbr_lo : brLo <
      (3 * table1NoSOC.d5 / (c0 + table1NoSOC.d5)) * (g / (g + table1NoSOC.vERLeak)) -
        (7 / 4 : ℝ) * table1NoSOC.kSERCA ^ (7 / 4 : ℝ) /
          (c0 ^ (7 / 4 : ℝ) + table1NoSOC.kSERCA ^ (7 / 4 : ℝ)) := by
    rw [hf_d5] at hd5_frac_lo
    rw [hf_leak] at hg_frac_lo
    have hprod := mul_lt_mul'' hd5_frac_lo hg_frac_lo (by norm_num) (by norm_num)
    rw [hf_d5, hf_leak]
    dsimp only [brLo]; linarith only [hprod, hk_frac_hi]
  have hbrLo_pos : 0 < brLo := by
    dsimp only [brLo]; norm_num
  have hjs_over_c_lo :
      (9 / 10 : ℝ) * (887 / 10000 : ℝ) / (352 / 100000 + 178 / 10000) <
      jSERCA table1NoSOC c0 / c0 := by
    unfold jSERCA
    rw [hk_eq, hf_serca]
    have hc0_split : c0 ^ (7 / 4 : ℝ) = c0 * c0 ^ (3 / 4 : ℝ) := by
      have h1 : (7 / 4 : ℝ) = 1 + 3 / 4 := by norm_num
      rw [h1, Real.rpow_add hc0pos, Real.rpow_one]
    set D := c0 ^ (7 / 4 : ℝ) + (1 / 10 : ℝ) ^ (7 / 4 : ℝ)
    have hden_pos : 0 < D :=
      add_pos (Real.rpow_pos_of_pos hc0pos _) (Real.rpow_pos_of_pos (by norm_num) _)
    have hrew : (9 / 10 : ℝ) * c0 ^ (7 / 4 : ℝ) / D / c0 =
        (9 / 10 : ℝ) * c0 ^ (3 / 4 : ℝ) / D := by
      rw [hc0_split]
      have hcne : c0 ≠ 0 := ne_of_gt hc0pos
      have hdne : D ≠ 0 := ne_of_gt hden_pos
      field_simp [hcne, hdne]
    rw [hrew]
    have hnum : (9 / 10 : ℝ) * (887 / 10000 : ℝ) < (9 / 10 : ℝ) * c0 ^ (3 / 4 : ℝ) :=
      mul_lt_mul_of_pos_left hc3_lo (by norm_num)
    have hden_lt : D < 352 / 100000 + 178 / 10000 := by dsimp only [D]; linarith only [hc7_hi, hk7_hi]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 352 / 100000 + 178 / 10000) hden_pos]
    have hmul1 : (9 / 10 : ℝ) * (887 / 10000 : ℝ) * D <
        (9 / 10 : ℝ) * (887 / 10000 : ℝ) * (352 / 100000 + 178 / 10000) :=
      mul_lt_mul_of_pos_left hden_lt (by norm_num)
    have hmul2 : (9 / 10 : ℝ) * (887 / 10000 : ℝ) * (352 / 100000 + 178 / 10000) <
        (9 / 10 : ℝ) * c0 ^ (3 / 4 : ℝ) * (352 / 100000 + 178 / 10000) :=
      mul_lt_mul_of_pos_right hnum (by norm_num)
    linarith only [hmul1, hmul2]
  have hdphi_hi : phiPMDeriv table1NoSOC c0 <
      (12 / 10 : ℝ) + 2 * 10 * (3961 / 100000) / (25 / 10) ^ 2 := by
    unfold phiPMDeriv jPMCADeriv
    rw [hf_kout, hf_vpmca, hf_kpmca]
    have hsq0 : 0 < c0 ^ 2 := sq_pos_of_pos hc0pos
    have hden : (25 / 10 : ℝ) ^ 4 < (c0 ^ 2 + (25 / 10 : ℝ) ^ 2) ^ 2 := by nlinarith only [hsq0]
    have hstep : 2 * 10 * c0 * (25 / 10 : ℝ) ^ 2 / (c0 ^ 2 + (25 / 10 : ℝ) ^ 2) ^ 2 <
        2 * 10 * (3961 / 100000 : ℝ) / (25 / 10 : ℝ) ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 2 * 10 * c0 * (25 / 10 : ℝ) ^ 2 * (25 / 10 : ℝ) ^ 2 <
          2 * 10 * (3961 / 100000 : ℝ) * (25 / 10 : ℝ) ^ 4 := by linarith only [hc0_hi_s]
      have h2 : 2 * 10 * (3961 / 100000 : ℝ) * (25 / 10 : ℝ) ^ 4 <
          2 * 10 * (3961 / 100000 : ℝ) * (c0 ^ 2 + (25 / 10 : ℝ) ^ 2) ^ 2 :=
        mul_lt_mul_of_pos_left hden (by norm_num)
      linarith only [h1, h2]
    linarith only [hstep]
  have hterm1_lo :
      ((9 / 10 : ℝ) * (887 / 10000 : ℝ) / (352 / 100000 + 178 / 10000)) * brLo <
      (jSERCA table1NoSOC c0 / c0) *
        ((3 * table1NoSOC.d5 / (c0 + table1NoSOC.d5)) * (g / (g + table1NoSOC.vERLeak)) -
          (7 / 4 : ℝ) * table1NoSOC.kSERCA ^ (7 / 4 : ℝ) /
            (c0 ^ (7 / 4 : ℝ) + table1NoSOC.kSERCA ^ (7 / 4 : ℝ))) :=
    mul_lt_mul'' hjs_over_c_lo hbr_lo (by norm_num) (le_of_lt hbrLo_pos)
  have hfinal_num :
      ((69 / 10000 : ℝ) + 2 / 1000) * (54054 / 10000 + 1) +
        (2 / 10 : ℝ) * ((12 / 10 : ℝ) + 2 * 10 * (3961 / 100000) / (25 / 10) ^ 2) +
        (4 / 100 : ℝ) * (105 / 100 + 3961 / 100000) <
      ((9 / 10 : ℝ) * (887 / 10000 : ℝ) / (352 / 100000 + 178 / 10000)) * brLo := by
    dsimp only [brLo]
    norm_num
  have htr_pos : 0 < -(socZeroC2 table1NoSOC c0 100) := by
    rw [htr]
    have hg_part : (g + table1NoSOC.vERLeak) * (table1NoSOC.gamma + 1) <
        ((69 / 10000 : ℝ) + 2 / 1000) * (54054 / 10000 + 1) := by
      rw [hf_leak, hf_gam]; linarith only [hg_hi]
    have hd_part : table1NoSOC.delta * phiPMDeriv table1NoSOC c0 <
        (2 / 10 : ℝ) * ((12 / 10 : ℝ) + 2 * 10 * (3961 / 100000) / (25 / 10) ^ 2) := by
      rw [hf_del]; linarith only [hdphi_hi]
    have ha_part : table1NoSOC.a2 * (q2Fn table1NoSOC 100 + c0) <
        (4 / 100 : ℝ) * (105 / 100 + 3961 / 100000) := by
      rw [hf_a2]; linarith only [hq_hi, hc0_hi_s]
    linarith only [hterm1_lo, hfinal_num, hg_part, hd_part, ha_part]
  linarith only [htr_pos]

theorem solution_complete_soc_block_cubic_and_hopf_erratum :
    StatementCompleteSOCBlockCubicAndHopfErratum := by
  have hcubic_iff : ∀ (P : AstroParams) (c : ℝ), P.Valid →
      (jECSAdd P c - jPMCA P c = 0 ↔ socZeroCubic P c = 0) := by
    intro P c hP
    have hk := hP.2.2.2.2.2.2.2.2.1
    have hden : c ^ 2 + P.kPMCA ^ 2 ≠ 0 := by positivity
    unfold jECSAdd jPMCA socZeroCubic
    constructor
    · intro h
      have h1 : (P.vIn - P.kOut * c - P.vPMCA * c ^ 2 / (c ^ 2 + P.kPMCA ^ 2)) *
          (c ^ 2 + P.kPMCA ^ 2) = 0 := by rw [h, zero_mul]
      field_simp [hden] at h1
      linarith
    · intro h
      field_simp [hden]
      linarith
  have hphi_iff : ∀ (P : AstroParams) (c : ℝ), P.Valid →
      (phiPM P c = 0 ↔ socZeroCubic P c = 0) := by
    intro P c hP
    rw [← hcubic_iff P c hP]
    unfold phiPM jECSAdd
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- (a) Exact cubic reduction and unique positive root
  · intro P c hP
    refine ⟨hcubic_iff P c hP, ?_⟩
    intro _
    obtain ⟨c0, ⟨hc0, hphi0⟩, huniq⟩ := existsUnique_phiPM_zero hP
    refine ⟨c0, ⟨hc0, (hphi_iff P c0 hP).mp hphi0⟩, ?_⟩
    intro y ⟨hy0, hyc⟩
    exact huniq y ⟨hy0, (hphi_iff P y hP).mpr hyc⟩
  -- (b) Exact Table 1 refutation of real uniqueness (3 distinct real roots)
  · have hnv := nonvacuous
    obtain ⟨r1, hr1m, hr1z⟩ :=
      intermediate_value_Icc (by norm_num : (-8 : ℝ) ≤ -7)
        (socZeroCubic_continuous table1NoSOC).continuousOn
        ⟨le_of_lt hnv.2.2.2.2.2.1, le_of_lt hnv.2.2.2.2.2.2.1⟩
    obtain ⟨r2, hr2m, hr2z⟩ :=
      intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
        (socZeroCubic_continuous table1NoSOC).continuousOn
        ⟨le_of_lt hnv.2.2.2.2.2.2.2.2.1, le_of_lt hnv.2.2.2.2.2.2.2.1⟩
    obtain ⟨c0, hc0m, hc0z⟩ :=
      intermediate_value_Icc (by norm_num : (223 / 500 : ℝ) ^ 4 ≤ (4461 / 10000 : ℝ) ^ 4)
        (socZeroCubic_continuous table1NoSOC).continuousOn
        ⟨le_of_lt hnv.2.2.2.2.2.2.2.2.2.1, le_of_lt hnv.2.2.2.2.2.2.2.2.2.2⟩
    have hr1_lt : -8 < r1 ∧ r1 < -7 := by
      refine ⟨lt_of_le_of_ne hr1m.1 ?_, lt_of_le_of_ne hr1m.2 ?_⟩
      · intro h; rw [← h] at hr1z; linarith [hnv.2.2.2.2.2.1]
      · intro h; rw [h] at hr1z; linarith [hnv.2.2.2.2.2.2.1]
    have hr2_lt : -1 < r2 ∧ r2 < -(1 / 2 : ℝ) := by
      refine ⟨lt_of_le_of_ne hr2m.1 ?_, lt_of_le_of_ne hr2m.2 ?_⟩
      · intro h; rw [← h] at hr2z; linarith [hnv.2.2.2.2.2.2.2.1]
      · intro h; rw [h] at hr2z; linarith [hnv.2.2.2.2.2.2.2.2.1]
    have hc0_lt : (223 / 500 : ℝ) ^ 4 < c0 ∧ c0 < (4461 / 10000 : ℝ) ^ 4 := by
      refine ⟨lt_of_le_of_ne hc0m.1 ?_, lt_of_le_of_ne hc0m.2 ?_⟩
      · intro h; rw [← h] at hc0z; linarith [hnv.2.2.2.2.2.2.2.2.2.1]
      · intro h; rw [h] at hc0z; linarith [hnv.2.2.2.2.2.2.2.2.2.2]
    exact ⟨r1, r2, c0, hr1_lt.1, hr1_lt.2, hr2_lt.1, hr2_lt.2, hc0_lt.1, hc0_lt.2, hr1z, hr2z, hc0z⟩
  -- (c) Exact p-invariance of c* = c0* and strict decrease of c_ER*(p)
  · intro n P c0 hP hvSOC _ hvSERCA hc0pos hc0root
    have hgam : P.gamma ≠ 0 := ne_of_gt hP.1
    have hdel := hP.2.2.2.2.2.2.2.2.2.2.2.1
    have hcoord : ∀ c cER, cEROf P c (ctotOf P c cER) = cER := by
      intro c cER; unfold cEROf ctotOf; field_simp [hgam]; ring
    have hphi0 : phiPM P c0 = 0 := (hphi_iff P c0 hP).mpr hc0root
    constructor
    · intro p c cER h hp hc _
      have htau := tauH_pos hP hc hp
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hpm0 : jPM n P c cER = 0 := by
          unfold rhsCtot at h2; rw [hcoord] at h2
          exact (mul_eq_zero.mp h2).resolve_left (ne_of_gt hdel)
        have hphic : phiPM P c = 0 := by
          unfold jPM jECSAdd jSOC at hpm0; rw [hvSOC] at hpm0
          unfold phiPM; simp at hpm0; linarith
        have hc_eq : c = c0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := phiPM_strictMono hP hc (le_of_lt hc0pos) hlt; linarith
          · have := phiPM_strictMono hP (le_of_lt hc0pos) hc hgt; linarith
        rw [hc_eq] at h1 h3 hpm0 ⊢
        have hh_eq : h = hInf P c0 p := by
          unfold rhsH at h3
          have htau0 := tauH_pos hP (le_of_lt hc0pos) hp
          have := (div_eq_zero_iff.mp h3).resolve_right (ne_of_gt htau0)
          linarith
        rw [hh_eq] at h1 ⊢
        have hgpos : 0 < gIP3R P c0 p (hInf P c0 p) + P.vERLeak :=
          add_pos_of_nonneg_of_pos
            (gIP3R_nonneg hP (le_of_lt hc0pos) hp (le_of_lt (hInf_pos hP (le_of_lt hc0pos) hp))) hP.2.2.1
        have her : (gIP3R P c0 p (hInf P c0 p) + P.vERLeak) * (cER - c0) = jSERCA P c0 := by
          unfold rhsC jERNet jIP3R jERLeak at h1; rw [hcoord, hpm0] at h1; linarith
        have hcER_eq : cER = socZeroCER P c0 p := by
          unfold socZeroCER
          have hsub : cER - c0 = jSERCA P c0 / (gIP3R P c0 p (hInf P c0 p) + P.vERLeak) := by
            rw [eq_div_iff (ne_of_gt hgpos)]; linarith
          linarith
        exact ⟨rfl, hcER_eq, rfl⟩
      · rintro ⟨hc_eq, hcER_eq, hh_eq⟩
        rw [hc_eq, hcER_eq, hh_eq]
        have hpm0 : jPM n P c0 (socZeroCER P c0 p) = 0 := by
          unfold jPM jECSAdd jSOC; rw [hvSOC]; unfold phiPM at hphi0; simp; linarith
        have hgpos : 0 < gIP3R P c0 p (hInf P c0 p) + P.vERLeak :=
          add_pos_of_nonneg_of_pos
            (gIP3R_nonneg hP (le_of_lt hc0pos) hp (le_of_lt (hInf_pos hP (le_of_lt hc0pos) hp))) hP.2.2.1
        refine ⟨?_, ?_, ?_⟩
        · unfold rhsC jERNet jIP3R jERLeak
          rw [hcoord, hpm0]
          unfold socZeroCER
          have hne : gIP3R P c0 p (hInf P c0 p) + P.vERLeak ≠ 0 := ne_of_gt hgpos
          field_simp [hne]; ring
        · unfold rhsCtot; rw [hcoord, hpm0]; ring
        · unfold rhsH; simp
    · intro hd13 p1 p2 hp1 hlt
      unfold socZeroCER
      have hp2 : 0 ≤ p2 := le_trans hp1 (le_of_lt hlt)
      have hm1 := mInf_nonneg hP hp1
      have hm_lt := mInf_strictMono hP hp1 hlt
      have hh1 := hInf_pos hP (le_of_lt hc0pos) hp1
      have hh2 := hInf_pos hP (le_of_lt hc0pos) hp2
      have hh_lt := hInf_strictMono_p hP hd13 hc0pos hp1 hlt
      have hm3 : mInf P p1 ^ 3 < mInf P p2 ^ 3 := pow_lt_pow_left₀ hm_lt hm1 (by norm_num)
      have hh3 : hInf P c0 p1 ^ 3 < hInf P c0 p2 ^ 3 :=
        pow_lt_pow_left₀ hh_lt (le_of_lt hh1) (by norm_num)
      have hprod' : mInf P p1 ^ 3 * hInf P c0 p1 ^ 3 < mInf P p2 ^ 3 * hInf P c0 p2 ^ 3 := by
        have h1 : mInf P p1 ^ 3 * hInf P c0 p1 ^ 3 ≤ mInf P p1 ^ 3 * hInf P c0 p2 ^ 3 :=
          mul_le_mul_of_nonneg_left (le_of_lt hh3) (by positivity)
        have h2 : mInf P p1 ^ 3 * hInf P c0 p2 ^ 3 < mInf P p2 ^ 3 * hInf P c0 p2 ^ 3 :=
          mul_lt_mul_of_pos_right hm3 (pow_pos hh2 3)
        exact lt_of_le_of_lt h1 h2
      have hg_lt : gIP3R P c0 p1 (hInf P c0 p1) < gIP3R P c0 p2 (hInf P c0 p2) := by
        unfold gIP3R
        have hv := hP.2.1
        have hn3 : 0 < nInf P c0 ^ 3 := pow_pos (nInf_pos hP hc0pos) 3
        have hrew : ∀ p : ℝ,
            P.vIP3R * mInf P p ^ 3 * nInf P c0 ^ 3 * hInf P c0 p ^ 3 =
              P.vIP3R * nInf P c0 ^ 3 * (mInf P p ^ 3 * hInf P c0 p ^ 3) := fun _ => by ring
        rw [hrew p1, hrew p2]
        exact mul_lt_mul_of_pos_left hprod' (mul_pos hv hn3)
      have hden1 : 0 < gIP3R P c0 p1 (hInf P c0 p1) + P.vERLeak :=
        add_pos_of_nonneg_of_pos (gIP3R_nonneg hP (le_of_lt hc0pos) hp1 (le_of_lt hh1)) hP.2.2.1
      have hser := jSERCA_pos hP hvSERCA hc0pos
      have hdiv : jSERCA P c0 / (gIP3R P c0 p2 (hInf P c0 p2) + P.vERLeak) <
          jSERCA P c0 / (gIP3R P c0 p1 (hInf P c0 p1) + P.vERLeak) :=
        div_lt_div_of_pos_left hser hden1 (by linarith)
      linarith
  -- (d) Exact factored trace identity at v_SOC = 0
  · intro P c0 p hP hc0 hp
    exact socZero_factored_trace hP hc0 hp
  -- (e) Formal refutation of Sect. 3.2.2 on exact Table 1 parameters at v_SOC = 0
  · intro c0 hc0pos hc0root
    have hP : table1NoSOC.Valid := nonvacuous.2.1
    -- Step 1: Tight rational 4th-power bracket on c0
    have hc0_lo : (223 / 500 : ℝ) ^ 4 < c0 := by
      have hphi0 : phiPM table1NoSOC c0 = 0 := (hphi_iff table1NoSOC c0 hP).mpr hc0root
      have hphiLo_neg : phiPM table1NoSOC ((223 / 500 : ℝ) ^ 4) < 0 := by
        unfold phiPM jPMCA table1NoSOC table1Params; norm_num
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · linarith
      · have := phiPM_strictMono hP (le_of_lt hc0pos) (by positivity : (0 : ℝ) ≤ (223 / 500) ^ 4) hlt
        linarith
    have hc0_hi : c0 < (4461 / 10000 : ℝ) ^ 4 := by
      have hphi0 : phiPM table1NoSOC c0 = 0 := (hphi_iff table1NoSOC c0 hP).mpr hc0root
      have hphiHi_pos : 0 < phiPM table1NoSOC ((4461 / 10000 : ℝ) ^ 4) := by
        unfold phiPM jPMCA table1NoSOC table1Params; norm_num
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · linarith
      · have := phiPM_strictMono hP (by positivity : (0 : ℝ) ≤ (4461 / 10000) ^ 4) (le_of_lt hc0pos) hgt
        linarith
    -- Step 2: Resting Hurwitz stability at p = 0 and det < 0 for all p >= 0
    have hstab0 : 0 < socZeroC2 table1NoSOC c0 0 ∧ 0 < socZeroH2 table1NoSOC c0 0 := by
      have h2 := solution_jacobian_saddle_node_reduction_and_resting_stability.2.2.1 4 table1NoSOC
        c0 (socZeroCER table1NoSOC c0 0) hP (by norm_num) hc0pos (by
          unfold socZeroCER
          have h1 := jSERCA_nonneg hP (le_of_lt hc0pos)
          have h2 := gIP3R_nonneg hP (le_of_lt hc0pos) le_rfl (le_of_lt (hInf_pos hP (le_of_lt hc0pos) le_rfl))
          have h3 := hP.2.2.1
          positivity)
      dsimp only at h2
      have hj0 : jSOCDeriv 4 table1NoSOC (socZeroCER table1NoSOC c0 0) = 0 := by
        unfold jSOCDeriv table1NoSOC; simp
      rw [hj0] at h2
      unfold socZeroC2 socZeroH2
      exact ⟨h2.2.1, h2.2.2.2.2⟩
    have hc0_all_pos : ∀ p : ℝ, 0 ≤ p → 0 < socZeroC0 table1NoSOC c0 p := by
      intro p hp
      have hdet := (solution_jacobian_saddle_node_reduction_and_resting_stability.2.1 4
        table1NoSOC p c0 hP (by norm_num) hp hc0pos).2 (socZeroCER table1NoSOC c0 p)
      have hdet_eq := (solution_jacobian_saddle_node_reduction_and_resting_stability.1
        table1NoSOC.gamma table1NoSOC.delta
        (equilAc table1NoSOC p c0 (socZeroCER table1NoSOC c0 p))
        (equilAE table1NoSOC p c0)
        (equilAh table1NoSOC p c0 (socZeroCER table1NoSOC c0 p))
        (-phiPMDeriv table1NoSOC c0) 0
        (-table1NoSOC.a2 * hInf table1NoSOC c0 p)
        (-table1NoSOC.a2 * (q2Fn table1NoSOC p + c0)) 0 (ne_of_gt hP.1)).2.2.2.2.2.2.1
      unfold socZeroC0
      linarith [hdet.2, hdet_eq]
    -- Step 3: Fast low-denominator rational interval proof that tr(J(100)) > 0!
    have hc2_100_neg : socZeroC2 table1NoSOC c0 100 < 0 :=
      table1NoSOC_c2_100_neg hc0_lo hc0_hi
    -- Step 4: First trace-zero crossing p0 in (0, 100) forces exact Hopf crossing pH in (0, p0)!
    refine ⟨hstab0.1, hstab0.2, hc2_100_neg, hc0_all_pos, ?_⟩
    set S : Set ℝ := {p ∈ Set.Icc (0 : ℝ) 100 | socZeroC2 table1NoSOC c0 p ≤ 0}
    have hS_ne : S.Nonempty := ⟨100, ⟨by norm_num, le_rfl⟩, le_of_lt hc2_100_neg⟩
    have hS_bdd : BddBelow S := ⟨0, fun p hp => hp.1.1⟩
    have hS_closed : IsClosed S := by
      have hc2_cont : ContinuousOn (socZeroC2 table1NoSOC c0) (Set.Icc 0 100) :=
        (socZeroC2_continuousOn hP hc0pos).mono (fun p hp => hp.1)
      have h1 := hc2_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      convert h1 using 1
      ext p
      simp [S]
    set p0 := sInf S
    have hp0_mem : p0 ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hp0_pos : 0 < p0 := by
      rcases eq_or_lt_of_le hp0_mem.1.1 with hzero | hpos
      · exfalso; have := hp0_mem.2; rw [← hzero] at this; linarith [hstab0.1]
      · exact hpos
    have hp0_le : p0 ≤ 100 := hp0_mem.1.2
    have hc2_pos_before : ∀ p : ℝ, 0 ≤ p → p < p0 → 0 < socZeroC2 table1NoSOC c0 p := by
      intro p hp0 hlt
      by_contra hle; push Not at hle
      have hmem : p ∈ S := ⟨⟨hp0, le_trans (le_of_lt hlt) hp0_le⟩, hle⟩
      have := csInf_le hS_bdd hmem
      linarith
    have hc2_p0_zero : socZeroC2 table1NoSOC c0 p0 = 0 := by
      rcases eq_or_lt_of_le hp0_mem.2 with heq | hneg
      · exact heq
      · exfalso
        have hcont_at : ContinuousWithinAt (socZeroC2 table1NoSOC c0) (Set.Ici 0) p0 :=
          (socZeroC2_continuousOn hP hc0pos) p0 hp0_mem.1.1
        obtain ⟨eps, heps, hball⟩ := Metric.continuousWithinAt_iff.mp hcont_at
          (-socZeroC2 table1NoSOC c0 p0) (by linarith)
        set q := max 0 (p0 - eps / 2)
        have hq_ge : 0 ≤ q := le_max_left _ _
        have hq_lt : q < p0 := max_lt hp0_pos (by linarith)
        have hq_dist : dist q p0 < eps := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          have : p0 - eps / 2 ≤ q := le_max_right _ _
          linarith
        have hq_d := hball hq_ge hq_dist
        rw [Real.dist_eq] at hq_d
        have hq_neg : socZeroC2 table1NoSOC c0 q < 0 := by
          have := (abs_lt.mp hq_d).2
          linarith
        have hq_pos := hc2_pos_before q hq_ge hq_lt
        linarith
    have hH2_p0_neg : socZeroH2 table1NoSOC c0 p0 < 0 := by
      have heq : socZeroH2 table1NoSOC c0 p0 =
          socZeroC2 table1NoSOC c0 p0 * socZeroC1 table1NoSOC c0 p0 -
            socZeroC0 table1NoSOC c0 p0 := rfl
      rw [heq, hc2_p0_zero, zero_mul, zero_sub]
      linarith [hc0_all_pos p0 hp0_mem.1.1]
    have hH2_cont : ContinuousOn (socZeroH2 table1NoSOC c0) (Set.Icc 0 p0) :=
      (socZeroH2_continuousOn hP hc0pos).mono (fun p hp => hp.1)
    obtain ⟨pH, hpH_mem, hH2_zero⟩ :=
      intermediate_value_Icc' (le_of_lt hp0_pos) hH2_cont
        ⟨le_of_lt hH2_p0_neg, le_of_lt hstab0.2⟩
    have hpH_pos : 0 < pH := by
      rcases eq_or_lt_of_le hpH_mem.1 with hzero | hpos
      · exfalso; rw [← hzero] at hH2_zero; linarith [hstab0.2]
      · exact hpos
    have hpH_lt_p0 : pH < p0 := by
      rcases eq_or_lt_of_le hpH_mem.2 with heq | hlt
      · exfalso; rw [heq] at hH2_zero; linarith [hH2_p0_neg]
      · exact hlt
    have hpH_lt_100 : pH < 100 := lt_of_lt_of_le hpH_lt_p0 hp0_le
    have hc2_pH : 0 < socZeroC2 table1NoSOC c0 pH :=
      hc2_pos_before pH (le_of_lt hpH_pos) hpH_lt_p0
    have hc0_pH : 0 < socZeroC0 table1NoSOC c0 pH := hc0_all_pos pH (le_of_lt hpH_pos)
    have hrel : socZeroC2 table1NoSOC c0 pH * socZeroC1 table1NoSOC c0 pH =
        socZeroC0 table1NoSOC c0 pH := by
      have : socZeroH2 table1NoSOC c0 pH =
          socZeroC2 table1NoSOC c0 pH * socZeroC1 table1NoSOC c0 pH -
            socZeroC0 table1NoSOC c0 pH := rfl
      linarith
    have hc1_pH : 0 < socZeroC1 table1NoSOC c0 pH := by nlinarith
    refine ⟨pH, hpH_pos, hpH_lt_100, hc2_pH, hc1_pH, hc0_pH, hH2_zero, ?_⟩
    intro lam
    linear_combination -hrel

/-! ### Theorem 4: Non-Competitive Blocker Comparative Statics & Verbatim FD12 Audit -/

theorem solution_channel_block_comparative_statics_and_soc_hill_erratum :
    StatementChannelBlockComparativeStaticsAndSOCHillErratum := by
  have hf0_eq : ∀ (n : ℕ) (P : AstroParams) (c : ℝ),
      fEq n P 0 c = P.vERLeak * (psiER n P c - c) - jSERCA P c := by
    intro n P c; unfold fEq jERNet jIP3R gIP3R mInf jERLeak; simp
  have hf0_anti : ∀ (n : ℕ) (P : AstroParams) (c1 c2 : ℝ),
      0 < n → P.Valid → 0 < P.vSERCA →
      0 < c1 → c1 < c2 → 0 < phiPM P c1 → phiPM P c2 < P.vSOC →
      fEq n P 0 c2 < fEq n P 0 c1 := by
    intro n P c1 c2 hn hP hvSERCA hc1 hlt hphi1 hphi2
    rw [hf0_eq, hf0_eq]
    have hpsi := psiER_strictAnti hP hn (le_of_lt hc1) hlt hphi1 hphi2
    have hser := jSERCA_strictMono hP hvSERCA (le_of_lt hc1) hlt
    have hleak := hP.2.2.1
    nlinarith
  have hpsi_from_f0 : ∀ (n : ℕ) (P : AstroParams) (c : ℝ),
      P.Valid → fEq n P 0 c = 0 → psiER n P c = c + jSERCA P c / P.vERLeak := by
    intro n P c hP hf
    rw [hf0_eq] at hf
    have hleak := ne_of_gt hP.2.2.1
    field_simp [hleak]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  -- (a) Exact resting-state (p = 0) comparative statics under non-competitive blockers
  · intro n P1 P2 c1 c2 hn hP1 hP2 hvSOC1 _hvSOC2 hvSERCA1 hvSERCA2
      hc1 hphi1pos hphi1lt hf1 hc2 hphi2pos hphi2lt hf2
    have hsame_cER : P2.vERLeak = P1.vERLeak → P2.vSERCA = P1.vSERCA → P2.kSERCA = P1.kSERCA →
        ∀ a b : ℝ, 0 < a → a < b →
        a + jSERCA P1 a / P1.vERLeak < b + jSERCA P2 b / P2.vERLeak := by
      intro hl hv hk a b ha hlt
      have hj : jSERCA P1 a < jSERCA P2 b := by
        have heq : jSERCA P2 b = jSERCA P1 b := by unfold jSERCA; rw [hv, hk]
        rw [heq]; exact jSERCA_strictMono hP1 hvSERCA1 (le_of_lt ha) hlt
      rw [hl]
      have hdiv := div_lt_div_of_pos_right hj hP1.2.2.1
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    -- SOC block: vSOC1 < vSOC2 => c1 < c2 and cER1 < cER2
    · rintro ⟨hPeq, hvlt⟩
      have hphi_eq : phiPM P2 c1 = phiPM P1 c1 := by
        rw [hPeq]; unfold phiPM jPMCA; rfl
      have hpsi_lt : psiER n P1 c1 < psiER n P2 c1 := by
        have hk2 : P2.kSOC = P1.kSOC := by rw [hPeq]
        unfold psiER; rw [hk2, hphi_eq]
        have hk := hP1.2.2.2.2.2.2.2.2.2.2.1
        have hr1 : 0 < P1.vSOC / phiPM P1 c1 - 1 := by
          rw [sub_pos, one_lt_div hphi1pos]; exact hphi1lt
        have hdiv : P1.vSOC / phiPM P1 c1 < P2.vSOC / phiPM P1 c1 :=
          div_lt_div_of_pos_right hvlt hphi1pos
        have hnR : (0 : ℝ) < 1 / (n : ℝ) := by
          have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
        exact mul_lt_mul_of_pos_left
          (Real.rpow_lt_rpow (le_of_lt hr1) (by linarith) hnR) hk
      have hf2_pos : 0 < fEq n P2 0 c1 := by
        have hl : P2.vERLeak = P1.vERLeak := by rw [hPeq]
        have hj : jSERCA P2 c1 = jSERCA P1 c1 := by rw [hPeq]; unfold jSERCA; rfl
        rw [hf0_eq, hl, hj]; rw [hf0_eq] at hf1
        have hleak := hP1.2.2.1; nlinarith
      have hc_lt : c1 < c2 := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith
        · have := hf0_anti n P2 c2 c1 hn hP2 hvSERCA2 hc2 hgt hphi2pos (by linarith)
          linarith
      refine ⟨hc_lt, ?_⟩
      rw [hpsi_from_f0 n P1 c1 hP1 hf1, hpsi_from_f0 n P2 c2 hP2 hf2]
      exact hsame_cER (by rw [hPeq]) (by rw [hPeq]) (by rw [hPeq]) c1 c2 hc1 hc_lt
    -- v_in decrease: vIn1 < vIn2 => c1 < c2 and cER1 < cER2
    · rintro ⟨hPeq, hvlt⟩
      have hphi_lt : phiPM P2 c1 < phiPM P1 c1 := by
        rw [hPeq]; unfold phiPM jPMCA; dsimp only; linarith
      have hc_lt : c1 < c2 := by
        by_cases hpos : 0 < phiPM P2 c1
        · have hpsi_lt : psiER n P1 c1 < psiER n P2 c1 := by
            have hk2 : P2.kSOC = P1.kSOC := by rw [hPeq]
            have hv2 : P2.vSOC = P1.vSOC := by rw [hPeq]
            unfold psiER; rw [hk2, hv2]
            have hk := hP1.2.2.2.2.2.2.2.2.2.2.1
            have hr1 : 0 < P1.vSOC / phiPM P1 c1 - 1 := by
              rw [sub_pos, one_lt_div hphi1pos]; exact hphi1lt
            have hdiv : P1.vSOC / phiPM P1 c1 < P1.vSOC / phiPM P2 c1 :=
              div_lt_div_of_pos_left hvSOC1 hpos hphi_lt
            have hnR : (0 : ℝ) < 1 / (n : ℝ) := by
              have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
            exact mul_lt_mul_of_pos_left
              (Real.rpow_lt_rpow (le_of_lt hr1) (by linarith) hnR) hk
          have hf2_pos : 0 < fEq n P2 0 c1 := by
            have hl : P2.vERLeak = P1.vERLeak := by rw [hPeq]
            have hj : jSERCA P2 c1 = jSERCA P1 c1 := by rw [hPeq]; unfold jSERCA; rfl
            rw [hf0_eq, hl, hj]; rw [hf0_eq] at hf1
            have hleak := hP1.2.2.1; nlinarith
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · linarith
          · have hv2 : P2.vSOC = P1.vSOC := by rw [hPeq]
            have := hf0_anti n P2 c2 c1 hn hP2 hvSERCA2 hc2 hgt hphi2pos (by linarith)
            linarith
        · push Not at hpos
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · linarith
          · have := phiPM_strictMono hP2 (le_of_lt hc2) (le_of_lt hc1) hgt; linarith
      refine ⟨hc_lt, ?_⟩
      rw [hpsi_from_f0 n P1 c1 hP1 hf1, hpsi_from_f0 n P2 c2 hP2 hf2]
      exact hsame_cER (by rw [hPeq]) (by rw [hPeq]) (by rw [hPeq]) c1 c2 hc1 hc_lt
    -- PMCA block: vPMCA1 < vPMCA2 => c2 < c1 and cER2 < cER1
    · rintro ⟨hPeq, hvlt⟩
      have hphi_lt : phiPM P1 c2 < phiPM P2 c2 := by
        rw [hPeq]; unfold phiPM jPMCA; dsimp only
        have hk := hP1.2.2.2.2.2.2.2.2.1
        have hsq : 0 < c2 ^ 2 := sq_pos_of_pos hc2
        have hden : 0 < c2 ^ 2 + P1.kPMCA ^ 2 := by positivity
        have hdiv : P1.vPMCA * c2 ^ 2 / (c2 ^ 2 + P1.kPMCA ^ 2) <
            P2.vPMCA * c2 ^ 2 / (c2 ^ 2 + P1.kPMCA ^ 2) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hvlt hsq) hden
        linarith
      have hc_lt : c2 < c1 := by
        by_cases hpos : 0 < phiPM P1 c2
        · have hpsi_lt : psiER n P2 c2 < psiER n P1 c2 := by
            have hk2 : P2.kSOC = P1.kSOC := by rw [hPeq]
            have hv2 : P2.vSOC = P1.vSOC := by rw [hPeq]
            unfold psiER; rw [hk2, hv2]
            have hk := hP1.2.2.2.2.2.2.2.2.2.2.1
            have hr2 : 0 < P1.vSOC / phiPM P2 c2 - 1 := by
              rw [sub_pos, one_lt_div hphi2pos]; linarith
            have hdiv : P1.vSOC / phiPM P2 c2 < P1.vSOC / phiPM P1 c2 :=
              div_lt_div_of_pos_left hvSOC1 hpos hphi_lt
            have hnR : (0 : ℝ) < 1 / (n : ℝ) := by
              have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
            exact mul_lt_mul_of_pos_left
              (Real.rpow_lt_rpow (le_of_lt hr2) (by linarith) hnR) hk
          have hf1_pos : 0 < fEq n P1 0 c2 := by
            have hl : P2.vERLeak = P1.vERLeak := by rw [hPeq]
            have hj : jSERCA P2 c2 = jSERCA P1 c2 := by rw [hPeq]; unfold jSERCA; rfl
            rw [hf0_eq]; rw [hf0_eq, hl, hj] at hf2
            have hleak := hP1.2.2.1; nlinarith
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · linarith
          · have hv2 : P2.vSOC = P1.vSOC := by rw [hPeq]
            have := hf0_anti n P1 c1 c2 hn hP1 hvSERCA1 hc1 hgt hphi1pos (by linarith)
            linarith
        · push Not at hpos
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · linarith
          · have := phiPM_strictMono hP1 (le_of_lt hc1) (le_of_lt hc2) hgt; linarith
      refine ⟨hc_lt, ?_⟩
      rw [hpsi_from_f0 n P1 c1 hP1 hf1, hpsi_from_f0 n P2 c2 hP2 hf2]
      have h1 : c2 + jSERCA P2 c2 / P2.vERLeak < c1 + jSERCA P1 c1 / P1.vERLeak := by
        have hl : P2.vERLeak = P1.vERLeak := by rw [hPeq]
        have hv : P2.vSERCA = P1.vSERCA := by rw [hPeq]
        have hk : P2.kSERCA = P1.kSERCA := by rw [hPeq]
        have hj : jSERCA P2 c2 < jSERCA P1 c1 := by
          have heq : jSERCA P2 c2 = jSERCA P1 c2 := by unfold jSERCA; rw [hv, hk]
          rw [heq]; exact jSERCA_strictMono hP1 hvSERCA1 (le_of_lt hc2) hc_lt
        rw [hl]
        have hdiv := div_lt_div_of_pos_right hj hP1.2.2.1
        linarith
      exact h1
    -- SERCA block: vSERCA1 < vSERCA2 => c2 < c1 and cER1 < cER2 (ER depletion!)
    · rintro ⟨hPeq, hvlt⟩
      have hphi_eq : ∀ c, phiPM P2 c = phiPM P1 c := by
        intro c; rw [hPeq]; unfold phiPM jPMCA; rfl
      have hpsi_eq : ∀ c, psiER n P2 c = psiER n P1 c := by
        intro c; rw [hPeq]; unfold psiER; rw [← hphi_eq c]; rw [hPeq]
      have hj_lt : jSERCA P1 c2 < jSERCA P2 c2 := by
        have hk2 : P2.kSERCA = P1.kSERCA := by rw [hPeq]
        unfold jSERCA; rw [hk2]
        have hc74 : 0 < c2 ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hc2 _
        have hk74 : 0 < P1.kSERCA ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hP1.2.2.2.2.2.2.1 _
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hvlt hc74) (by linarith)
      have hf1_pos : 0 < fEq n P1 0 c2 := by
        have hl : P2.vERLeak = P1.vERLeak := by rw [hPeq]
        rw [hf0_eq]; rw [hf0_eq, hl, hpsi_eq c2] at hf2
        linarith
      have hc_lt : c2 < c1 := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith
        · have hv2 : P2.vSOC = P1.vSOC := by rw [hPeq]
          have h2 : phiPM P1 c2 < P1.vSOC := by rw [← hphi_eq c2, ← hv2]; exact hphi2lt
          have := hf0_anti n P1 c1 c2 hn hP1 hvSERCA1 hc1 hgt hphi1pos h2
          linarith
      refine ⟨hc_lt, ?_⟩
      rw [hpsi_eq c2]
      have hphi2pos1 : 0 < phiPM P1 c2 := by rw [← hphi_eq c2]; exact hphi2pos
      exact psiER_strictAnti hP1 hn (le_of_lt hc2) hc_lt hphi2pos1 hphi1lt
  -- (b) Strict IP3 monotonicity of Q2, hInf, mInf^3 * hInf^3
  · intro P c p1 p2 hP hd13 hc hp1 hlt
    have hp2 : 0 ≤ p2 := le_trans hp1 (le_of_lt hlt)
    have hq := q2Fn_strictMono hP hd13 hp1 hlt
    have hh := hInf_strictMono_p hP hd13 hc hp1 hlt
    have hm1 := mInf_nonneg hP hp1
    have hm_lt := mInf_strictMono hP hp1 hlt
    have hh1 := hInf_pos hP (le_of_lt hc) hp1
    have hh2 := hInf_pos hP (le_of_lt hc) hp2
    have hm3 : mInf P p1 ^ 3 < mInf P p2 ^ 3 := pow_lt_pow_left₀ hm_lt hm1 (by norm_num)
    have hh3 : hInf P c p1 ^ 3 < hInf P c p2 ^ 3 :=
      pow_lt_pow_left₀ hh (le_of_lt hh1) (by norm_num)
    have h1 : mInf P p1 ^ 3 * hInf P c p1 ^ 3 ≤ mInf P p1 ^ 3 * hInf P c p2 ^ 3 :=
      mul_le_mul_of_nonneg_left (le_of_lt hh3) (by positivity)
    have h2 : mInf P p1 ^ 3 * hInf P c p2 ^ 3 < mInf P p2 ^ 3 * hInf P c p2 ^ 3 :=
      mul_lt_mul_of_pos_right hm3 (pow_pos hh2 3)
    exact ⟨hq, hh, lt_of_le_of_lt h1 h2⟩
  -- (c) Exact SOC reverse-Hill crossover identity (n = 2 vs n = 4)
  · intro P cER hP hvSOC hcER
    have hk := hP.2.2.2.2.2.2.2.2.2.2.1
    have hid : jSOC 2 P cER - jSOC 4 P cER =
        P.vSOC * P.kSOC ^ 2 * cER ^ 2 * (cER ^ 2 - P.kSOC ^ 2) /
          ((P.kSOC ^ 2 + cER ^ 2) * (P.kSOC ^ 4 + cER ^ 4)) := by
      unfold jSOC
      have h1 : P.kSOC ^ 2 + cER ^ 2 ≠ 0 := by positivity
      have h2 : P.kSOC ^ 4 + cER ^ 4 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    have hpref : 0 < P.vSOC * P.kSOC ^ 2 * cER ^ 2 /
        ((P.kSOC ^ 2 + cER ^ 2) * (P.kSOC ^ 4 + cER ^ 4)) := by positivity
    have hrew : jSOC 2 P cER - jSOC 4 P cER =
        (P.vSOC * P.kSOC ^ 2 * cER ^ 2 /
          ((P.kSOC ^ 2 + cER ^ 2) * (P.kSOC ^ 4 + cER ^ 4))) * (cER ^ 2 - P.kSOC ^ 2) := by
      rw [hid]; ring
    refine ⟨hid, ?_, ?_, jSOC_at_kSOC hP, jSOC_at_kSOC hP, ?_, ?_⟩
    · constructor
      · intro hlt
        have hsq : P.kSOC ^ 2 < cER ^ 2 := by nlinarith [hrew]
        nlinarith
      · intro hlt
        have hsq : P.kSOC ^ 2 < cER ^ 2 := by nlinarith
        nlinarith [hrew]
    · constructor
      · intro hlt
        have hsq : cER ^ 2 < P.kSOC ^ 2 := by nlinarith [hrew]
        nlinarith
      · intro hlt
        have hsq : cER ^ 2 < P.kSOC ^ 2 := by nlinarith
        nlinarith [hrew]
    · unfold jSOCDeriv
      have hkne : P.kSOC ≠ 0 := ne_of_gt hk
      field_simp [hkne]
      ring
    · unfold jSOCDeriv
      have hkne : P.kSOC ≠ 0 := ne_of_gt hk
      field_simp [hkne]
      ring
  -- (d) Exact Table 1 basal distortion proof (n = 2 vs n = 4)
  · intro c2 c4 hc2 hphi2pos hphi2lt hf2 hc4 hphi4pos hphi4lt hf4
    have hP : table1Params.Valid := nonvacuous.1
    have hvSOC : 0 < table1Params.vSOC := by unfold table1Params; norm_num
    have hvSERCA : 0 < table1Params.vSERCA := by unfold table1Params; norm_num
    have hphi_kS : phiPM table1Params table1Params.kSERCA < table1Params.vSOC / 2 :=
      nonvacuous.2.2.2.1
    have hleak_kSOC : table1Params.vERLeak * table1Params.kSOC ≤ table1Params.vSERCA / 2 :=
      nonvacuous.2.2.2.2.1
    -- Step 1: 3-line proof that psiER 4 table1Params c4 > kSOC = 90
    have hcER4_gt : table1Params.kSOC < psiER 4 table1Params c4 := by
      by_contra hle; push Not at hle
      have hpsi_pos := psiER_pos (n := 4) hP hphi4pos hphi4lt
      have hj_ge : table1Params.vSOC / 2 ≤ jSOC 4 table1Params (psiER 4 table1Params c4) := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, jSOC_at_kSOC hP]
        · have := jSOC_strictAnti hP (by norm_num : 0 < 4) hvSOC
            (le_of_lt hpsi_pos) (le_of_lt hP.2.2.2.2.2.2.2.2.2.2.1) hlt
          rw [jSOC_at_kSOC hP] at this
          exact le_of_lt this
      rw [jSOC_psiER hP (by norm_num : 0 < 4) hphi4pos hphi4lt] at hj_ge
      have hc4_gt_kS : table1Params.kSERCA < c4 := by
        by_contra hle2; push Not at hle2
        rcases eq_or_lt_of_le hle2 with heq | hlt2
        · rw [heq] at hj_ge; linarith
        · have := phiPM_strictMono hP (le_of_lt hc4) (le_of_lt hP.2.2.2.2.2.2.1) hlt2
          linarith
      have hser_gt : table1Params.vSERCA / 2 < jSERCA table1Params c4 := by
        rw [← jSERCA_at_kSERCA hP]
        exact jSERCA_strictMono hP hvSERCA (le_of_lt hP.2.2.2.2.2.2.1) hc4_gt_kS
      rw [hf0_eq] at hf4
      have hleak := hP.2.2.1
      nlinarith
    -- Step 2: Compare jSOC 4 < jSOC 2 at cER4 > kSOC => psiER 4 c4 < psiER 2 c4 => c4 < c2
    have hj_lt : jSOC 4 table1Params (psiER 4 table1Params c4) <
        jSOC 2 table1Params (psiER 4 table1Params c4) := by
      have hpsi_pos := psiER_pos (n := 4) hP hphi4pos hphi4lt
      have hk := hP.2.2.2.2.2.2.2.2.2.2.1
      have hid : jSOC 2 table1Params (psiER 4 table1Params c4) -
          jSOC 4 table1Params (psiER 4 table1Params c4) =
          table1Params.vSOC * table1Params.kSOC ^ 2 * psiER 4 table1Params c4 ^ 2 *
            (psiER 4 table1Params c4 ^ 2 - table1Params.kSOC ^ 2) /
            ((table1Params.kSOC ^ 2 + psiER 4 table1Params c4 ^ 2) *
              (table1Params.kSOC ^ 4 + psiER 4 table1Params c4 ^ 4)) := by
        unfold jSOC
        have h1 : table1Params.kSOC ^ 2 + psiER 4 table1Params c4 ^ 2 ≠ 0 := by positivity
        have h2 : table1Params.kSOC ^ 4 + psiER 4 table1Params c4 ^ 4 ≠ 0 := by positivity
        field_simp [h1, h2]; ring
      have hsq : 0 < psiER 4 table1Params c4 ^ 2 - table1Params.kSOC ^ 2 := by nlinarith
      have hpos : 0 < jSOC 2 table1Params (psiER 4 table1Params c4) -
          jSOC 4 table1Params (psiER 4 table1Params c4) := by
        rw [hid]; positivity
      linarith
    rw [jSOC_psiER hP (by norm_num : 0 < 4) hphi4pos hphi4lt] at hj_lt
    have hpsi_lt : psiER 4 table1Params c4 < psiER 2 table1Params c4 := by
      by_contra hge; push Not at hge
      have hpsi2_pos := psiER_pos (n := 2) hP hphi4pos hphi4lt
      have hpsi4_pos := psiER_pos (n := 4) hP hphi4pos hphi4lt
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [← heq, jSOC_psiER hP (by norm_num : 0 < 2) hphi4pos hphi4lt] at hj_lt; linarith
      · have := jSOC_strictAnti hP (by norm_num : 0 < 2) hvSOC
          (le_of_lt hpsi2_pos) (le_of_lt hpsi4_pos) hgt
        rw [jSOC_psiER hP (by norm_num : 0 < 2) hphi4pos hphi4lt] at this
        linarith
    have hf2_at_c4_pos : 0 < fEq 2 table1Params 0 c4 := by
      rw [hf0_eq]; rw [hf0_eq] at hf4
      have hleak := hP.2.2.1; nlinarith
    have hc4_lt_c2 : c4 < c2 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · linarith
      · have := hf0_anti 2 table1Params c2 c4 (by norm_num) hP hvSERCA hc2 hgt hphi2pos hphi4lt
        linarith
    refine ⟨hcER4_gt, hc4_lt_c2, ?_⟩
    rw [hpsi_from_f0 4 table1Params c4 hP hf4, hpsi_from_f0 2 table1Params c2 hP hf2]
    have hj := jSERCA_strictMono hP hvSERCA (le_of_lt hc4) hc4_lt_c2
    have hdiv := div_lt_div_of_pos_right hj hP.2.2.1
    linarith

/-! ### Theorem 5: Explicit IP3 Waveform (Eq. (4), FD15–FD16) & AUC Monotonicity -/

private lemma exp_sub_exp_neg_gt_two_mul {u : ℝ} (hu : 0 < u) :
    2 * u < Real.exp u - Real.exp (-u) := by
  set k : ℝ → ℝ := fun x => Real.exp x - Real.exp (-x) - 2 * x
  have hk_deriv : ∀ x : ℝ, HasDerivAt k (Real.exp x + Real.exp (-x) - 2) x := by
    intro x
    have h1 := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x :=
      hasDerivAt_eq ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)) (fun _ => rfl) (by ring)
    have h3 : HasDerivAt (fun t => 2 * t) 2 x :=
      hasDerivAt_eq ((hasDerivAt_id x).const_mul (2 : ℝ)) (fun _ => rfl) (by ring)
    refine hasDerivAt_eq ((h1.sub h2).sub h3) (fun _ => rfl) ?_
    ring
  have hmono : StrictMonoOn k (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun x => (hk_deriv x).continuousAt).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hk_deriv x).deriv]
      have hpos : 0 < Real.exp x := Real.exp_pos x
      have hne : Real.exp x ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.mpr hx)
      have he1 : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hmul : Real.exp x * (Real.exp x + Real.exp (-x) - 2) = (Real.exp x - 1) ^ 2 := by
        linear_combination he1
      have hsq : 0 < (Real.exp x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      nlinarith
  have hk0 : k 0 = 0 := by dsimp only [k]; simp
  have hlt := hmono (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt hu) hu
  dsimp only [k] at hlt hk0
  linarith

private lemma rise_auc_aux_gt_half {x : ℝ} (hx : 0 < x) :
    (1 / 2 : ℝ) < 1 / (1 - Real.exp (-x)) - 1 / x := by
  have he : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e : 0 < 1 - Real.exp (-x) := by linarith
  set m : ℝ → ℝ := fun t => (t - 2) * Real.exp t + t + 2
  set m' : ℝ → ℝ := fun t => (t - 1) * Real.exp t + 1
  have hm'_deriv : ∀ t : ℝ, HasDerivAt m' (t * Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s => s - 1) 1 t :=
      hasDerivAt_eq ((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))) (fun _ => rfl) (by ring)
    have h2 := (h1.mul (Real.hasDerivAt_exp t)).add (hasDerivAt_const t (1 : ℝ))
    refine hasDerivAt_eq h2 (fun _ => rfl) ?_
    ring
  have hm_deriv : ∀ t : ℝ, HasDerivAt m (m' t) t := by
    intro t
    have h1 : HasDerivAt (fun s => s - 2) 1 t :=
      hasDerivAt_eq ((hasDerivAt_id t).sub (hasDerivAt_const t (2 : ℝ))) (fun _ => rfl) (by ring)
    have h2 := ((h1.mul (Real.hasDerivAt_exp t)).add (hasDerivAt_id t)).add
      (hasDerivAt_const t (2 : ℝ))
    refine hasDerivAt_eq h2 (fun _ => rfl) ?_
    dsimp only [m']; ring
  have hm'_mono : StrictMonoOn m' (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hm'_deriv t).continuousAt).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hm'_deriv t).deriv]
      exact mul_pos ht (Real.exp_pos t)
  have hm_mono : StrictMonoOn m (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hm_deriv t).continuousAt).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hm_deriv t).deriv]
      have hm'0 : m' 0 = 0 := by dsimp only [m']; simp
      have htpos : (0 : ℝ) < t := ht
      linarith [hm'_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt htpos)) htpos]
  have hm0 : m 0 = 0 := by dsimp only [m]; simp
  have hm_pos : 0 < m x := by linarith [hm_mono (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt hx) hx]
  have hprod : 0 < Real.exp x * ((1 / (1 - Real.exp (-x)) - 1 / x) - 1 / 2) *
      (2 * x * (1 - Real.exp (-x))) := by
    have hne1 : 1 - Real.exp (-x) ≠ 0 := ne_of_gt h1e
    have hne2 : x ≠ 0 := ne_of_gt hx
    have hsimp : Real.exp x * ((1 / (1 - Real.exp (-x)) - 1 / x) - 1 / 2) *
        (2 * x * (1 - Real.exp (-x))) = m x := by
      field_simp [hne1, hne2]
      have he1 : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      dsimp only [m]
      linear_combination (x + 2) * he1
    rw [hsimp]
    exact hm_pos
  have hfac : 0 < Real.exp x * (2 * x * (1 - Real.exp (-x))) := by
    have := Real.exp_pos x; positivity
  have hrew : Real.exp x * ((1 / (1 - Real.exp (-x)) - 1 / x) - 1 / 2) *
      (2 * x * (1 - Real.exp (-x))) =
      (Real.exp x * (2 * x * (1 - Real.exp (-x)))) *
        ((1 / (1 - Real.exp (-x)) - 1 / x) - 1 / 2) := by ring
  rw [hrew] at hprod
  have hsub : 0 < (1 / (1 - Real.exp (-x)) - 1 / x) - 1 / 2 := by nlinarith
  linarith

private lemma rise_auc_aux_lt_one {x : ℝ} (hx : 0 < x) :
    1 / (1 - Real.exp (-x)) - 1 / x < 1 := by
  have he : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e : 0 < 1 - Real.exp (-x) := by linarith
  have hexp_gt : x + 1 < Real.exp x := Real.add_one_lt_exp (ne_of_gt hx)
  have hrew : 1 - (1 / (1 - Real.exp (-x)) - 1 / x) =
      (1 - Real.exp (-x) - x * Real.exp (-x)) / (x * (1 - Real.exp (-x))) := by
    field_simp [ne_of_gt h1e, ne_of_gt hx]; ring
  have hnum_pos : 0 < 1 - Real.exp (-x) - x * Real.exp (-x) := by
    have he1 : Real.exp x * (1 - Real.exp (-x) - x * Real.exp (-x)) = Real.exp x - (x + 1) := by
      have h0 : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination -(1 + x) * h0
    have hexp_pos := Real.exp_pos x
    nlinarith
  have hdiv : 0 < 1 - (1 / (1 - Real.exp (-x)) - 1 / x) := by
    rw [hrew]; exact div_pos hnum_pos (mul_pos hx h1e)
  linarith

private lemma rise_auc_aux_strictMono :
    StrictMonoOn (fun x : ℝ => 1 / (1 - Real.exp (-x)) - 1 / x) (Set.Ioi 0) := by
  set g : ℝ → ℝ := fun x => 1 / (1 - Real.exp (-x)) - 1 / x
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (1 / x ^ 2 - Real.exp (-x) / (1 - Real.exp (-x)) ^ 2) x := by
    intro x hx
    have hxpos : 0 < x := hx
    have h1e : 0 < 1 - Real.exp (-x) := by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -x < 0)]
    have hexp_d : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-x)) x := by
      have h1 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x :=
        hasDerivAt_eq ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)) (fun _ => rfl) (by ring)
      refine hasDerivAt_eq ((hasDerivAt_const x (1 : ℝ)).sub h1) (fun _ => rfl) ?_; ring
    have hd1 : HasDerivAt (fun t => 1 / (1 - Real.exp (-t)))
        (-Real.exp (-x) / (1 - Real.exp (-x)) ^ 2) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).div hexp_d (ne_of_gt h1e)
      refine hasDerivAt_eq h (fun _ => rfl) ?_; ring
    have hd2 : HasDerivAt (fun t => 1 / t) (-1 / x ^ 2) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) (ne_of_gt hxpos)
      refine hasDerivAt_eq h (fun _ => rfl) ?_; simp [id]
    refine hasDerivAt_eq (hd1.sub hd2) (fun _ => rfl) ?_; ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx; exact (hg_deriv x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hg_deriv x hx).deriv]
    have hxpos : 0 < x := hx
    have h1e : 0 < 1 - Real.exp (-x) := by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -x < 0)]
    have hsh : x < Real.exp (x / 2) - Real.exp (-(x / 2)) := by
      have h := exp_sub_exp_neg_gt_two_mul (by linarith : 0 < x / 2)
      linarith
    have hsh_sq : x ^ 2 < (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := by nlinarith
    have hid : Real.exp x * ((1 - Real.exp (-x)) ^ 2 - x ^ 2 * Real.exp (-x)) =
        (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 - x ^ 2 := by
      have he1 : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have he2 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
        rw [← Real.exp_add]; congr 1; ring
      have he3 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
        rw [← Real.exp_add]; congr 1; ring
      have he4 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have he5 : Real.exp x * Real.exp (-x) ^ 2 = Real.exp (-x) := by
        linear_combination Real.exp (-x) * he1
      linear_combination -he2 - he3 + 2 * he4 - 2 * he1 + he5 - x ^ 2 * he1
    have hnum : 0 < (1 - Real.exp (-x)) ^ 2 - x ^ 2 * Real.exp (-x) := by
      have hexp_pos := Real.exp_pos x
      nlinarith
    have hrew : 1 / x ^ 2 - Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 =
        ((1 - Real.exp (-x)) ^ 2 - x ^ 2 * Real.exp (-x)) /
          (x ^ 2 * (1 - Real.exp (-x)) ^ 2) := by
      field_simp [ne_of_gt hxpos, ne_of_gt h1e]
    rw [hrew]
    exact div_pos hnum (by positivity)

theorem solution_ip3_waveform_analysis_and_exposure_monotonicity :
    StatementIP3WaveformAnalysisAndExposureMonotonicity := by
  have hSinf_gt : ∀ A rRise dRise : ℝ, 0 < A → 0 < rRise → 0 < dRise →
      A < ip3SInf A rRise dRise := by
    intro A rRise dRise hA hr hd
    unfold ip3SInf
    have he_pos : 0 < Real.exp (-(rRise * dRise)) := Real.exp_pos _
    have he_lt : Real.exp (-(rRise * dRise)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hRDec_eq : ∀ A dDecay : ℝ, 0 < A → 0 < dDecay →
      ip3RDec A dDecay = Real.log (200 * A) / dDecay := by
    intro A dDecay hA _hd
    unfold ip3RDec
    have h1 : (1 / 200 : ℝ) / A = (200 * A)⁻¹ := by field_simp [ne_of_gt hA]
    rw [h1, Real.log_inv]
    ring
  have hpeak_eq : ∀ A rRise dRise : ℝ, 0 < rRise → 0 < dRise →
      ip3SInf A rRise dRise * (1 - Real.exp (-rRise * dRise)) = A := by
    intro A rRise dRise hr hd
    unfold ip3SInf
    have hne : 1 - Real.exp (-(rRise * dRise)) ≠ 0 :=
      ne_of_gt (by linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -(rRise * dRise) < 0)])
    have hneg : -rRise * dRise = -(rRise * dRise) := by ring
    rw [hneg]
    exact div_mul_cancel₀ A hne
  refine ⟨?_, ?_, ?_, ?_⟩
  -- (a) Exact continuity, S_inf > A, and decay-rate dichotomy
  · intro tStar A rRise dRise dDecay hA hr hd hdd
    have hSinf := hSinf_gt A rRise dRise hA hr hd
    have hcont : Continuous (ip3Wave tStar A rRise dRise dDecay) := by
      let f1 : ℝ → ℝ := fun _ => 0
      let f2 : ℝ → ℝ := fun t => ip3SInf A rRise dRise * (1 - Real.exp (-rRise * (t - tStar)))
      let f3 : ℝ → ℝ := fun t => A * Real.exp (-ip3RDec A dDecay * (t - (tStar + dRise)))
      have hf1 : Continuous f1 := continuous_const
      have hf2 : Continuous f2 := by fun_prop
      have hf3 : Continuous f3 := by fun_prop
      let g23 : ℝ → ℝ := fun t => if t ≤ tStar + dRise then f2 t else f3 t
      have hg23_eq : ∀ t, (if t < tStar + dRise then f2 t else f3 t) = g23 t := by
        intro t
        dsimp only [g23]
        by_cases hlt : t < tStar + dRise
        · rw [if_pos hlt, if_pos (le_of_lt hlt)]
        · push Not at hlt
          rcases eq_or_lt_of_le hlt with heq | hgt
          · rw [if_neg (not_lt.mpr hlt), if_pos (le_of_eq heq.symm), ← heq]
            dsimp only [f2, f3]
            rw [show tStar + dRise - tStar = dRise by ring, sub_self, mul_zero, Real.exp_zero,
              mul_one, hpeak_eq A rRise dRise hr hd]
          · rw [if_neg (not_lt.mpr (le_of_lt hgt)), if_neg (not_le.mpr hgt)]
      have hg23_cont : Continuous g23 := by
        refine Continuous.if_le hf2 hf3 continuous_id continuous_const ?_
        intro t ht
        rw [ht]
        dsimp only [f2, f3]
        rw [show tStar + dRise - tStar = dRise by ring, sub_self, mul_zero, Real.exp_zero,
          mul_one, hpeak_eq A rRise dRise hr hd]
      have hwave_eq : ip3Wave tStar A rRise dRise dDecay =
          fun t => if t ≤ tStar then f1 t else g23 t := by
        funext t
        unfold ip3Wave
        by_cases hlt : t < tStar
        · rw [if_pos hlt, if_pos (le_of_lt hlt)]
        · push Not at hlt
          rcases eq_or_lt_of_le hlt with heq | hgt
          · rw [if_neg (not_lt.mpr hlt), if_pos (le_of_eq heq.symm), ← heq, hg23_eq tStar]
            dsimp only [f1, g23, f2]
            rw [if_pos (by linarith : tStar ≤ tStar + dRise), sub_self, mul_zero, Real.exp_zero,
              sub_self, mul_zero]
          · rw [if_neg (not_lt.mpr (le_of_lt hgt)), if_neg (not_le.mpr hgt), hg23_eq t]
      rw [hwave_eq]
      refine Continuous.if_le hf1 hg23_cont continuous_id continuous_const ?_
      intro t ht
      rw [ht]
      dsimp only [f1, g23, f2]
      rw [if_pos (by linarith : tStar ≤ tStar + dRise), sub_self, mul_zero, Real.exp_zero,
        sub_self, mul_zero]
    rw [hRDec_eq A dDecay hA hdd]
    have h200A : 0 < 200 * A := by linarith
    refine ⟨hSinf, hcont, ?_, ?_, ?_⟩
    · rw [div_pos_iff_of_pos_right hdd, Real.log_pos_iff (le_of_lt h200A)]
      constructor <;> intro h <;> linarith
    · rw [div_eq_zero_iff, or_iff_left (ne_of_gt hdd), Real.log_eq_zero]
      constructor
      · rintro (h | h | h) <;> linarith
      · intro h; right; left; linarith
    · rw [div_neg_iff, or_iff_right (by intro ⟨_, h⟩; linarith)]
      constructor
      · rintro ⟨h, _⟩
        have hlt := (Real.log_neg_iff h200A).mp h
        linarith
      · intro h
        exact ⟨(Real.log_neg_iff h200A).mpr (by linarith), hdd⟩
  -- (b) Strict unimodality, exact peak A, calibration 0.005 uM, corner derivatives
  · intro tStar A rRise dRise dDecay hA hr hd hdd
    have hApos : 0 < A := by linarith
    have hSinf_pos : 0 < ip3SInf A rRise dRise := lt_trans hApos (hSinf_gt A rRise dRise hApos hr hd)
    have hrdec_pos : 0 < ip3RDec A dDecay := by
      rw [hRDec_eq A dDecay hApos hdd]
      exact div_pos (Real.log_pos (by linarith)) hdd
    have hwave_Iic : ∀ t ≤ tStar, ip3Wave tStar A rRise dRise dDecay t = 0 := by
      intro t ht
      unfold ip3Wave
      rcases eq_or_lt_of_le ht with rfl | hlt
      · rw [if_neg (lt_irrefl _), if_pos (by linarith), sub_self, mul_zero, Real.exp_zero,
          sub_self, mul_zero]
      · rw [if_pos hlt]
    have hwave_rise : ∀ t ∈ Set.Icc tStar (tStar + dRise),
        ip3Wave tStar A rRise dRise dDecay t =
          ip3SInf A rRise dRise * (1 - Real.exp (-rRise * (t - tStar))) := by
      intro t ⟨ht1, ht2⟩
      unfold ip3Wave
      rw [if_neg (not_lt.mpr ht1)]
      rcases eq_or_lt_of_le ht2 with rfl | hlt
      · rw [if_neg (lt_irrefl _), sub_self, mul_zero, Real.exp_zero, mul_one,
          show tStar + dRise - tStar = dRise by ring, hpeak_eq A rRise dRise hr hd]
      · rw [if_pos hlt]
    have hwave_dec : ∀ t ≥ tStar + dRise,
        ip3Wave tStar A rRise dRise dDecay t =
          A * Real.exp (-ip3RDec A dDecay * (t - (tStar + dRise))) := by
      intro t ht
      unfold ip3Wave
      rw [if_neg (not_lt.mpr (by linarith)), if_neg (not_lt.mpr ht)]
    have hmono : StrictMonoOn (ip3Wave tStar A rRise dRise dDecay) (Set.Icc tStar (tStar + dRise)) := by
      intro x hx y hy hlt
      rw [hwave_rise x hx, hwave_rise y hy]
      have hexp : Real.exp (-rRise * (y - tStar)) < Real.exp (-rRise * (x - tStar)) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      nlinarith
    have hanti : StrictAntiOn (ip3Wave tStar A rRise dRise dDecay) (Set.Ici (tStar + dRise)) := by
      intro x hx y hy hlt
      rw [hwave_dec x hx, hwave_dec y hy]
      have hexp : Real.exp (-ip3RDec A dDecay * (y - (tStar + dRise))) <
          Real.exp (-ip3RDec A dDecay * (x - (tStar + dRise))) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      nlinarith
    have hp_tStar : ip3Wave tStar A rRise dRise dDecay tStar = 0 := hwave_Iic tStar le_rfl
    have hp_peak : ip3Wave tStar A rRise dRise dDecay (tStar + dRise) = A := by
      rw [hwave_dec (tStar + dRise) le_rfl, sub_self, mul_zero, Real.exp_zero, mul_one]
    have hp_cal : ip3Wave tStar A rRise dRise dDecay (tStar + dRise + dDecay) = 1 / 200 := by
      rw [hwave_dec (tStar + dRise + dDecay) (by linarith)]
      rw [show tStar + dRise + dDecay - (tStar + dRise) = dDecay by ring,
        hRDec_eq A dDecay hApos hdd]
      have harg : -(Real.log (200 * A) / dDecay) * dDecay = -Real.log (200 * A) := by
        field_simp [ne_of_gt hdd]
      rw [harg, Real.exp_neg, Real.exp_log (by linarith : 0 < 200 * A)]
      field_simp [ne_of_gt hApos]
    have hbounds : ∀ t : ℝ, 0 ≤ ip3Wave tStar A rRise dRise dDecay t ∧
        ip3Wave tStar A rRise dRise dDecay t ≤ A := by
      intro t
      by_cases h1 : t ≤ tStar
      · rw [hwave_Iic t h1]; exact ⟨le_rfl, le_of_lt hApos⟩
      · push Not at h1
        by_cases h2 : t ≤ tStar + dRise
        · have hmem : t ∈ Set.Icc tStar (tStar + dRise) := ⟨le_of_lt h1, h2⟩
          refine ⟨?_, ?_⟩
          · have hlt := hmono ⟨le_rfl, by linarith⟩ hmem h1
            linarith [hp_tStar]
          · rcases eq_or_lt_of_le h2 with rfl | hlt
            · exact le_of_eq hp_peak
            · have hlt' := hmono hmem ⟨by linarith, le_rfl⟩ hlt
              linarith [hp_peak]
        · push Not at h2
          rw [hwave_dec t (le_of_lt h2)]
          refine ⟨by positivity, ?_⟩
          have hexp : Real.exp (-ip3RDec A dDecay * (t - (tStar + dRise))) < 1 :=
            Real.exp_lt_one_iff.mpr (by nlinarith)
          nlinarith
    have hstrict_peak : ∀ t : ℝ, t ≠ tStar + dRise →
        ip3Wave tStar A rRise dRise dDecay t < A := by
      intro t hne
      by_cases h1 : t ≤ tStar
      · rw [hwave_Iic t h1]; exact hApos
      · push Not at h1
        by_cases h2 : t < tStar + dRise
        · have hlt := hmono ⟨le_of_lt h1, le_of_lt h2⟩ ⟨by linarith, le_rfl⟩ h2
          linarith [hp_peak]
        · push Not at h2
          have hgt : tStar + dRise < t := lt_of_le_of_ne h2 hne.symm
          have hlt := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hgt)) hgt
          linarith [hp_peak]
    -- Four exact one-sided corner derivatives
    have hd_left_tStar :
        HasDerivWithinAt (ip3Wave tStar A rRise dRise dDecay) 0 (Set.Iic tStar) tStar :=
      (hasDerivAt_const tStar (0 : ℝ)).hasDerivWithinAt.congr
        (fun t ht => hwave_Iic t ht) hp_tStar
    have hf2_deriv : ∀ x : ℝ,
        HasDerivAt (fun t => ip3SInf A rRise dRise * (1 - Real.exp (-rRise * (t - tStar))))
          (ip3SInf A rRise dRise * rRise * Real.exp (-rRise * (x - tStar))) x := by
      intro x
      have h0 : HasDerivAt (fun t => t - tStar) 1 x :=
        hasDerivAt_eq ((hasDerivAt_id x).sub (hasDerivAt_const x tStar)) (fun _ => rfl) (by ring)
      have h1 : HasDerivAt (fun t => -rRise * (t - tStar)) (-rRise) x :=
        hasDerivAt_eq (h0.const_mul (-rRise)) (fun _ => rfl) (by ring)
      have h2 := (hasDerivAt_const x (1 : ℝ)).sub h1.exp
      refine hasDerivAt_eq (h2.const_mul (ip3SInf A rRise dRise)) (fun _ => rfl) ?_
      ring
    have hd_right_tStar :
        HasDerivWithinAt (ip3Wave tStar A rRise dRise dDecay)
          (ip3SInf A rRise dRise * rRise) (Set.Ici tStar) tStar := by
      have hloc : HasDerivWithinAt
          (fun t => ip3SInf A rRise dRise * (1 - Real.exp (-rRise * (t - tStar))))
          (ip3SInf A rRise dRise * rRise) (Set.Ici tStar) tStar := by
        have h := (hf2_deriv tStar).hasDerivWithinAt (s := Set.Ici tStar)
        simpa [sub_self, mul_zero, Real.exp_zero, mul_one] using h
      refine hloc.congr_of_eventuallyEq ?_ ?_
      · have hnhds : Set.Iio (tStar + dRise) ∈ nhds tStar :=
          isOpen_Iio.mem_nhds (show tStar < tStar + dRise by linarith)
        filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t ht1 ht2
        exact hwave_rise t ⟨ht2, le_of_lt ht1⟩
      · rw [hp_tStar]; simp
    have hd_left_peak :
        HasDerivWithinAt (ip3Wave tStar A rRise dRise dDecay)
          (ip3SInf A rRise dRise * rRise * Real.exp (-(rRise * dRise)))
          (Set.Iic (tStar + dRise)) (tStar + dRise) := by
      have hloc : HasDerivWithinAt
          (fun t => ip3SInf A rRise dRise * (1 - Real.exp (-rRise * (t - tStar))))
          (ip3SInf A rRise dRise * rRise * Real.exp (-(rRise * dRise)))
          (Set.Iic (tStar + dRise)) (tStar + dRise) := by
        have h := (hf2_deriv (tStar + dRise)).hasDerivWithinAt (s := Set.Iic (tStar + dRise))
        rw [show tStar + dRise - tStar = dRise by ring, show -rRise * dRise = -(rRise * dRise) by ring] at h
        exact h
      refine hloc.congr_of_eventuallyEq ?_ ?_
      · have hnhds : Set.Ioi tStar ∈ nhds (tStar + dRise) :=
          isOpen_Ioi.mem_nhds (show tStar < tStar + dRise by linarith)
        filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t ht1 ht2
        exact hwave_rise t ⟨le_of_lt ht1, ht2⟩
      · rw [hp_peak, show tStar + dRise - tStar = dRise by ring, hpeak_eq A rRise dRise hr hd]
    have hd_right_peak :
        HasDerivWithinAt (ip3Wave tStar A rRise dRise dDecay)
          (-(A * ip3RDec A dDecay)) (Set.Ici (tStar + dRise)) (tStar + dRise) := by
      have h0 : HasDerivAt (fun t => t - (tStar + dRise)) 1 (tStar + dRise) :=
        hasDerivAt_eq ((hasDerivAt_id (tStar + dRise)).sub
          (hasDerivAt_const (tStar + dRise) (tStar + dRise))) (fun _ => rfl) (by ring)
      have h1 : HasDerivAt (fun t => -ip3RDec A dDecay * (t - (tStar + dRise)))
          (-ip3RDec A dDecay) (tStar + dRise) :=
        hasDerivAt_eq (h0.const_mul (-ip3RDec A dDecay)) (fun _ => rfl) (by ring)
      have h2 := h1.exp.const_mul A
      have h3 : HasDerivAt (fun t => A * Real.exp (-ip3RDec A dDecay * (t - (tStar + dRise))))
          (-(A * ip3RDec A dDecay)) (tStar + dRise) :=
        hasDerivAt_eq h2 (fun _ => rfl) (by simp)
      exact h3.hasDerivWithinAt.congr (fun t ht => hwave_dec t ht) (by rw [hp_peak]; simp)
    exact ⟨hmono, hanti, hp_tStar, hp_peak, hp_cal, hbounds, hstrict_peak,
      hd_left_tStar, hd_right_tStar, hd_left_peak, hd_right_peak⟩
  -- (c) Exact closed-form rising and decaying cumulative IP3 exposure integrals
  · intro tStar A rRise dRise dDecay hA hr hd hdd
    have hApos : 0 < A := by linarith
    have hrdec_pos : 0 < ip3RDec A dDecay := by
      rw [hRDec_eq A dDecay hApos hdd]
      exact div_pos (Real.log_pos (by linarith)) hdd
    have hwave_rise : ∀ t ∈ Set.uIcc tStar (tStar + dRise),
        ip3Wave tStar A rRise dRise dDecay t =
          ip3SInf A rRise dRise * (1 - Real.exp (-rRise * (t - tStar))) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith : tStar ≤ tStar + dRise)] at ht
      unfold ip3Wave
      rw [if_neg (not_lt.mpr ht.1)]
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [if_neg (lt_irrefl _), sub_self, mul_zero, Real.exp_zero, mul_one,
          show tStar + dRise - tStar = dRise by ring, hpeak_eq A rRise dRise hr hd]
      · rw [if_pos hlt]
    have hrise_int :
        (∫ t in tStar..(tStar + dRise), ip3Wave tStar A rRise dRise dDecay t) =
          ip3RiseAUC A rRise dRise := by
      rw [intervalIntegral.integral_congr hwave_rise]
      let F : ℝ → ℝ := fun t =>
        ip3SInf A rRise dRise * ((t - tStar) + Real.exp (-rRise * (t - tStar)) / rRise)
      have hF : ∀ t ∈ Set.uIcc tStar (tStar + dRise),
          HasDerivAt F (ip3SInf A rRise dRise * (1 - Real.exp (-rRise * (t - tStar)))) t := by
        intro t _
        have h0 : HasDerivAt (fun s => s - tStar) 1 t :=
          hasDerivAt_eq ((hasDerivAt_id t).sub (hasDerivAt_const t tStar)) (fun _ => rfl) (by ring)
        have h1 : HasDerivAt (fun s => -rRise * (s - tStar)) (-rRise) t :=
          hasDerivAt_eq (h0.const_mul (-rRise)) (fun _ => rfl) (by ring)
        have h2 := h0.add (h1.exp.div_const rRise)
        refine hasDerivAt_eq (h2.const_mul (ip3SInf A rRise dRise)) (fun _ => rfl) ?_
        field_simp [ne_of_gt hr]; ring
      have hint : IntervalIntegrable
          (fun t => ip3SInf A rRise dRise * (1 - Real.exp (-rRise * (t - tStar))))
          MeasureTheory.volume tStar (tStar + dRise) :=
        (by fun_prop : Continuous
          (fun t => ip3SInf A rRise dRise * (1 - Real.exp (-rRise * (t - tStar))))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
      dsimp only [F]
      rw [show tStar + dRise - tStar = dRise by ring, sub_self, mul_zero, Real.exp_zero, zero_add]
      unfold ip3RiseAUC
      have hp := hpeak_eq A rRise dRise hr hd
      have hrne : rRise ≠ 0 := ne_of_gt hr
      rw [show -rRise * dRise = -(rRise * dRise) by ring] at hp
      rw [show -rRise * dRise = -(rRise * dRise) by ring]
      field_simp [hrne]
      rw [mul_comm dRise rRise]
      linear_combination -hp
    have hdec_int : ∀ T : ℝ, tStar + dRise ≤ T →
        (∫ t in (tStar + dRise)..T, ip3Wave tStar A rRise dRise dDecay t) =
          ip3DecayAUC A dDecay * (1 - Real.exp (-ip3RDec A dDecay * (T - (tStar + dRise)))) := by
      intro T hT
      have hcongr : ∀ t ∈ Set.uIcc (tStar + dRise) T,
          ip3Wave tStar A rRise dRise dDecay t =
            A * Real.exp (-ip3RDec A dDecay * (t - (tStar + dRise))) := by
        intro t ht
        rw [Set.uIcc_of_le hT] at ht
        unfold ip3Wave
        rw [if_neg (not_lt.mpr (by linarith [ht.1])), if_neg (not_lt.mpr ht.1)]
      rw [intervalIntegral.integral_congr hcongr]
      let G : ℝ → ℝ := fun t =>
        -(A / ip3RDec A dDecay) * Real.exp (-ip3RDec A dDecay * (t - (tStar + dRise)))
      have hG : ∀ t ∈ Set.uIcc (tStar + dRise) T,
          HasDerivAt G (A * Real.exp (-ip3RDec A dDecay * (t - (tStar + dRise)))) t := by
        intro t _
        have h0 : HasDerivAt (fun s => s - (tStar + dRise)) 1 t :=
          hasDerivAt_eq ((hasDerivAt_id t).sub (hasDerivAt_const t (tStar + dRise)))
            (fun _ => rfl) (by ring)
        have h1 : HasDerivAt (fun s => -ip3RDec A dDecay * (s - (tStar + dRise)))
            (-ip3RDec A dDecay) t :=
          hasDerivAt_eq (h0.const_mul (-ip3RDec A dDecay)) (fun _ => rfl) (by ring)
        refine hasDerivAt_eq (h1.exp.const_mul (-(A / ip3RDec A dDecay))) (fun _ => rfl) ?_
        field_simp [ne_of_gt hrdec_pos]
      have hint : IntervalIntegrable
          (fun t => A * Real.exp (-ip3RDec A dDecay * (t - (tStar + dRise))))
          MeasureTheory.volume (tStar + dRise) T :=
        (by fun_prop : Continuous
          (fun t => A * Real.exp (-ip3RDec A dDecay * (t - (tStar + dRise))))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
      dsimp only [G]
      rw [sub_self, mul_zero, Real.exp_zero, mul_one]
      have hratio : A / ip3RDec A dDecay = ip3DecayAUC A dDecay := by
        rw [hRDec_eq A dDecay hApos hdd]
        unfold ip3DecayAUC
        have hlog : Real.log (200 * A) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
        field_simp [ne_of_gt hdd, hlog]
      rw [hratio]
      ring
    have htend : Filter.Tendsto
        (fun T => ∫ t in (tStar + dRise)..T, ip3Wave tStar A rRise dRise dDecay t)
        Filter.atTop (nhds (ip3DecayAUC A dDecay)) := by
      have hlim : Filter.Tendsto
          (fun T => ip3DecayAUC A dDecay * (1 - Real.exp (-ip3RDec A dDecay * (T - (tStar + dRise)))))
          Filter.atTop (nhds (ip3DecayAUC A dDecay)) := by
        have h1 : Filter.Tendsto (fun T : ℝ => T - (tStar + dRise)) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right _ (-(tStar + dRise)) Filter.tendsto_id
        have h2 : Filter.Tendsto (fun T : ℝ => -ip3RDec A dDecay * (T - (tStar + dRise)))
            Filter.atTop Filter.atBot :=
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) h1)
        have h3 : Filter.Tendsto
            (fun T : ℝ => Real.exp (-ip3RDec A dDecay * (T - (tStar + dRise))))
            Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp h2
        have h4 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h3).const_mul (ip3DecayAUC A dDecay)
        simpa [sub_zero, mul_one] using h4
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (tStar + dRise)] with T hT
      exact (hdec_int T hT).symm
    exact ⟨hrise_int, hdec_int, htend⟩
  -- (d) Sharp universal bounds and strict rise-rate monotonicity of AUC_rise
  · intro A dRise r1 r2 hA hd hr1 hlt
    have hrew : ∀ r : ℝ, 0 < r →
        ip3RiseAUC A r dRise =
          A * dRise * (1 / (1 - Real.exp (-(r * dRise))) - 1 / (r * dRise)) := by
      intro r hr
      unfold ip3RiseAUC ip3SInf
      field_simp [ne_of_gt hr, ne_of_gt hd]
    have hr2 : 0 < r2 := lt_trans hr1 hlt
    rw [hrew r1 hr1, hrew r2 hr2]
    have hAd : 0 < A * dRise := mul_pos hA hd
    have hx1 : 0 < r1 * dRise := mul_pos hr1 hd
    have hx2 : 0 < r2 * dRise := mul_pos hr2 hd
    have hxlt : r1 * dRise < r2 * dRise := mul_lt_mul_of_pos_right hlt hd
    refine ⟨?_, ?_, ?_⟩
    · have h := rise_auc_aux_gt_half hx1
      nlinarith
    · exact mul_lt_mul_of_pos_left (rise_auc_aux_strictMono hx1 hx2 hxlt) hAd
    · have h := rise_auc_aux_lt_one hx2
      nlinarith

end BioProblems.AstrocyteIP3CalciumDynamics
