import BioProblems.Statements.HomologousBasalGangliaMeanField

/-!
# Proofs for Homologous Basal Ganglia Network Models in Physiological and Parkinsonian Conditions

Complete machine-checked Lean 4 proofs for Jyotika Bahuguna, Tom Tetzlaff, Arvind Kumar,
Jeanette Hellgren Kotaleski, and Abigail Morrison (2017),
*Frontiers in Computational Neuroscience* 11:79
(DOI:10.3389/fncom.2017.00079, PMC5572265, PMID:28878643).
-/

namespace BioProblems.HomologousBasalGangliaMeanField

/-! ## Elementary exponential calculus and improper integral helpers -/

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * x)) x :=
  ((Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id' x).const_mul c)).congr_deriv (by ring)

private lemma hasDerivAt_exp_neg_div (c x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t / c)) (-(1 / c) * Real.exp (-x / c)) x := by
  have h := hasDerivAt_exp_mul (-(1 / c)) x
  have hfn : (fun t : ℝ => Real.exp (-(1 / c) * t)) = (fun t : ℝ => Real.exp (-t / c)) := by
    funext t; congr 1; ring
  rw [hfn] at h
  exact h.congr_deriv (by ring)

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-a * t)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) Filter.tendsto_id)

private lemma integrableOn_exp_neg_div_Ioi {c : ℝ} (hc : 0 < c) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t / c))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  have h := integrableOn_exp_mul_Ioi (show -(1 / c) < 0 by linarith [div_pos one_pos hc]) 0
  refine h.congr_fun (fun t _ => by dsimp only; rw [show -(1 / c) * t = -t / c by ring]) measurableSet_Ioi

private lemma integral_exp_neg_div_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / c) = c := by
  have h1 : Filter.Tendsto (fun t : ℝ => -c * Real.exp (-t / c)) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_exp_neg_mul_atTop (show (0 : ℝ) < 1 / c by positivity)).const_mul (-c)
    simp only [mul_zero] at h0
    exact h0.congr (fun t => by congr 2; ring)
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun t => -c * Real.exp (-t / c))
    (g' := fun t => Real.exp (-t / c)) (a := 0) (l := 0)
    (fun t _ => ((hasDerivAt_exp_neg_div c t).const_mul (-c)).congr_deriv
      (by field_simp [ne_of_gt hc]))
    (fun t _ => le_of_lt (Real.exp_pos _)) h1
  rw [h]; simp

/-! ## Theorem 1: LIF Synaptic Kernel, Effective Connectivity & Section 2.1.1 / Table 2 Errata -/

private lemma lifDoubleExpPSP_deriv (R I tm ts t : ℝ) (htm : tm ≠ 0) (hts : ts ≠ 0)
    (hne : tm ≠ ts) :
    HasDerivAt (lifDoubleExpPSP R I tm ts)
      ((R * expPSC I ts t - lifDoubleExpPSP R I tm ts t) / tm) t := by
  have hsub : ts - tm ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x / ts) - Real.exp (-x / tm))
      (-(1 / ts) * Real.exp (-t / ts) - -(1 / tm) * Real.exp (-t / tm)) t :=
    (hasDerivAt_exp_neg_div ts t).sub (hasDerivAt_exp_neg_div tm t)
  have h2 := h1.const_mul (R * I * (ts / (ts - tm)))
  refine h2.congr_deriv ?_
  unfold expPSC lifDoubleExpPSP
  field_simp [htm, hts, hsub]
  ring

private lemma lifPeakTime_pos {tm ts : ℝ} (htm : 0 < tm) (hts : 0 < ts) (hne : tm ≠ ts) :
    0 < lifPeakTime tm ts := by
  unfold lifPeakTime
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : tm - ts < 0 := sub_neg.mpr hlt
    have hlog : Real.log (tm / ts) < 0 :=
      Real.log_neg (div_pos htm hts) ((div_lt_one hts).mpr hlt)
    have hfrac : tm * ts / (tm - ts) < 0 := div_neg_of_pos_of_neg (mul_pos htm hts) hsub
    exact mul_pos_of_neg_of_neg hfrac hlog
  · have hsub : 0 < tm - ts := sub_pos.mpr hgt
    have hlog : 0 < Real.log (tm / ts) := Real.log_pos ((one_lt_div hts).mpr hgt)
    have hfrac : 0 < tm * ts / (tm - ts) := div_pos (mul_pos htm hts) hsub
    exact mul_pos hfrac hlog

private lemma exp_peak_ratio {tm ts : ℝ} (htm : 0 < tm) (hts : 0 < ts) (hne : tm ≠ ts) :
    Real.exp (-lifPeakTime tm ts / ts) = (ts / tm) * Real.exp (-lifPeakTime tm ts / tm) := by
  have hsub : tm - ts ≠ 0 := sub_ne_zero.mpr hne
  have hexp : -lifPeakTime tm ts / ts = -Real.log (tm / ts) + (-lifPeakTime tm ts / tm) := by
    unfold lifPeakTime
    field_simp [ne_of_gt htm, ne_of_gt hts, hsub]
    ring
  rw [hexp, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos htm hts), inv_div]

theorem solution_lif_synaptic_kernel_and_table2_errata :
    StatementLIFSynapticKernelAndTable2Errata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Eq. (6) LIF impulse response
    intro tm htm
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have h := (hasDerivAt_exp_neg_div tm t).const_mul (1 / tm)
      refine h.congr_deriv ?_
      unfold lifImpulse
      field_simp [ne_of_gt htm]
    · simp [lifImpulse]
    · unfold lifImpulse
      rw [MeasureTheory.integral_const_mul, integral_exp_neg_div_Ioi htm]
      field_simp [ne_of_gt htm]
  · -- Part 2: Eq. (9) convolution, Eq. (5) LIF ODE, IC, and Eq. (10) tau_m-independent area
    intro R I tm ts htm hts hne
    have hsub : ts - tm ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Exact convolution (R * i * h)(t) = v(t)
      intro t
      let α : ℝ := 1 / tm - 1 / ts
      have hα : α = (ts - tm) / (tm * ts) := by
        dsimp [α]; field_simp [ne_of_gt htm, ne_of_gt hts]
      let G : ℝ → ℝ := fun u =>
        (R * I * (ts / (ts - tm))) * Real.exp (-t / tm) * Real.exp (α * u)
      have hG_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt G (R * expPSC I ts u * lifImpulse tm (t - u)) u := by
        intro u _
        have hd := (hasDerivAt_exp_mul α u).const_mul
          ((R * I * (ts / (ts - tm))) * Real.exp (-t / tm))
        refine hd.congr_deriv ?_
        unfold expPSC lifImpulse
        have hexp : Real.exp (-t / tm) * Real.exp (α * u) =
            Real.exp (-u / ts) * Real.exp (-(t - u) / tm) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1; dsimp [α]; ring
        rw [show (R * I * (ts / (ts - tm))) * Real.exp (-t / tm) * (α * Real.exp (α * u)) =
            (R * I * (ts / (ts - tm)) * α) * (Real.exp (-t / tm) * Real.exp (α * u)) by ring]
        rw [hexp, hα]
        field_simp [ne_of_gt htm, ne_of_gt hts, hsub]
      have hcont : Continuous (fun u : ℝ => R * expPSC I ts u * lifImpulse tm (t - u)) := by
        unfold expPSC lifImpulse
        fun_prop
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
        (hcont.intervalIntegrable 0 t)
      rw [hint]
      dsimp [G, lifDoubleExpPSP]
      have hexpt : Real.exp (-t / tm) * Real.exp (α * t) = Real.exp (-t / ts) := by
        rw [← Real.exp_add]; congr 1; dsimp [α]; ring
      rw [mul_zero, Real.exp_zero, mul_one, mul_assoc, hexpt]
      ring
    · -- LIF ODE Eq. (5)
      intro t
      exact lifDoubleExpPSP_deriv R I tm ts t (ne_of_gt htm) (ne_of_gt hts) hne
    · -- v(0) = 0
      simp [lifDoubleExpPSP]
    · -- Exact area Eq. (10): int_0^infty v(t) dt = R * I * ts
      unfold lifDoubleExpPSP
      rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub (integrableOn_exp_neg_div_Ioi hts)
            (integrableOn_exp_neg_div_Ioi htm),
          integral_exp_neg_div_Ioi hts, integral_exp_neg_div_Ioi htm]
      field_simp [hsub]
  · -- Part 3: Peak time, positivity, peak amplitude bound, and global maximum
    intro R I tm ts hR hI htm hts hne
    have hsub : ts - tm ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hsub' : tm - ts ≠ 0 := sub_ne_zero.mpr hne
    set tStar := lifPeakTime tm ts
    have htStar_pos : 0 < tStar := lifPeakTime_pos htm hts hne
    have hratio : Real.exp (-tStar / ts) = (ts / tm) * Real.exp (-tStar / tm) :=
      exp_peak_ratio htm hts hne
    have hderiv_all : ∀ t : ℝ, HasDerivAt (lifDoubleExpPSP R I tm ts)
        ((R * I / (tm - ts)) * Real.exp (-t / tm) *
          (Real.exp (t * (1 / tm - 1 / ts)) - ts / tm)) t := by
      intro t
      have hd := lifDoubleExpPSP_deriv R I tm ts t (ne_of_gt htm) (ne_of_gt hts) hne
      refine hd.congr_deriv ?_
      unfold expPSC lifDoubleExpPSP
      have hexp : Real.exp (-t / tm) * Real.exp (t * (1 / tm - 1 / ts)) = Real.exp (-t / ts) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsplit : (R * I / (tm - ts)) * Real.exp (-t / tm) *
          (Real.exp (t * (1 / tm - 1 / ts)) - ts / tm) =
          (R * I / (tm - ts)) * (Real.exp (-t / tm) * Real.exp (t * (1 / tm - 1 / ts))) -
          (R * I / (tm - ts)) * (ts / tm) * Real.exp (-t / tm) := by ring
      rw [hsplit, hexp]
      field_simp [ne_of_gt htm, hsub, hsub']
      ring
    have hval_peak : lifDoubleExpPSP R I tm ts tStar = R * I * Real.exp (-tStar / ts) := by
      unfold lifDoubleExpPSP
      rw [hratio]
      field_simp [ne_of_gt htm, hsub]
    have hpeak_lt : lifDoubleExpPSP R I tm ts tStar < R * I := by
      rw [hval_peak]
      have hexp_lt : Real.exp (-tStar / ts) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr htStar_pos) hts)
      nlinarith [mul_pos hR hI]
    refine ⟨htStar_pos, ?_, ?_, hval_peak, hpeak_lt, ?_, ?_⟩
    · -- Positivity for t > 0
      intro t ht
      unfold lifDoubleExpPSP
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : 0 < ts / (ts - tm) := div_pos hts (sub_pos.mpr hlt)
        have h2 : -t / tm < -t / ts := by
          have hdiv : t / ts < t / tm := div_lt_div_of_pos_left ht htm hlt
          rw [neg_div, neg_div]; linarith
        have h3 : 0 < Real.exp (-t / ts) - Real.exp (-t / tm) :=
          sub_pos.mpr (Real.exp_lt_exp.mpr h2)
        exact mul_pos (mul_pos (mul_pos hR hI) h1) h3
      · have h1 : ts / (ts - tm) < 0 := div_neg_of_pos_of_neg hts (sub_neg.mpr hgt)
        have h2 : -t / ts < -t / tm := by
          have hdiv : t / tm < t / ts := div_lt_div_of_pos_left ht hts hgt
          rw [neg_div, neg_div]; linarith
        have h3 : Real.exp (-t / ts) - Real.exp (-t / tm) < 0 :=
          sub_neg.mpr (Real.exp_lt_exp.mpr h2)
        exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hR hI) h1) h3
    · -- deriv v tStar = 0
      rw [(hderiv_all tStar).deriv]
      have hexp_eq : Real.exp (tStar * (1 / tm - 1 / ts)) = ts / tm := by
        have harg : tStar * (1 / tm - 1 / ts) = -Real.log (tm / ts) := by
          dsimp [tStar, lifPeakTime]
          field_simp [ne_of_gt htm, ne_of_gt hts, hsub']
          ring
        rw [harg, Real.exp_neg, Real.exp_log (div_pos htm hts), inv_div]
      rw [hexp_eq, sub_self, mul_zero]
    · -- effConnEq12 1 v(tStar) ts < R * I * ts
      unfold effConnEq12
      rw [one_mul]
      exact mul_lt_mul_of_pos_right hpeak_lt hts
    · -- Global maximum on [0, infty)
      have hderiv_sign_le : ∀ t : ℝ, t ≤ tStar →
          0 ≤ (R * I / (tm - ts)) * Real.exp (-t / tm) *
            (Real.exp (t * (1 / tm - 1 / ts)) - ts / tm) := by
        intro t ht
        have harg : t * (1 / tm - 1 / ts) - (-Real.log (tm / ts)) =
            (t - tStar) * (ts - tm) / (tm * ts) := by
          dsimp [tStar, lifPeakTime]
          field_simp [ne_of_gt htm, ne_of_gt hts, hsub']
          ring
        have hts_tm : ts / tm = Real.exp (-Real.log (tm / ts)) := by
          rw [Real.exp_neg, Real.exp_log (div_pos htm hts), inv_div]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdiff : (t - tStar) * (ts - tm) / (tm * ts) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (le_of_lt (sub_pos.mpr hlt)))
              (le_of_lt (mul_pos htm hts))
          have hexp_le : Real.exp (t * (1 / tm - 1 / ts)) - ts / tm ≤ 0 := by
            rw [hts_tm]; exact sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))
          have hcoef : (R * I / (tm - ts)) * Real.exp (-t / tm) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (le_of_lt (div_neg_of_pos_of_neg (mul_pos hR hI) (sub_neg.mpr hlt)))
              (le_of_lt (Real.exp_pos _))
          exact mul_nonneg_of_nonpos_of_nonpos hcoef hexp_le
        · have hdiff : 0 ≤ (t - tStar) * (ts - tm) / (tm * ts) :=
            div_nonneg
              (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht) (le_of_lt (sub_neg.mpr hgt)))
              (le_of_lt (mul_pos htm hts))
          have hexp_ge : 0 ≤ Real.exp (t * (1 / tm - 1 / ts)) - ts / tm := by
            rw [hts_tm]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
          have hcoef : 0 ≤ (R * I / (tm - ts)) * Real.exp (-t / tm) :=
            mul_nonneg
              (le_of_lt (div_pos (mul_pos hR hI) (sub_pos.mpr hgt)))
              (le_of_lt (Real.exp_pos _))
          exact mul_nonneg hcoef hexp_ge
      have hderiv_sign_ge : ∀ t : ℝ, tStar ≤ t →
          (R * I / (tm - ts)) * Real.exp (-t / tm) *
            (Real.exp (t * (1 / tm - 1 / ts)) - ts / tm) ≤ 0 := by
        intro t ht
        have harg : t * (1 / tm - 1 / ts) - (-Real.log (tm / ts)) =
            (t - tStar) * (ts - tm) / (tm * ts) := by
          dsimp [tStar, lifPeakTime]
          field_simp [ne_of_gt htm, ne_of_gt hts, hsub']
          ring
        have hts_tm : ts / tm = Real.exp (-Real.log (tm / ts)) := by
          rw [Real.exp_neg, Real.exp_log (div_pos htm hts), inv_div]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdiff : 0 ≤ (t - tStar) * (ts - tm) / (tm * ts) :=
            div_nonneg
              (mul_nonneg (sub_nonneg.mpr ht) (le_of_lt (sub_pos.mpr hlt)))
              (le_of_lt (mul_pos htm hts))
          have hexp_ge : 0 ≤ Real.exp (t * (1 / tm - 1 / ts)) - ts / tm := by
            rw [hts_tm]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
          have hcoef : (R * I / (tm - ts)) * Real.exp (-t / tm) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (le_of_lt (div_neg_of_pos_of_neg (mul_pos hR hI) (sub_neg.mpr hlt)))
              (le_of_lt (Real.exp_pos _))
          exact mul_nonpos_of_nonpos_of_nonneg hcoef hexp_ge
        · have hdiff : (t - tStar) * (ts - tm) / (tm * ts) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (le_of_lt (sub_neg.mpr hgt)))
              (le_of_lt (mul_pos htm hts))
          have hexp_le : Real.exp (t * (1 / tm - 1 / ts)) - ts / tm ≤ 0 := by
            rw [hts_tm]; exact sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))
          have hcoef : 0 ≤ (R * I / (tm - ts)) * Real.exp (-t / tm) :=
            mul_nonneg
              (le_of_lt (div_pos (mul_pos hR hI) (sub_pos.mpr hgt)))
              (le_of_lt (Real.exp_pos _))
          exact mul_nonpos_of_nonneg_of_nonpos hcoef hexp_le
      have hmono : MonotoneOn (lifDoubleExpPSP R I tm ts) (Set.Icc 0 tStar) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 tStar)
          (fun x _ => (hderiv_all x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv_all x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hderiv_all x).deriv]
            rw [interior_Icc] at hx
            exact hderiv_sign_le x (le_of_lt hx.2))
      have hanti : AntitoneOn (lifDoubleExpPSP R I tm ts) (Set.Ici tStar) :=
        antitoneOn_of_deriv_nonpos (convex_Ici tStar)
          (fun x _ => (hderiv_all x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv_all x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hderiv_all x).deriv]
            rw [interior_Ici] at hx
            exact hderiv_sign_ge x (le_of_lt hx))
      intro t ht0
      rcases le_total t tStar with hle | hge
      · exact hmono ⟨ht0, hle⟩ ⟨le_of_lt htStar_pos, le_refl tStar⟩ hle
      · exact hanti (le_refl tStar) hge hge
  · -- Part 4: Erratum 1 — inline PSC formula before Eq. (15) has extraneous factor tau_s
    intro K R G Erev Vhold ts
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold effConnEq13 pscFromCondExact effConnEq15; ring
    · unfold effConnEq14 pscFromCondPrintedSec211 effConnEq15; ring
    · unfold effConnEq13 pscFromCondPrintedSec211 effConnEq15; ring
    · intro hne hts0 hts1 heq
      unfold effConnEq13 pscFromCondPrintedSec211 effConnEq15 at heq
      have hfac : K * R * G * (Erev - Vhold) * ts * (ts - 1) = 0 := by linarith
      have hnz : K * R * G * (Erev - Vhold) * ts * (ts - 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hne hts0) (sub_ne_zero.mpr hts1)
      exact hnz hfac
  · -- Part 5: Erratum 2 — Eq. (17) swapped FSI-MSN connection probabilities
    unfold fsiInDegreeEq17
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- Part 6: Errata 3 & 4 — Table 2 Row 3, Row 9, and Rows 9a/10a exact rational audit
    unfold effConnEq15 effConnEq12 effConnEq13
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Theorem 2: 7-Population Mean-Field Invariance, GPi Decoupling & Contraction -/

private lemma sigmoid_bounds (a theta : ℝ) {lmax : ℝ} (hlmax : 0 < lmax) (x : ℝ) :
    0 < sigmoid a theta lmax x ∧ sigmoid a theta lmax x < lmax := by
  unfold sigmoid
  have hexp : 0 < Real.exp (-a * (x - theta)) := Real.exp_pos _
  have hden : 1 < 1 + Real.exp (-a * (x - theta)) := by linarith
  refine ⟨div_pos hlmax (by linarith), ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

private lemma hasDerivAt_sigmoid (a theta lmax x : ℝ) (hlmax : lmax ≠ 0) :
    HasDerivAt (sigmoid a theta lmax)
      ((a / lmax) * sigmoid a theta lmax x * (lmax - sigmoid a theta lmax x)) x := by
  have harg : HasDerivAt (fun t : ℝ => -a * (t - theta)) (-a) x := by
    have h1 := ((hasDerivAt_id' x).sub_const theta).const_mul (-a)
    exact h1.congr_deriv (by ring)
  have hexp : HasDerivAt (fun t : ℝ => 1 + Real.exp (-a * (t - theta)))
      (-a * Real.exp (-a * (x - theta))) x := by
    have h1 := ((Real.hasDerivAt_exp (-a * (x - theta))).comp x harg).const_add (1 : ℝ)
    exact h1.congr_deriv (by ring)
  have hden_ne : 1 + Real.exp (-a * (x - theta)) ≠ 0 := by linarith [Real.exp_pos (-a * (x - theta))]
  have hq := (hasDerivAt_const x lmax).div hexp hden_ne
  refine hq.congr_deriv ?_
  unfold sigmoid
  have _ := hlmax
  field_simp [hden_ne]
  ring

private lemma sigmoid_deriv_le {a theta lmax : ℝ} (ha : 0 < a) (hlmax : 0 < lmax) (x : ℝ) :
    (a / lmax) * sigmoid a theta lmax x * (lmax - sigmoid a theta lmax x) ≤ a * lmax / 4 := by
  set u := sigmoid a theta lmax x
  have hsq : 0 ≤ (u - lmax / 2) ^ 2 := sq_nonneg _
  have hprod : u * (lmax - u) ≤ lmax ^ 2 / 4 := by nlinarith
  have hfac : 0 < a / lmax := div_pos ha hlmax
  calc (a / lmax) * u * (lmax - u) = (a / lmax) * (u * (lmax - u)) := by ring
    _ ≤ (a / lmax) * (lmax ^ 2 / 4) := mul_le_mul_of_nonneg_left hprod (le_of_lt hfac)
    _ = a * lmax / 4 := by field_simp [ne_of_gt hlmax]

private lemma sigmoid_lipschitz {a theta lmax : ℝ} (ha : 0 < a) (hlmax : 0 < lmax)
    (x₁ x₂ : ℝ) :
    |sigmoid a theta lmax x₁ - sigmoid a theta lmax x₂| ≤ (a * lmax / 4) * |x₁ - x₂| := by
  have hbound : ∀ x ∈ (Set.univ : Set ℝ),
      ‖(a / lmax) * sigmoid a theta lmax x * (lmax - sigmoid a theta lmax x)‖ ≤ a * lmax / 4 := by
    intro x _
    have hb := sigmoid_bounds a theta hlmax x
    have hnonneg : 0 ≤ (a / lmax) * sigmoid a theta lmax x * (lmax - sigmoid a theta lmax x) := by
      have h1 : 0 < a / lmax := div_pos ha hlmax
      have h2 : 0 < lmax - sigmoid a theta lmax x := sub_pos.mpr hb.2
      exact mul_nonneg (mul_nonneg (le_of_lt h1) (le_of_lt hb.1)) (le_of_lt h2)
    rw [Real.norm_of_nonneg hnonneg]
    exact sigmoid_deriv_le ha hlmax x
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := sigmoid a theta lmax)
    (f' := fun x => (a / lmax) * sigmoid a theta lmax x * (lmax - sigmoid a theta lmax x))
    (s := Set.univ) (C := a * lmax / 4)
    (fun x _ => (hasDerivAt_sigmoid a theta lmax x (ne_of_gt hlmax)).hasDerivWithinAt)
    hbound convex_univ (Set.mem_univ x₂) (Set.mem_univ x₁)
  simpa only [Real.norm_eq_abs] using h

private lemma sigmoid_sigmoidInv {a theta lmax y : ℝ} (ha : a ≠ 0) (hy0 : 0 < y) (hyl : y < lmax) :
    sigmoid a theta lmax (sigmoidInv a theta lmax y) = y := by
  unfold sigmoid sigmoidInv
  have hsub : 0 < lmax - y := sub_pos.mpr hyl
  have harg : -a * (theta + 1 / a * Real.log (y / (lmax - y)) - theta) =
      -Real.log (y / (lmax - y)) := by
    field_simp [ha]; ring
  rw [harg, Real.exp_neg, Real.exp_log (div_pos hy0 hsub), inv_div]
  have hden : lmax ≠ 0 := ne_of_gt (lt_trans hy0 hyl)
  field_simp [ne_of_gt hy0, ne_of_gt hsub, hden]
  ring

private lemma sigmoidInv_sigmoid {a theta lmax : ℝ} (ha : a ≠ 0) (hlmax : 0 < lmax) (x : ℝ) :
    sigmoidInv a theta lmax (sigmoid a theta lmax x) = x := by
  unfold sigmoidInv sigmoid
  have hexp : 0 < Real.exp (-a * (x - theta)) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (-a * (x - theta)) := by linarith
  have hfrac : (lmax / (1 + Real.exp (-a * (x - theta)))) /
      (lmax - lmax / (1 + Real.exp (-a * (x - theta)))) = Real.exp (a * (x - theta)) := by
    rw [show a * (x - theta) = -(-a * (x - theta)) by ring, Real.exp_neg]
    field_simp [ne_of_gt hlmax, ne_of_gt hden, ne_of_gt hexp]
    ring
  rw [hfrac, Real.log_exp]
  field_simp [ha]
  ring

theorem solution_mean_field_invariance_gpi_decoupling_and_contraction :
    StatementMeanFieldInvarianceGPiDecouplingAndContraction := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Sigmoid analytic bounds & logit inverse
    intro a theta lmax ha hlmax
    refine ⟨sigmoid_bounds a theta hlmax, ?_,
      fun x => hasDerivAt_sigmoid a theta lmax x (ne_of_gt hlmax),
      sigmoid_deriv_le ha hlmax,
      sigmoid_lipschitz ha hlmax,
      fun y hy0 hyl => sigmoid_sigmoidInv (ne_of_gt ha) hy0 hyl,
      sigmoidInv_sigmoid (ne_of_gt ha) hlmax⟩
    unfold sigmoid
    simp [sub_self, Real.exp_zero]
    ring
  · -- Part 2: 7D positively invariant hypercube
    intro tau a theta lmax A B lCTX htau _ hlmax
    refine ⟨?_, ?_⟩
    · intro Y i
      have hb := sigmoid_bounds a (theta i) (hlmax i) ((∑ j : Fin 7, A i j * Y j) + B i * lCTX)
      unfold bgVectorField bgSteadyMap
      refine ⟨fun h0 => ?_, fun hl => ?_⟩
      · rw [h0, neg_zero, zero_add]
        exact div_pos hb.1 htau
      · rw [hl]
        exact div_neg_of_neg_of_pos (by linarith [hb.2]) htau
    · intro Y hY i
      have hYi : Y i = bgSteadyMap a theta lmax A B lCTX Y i := (congrFun hY i).symm
      rw [hYi]
      exact sigmoid_bounds a (theta i) (hlmax i) _
  · -- Part 3: Exact GPi sink decoupling & block lower-triangular characteristic factorization
    intro fw w tau g mu
    have hA6 : ∀ i : Fin 7, couplingMatrixA fw w i 6 = 0 := by
      intro i; fin_cases i <;> rfl
    have hB6 : inputVectorB w 6 = 0 := rfl
    refine ⟨hA6, hB6, ?_⟩
    let M7 : Matrix (Fin 7) (Fin 7) ℂ :=
      mu • (1 : Matrix (Fin 7) (Fin 7) ℂ) -
        (bgJacobian tau g (couplingMatrixA fw w)).map (algebraMap ℝ ℂ)
    let M6 : Matrix (Fin 6) (Fin 6) ℂ :=
      mu • (1 : Matrix (Fin 6) (Fin 6) ℂ) -
        (coreSubmatrix (bgJacobian tau g (couplingMatrixA fw w))).map (algebraMap ℝ ℂ)
    let R1 : Matrix (Fin 1) (Fin 6) ℂ :=
      fun _ j => M7 (Fin.last 6) j.castSucc
    let D1 : Matrix (Fin 1) (Fin 1) ℂ :=
      fun _ _ => mu + ((1 / tau : ℝ) : ℂ)
    let e : Fin 6 ⊕ Fin 1 ≃ Fin 7 := finSumFinEquiv
    have hreidx : Matrix.reindex e.symm e.symm M7 = Matrix.fromBlocks M6 0 R1 D1 := by
      ext (i | i) (j | j)
      · change M7 (e (Sum.inl i)) (e (Sum.inl j)) = M6 i j
        have hi : e (Sum.inl i) = i.castSucc := rfl
        have hj : e (Sum.inl j) = j.castSucc := rfl
        rw [hi, hj]
        dsimp [M7, M6, coreSubmatrix]
        simp [Matrix.one_apply]
      · have hj0 : j = 0 := Fin.eq_zero j
        subst hj0
        change M7 (e (Sum.inl i)) (e (Sum.inr 0)) = 0
        have hi : e (Sum.inl i) = i.castSucc := rfl
        have h6 : e (Sum.inr 0) = (6 : Fin 7) := rfl
        rw [hi, h6]
        have hne : i.castSucc ≠ (6 : Fin 7) := by
          intro h; have hv := congrArg Fin.val h; exact Nat.ne_of_lt i.isLt hv
        dsimp [M7, bgJacobian]
        simp [hne, hA6]
      · have hi0 : i = 0 := Fin.eq_zero i
        subst hi0
        rfl
      · have hi0 : i = 0 := Fin.eq_zero i
        have hj0 : j = 0 := Fin.eq_zero j
        subst hi0; subst hj0
        change M7 (e (Sum.inr 0)) (e (Sum.inr 0)) = D1 0 0
        have h6 : e (Sum.inr 0) = (6 : Fin 7) := rfl
        rw [h6]
        dsimp [M7, D1, bgJacobian]
        simp [hA6 6, neg_div]
    have hdet : M7.det = (Matrix.fromBlocks M6 0 R1 D1).det := by
      rw [← Matrix.det_reindex_self e.symm M7, hreidx]
    change M7.det = (mu + ((1 / tau : ℝ) : ℂ)) * M6.det
    rw [hdet, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]
    dsimp [D1]
    ring
  · -- Part 4: Banach contraction uniqueness
    intro tau a theta lmax A B lCTX κ _ ha hlmax hκ0 hκ1 hrow
    let F : (Fin 7 → ℝ) → (Fin 7 → ℝ) := bgSteadyMap a theta lmax A B lCTX
    let K : NNReal := ⟨κ, hκ0⟩
    have hlip : LipschitzWith K F := by
      refine LipschitzWith.of_dist_le_mul (fun Y Z => ?_)
      change dist (F Y) (F Z) ≤ κ * dist Y Z
      rw [dist_pi_le_iff (mul_nonneg hκ0 dist_nonneg)]
      intro i
      rw [Real.dist_eq]
      dsimp [F, bgSteadyMap]
      have h1 := @sigmoid_lipschitz a (theta i) (lmax i) ha (hlmax i)
        ((∑ j : Fin 7, A i j * Y j) + B i * lCTX)
        ((∑ j : Fin 7, A i j * Z j) + B i * lCTX)
      have hsub : ((∑ j : Fin 7, A i j * Y j) + B i * lCTX) -
          ((∑ j : Fin 7, A i j * Z j) + B i * lCTX) =
          ∑ j : Fin 7, A i j * (Y j - Z j) := by
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      have hsum : |∑ j : Fin 7, A i j * (Y j - Z j)| ≤
          (∑ j : Fin 7, |A i j|) * dist Y Z := by
        calc |∑ j : Fin 7, A i j * (Y j - Z j)|
            ≤ ∑ j : Fin 7, |A i j * (Y j - Z j)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin 7, |A i j| * |Y j - Z j| :=
              Finset.sum_congr rfl (fun j _ => abs_mul _ _)
          _ ≤ ∑ j : Fin 7, |A i j| * dist Y Z := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              have hdj : |Y j - Z j| ≤ dist Y Z := by
                rw [← Real.dist_eq]; exact dist_le_pi_dist Y Z j
              exact mul_le_mul_of_nonneg_left hdj (abs_nonneg _)
          _ = (∑ j : Fin 7, |A i j|) * dist Y Z := (Finset.sum_mul _ _ _).symm
      have hcoef : 0 ≤ a * lmax i / 4 := by
        have := hlmax i; positivity
      calc |sigmoid a (theta i) (lmax i) ((∑ j, A i j * Y j) + B i * lCTX) -
            sigmoid a (theta i) (lmax i) ((∑ j, A i j * Z j) + B i * lCTX)|
          ≤ (a * lmax i / 4) * |∑ j : Fin 7, A i j * (Y j - Z j)| := by rw [← hsub]; exact h1
        _ ≤ (a * lmax i / 4) * ((∑ j : Fin 7, |A i j|) * dist Y Z) :=
            mul_le_mul_of_nonneg_left hsum hcoef
        _ = ((a * lmax i / 4) * (∑ j : Fin 7, |A i j|)) * dist Y Z := by ring
        _ ≤ κ * dist Y Z := mul_le_mul_of_nonneg_right (hrow i) dist_nonneg
    have hcontr : ContractingWith K F := ⟨NNReal.coe_lt_coe.mp hκ1, hlip⟩
    refine ⟨hcontr.fixedPoint F, hcontr.fixedPoint_isFixedPt, fun Y hY => ?_⟩
    exact hcontr.fixedPoint_unique hY
  · -- Part 5: Complex Gershgorin asymptotic stability
    intro tau g A htau hg hdiag mu v hv heig
    obtain ⟨i₀, _, hi₀_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin 7)) (fun i => ‖v i‖) Finset.univ_nonempty
    have hv0 : 0 < ‖v i₀‖ := by
      rcases hv with ⟨k, hk⟩
      exact lt_of_lt_of_le (norm_pos_iff.mpr hk) (hi₀_max k (Finset.mem_univ k))
    have hrow_eq := heig i₀
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hrow_eq
    have hiso : (mu - ((bgJacobian tau g A i₀ i₀ : ℝ) : ℂ)) * v i₀ =
        ∑ j ∈ Finset.univ.erase i₀, ((bgJacobian tau g A i₀ j : ℝ) : ℂ) * v j := by
      linear_combination -hrow_eq
    have hnorm_lhs : ‖(mu - ((bgJacobian tau g A i₀ i₀ : ℝ) : ℂ)) * v i₀‖ =
        ‖mu - ((bgJacobian tau g A i₀ i₀ : ℝ) : ℂ)‖ * ‖v i₀‖ := norm_mul _ _
    have hnorm_rhs : ‖∑ j ∈ Finset.univ.erase i₀, ((bgJacobian tau g A i₀ j : ℝ) : ℂ) * v j‖ ≤
        (∑ j ∈ Finset.univ.erase i₀, |bgJacobian tau g A i₀ j|) * ‖v i₀‖ := by
      calc ‖∑ j ∈ Finset.univ.erase i₀, ((bgJacobian tau g A i₀ j : ℝ) : ℂ) * v j‖
          ≤ ∑ j ∈ Finset.univ.erase i₀, ‖((bgJacobian tau g A i₀ j : ℝ) : ℂ) * v j‖ :=
            norm_sum_le _ _
        _ = ∑ j ∈ Finset.univ.erase i₀, |bgJacobian tau g A i₀ j| * ‖v j‖ := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ j ∈ Finset.univ.erase i₀, |bgJacobian tau g A i₀ j| * ‖v i₀‖ :=
            Finset.sum_le_sum (fun j _ =>
              mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _))
        _ = (∑ j ∈ Finset.univ.erase i₀, |bgJacobian tau g A i₀ j|) * ‖v i₀‖ :=
            (Finset.sum_mul _ _ _).symm
    rw [← hiso, hnorm_lhs] at hnorm_rhs
    have hgersh : ‖mu - ((bgJacobian tau g A i₀ i₀ : ℝ) : ℂ)‖ ≤
        ∑ j ∈ Finset.univ.erase i₀, |bgJacobian tau g A i₀ j| :=
      le_of_mul_le_mul_right hnorm_rhs hv0
    have hre_le : mu.re - bgJacobian tau g A i₀ i₀ ≤
        ‖mu - ((bgJacobian tau g A i₀ i₀ : ℝ) : ℂ)‖ := by
      have h := Complex.re_le_norm (mu - ((bgJacobian tau g A i₀ i₀ : ℝ) : ℂ))
      simpa using h
    have hoff : ∑ j ∈ Finset.univ.erase i₀, |bgJacobian tau g A i₀ j| =
        (g i₀ * (∑ j ∈ Finset.univ.erase i₀, |A i₀ j|)) / tau := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hne : i₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
      unfold bgJacobian
      simp only [hne, ↓reduceIte, zero_add, abs_div, abs_mul,
        abs_of_nonneg (hg i₀), abs_of_pos htau]
    have hdiag_val : bgJacobian tau g A i₀ i₀ = (-1 + g i₀ * A i₀ i₀) / tau := by
      unfold bgJacobian; simp
    have hstrict : (g i₀ * (∑ j ∈ Finset.univ.erase i₀, |A i₀ j|)) / tau <
        (1 - g i₀ * A i₀ i₀) / tau :=
      div_lt_div_of_pos_right (hdiag i₀) htau
    rw [hoff] at hgersh
    rw [hdiag_val] at hre_le hgersh
    linarith [show (-1 + g i₀ * A i₀ i₀) / tau + (1 - g i₀ * A i₀ i₀) / tau = 0 by ring]

/-! ## Theorem 3: 14D Homology Manifold, Mean vs Shuffle 2x Law & Fig. 4A / Table 5 Errata -/

private lemma isCoreHomologous_iff_linear {a : ℝ} {theta lmax : Fin 7 → ℝ} {fw : FixedWeights}
    {lCTX : ℝ} {Y : Fin 7 → ℝ} {w : FreeWeights}
    (ha : 0 < a) (hY : ∀ i : Fin 7, 0 < Y i ∧ Y i < lmax i) :
    IsCoreHomologous a theta lmax fw lCTX Y w ↔
      ∀ i : Fin 6,
        (∑ j : Fin 7, couplingMatrixA fw w i.castSucc j * Y j) +
          inputVectorB w i.castSucc * lCTX =
        sigmoidInv a (theta i.castSucc) (lmax i.castSucc) (Y i.castSucc) := by
  constructor
  · intro h i
    have hi := h i
    unfold bgSteadyMap at hi
    have hl : 0 < lmax i.castSucc := lt_trans (hY i.castSucc).1 (hY i.castSucc).2
    calc (∑ j : Fin 7, couplingMatrixA fw w i.castSucc j * Y j) +
          inputVectorB w i.castSucc * lCTX
        = sigmoidInv a (theta i.castSucc) (lmax i.castSucc)
            (sigmoid a (theta i.castSucc) (lmax i.castSucc)
              ((∑ j : Fin 7, couplingMatrixA fw w i.castSucc j * Y j) +
                inputVectorB w i.castSucc * lCTX)) :=
          (sigmoidInv_sigmoid (ne_of_gt ha) hl _).symm
      _ = sigmoidInv a (theta i.castSucc) (lmax i.castSucc) (Y i.castSucc) := by rw [hi]
  · intro h i
    unfold bgSteadyMap
    rw [h i]
    exact sigmoid_sigmoidInv (ne_of_gt ha) (hY i.castSucc).1 (hY i.castSucc).2

theorem solution_homology_manifold_mean_vs_shuffle_and_table5_errata :
    StatementHomologyManifoldMeanVsShuffleAndTable5Errata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact 14-dimensional bijection via 6 unique row pivots
    intro a theta lmax fw lCTX Y ha hY hlCTX hY5 c
    let x : Fin 6 → ℝ := fun i => sigmoidInv a (theta i.castSucc) (lmax i.castSucc) (Y i.castSucc)
    let w0 : FreeWeights := {
      J_D1_TA := c.J_D1_TA
      J_D1_TI := c.J_D1_TI
      J_D2_TA := c.J_D2_TA
      J_D2_TI := c.J_D2_TI
      J_FSI_TA := c.J_FSI_TA
      J_FSI_TI := c.J_FSI_TI
      J_TA_D2 := c.J_TA_D2
      J_TA_TA := c.J_TA_TA
      J_TA_TI := c.J_TA_TI
      J_TA_STN := (x 3 - c.J_TA_D2 * Y 1 - c.J_TA_TA * Y 3 - c.J_TA_TI * Y 4) / Y 5
      J_TI_D2 := c.J_TI_D2
      J_TI_TA := c.J_TI_TA
      J_TI_TI := c.J_TI_TI
      J_TI_STN := (x 4 - c.J_TI_D2 * Y 1 - c.J_TI_TA * Y 3 - c.J_TI_TI * Y 4) / Y 5
      J_STN_TA := c.J_STN_TA
      J_STN_TI := c.J_STN_TI
      J_D1_CTX := (x 0 - fw.J_D1_D1 * Y 0 - fw.J_D1_D2 * Y 1 - fw.J_D1_FSI * Y 2 -
        c.J_D1_TA * Y 3 - c.J_D1_TI * Y 4) / lCTX
      J_D2_CTX := (x 1 - fw.J_D2_D1 * Y 0 - fw.J_D2_D2 * Y 1 - fw.J_D2_FSI * Y 2 -
        c.J_D2_TA * Y 3 - c.J_D2_TI * Y 4) / lCTX
      J_FSI_CTX := (x 2 - c.J_FSI_TA * Y 3 - c.J_FSI_TI * Y 4) / lCTX
      J_STN_CTX := (x 5 - c.J_STN_TA * Y 3 - c.J_STN_TI * Y 4) / lCTX
    }
    refine ⟨w0, ⟨rfl, ?_⟩, ?_⟩
    · rw [isCoreHomologous_iff_linear ha hY]
      intro i
      fin_cases i
      · simp [Fin.sum_univ_seven, couplingMatrixA, inputVectorB, w0, x]
        field_simp [hlCTX]; ring
      · simp [Fin.sum_univ_seven, couplingMatrixA, inputVectorB, w0, x]
        field_simp [hlCTX]; ring
      · simp [Fin.sum_univ_seven, couplingMatrixA, inputVectorB, w0, x]
        field_simp [hlCTX]; ring
      · simp [Fin.sum_univ_seven, couplingMatrixA, inputVectorB, w0, x]
        field_simp [hY5]; ring
      · simp [Fin.sum_univ_seven, couplingMatrixA, inputVectorB, w0, x]
        field_simp [hY5]; ring
      · simp [Fin.sum_univ_seven, couplingMatrixA, inputVectorB, w0, x]
        field_simp [hlCTX]; ring
    · rintro ⟨w00, w01, w02, w03, w04, w05, w06, w07, w08, w09,
              w10, w11, w12, w13, w14, w15, w16, w17, w18, w19⟩ ⟨hc, hhom⟩
      rw [isCoreHomologous_iff_linear ha hY] at hhom
      have h0 := hhom 0; have h1 := hhom 1; have h2 := hhom 2
      have h3 := hhom 3; have h4 := hhom 4; have h5 := hhom 5
      simp [Fin.sum_univ_seven, couplingMatrixA, inputVectorB] at h0 h1 h2 h3 h4 h5
      have hc0 : w00 = c.J_D1_TA := congrArg HomologyFreeCoords14.J_D1_TA hc
      have hc1 : w01 = c.J_D1_TI := congrArg HomologyFreeCoords14.J_D1_TI hc
      have hc2 : w02 = c.J_D2_TA := congrArg HomologyFreeCoords14.J_D2_TA hc
      have hc3 : w03 = c.J_D2_TI := congrArg HomologyFreeCoords14.J_D2_TI hc
      have hc4 : w04 = c.J_FSI_TA := congrArg HomologyFreeCoords14.J_FSI_TA hc
      have hc5 : w05 = c.J_FSI_TI := congrArg HomologyFreeCoords14.J_FSI_TI hc
      have hc6 : w06 = c.J_TA_D2 := congrArg HomologyFreeCoords14.J_TA_D2 hc
      have hc7 : w07 = c.J_TA_TA := congrArg HomologyFreeCoords14.J_TA_TA hc
      have hc8 : w08 = c.J_TA_TI := congrArg HomologyFreeCoords14.J_TA_TI hc
      have hc9 : w10 = c.J_TI_D2 := congrArg HomologyFreeCoords14.J_TI_D2 hc
      have hc10 : w11 = c.J_TI_TA := congrArg HomologyFreeCoords14.J_TI_TA hc
      have hc11 : w12 = c.J_TI_TI := congrArg HomologyFreeCoords14.J_TI_TI hc
      have hc12 : w14 = c.J_STN_TA := congrArg HomologyFreeCoords14.J_STN_TA hc
      have hc13 : w15 = c.J_STN_TI := congrArg HomologyFreeCoords14.J_STN_TI hc
      subst hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13
      dsimp only [w0, x]
      congr 1
      · change w09 = (sigmoidInv a (theta 3) (lmax 3) (Y 3) - c.J_TA_D2 * Y 1 - c.J_TA_TA * Y 3 -
          c.J_TA_TI * Y 4) / Y 5
        field_simp [hY5]; linarith
      · change w13 = (sigmoidInv a (theta 4) (lmax 4) (Y 4) - c.J_TI_D2 * Y 1 - c.J_TI_TA * Y 3 -
          c.J_TI_TI * Y 4) / Y 5
        field_simp [hY5]; linarith
      · change w16 = (sigmoidInv a (theta 0) (lmax 0) (Y 0) - fw.J_D1_D1 * Y 0 - fw.J_D1_D2 * Y 1 -
          fw.J_D1_FSI * Y 2 - c.J_D1_TA * Y 3 - c.J_D1_TI * Y 4) / lCTX
        field_simp [hlCTX]; linarith
      · change w17 = (sigmoidInv a (theta 1) (lmax 1) (Y 1) - fw.J_D2_D1 * Y 0 - fw.J_D2_D2 * Y 1 -
          fw.J_D2_FSI * Y 2 - c.J_D2_TA * Y 3 - c.J_D2_TI * Y 4) / lCTX
        field_simp [hlCTX]; linarith
      · change w18 = (sigmoidInv a (theta 2) (lmax 2) (Y 2) - c.J_FSI_TA * Y 3 -
          c.J_FSI_TI * Y 4) / lCTX
        field_simp [hlCTX]; linarith
      · change w19 = (sigmoidInv a (theta 5) (lmax 5) (Y 5) - c.J_STN_TA * Y 3 -
          c.J_STN_TI * Y 4) / lCTX
        field_simp [hlCTX]; linarith
  · -- Part 2: Full replace-by-mean preserves exact homology
    intro M a theta lmax fw lCTX Y ens hM ha hY hens
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    have hlin : ∀ m : Fin M, ∀ i : Fin 6,
        (∑ j : Fin 7, couplingMatrixA fw (ens m) i.castSucc j * Y j) +
          inputVectorB (ens m) i.castSucc * lCTX =
        sigmoidInv a (theta i.castSucc) (lmax i.castSucc) (Y i.castSucc) :=
      fun m => (isCoreHomologous_iff_linear ha hY).mp (hens m)
    rw [isCoreHomologous_iff_linear ha hY]
    intro i
    have havg : (∑ m : Fin M,
        ((∑ j : Fin 7, couplingMatrixA fw (ens m) i.castSucc j * Y j) +
          inputVectorB (ens m) i.castSucc * lCTX)) / (M : ℝ) =
        sigmoidInv a (theta i.castSucc) (lmax i.castSucc) (Y i.castSucc) := by
      have hconst : ∑ m : Fin M,
          ((∑ j : Fin 7, couplingMatrixA fw (ens m) i.castSucc j * Y j) +
            inputVectorB (ens m) i.castSucc * lCTX) =
          (M : ℝ) * sigmoidInv a (theta i.castSucc) (lmax i.castSucc) (Y i.castSucc) := by
        calc ∑ m : Fin M,
              ((∑ j : Fin 7, couplingMatrixA fw (ens m) i.castSucc j * Y j) +
                inputVectorB (ens m) i.castSucc * lCTX)
            = ∑ _m : Fin M, sigmoidInv a (theta i.castSucc) (lmax i.castSucc) (Y i.castSucc) :=
              Finset.sum_congr rfl (fun m _ => hlin m i)
          _ = (M : ℝ) * sigmoidInv a (theta i.castSucc) (lmax i.castSucc) (Y i.castSucc) := by
              simp
      rw [hconst]; field_simp [hMne]
    rw [← havg]
    fin_cases i <;>
      · simp [Fin.sum_univ_seven, couplingMatrixA, inputVectorB, FreeWeights.ensembleMean,
          Finset.sum_add_distrib, ← Finset.sum_mul]
        field_simp [hMne]
  · -- Part 3: Universal exact 2x shuffle-vs-mean MSE identity
    intro M x hM
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    set μ := (∑ m : Fin M, x m) / (M : ℝ)
    have hzero : ∑ m : Fin M, (x m - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp [μ]; field_simp [hMne]; ring
    have hexpand : ∑ m : Fin M, ∑ n : Fin M, (x n - x m) ^ 2 =
        2 * (M : ℝ) * ∑ m : Fin M, (μ - x m) ^ 2 := by
      have hterm : ∀ m n : Fin M,
          (x n - x m) ^ 2 =
            (x n - μ) ^ 2 - 2 * (x n - μ) * (x m - μ) + (x m - μ) ^ 2 := fun m n => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hcross : ∑ m : Fin M, ∑ n : Fin M, 2 * (x n - μ) * (x m - μ) = 0 := by
        refine Finset.sum_eq_zero (fun m _ => ?_)
        have : ∑ n : Fin M, 2 * (x n - μ) * (x m - μ) =
            (2 * (x m - μ)) * ∑ n : Fin M, (x n - μ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun n _ => by ring)
        rw [this, hzero, mul_zero]
      have hsq_eq : ∀ m : Fin M, (x m - μ) ^ 2 = (μ - x m) ^ 2 := fun m => by ring
      rw [hcross, sub_zero]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsq_eq,
        ← Finset.mul_sum]
      ring
    rw [hexpand]
    field_simp [hMne]
  · -- Part 4: Two-network correlation trade-off witness
    intro w1a w2a w1b w2b lam1 lam2 c h1 h2 ha hb hne
    dsimp only
    have hmean : (w1a + w1b) / 2 * lam1 + (w2a + w2b) / 2 * lam2 = c := by linarith
    have hpart_val : (w1a + w1b) / 2 * lam1 + w2a * lam2 - c = (w1b - w1a) * lam1 / 2 := by
      linarith
    have hshuf_val : w1b * lam1 + w2a * lam2 - c = (w1b - w1a) * lam1 := by linarith
    have hnz : (w1b - w1a) * lam1 ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) (ne_of_gt h1)
    refine ⟨hmean, ?_, ?_, ?_⟩
    · intro heq; apply hnz; linarith
    · intro heq; apply hnz; linarith
    · rw [hpart_val, hshuf_val, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
  · -- Part 5: Erratum 5 — Figure 4A caption IQR = Q1 - Q3 whisker inversion
    intro Q1 Q3 hlt
    unfold whiskerExactLo whiskerExactHi whiskerPrintedFig4ALo whiskerPrintedFig4AHi
    refine ⟨by linarith, by linarith, by ring, by linarith, by linarith, by ring⟩
  · -- Part 6: Erratum 6 — Table 5 search-bound violations & negative-quartile reversal
    refine ⟨by norm_num, by norm_num, by norm_num⟩

/-! ## Theorem 4: Indirect-Pathway Zero-Delay Hopf Bifurcation & Phase Switching -/

theorem solution_indirect_pathway_hopf_bifurcation_and_phase_switching :
    StatementIndirectPathwayHopfBifurcationAndPhaseSwitching := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: 2-population GPe-TI–STN zero-delay Hopf impossibility
    intro tau gTI gSTN J_TITI J_TISTN J_STNTI htau hgTI hgSTN hTITI hTISTN hSTNTI
    set M2 := matGPeTISTN tau gTI gSTN J_TITI J_TISTN J_STNTI
    have htr_eq : Matrix.trace M2 = (-2 + gTI * J_TITI) / tau := by
      simp only [M2, matGPeTISTN, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hdet_eq : Matrix.det M2 =
        (1 - gTI * J_TITI - gTI * gSTN * J_TISTN * J_STNTI) / tau ^ 2 := by
      simp only [M2, matGPeTISTN, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hTITI_le : gTI * J_TITI ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hgTI) hTITI
    have hprod_nonneg : 0 ≤ -(gTI * gSTN * J_TISTN * J_STNTI) := by
      have : gTI * gSTN * J_TISTN * J_STNTI ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hSTNTI
      linarith
    have htr_le : Matrix.trace M2 ≤ -2 / tau := by
      rw [htr_eq]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt htau)
    have hdet_ge : 1 / tau ^ 2 ≤ Matrix.det M2 := by
      rw [hdet_eq]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg tau)
    refine ⟨htr_le, hdet_ge, ?_⟩
    intro μ hroot
    have hre := congrArg Complex.re hroot
    have him := congrArg Complex.im hroot
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, sq, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero] at hre
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, sq, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero] at him
    by_cases hy : μ.im = 0
    · rw [hy] at hre
      have hquad : μ.re * μ.re - Matrix.trace M2 * μ.re + Matrix.det M2 = 0 := by linarith
      rw [htr_eq, hdet_eq] at hquad
      by_contra hgt
      push Not at hgt
      rw [neg_div] at hgt
      have hfac1 : 0 < μ.re + 1 / tau := by linarith
      have hfac2 : 0 < μ.re + (1 - gTI * J_TITI) / tau := by
        have : 1 / tau ≤ (1 - gTI * J_TITI) / tau :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt htau)
        linarith
      have hterm3 : 0 ≤ -(gTI * gSTN * J_TISTN * J_STNTI) / tau ^ 2 :=
        div_nonneg hprod_nonneg (sq_nonneg tau)
      have hdecomp : μ.re * μ.re - (-2 + gTI * J_TITI) / tau * μ.re +
          (1 - gTI * J_TITI - gTI * gSTN * J_TISTN * J_STNTI) / tau ^ 2 =
          (μ.re + 1 / tau) * (μ.re + (1 - gTI * J_TITI) / tau) +
          -(gTI * gSTN * J_TISTN * J_STNTI) / tau ^ 2 := by
        field_simp [ne_of_gt htau]; ring
      nlinarith [mul_pos hfac1 hfac2]
    · have him_fac : μ.im * (2 * μ.re - Matrix.trace M2) = 0 := by linarith
      have h2x : 2 * μ.re - Matrix.trace M2 = 0 :=
        (mul_eq_zero.mp him_fac).resolve_left hy
      rw [neg_div]
      have htr_le' : Matrix.trace M2 ≤ -(2 / tau) := by rw [← neg_div]; exact htr_le
      linarith [show -(2 / tau) = 2 * -(1 / tau) by ring]
  · -- Part 2: 3-population D2–GPe-TI–STN cubic & Hurwitz determinant
    intro d2 dTI a12 a21 a23 a32 s
    refine ⟨?_, ?_⟩
    · simp [Matrix.det_fin_three, matD2TISTN, Fin.ext_iff]
      ring
    · intro hpos
      unfold pHopfD2TISTN
      field_simp [ne_of_gt hpos]; ring
  · -- Part 3: Impossibility without D2 lateral self-inhibition (d2 = 1)
    intro dTI n hdTI hn
    have hpos : (0 : ℝ) < 1 + dTI := by linarith
    have hgap : pHopfD2TISTN 1 dTI n - pSaddleD2TISTN 1 dTI n = dTI + 2 := by
      unfold pHopfD2TISTN pSaddleD2TISTN
      field_simp [ne_of_gt hpos]; ring
    refine ⟨hgap, ?_⟩
    intro p hp
    unfold pSaddleD2TISTN at hp
    have hH2 : (1 + dTI + 1) * (dTI + 1 + dTI + n - p) - (dTI + n - p) =
        (1 + dTI) * (pHopfD2TISTN 1 dTI n - p) := by
      unfold pHopfD2TISTN; field_simp [ne_of_gt hpos]; ring
    rw [hH2]
    have hp_lt : p < pHopfD2TISTN 1 dTI n := by
      have : pSaddleD2TISTN 1 dTI n < pHopfD2TISTN 1 dTI n := by linarith
      unfold pSaddleD2TISTN at this; linarith
    exact mul_pos hpos (sub_pos.mpr hp_lt)
  · -- Part 4: Exact Hopf-before-saddle threshold & cubic factorization
    intro d2 dTI n hd2 hdTI hn
    have hsum : 0 < d2 + dTI := by linarith
    have hdiff : pSaddleD2TISTN d2 dTI n - pHopfD2TISTN d2 dTI n =
        (d2 + dTI + 1) * ((d2 - 1) * n - (d2 + dTI)) / (d2 + dTI) := by
      unfold pSaddleD2TISTN pHopfD2TISTN
      field_simp [ne_of_gt hsum]; ring
    refine ⟨?_, ?_⟩
    · constructor
      · intro hlt
        have hpos : 0 < (d2 + dTI + 1) * ((d2 - 1) * n - (d2 + dTI)) / (d2 + dTI) := by
          linarith
        have hnum : 0 < (d2 + dTI + 1) * ((d2 - 1) * n - (d2 + dTI)) :=
          (div_pos_iff_of_pos_right hsum).mp hpos
        nlinarith
      · intro hcond
        have hpos : 0 < (d2 + dTI + 1) * ((d2 - 1) * n - (d2 + dTI)) / (d2 + dTI) :=
          div_pos (mul_pos (by linarith) (sub_pos.mpr hcond)) hsum
        linarith
    · intro hcond
      have hc0 : d2 * dTI + d2 * n - pHopfD2TISTN d2 dTI n =
          (d2 + dTI + 1) * ((d2 - 1) * n - (d2 + dTI)) / (d2 + dTI) := by
        unfold pHopfD2TISTN; field_simp [ne_of_gt hsum]; ring
      have hc1 : d2 * dTI + d2 + dTI + n - pHopfD2TISTN d2 dTI n =
          omegaHopfSqD2TISTN d2 dTI n := by
        unfold pHopfD2TISTN omegaHopfSqD2TISTN; field_simp [ne_of_gt hsum]; ring
      refine ⟨?_, ?_, hc1, ?_⟩
      · rw [hc0]; exact div_pos (mul_pos (by linarith) (sub_pos.mpr hcond)) hsum
      · unfold omegaHopfSqD2TISTN; exact div_pos (sub_pos.mpr hcond) hsum
      · intro s
        rw [hc1, hc0]
        unfold omegaHopfSqD2TISTN
        field_simp [ne_of_gt hsum]; ring
  · -- Part 5: Strict monotonicity in GPe-TI self-inhibition dTI
    intro d2 dTI1 dTI2 n hd2 hdTI1 hlt hn
    have h1 : 0 < d2 + dTI1 := by linarith
    have h2 : 0 < d2 + dTI2 := by linarith
    have hgap : pHopfD2TISTN d2 dTI2 n - pHopfD2TISTN d2 dTI1 n =
        (dTI2 - dTI1) *
          (d2 ^ 3 + d2 ^ 2 * dTI1 + d2 ^ 2 * dTI2 + d2 ^ 2 + d2 * dTI1 * dTI2 +
            d2 * dTI1 + d2 * dTI2 + dTI1 * dTI2 + (d2 - 1) * n) / ((d2 + dTI1) * (d2 + dTI2)) := by
      unfold pHopfD2TISTN
      field_simp [ne_of_gt h1, ne_of_gt h2]; ring
    have hwgap : omegaHopfSqD2TISTN d2 dTI1 n - omegaHopfSqD2TISTN d2 dTI2 n =
        (d2 - 1) * n * (dTI2 - dTI1) / ((d2 + dTI1) * (d2 + dTI2)) := by
      unfold omegaHopfSqD2TISTN
      field_simp [ne_of_gt h1, ne_of_gt h2]; ring
    refine ⟨?_, ?_, ?_⟩
    · have hnum : 0 < (dTI2 - dTI1) *
          (d2 ^ 3 + d2 ^ 2 * dTI1 + d2 ^ 2 * dTI2 + d2 ^ 2 + d2 * dTI1 * dTI2 +
            d2 * dTI1 + d2 * dTI2 + dTI1 * dTI2 + (d2 - 1) * n) := by
        have hpos_inner : 0 < d2 ^ 3 + d2 ^ 2 * dTI1 + d2 ^ 2 * dTI2 + d2 ^ 2 +
            d2 * dTI1 * dTI2 + d2 * dTI1 + d2 * dTI2 + dTI1 * dTI2 + (d2 - 1) * n := by
          have hd2_pos : 0 < d2 := by linarith
          have hdTI2_pos : 0 < dTI2 := by linarith
          have hdn : 0 < (d2 - 1) * n := mul_pos (by linarith) hn
          positivity
        exact mul_pos (sub_pos.mpr hlt) hpos_inner
      have : 0 < pHopfD2TISTN d2 dTI2 n - pHopfD2TISTN d2 dTI1 n := by
        rw [hgap]; exact div_pos hnum (mul_pos h1 h2)
      linarith
    · exact div_lt_div_of_pos_right (by linarith) (by linarith)
    · have : 0 < omegaHopfSqD2TISTN d2 dTI1 n - omegaHopfSqD2TISTN d2 dTI2 n := by
        rw [hwgap]
        exact div_pos (mul_pos (mul_pos (by linarith) hn) (sub_pos.mpr hlt)) (mul_pos h1 h2)
      linarith
  · -- Part 6: Symmetric 3-cycle negative feedback beta resonance (18–19 Hz at tau = 15 ms)
    have hsqrt3_gt : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt3_lt : Real.sqrt 3 < (17321 / 10000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have h18 : (18 : ℝ) < betaFreq3Cycle (15 / 1000) := by
      unfold betaFreq3Cycle
      rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.pi * (15 / 1000))]
      nlinarith
    have h19 : betaFreq3Cycle (15 / 1000) < 19 := by
      unfold betaFreq3Cycle
      rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi * (15 / 1000))]
      nlinarith
    have hscale : betaFreq3Cycle (1 / 1000) = 15 * betaFreq3Cycle (15 / 1000) := by
      unfold betaFreq3Cycle
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hpi_ne]
    refine ⟨fun s k => by ring, h18, h19, hscale, by linarith⟩
  · -- Part 7: Quasi-static GPe-TA / GPe-TI phase-reversal ratio window
    intro J_TA_STN J_TA_D2 J_TI_STN J_TI_D2 dSTN dD2 h1 h2 h3 h4 hdS hdD
    have hneg2 : 0 < -J_TA_D2 := neg_pos.mpr h2
    have hneg4 : 0 < -J_TI_D2 := neg_pos.mpr h4
    refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    constructor
    · rintro ⟨hTA, hTI⟩
      refine ⟨?_, ?_⟩
      · rw [div_lt_div_iff₀ hneg4 hdS]; nlinarith
      · rw [div_lt_div_iff₀ hdS hneg2]; nlinarith
    · rintro ⟨hlo, hhi⟩
      rw [div_lt_div_iff₀ hneg4 hdS] at hlo
      rw [div_lt_div_iff₀ hdS hneg2] at hhi
      exact ⟨by nlinarith, by nlinarith⟩

/-! ## Theorem 5: Feature Space `(GS, SO)`, Fano Factor & Eq. (22) Erratum -/

theorem solution_dynamical_feature_space_gpi_suppression_and_eq22_erratum :
    StatementDynamicalFeatureSpaceGPiSuppressionAndEq22Erratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Fano factor nonnegativity & constant characterization
    intro T x hT hmean
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hvar_nonneg : 0 ≤ sampleVar x :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (le_of_lt hTpos)
    refine ⟨div_nonneg hvar_nonneg (le_of_lt hmean), ?_⟩
    unfold fanoFactor sampleVar
    rw [div_eq_zero_iff, div_eq_zero_iff]
    constructor
    · intro h
      have hsum0 : ∑ t : Fin T, (x t - sampleMean x) ^ 2 = 0 := by
        rcases h with (h0 | hT0) | hm0
        · exact h0
        · exact absurd hT0 (ne_of_gt hTpos)
        · exact absurd hm0 (ne_of_gt hmean)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg (x t - sampleMean x))).mp hsum0
      intro t
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall t (Finset.mem_univ t)))
    · intro hall
      left; left
      refine Finset.sum_eq_zero (fun t _ => ?_)
      rw [hall t, sub_self, sq, mul_zero]
  · -- Part 2: Table 4 mutual exclusivity
    intro lamGPeSWA lamGPeBeta ffTA ffTI h
    linarith [h.1.1, h.2.1]
  · -- Part 3: GPi suppression GS bounds (Eq. 19)
    intro pre post hpre hpost
    have hpre_ne : pre ≠ 0 := ne_of_gt hpre
    have hrew : gpiSuppression pre post = 1 - post / pre := by
      unfold gpiSuppression; field_simp [hpre_ne]
    refine ⟨hrew, ?_, ?_, ?_, ?_⟩
    · rw [hrew]; linarith [div_pos hpost hpre]
    · unfold gpiSuppression; rw [div_pos_iff_of_pos_right hpre]; exact sub_pos
    · unfold gpiSuppression; rw [div_neg_iff]; constructor
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
      · intro hlt; right; exact ⟨by linarith, hpre⟩
    · unfold gpiSuppression; rw [div_le_iff₀ hpre]; constructor <;> intro h <;> linarith
  · -- Part 4: Go/No-Go pathway sign equivalence for GPi suppression
    intro a theta lmax xPre xPost ha hlmax
    have hpre_pos := (sigmoid_bounds a theta hlmax xPre).1
    have hpost_pos := (sigmoid_bounds a theta hlmax xPost).1
    unfold gpiSuppression
    rw [div_pos_iff_of_pos_right hpre_pos, sub_pos]
    unfold sigmoid
    have hd1 : 0 < 1 + Real.exp (-a * (xPre - theta)) := by linarith [Real.exp_pos (-a * (xPre - theta))]
    have hd2 : 0 < 1 + Real.exp (-a * (xPost - theta)) := by linarith [Real.exp_pos (-a * (xPost - theta))]
    constructor
    · intro hlt
      rw [div_lt_div_iff₀ hd2 hd1] at hlt
      have hexp : Real.exp (-a * (xPre - theta)) < Real.exp (-a * (xPost - theta)) := by nlinarith
      have harg := Real.exp_lt_exp.mp hexp
      nlinarith
    · intro hlt
      rw [div_lt_div_iff₀ hd2 hd1]
      have hexp : Real.exp (-a * (xPre - theta)) < Real.exp (-a * (xPost - theta)) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      nlinarith
  · -- Part 5: Exact Shannon-Gibbs bounds 0 <= SE_norm <= 1 and 0 <= SO_norm <= 1
    intro N p hN hp hsum
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hnonneg_num : 0 ≤ -(∑ k : Fin N, p k * Real.log (p k)) := by
      rw [neg_nonneg]
      refine Finset.sum_nonpos (fun k _ => ?_)
      rcases eq_or_lt_of_le (hp k) with h0 | hpos
      · rw [← h0, zero_mul]
      · have hle1 : p k ≤ 1 := by
          calc p k ≤ ∑ j : Fin N, p j := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ k)
            _ = 1 := hsum
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (Real.log_nonpos (le_of_lt hpos) hle1)
    have hgibbs : -(∑ k : Fin N, p k * Real.log (p k)) ≤ Real.log (N : ℝ) := by
      have hterm : ∀ k : Fin N,
          -(p k * Real.log (p k)) - p k * Real.log (N : ℝ) ≤ 1 / (N : ℝ) - p k := by
        intro k
        rcases eq_or_lt_of_le (hp k) with h0 | hpos
        · rw [← h0]; simp
        · have harg : 0 < 1 / ((N : ℝ) * p k) := by positivity
          have hlog_le := Real.log_le_sub_one_of_pos harg
          have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hpos)
          have hlog_eq : Real.log (1 / ((N : ℝ) * p k)) =
              -(Real.log (N : ℝ) + Real.log (p k)) := by
            rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hNpos) (ne_of_gt hpos)]
          rw [hlog_eq] at hmul
          have hrhs : p k * (1 / ((N : ℝ) * p k) - 1) = 1 / (N : ℝ) - p k := by
            field_simp [ne_of_gt hNpos, ne_of_gt hpos]
          rw [hrhs] at hmul
          linarith
      have hsum_le := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin N))) => hterm k)
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hsum, one_mul] at hsum_le
      have hNN : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp [ne_of_gt hNpos]
      rw [hNN] at hsum_le
      linarith
    have hSE0 : 0 ≤ spectralEntropyNormalized p := div_nonneg hnonneg_num (le_of_lt hlogN)
    have hSE1 : spectralEntropyNormalized p ≤ 1 := (div_le_one hlogN).mpr hgibbs
    unfold susceptibilityOscNormalized
    exact ⟨hSE0, hSE1, by linarith, by linarith⟩
  · -- Part 6: Exact attainment at uniform spectrum (SO = 0) and single-frequency Dirac peak (SO = 1)
    intro N hN
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hlogN_ne : Real.log (N : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hN1)
    have hunif : spectralEntropyNormalized (fun _ : Fin N => (1 : ℝ) / (N : ℝ)) = 1 := by
      unfold spectralEntropyNormalized
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        one_div, Real.log_inv]
      field_simp [ne_of_gt hNpos, hlogN_ne]
    refine ⟨hunif, by unfold susceptibilityOscNormalized; rw [hunif]; ring, ?_⟩
    intro k₀
    have hdirac : spectralEntropyNormalized (fun k : Fin N => if k = k₀ then (1 : ℝ) else 0) = 0 := by
      unfold spectralEntropyNormalized
      have hsum0 : ∑ k : Fin N, (if k = k₀ then (1 : ℝ) else 0) *
          Real.log (if k = k₀ then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun k _ => ?_)
        split_ifs <;> simp
      rw [hsum0, neg_zero, zero_div]
    exact ⟨hdirac, by unfold susceptibilityOscNormalized; rw [hdirac]; ring⟩
  · -- Part 7: Exact scale invariance of normalized SO
    intro N amp c _ hc hsum_pos
    have hnorm_eq : normalizeSpectrum (fun k => c * amp k) = normalizeSpectrum amp := by
      funext k
      unfold normalizeSpectrum
      have hnum : |c * amp k| = c * |amp k| := by rw [abs_mul, abs_of_pos hc]
      have hden : ∑ j : Fin N, |c * amp j| = c * ∑ j : Fin N, |amp j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by rw [abs_mul, abs_of_pos hc])
      rw [hnum, hden, mul_div_mul_left _ _ (ne_of_gt hc)]
    rw [hnorm_eq]
  · -- Part 8: Scaling defect identity for verbatim printed Eq. (22)
    intro N amp c hN hc
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN_ne : Real.log (N : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hN1)
    unfold spectralEntropyPrintedEq22
    have hsum : ∑ k : Fin N, |c * amp k| * Real.log |c * amp k| =
        c * (∑ k : Fin N, |amp k| * Real.log |amp k|) +
          (c * Real.log c) * (∑ k : Fin N, |amp k|) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases h0 : amp k = 0
      · simp [h0]
      · have habs : 0 < |amp k| := abs_pos.mpr h0
        rw [abs_mul, abs_of_pos hc, Real.log_mul (ne_of_gt hc) (ne_of_gt habs)]
        ring
    rw [hsum]
    field_simp [hlogN_ne]
    ring
  · -- Part 9: Uniform spectrum refutation of verbatim Eq. (22)
    intro N A hN hA
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hval : spectralEntropyPrintedEq22 (fun _ : Fin N => A) =
        -((N : ℝ) * A * Real.log A) / Real.log (N : ℝ) := by
      unfold spectralEntropyPrintedEq22
      simp only [abs_of_pos hA, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    refine ⟨hval, fun hA1 => ?_⟩
    have hneg : spectralEntropyPrintedEq22 (fun _ : Fin N => A) < 0 := by
      rw [hval]
      have hnum : 0 < (N : ℝ) * A * Real.log A :=
        mul_pos (mul_pos hNpos hA) (Real.log_pos hA1)
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hlogN
    unfold susceptibilityOscPrintedEq22
    exact ⟨hneg, by linarith⟩
  · -- Part 10: Concrete counterexample (N=100, A=10 => SE=-500, SO=501), Dirac failure, b=1.07>1
    have hlog100 : Real.log ((100 : ℕ) : ℝ) = 2 * Real.log 10 := by
      have h100 : ((100 : ℕ) : ℝ) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h100, Real.log_pow]
      norm_num
    have hlog10_ne : Real.log (10 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hSE100 : spectralEntropyPrintedEq22 (fun _ : Fin 100 => (10 : ℝ)) = -500 := by
      unfold spectralEntropyPrintedEq22
      simp only [abs_of_pos (by norm_num : (0 : ℝ) < 10), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hlog100]
      push_cast
      field_simp [hlog10_ne]
      ring
    refine ⟨hSE100, by unfold susceptibilityOscPrintedEq22; rw [hSE100]; norm_num, ?_, by norm_num⟩
    intro N k₀ A hN hA
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hdir : spectralEntropyPrintedEq22 (fun k : Fin N => if k = k₀ then A else 0) =
        -(A * Real.log A) / Real.log (N : ℝ) := by
      unfold spectralEntropyPrintedEq22
      have hsum : ∑ k : Fin N, |if k = k₀ then A else 0| *
          Real.log |if k = k₀ then A else 0| = A * Real.log A := by
        rw [Finset.sum_eq_single k₀]
        · simp [abs_of_pos hA]
        · intro k _ hne; simp [hne]
        · intro habs; exact absurd (Finset.mem_univ k₀) habs
      rw [hsum]
    refine ⟨hdir, fun hA1 => ?_, fun hA_lt1 => ?_⟩
    · unfold susceptibilityOscPrintedEq22
      rw [hdir]
      have hneg : -(A * Real.log A) / Real.log (N : ℝ) < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hA (Real.log_pos hA1))) hlogN
      linarith
    · unfold susceptibilityOscPrintedEq22
      rw [hdir]
      have hpos : 0 < -(A * Real.log A) / Real.log (N : ℝ) :=
        div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hA (Real.log_neg hA hA_lt1))) hlogN
      linarith

end BioProblems.HomologousBasalGangliaMeanField
