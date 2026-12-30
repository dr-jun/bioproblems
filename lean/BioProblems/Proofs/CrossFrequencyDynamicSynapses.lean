import BioProblems.Statements.CrossFrequencyDynamicSynapses

/-!
# Proofs for Bifurcation Analysis on Phase-Amplitude Cross-Frequency Coupling in Neural Networks with Dynamic Synapses

Complete machine-checked Lean 4 proofs for Takumi Sase, Yuichi Katori, Motomasa Komuro,
and Kazuyuki Aihara (2017), *Frontiers in Computational Neuroscience* 11:18
(DOI:10.3389/fncom.2017.00018, PMC5371682, PMID:28424606).
-/

namespace BioProblems.CrossFrequencyDynamicSynapses

/-! ### Helper lemmas for firing probability `g_beta` and equilibrium curve `A_bar` -/

private lemma firingProb_eq_inv_one_add_exp (beta h : ℝ) :
    firingProb beta h = (1 + Real.exp (-(2 * beta * h)))⁻¹ := by
  unfold firingProb
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he1 : 0 < Real.exp (beta * h) := Real.exp_pos _
  have he2 : 0 < Real.exp (-(beta * h)) := Real.exp_pos _
  have hsum : Real.exp (beta * h) + Real.exp (-(beta * h)) ≠ 0 := by positivity
  have hmul : Real.exp (beta * h) * Real.exp (-(2 * beta * h)) = Real.exp (-(beta * h)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hden : 1 + Real.exp (-(2 * beta * h)) ≠ 0 := by positivity
  rw [show (1 + (Real.exp (beta * h) - Real.exp (-(beta * h))) / 2 /
        ((Real.exp (beta * h) + Real.exp (-(beta * h))) / 2)) / 2 =
      Real.exp (beta * h) / (Real.exp (beta * h) + Real.exp (-(beta * h))) by
    field_simp [hsum]; ring]
  rw [div_eq_iff hsum]
  have hmul' : (1 + Real.exp (-(2 * beta * h)))⁻¹ *
      (Real.exp (beta * h) * (1 + Real.exp (-(2 * beta * h)))) = Real.exp (beta * h) := by
    field_simp [hden]
  have hsum_eq : Real.exp (beta * h) + Real.exp (-(beta * h)) =
      Real.exp (beta * h) * (1 + Real.exp (-(2 * beta * h))) := by
    linarith [hmul]
  rw [hsum_eq, hmul']

private lemma firingProb_pos (beta h : ℝ) : 0 < firingProb beta h := by
  rw [firingProb_eq_inv_one_add_exp]
  positivity

private lemma firingProb_lt_one (beta h : ℝ) : firingProb beta h < 1 := by
  rw [firingProb_eq_inv_one_add_exp]
  have hpos : 0 < Real.exp (-(2 * beta * h)) := Real.exp_pos _
  exact inv_lt_one_of_one_lt₀ (by linarith)

private lemma hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh (1 - (Real.tanh x) ^ 2) x := by
  have hfun : Real.tanh = fun t => Real.sinh t / Real.cosh t := by
    ext t
    exact Real.tanh_eq_sinh_div_cosh t
  rw [hfun]
  have hcosh : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh
  have hderiv : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
      1 - (Real.sinh x / Real.cosh x) ^ 2 := by
    field_simp [hcosh]
  rw [hderiv] at hd
  exact hd

private lemma hasDerivAt_firingProb (beta h : ℝ) :
    HasDerivAt (firingProb beta) (firingProbDeriv beta h) h := by
  have hfun : firingProb beta = fun x => (1 + Real.tanh (beta * x)) / 2 := rfl
  rw [hfun]
  have hlin : HasDerivAt (fun x => beta * x) beta h := by
    simpa using (hasDerivAt_id h).const_mul beta
  have htanh : HasDerivAt (fun x => Real.tanh (beta * x))
      ((1 - (Real.tanh (beta * h)) ^ 2) * beta) h :=
    (hasDerivAt_tanh_real (beta * h)).comp h hlin
  have hadd : HasDerivAt (fun x => 1 + Real.tanh (beta * x))
      ((1 - (Real.tanh (beta * h)) ^ 2) * beta) h := by
    simpa using htanh.const_add 1
  have hdiv := hadd.div_const 2
  have hderiv : (1 - (Real.tanh (beta * h)) ^ 2) * beta / 2 = firingProbDeriv beta h := by
    unfold firingProbDeriv
    ring
  rw [hderiv] at hdiv
  exact hdiv

private lemma firingProbDeriv_pos {beta h : ℝ} (hbeta : 0 < beta) :
    0 < firingProbDeriv beta h := by
  unfold firingProbDeriv
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh : 0 < Real.cosh (beta * h) := Real.cosh_pos _
  have hcs := Real.cosh_sq_sub_sinh_sq (beta * h)
  have h1 : 1 - (Real.sinh (beta * h) / Real.cosh (beta * h)) ^ 2 =
      1 / (Real.cosh (beta * h)) ^ 2 := by
    field_simp [ne_of_gt hcosh]
    linarith
  rw [h1]
  positivity

private lemma strictMono_firingProb {beta : ℝ} (hbeta : 0 < beta) :
    StrictMono (firingProb beta) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_firingProb beta x).deriv]
  exact firingProbDeriv_pos hbeta

private lemma subnetworkStep_inBox {p : SubnetworkParams} {Jcross Aother : ℝ} {s : SubnetworkState}
    (hta : 1 ≤ p.tauA) (htR : 1 ≤ p.tauR) (htF : 1 ≤ p.tauF)
    (huse0 : 0 < p.use) (huse1 : p.use ≤ 1) (hs : s.inBox p) :
    (subnetworkStep p Jcross Aother s).inBox p := by
  rcases hs with ⟨hm0, hm1, hA0, hA1, hX0, hX1, hU0, hU1⟩
  have hta_pos : 0 < p.tauA := by linarith
  have htR_pos : 0 < p.tauR := by linarith
  have htF_pos : 0 < p.tauF := by linarith
  have hinvA : 1 / p.tauA ≤ 1 := (div_le_one hta_pos).mpr hta
  have hinvR : 1 / p.tauR ≤ 1 := (div_le_one htR_pos).mpr htR
  have hinvF : 1 / p.tauF ≤ 1 := (div_le_one htF_pos).mpr htF
  have hU_nn : 0 ≤ s.U := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_of_lt (firingProb_pos _ _)
  · exact le_of_lt (firingProb_lt_one _ _)
  · dsimp only [subnetworkStep]
    have h1 : 0 ≤ s.A * (1 - 1 / p.tauA) := mul_nonneg hA0 (by linarith)
    have h2 : 0 ≤ s.m * s.X * s.U / p.use := by positivity
    have hrew : s.A - s.A / p.tauA + s.m * s.X * s.U / p.use =
        s.A * (1 - 1 / p.tauA) + s.m * s.X * s.U / p.use := by ring
    linarith
  · dsimp only [subnetworkStep]
    have hmXU : s.m * s.X * s.U ≤ 1 := by
      have h1 : s.m * s.X ≤ 1 := by nlinarith
      nlinarith
    have hterm2 : s.m * s.X * s.U / p.use ≤ 1 / p.use :=
      div_le_div_of_nonneg_right hmXU (le_of_lt huse0)
    have hterm1 : s.A * (1 - 1 / p.tauA) ≤ (p.tauA / p.use) * (1 - 1 / p.tauA) :=
      mul_le_mul_of_nonneg_right hA1 (by linarith)
    have halg : (p.tauA / p.use) * (1 - 1 / p.tauA) + 1 / p.use = p.tauA / p.use := by
      field_simp [ne_of_gt hta_pos, ne_of_gt huse0]
      ring
    have hrew : s.A - s.A / p.tauA + s.m * s.X * s.U / p.use =
        s.A * (1 - 1 / p.tauA) + s.m * s.X * s.U / p.use := by ring
    linarith
  · dsimp only [subnetworkStep]
    have hmU : s.m * s.U ≤ 1 := by nlinarith
    have h1 : 0 ≤ s.X * (1 - s.m * s.U) := mul_nonneg hX0 (by linarith)
    have h2 : 0 ≤ (1 - s.X) / p.tauR := div_nonneg (by linarith) (le_of_lt htR_pos)
    have hrew : s.X + (1 - s.X) / p.tauR - s.m * s.X * s.U =
        s.X * (1 - s.m * s.U) + (1 - s.X) / p.tauR := by ring
    linarith
  · dsimp only [subnetworkStep]
    have h1 : 0 ≤ (1 - s.X) * (1 - 1 / p.tauR) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ s.m * s.X * s.U := by positivity
    have hrew : 1 - (s.X + (1 - s.X) / p.tauR - s.m * s.X * s.U) =
        (1 - s.X) * (1 - 1 / p.tauR) + s.m * s.X * s.U := by ring
    linarith
  · dsimp only [subnetworkStep]
    have h1 : 0 ≤ (s.U - p.use) * (1 - 1 / p.tauF) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ p.use * (1 - s.U) * s.m :=
      mul_nonneg (mul_nonneg (le_of_lt huse0) (by linarith)) hm0
    have hrew : (s.U + (p.use - s.U) / p.tauF + p.use * (1 - s.U) * s.m) - p.use =
        (s.U - p.use) * (1 - 1 / p.tauF) + p.use * (1 - s.U) * s.m := by ring
    linarith
  · dsimp only [subnetworkStep]
    have hum : p.use * s.m ≤ 1 := by nlinarith
    have h1 : 0 ≤ (1 - s.U) * (1 - p.use * s.m) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (s.U - p.use) / p.tauF := div_nonneg (by linarith) (le_of_lt htF_pos)
    have hrew : 1 - (s.U + (p.use - s.U) / p.tauF + p.use * (1 - s.U) * s.m) =
        (1 - s.U) * (1 - p.use * s.m) + (s.U - p.use) / p.tauF := by ring
    linarith

private lemma eqARational_denom_pos {tauR tauF use m : ℝ}
    (htR : 0 < tauR) (htF : 0 < tauF) (huse : 0 < use) (hm : 0 ≤ m) :
    0 < 1 + (tauF + tauR) * use * m + use * tauF * tauR * m ^ 2 := by
  positivity

private lemma hasDerivAt_eqARational {tauA tauR tauF use m : ℝ}
    (htR : 0 < tauR) (htF : 0 < tauF) (huse : 0 < use) (hm : 0 ≤ m) :
    HasDerivAt (eqARational tauA tauR tauF use) (eqARationalDeriv tauA tauR tauF use m) m := by
  have hfun : eqARational tauA tauR tauF use =
      fun x => (tauA * x * (1 + tauF * x)) /
        (1 + (tauF + tauR) * use * x + use * tauF * tauR * x ^ 2) := rfl
  rw [hfun]
  have hnum : HasDerivAt (fun x => tauA * x * (1 + tauF * x))
      (tauA * (1 + 2 * tauF * m)) m := by
    have h1 : HasDerivAt (fun x => tauA * x) tauA m := by
      simpa using (hasDerivAt_id m).const_mul tauA
    have h2 : HasDerivAt (fun x => 1 + tauF * x) tauF m := by
      simpa using ((hasDerivAt_id m).const_mul tauF).const_add 1
    have hm12 := h1.mul h2
    have hder : tauA * (1 + tauF * m) + tauA * m * tauF = tauA * (1 + 2 * tauF * m) := by ring
    rw [hder] at hm12
    exact hm12
  have hden : HasDerivAt (fun x => 1 + (tauF + tauR) * use * x + use * tauF * tauR * x ^ 2)
      ((tauF + tauR) * use + 2 * use * tauF * tauR * m) m := by
    have h1 : HasDerivAt (fun x => 1 + (tauF + tauR) * use * x) ((tauF + tauR) * use) m := by
      simpa using ((hasDerivAt_id m).const_mul ((tauF + tauR) * use)).const_add 1
    have h2 : HasDerivAt (fun x => use * tauF * tauR * x ^ 2)
        (use * tauF * tauR * (2 * m)) m := by
      simpa [pow_one] using (hasDerivAt_pow 2 m).const_mul (use * tauF * tauR)
    have ha12 := h1.add h2
    have hder : (tauF + tauR) * use + use * tauF * tauR * (2 * m) =
        (tauF + tauR) * use + 2 * use * tauF * tauR * m := by ring
    rw [hder] at ha12
    exact ha12
  have hden_ne : 1 + (tauF + tauR) * use * m + use * tauF * tauR * m ^ 2 ≠ 0 :=
    ne_of_gt (eqARational_denom_pos htR htF huse hm)
  have hq := hnum.div hden hden_ne
  have hder :
      (tauA * (1 + 2 * tauF * m) * (1 + (tauF + tauR) * use * m + use * tauF * tauR * m ^ 2) -
        tauA * m * (1 + tauF * m) * ((tauF + tauR) * use + 2 * use * tauF * tauR * m)) /
      (1 + (tauF + tauR) * use * m + use * tauF * tauR * m ^ 2) ^ 2 =
      eqARationalDeriv tauA tauR tauF use m := by
    unfold eqARationalDeriv
    field_simp [hden_ne]
    ring
  rw [hder] at hq
  exact hq

private lemma eqARationalDeriv_pos {tauA tauR tauF use m : ℝ}
    (hta : 0 < tauA) (htR : 0 < tauR) (htF : 0 < tauF) (huse : 0 < use) (hm : 0 ≤ m) :
    0 < eqARationalDeriv tauA tauR tauF use m := by
  unfold eqARationalDeriv
  positivity

private lemma strictMonoOn_eqARational {tauA tauR tauF use : ℝ}
    (hta : 0 < tauA) (htR : 0 < tauR) (htF : 0 < tauF) (huse : 0 < use) :
    StrictMonoOn (eqARational tauA tauR tauF use) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · intro x hx
    exact (hasDerivAt_eqARational htR htF huse hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    rw [(hasDerivAt_eqARational htR htF huse hx0).deriv]
    exact eqARationalDeriv_pos hta htR htF huse hx0

private lemma antitoneOn_fixedPointMap1D {p : SubnetworkParams}
    (hJ : p.Jself ≤ 0) (hbeta : 0 < p.beta) (hta : 0 < p.tauA)
    (htR : 0 < p.tauR) (htF : 0 < p.tauF) (huse : 0 < p.use) :
    AntitoneOn (fixedPointMap1D p) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold fixedPointMap1D
  have hA : eqARational p.tauA p.tauR p.tauF p.use x ≤
      eqARational p.tauA p.tauR p.tauF p.use y :=
    (strictMonoOn_eqARational hta htR htF huse).monotoneOn hx hy hxy
  have hh : p.Jself * eqARational p.tauA p.tauR p.tauF p.use y + p.Iext ≤
      p.Jself * eqARational p.tauA p.tauR p.tauF p.use x + p.Iext := by nlinarith
  exact (strictMono_firingProb hbeta).monotone hh

private lemma existsUnique_fixedPoint1D {p : SubnetworkParams}
    (hJ : p.Jself ≤ 0) (hbeta : 0 < p.beta) (hta : 0 < p.tauA)
    (htR : 0 < p.tauR) (htF : 0 < p.tauF) (huse : 0 < p.use) :
    ∃! m : ℝ, 0 < m ∧ m < 1 ∧ fixedPointMap1D p m = m := by
  let g : ℝ → ℝ := fun x => fixedPointMap1D p x - x
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    intro x hx
    have hA : ContinuousAt (eqARational p.tauA p.tauR p.tauF p.use) x :=
      (hasDerivAt_eqARational htR htF huse hx.1).continuousAt
    have hf : ContinuousAt (fixedPointMap1D p) x := by
      unfold fixedPointMap1D
      have hlin : ContinuousAt
          (fun t => p.Jself * eqARational p.tauA p.tauR p.tauF p.use t + p.Iext) x :=
        (hA.const_mul p.Jself).add continuousAt_const
      exact (hasDerivAt_firingProb p.beta _).continuousAt.comp hlin
    exact (hf.sub continuousAt_id).continuousWithinAt
  have hg0 : 0 < g 0 := by
    dsimp only [g, fixedPointMap1D]
    have hp := firingProb_pos p.beta (p.Jself * eqARational p.tauA p.tauR p.tauF p.use 0 + p.Iext)
    linarith
  have hg1 : g 1 < 0 := by
    dsimp only [g, fixedPointMap1D]
    have hp := firingProb_lt_one p.beta (p.Jself * eqARational p.tauA p.tauR p.tauF p.use 1 + p.Iext)
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨le_of_lt hg1, le_of_lt hg0⟩
  obtain ⟨m, _, hgm⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hfm : fixedPointMap1D p m = m := by
    dsimp only [g] at hgm
    linarith
  have hm0 : 0 < m := by
    rw [← hfm]
    exact firingProb_pos _ _
  have hm1 : m < 1 := by
    rw [← hfm]
    exact firingProb_lt_one _ _
  refine ⟨m, ⟨hm0, hm1, hfm⟩, ?_⟩
  intro m' ⟨hm'0, _, hfm'⟩
  have hanti := antitoneOn_fixedPointMap1D hJ hbeta hta htR htF huse
  rcases lt_trichotomy m' m with hlt | heq | hgt
  · have hle := hanti (le_of_lt hm'0) (le_of_lt hm0) (le_of_lt hlt)
    linarith
  · exact heq
  · have hle := hanti (le_of_lt hm0) (le_of_lt hm'0) (le_of_lt hgt)
    linarith

/-! ### Theorem 1: Macroscopic Invariance, Steady-State Reduction & Inhibitory Uniqueness -/

theorem solution_macroscopic_invariance_and_equilibrium :
    StatementMacroscopicInvarianceAndEquilibrium := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro beta h
    refine ⟨firingProb_pos beta h, firingProb_lt_one beta h,
      hasDerivAt_firingProb beta h, fun hb => firingProbDeriv_pos hb, ?_⟩
    intro m hm
    have ht : Real.tanh (beta * h) = 2 * m - 1 := by
      unfold firingProb at hm
      linarith
    unfold firingProbDeriv
    rw [ht]
    ring
  · intro p s htaE htRE htFE huseE0 huseE1 htaI htRI htFI huseI0 huseI1 hs
    exact ⟨subnetworkStep_inBox htaE htRE htFE huseE0 huseE1 hs.1,
           subnetworkStep_inBox htaI htRI htFI huseI0 huseI1 hs.2⟩
  · intro tauR tauF use htR0 htR1 htF0 htF1 huse0 huse1
    dsimp only [subnetworkStep]
    constructor
    · have h1 : 1 < 1 / tauR := (one_lt_div htR0).mpr htR1
      linarith
    · have h1 : 1 < 1 / tauF := (one_lt_div htF0).mpr htF1
      have hrew : use - (1 + (use - 1) / tauF + use * (1 - 1) * 0) =
          (1 - use) * (1 / tauF - 1) := by ring
      have hpos : 0 < (1 - use) * (1 / tauF - 1) := mul_pos (by linarith) (by linarith)
      linarith
  · intro tauA tauR tauF use m hta htR htF huse0 huse1 hm
    dsimp only
    have hdenU : 0 < 1 + tauF * use * m := by positivity
    have htm_nn : 0 ≤ tauF * m := by positivity
    have hUge : use ≤ eqU tauF use m := by
      unfold eqU
      rw [le_div_iff₀ hdenU]
      have : use * (tauF * m) * (1 - use) ≥ 0 := by
        have : 0 ≤ 1 - use := by linarith
        positivity
      nlinarith
    have hUle : eqU tauF use m ≤ 1 := by
      unfold eqU
      rw [div_le_one hdenU]
      nlinarith
    have hUpos : 0 < eqU tauF use m := lt_of_lt_of_le huse0 hUge
    have htUm_nn : 0 ≤ tauR * eqU tauF use m * m := by positivity
    have hdenX : 0 < 1 + tauR * eqU tauF use m * m := by linarith
    have hXpos : 0 < eqX tauR tauF use m := by
      unfold eqX
      positivity
    have hXle : eqX tauR tauF use m ≤ 1 := by
      unfold eqX
      rw [div_le_one hdenX]
      linarith
    have hdenA : 0 < 1 + (tauF + tauR) * use * m + use * tauF * tauR * m ^ 2 :=
      eqARational_denom_pos htR htF huse0 hm
    refine ⟨hUge, hUle, hXpos, hXle, ?_, ?_, ?_, ?_,
      hasDerivAt_eqARational htR htF huse0 hm,
      eqARationalDeriv_pos hta htR htF huse0 hm⟩
    · unfold eqA
      field_simp [ne_of_gt hta, ne_of_gt huse0]
      ring
    · unfold eqX
      field_simp [ne_of_gt htR, ne_of_gt hdenX]
      ring
    · unfold eqU
      field_simp [ne_of_gt htF, ne_of_gt hdenU]
      ring
    · unfold eqA eqX eqU eqARational
      have hdenU_ne : 1 + tauF * use * m ≠ 0 := ne_of_gt hdenU
      have hdenA_ne : 1 + (tauF + tauR) * use * m + use * tauF * tauR * m ^ 2 ≠ 0 :=
        ne_of_gt hdenA
      have hdenX' : 1 + tauR * (use * (1 + tauF * m) / (1 + tauF * use * m)) * m ≠ 0 := by
        simpa [eqU] using ne_of_gt hdenX
      field_simp [ne_of_gt huse0, hdenU_ne, hdenA_ne, hdenX']
      ring
  · intro p hJ hbeta hta htR htF huse0 _
    exact existsUnique_fixedPoint1D hJ hbeta hta htR htF huse0

/-! ### Helper lemmas for 4x4 and 8x8 Jacobian Determinants -/

private lemma det_fin4_expand {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 -
               M 1 3 * M 2 2 * M 3 1 - M 1 2 * M 2 1 * M 3 3 - M 1 1 * M 2 3 * M 3 2) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 -
               M 1 3 * M 2 2 * M 3 0 - M 1 2 * M 2 0 * M 3 3 - M 1 0 * M 2 3 * M 3 2) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 + M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 -
               M 1 3 * M 2 1 * M 3 0 - M 1 1 * M 2 0 * M 3 3 - M 1 0 * M 2 3 * M 3 1) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 + M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 -
               M 1 2 * M 2 1 * M 3 0 - M 1 1 * M 2 0 * M 3 2 - M 1 0 * M 2 2 * M 3 1) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one,
    Fin.val_two, Fin.val_castSucc, Fin.castSucc_zero, Fin.castSucc_one]
  have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := by decide
  have hc2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := by decide
  simp only [hs2, hc2]
  norm_num [Fin.isValue]
  ring

private lemma det_jac4_char (Jself gp tauA tauR tauF use m X U lam : ℝ) (huse : use ≠ 0) :
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - jac4 Jself gp tauA tauR tauF use m X U).det =
      charPoly4 Jself gp tauA tauR tauF use m X U lam := by
  rw [det_fin4_expand]
  simp [jac4, charPoly4, feedbackPoly]
  field_simp [huse]
  ring

private lemma det_jac4_row0_replace (gp tauA tauR tauF use m X U lam c : ℝ) (huse : use ≠ 0) :
    ((lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - jac4 0 gp tauA tauR tauF use m X U).updateRow 0
        ![0, c, 0, 0]).det =
      c * feedbackPoly tauR tauF use m X U lam := by
  rw [det_fin4_expand]
  simp [Matrix.updateRow_apply, jac4, feedbackPoly]
  field_simp [huse]
  ring

private lemma feedbackPoly_at_one_eq {tauA tauR tauF use m : ℝ}
    (hta : 0 < tauA) (htR : 0 < tauR) (htF : 0 < tauF) (huse : 0 < use) (hm : 0 ≤ m) :
    feedbackPoly tauR tauF use m (eqX tauR tauF use m) (eqU tauF use m) 1 =
      (1 / tauA) * (1 / tauR + m * eqU tauF use m) * (1 / tauF + use * m) *
        eqARationalDeriv tauA tauR tauF use m := by
  have hdenU : 1 + tauF * use * m ≠ 0 := by positivity
  have hdenA : 1 + (tauF + tauR) * use * m + use * tauF * tauR * m ^ 2 ≠ 0 :=
    ne_of_gt (eqARational_denom_pos htR htF huse hm)
  have hU_pos : 0 < eqU tauF use m := by
    unfold eqU; positivity
  have hdenX : 1 + tauR * eqU tauF use m * m ≠ 0 := by positivity
  unfold feedbackPoly eqX eqU eqARationalDeriv
  have hdenX' : 1 + tauR * (use * (1 + tauF * m) / (1 + tauF * use * m)) * m ≠ 0 := by
    simpa [eqU] using hdenX
  field_simp [ne_of_gt hta, ne_of_gt htR, ne_of_gt htF, ne_of_gt huse, hdenU, hdenA, hdenX']
  ring

private lemma crossBlock4_row_ne_zero (gp Jcross : ℝ) {i : Fin 4} (hi : i ≠ 0) (j : Fin 4) :
    crossBlock4 gp Jcross i j = 0 := by
  fin_cases i
  · exact absurd rfl hi
  · fin_cases j <;> simp [crossBlock4]
  · fin_cases j <;> simp [crossBlock4]
  · fin_cases j <;> simp [crossBlock4]

/-! ### Theorem 2: Exact 4D and 8D Coupled E-I Jacobian Spectrum -/

theorem solution_four_dim_and_eight_dim_jacobian_spectrum :
    StatementFourDimAndEightDimJacobianSpectrum := by
  have hdet4 : ∀ Jself gp tauA tauR tauF use m X U lam : ℝ, use ≠ 0 →
      (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - jac4 Jself gp tauA tauR tauF use m X U).det =
        charPoly4 Jself gp tauA tauR tauF use m X U lam := det_jac4_char
  have hdet8 : ∀ JEE JEI JIE JII gpE gpI taE tRE tFE useE mE XE UE
      taI tRI tFI useI mI XI UI lam : ℝ, useE ≠ 0 → useI ≠ 0 →
      (lam • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ) -
          jac8 JEE JEI JIE JII gpE gpI taE tRE tFE useE mE XE UE taI tRI tFI useI mI XI UI).det =
        charPoly4 JEE gpE taE tRE tFE useE mE XE UE lam *
          charPoly4 JII gpI taI tRI tFI useI mI XI UI lam -
        gpE * gpI * JEI * JIE *
          feedbackPoly tRE tFE useE mE XE UE lam *
          feedbackPoly tRI tFI useI mI XI UI lam := by
    intro JEE JEI JIE JII gpE gpI taE tRE tFE useE mE XE UE taI tRI tFI useI mI XI UI lam
      huseE huseI
    let ME : Matrix (Fin 4) (Fin 4) ℝ := lam • 1 - jac4 JEE gpE taE tRE tFE useE mE XE UE
    let MI : Matrix (Fin 4) (Fin 4) ℝ := lam • 1 - jac4 JII gpI taI tRI tFI useI mI XI UI
    let M : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
      Matrix.fromBlocks ME (-crossBlock4 gpE JEI) (-crossBlock4 gpI JIE) MI
    have hMeq : lam • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ) -
        jac8 JEE JEI JIE JII gpE gpI taE tRE tFE useE mE XE UE taI tRI tFI useI mI XI UI = M := by
      ext i j
      cases i <;> cases j <;>
        simp [M, ME, MI, jac8, Matrix.fromBlocks, Matrix.one_apply]
    rw [hMeq]
    let rE1 : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim (ME 0) 0
    let rE2 : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim 0 (-(crossBlock4 gpE JEI) 0)
    have hrowE : M (Sum.inl 0) = rE1 + rE2 := by
      ext j
      cases j <;> simp [M, rE1, rE2, Matrix.fromBlocks]
    have hsplit1 : M.det = (M.updateRow (Sum.inl 0) rE1).det +
        (M.updateRow (Sum.inl 0) rE2).det := by
      conv_lhs => rw [← Matrix.updateRow_eq_self M (Sum.inl 0), hrowE]
      exact Matrix.det_updateRow_add M (Sum.inl 0) rE1 rE2
    have hM1_eq : M.updateRow (Sum.inl 0) rE1 =
        Matrix.fromBlocks ME 0 (-crossBlock4 gpI JIE) MI := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · by_cases hi : i = 0
        · subst hi; simp [M, rE1, Matrix.updateRow_apply, Matrix.fromBlocks]
        · simp [M, Matrix.updateRow_apply, hi, Matrix.fromBlocks]
      · by_cases hi : i = 0
        · subst hi; simp [M, rE1, Matrix.updateRow_apply, Matrix.fromBlocks]
        · simp [M, Matrix.updateRow_apply, hi, Matrix.fromBlocks, crossBlock4_row_ne_zero gpE JEI hi]
      · simp [M, Matrix.updateRow_apply, Matrix.fromBlocks]
      · simp [M, Matrix.updateRow_apply, Matrix.fromBlocks]
    have hdet1 : (M.updateRow (Sum.inl 0) rE1).det =
        charPoly4 JEE gpE taE tRE tFE useE mE XE UE lam *
        charPoly4 JII gpI taI tRI tFI useI mI XI UI lam := by
      rw [hM1_eq, Matrix.det_fromBlocks_zero₁₂]
      rw [hdet4 JEE gpE taE tRE tFE useE mE XE UE lam huseE,
          hdet4 JII gpI taI tRI tFI useI mI XI UI lam huseI]
    let M2 := M.updateRow (Sum.inl 0) rE2
    let rI1 : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim 0 (MI 0)
    let rI2 : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim (-(crossBlock4 gpI JIE) 0) 0
    have hrowI : M2 (Sum.inr 0) = rI1 + rI2 := by
      ext j
      cases j <;> simp [M2, M, rI1, rI2, Matrix.updateRow_apply, Matrix.fromBlocks]
    have hsplit2 : M2.det = (M2.updateRow (Sum.inr 0) rI1).det +
        (M2.updateRow (Sum.inr 0) rI2).det := by
      conv_lhs => rw [← Matrix.updateRow_eq_self M2 (Sum.inr 0), hrowI]
      exact Matrix.det_updateRow_add M2 (Sum.inr 0) rI1 rI2
    have hdet21 : (M2.updateRow (Sum.inr 0) rI1).det = 0 := by
      let ME0 : Matrix (Fin 4) (Fin 4) ℝ := ME.updateRow 0 0
      have hM21_eq : M2.updateRow (Sum.inr 0) rI1 =
          Matrix.fromBlocks ME0 (-crossBlock4 gpE JEI) 0 MI := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · by_cases hi : i = 0
          · subst hi; simp [M2, M, ME0, rE2, Matrix.updateRow_apply, Matrix.fromBlocks]
          · simp [M2, M, ME0, Matrix.updateRow_apply, hi, Matrix.fromBlocks]
        · by_cases hi : i = 0
          · subst hi; simp [M2, M, rE2, Matrix.updateRow_apply, Matrix.fromBlocks]
          · simp [M2, M, Matrix.updateRow_apply, hi, Matrix.fromBlocks]
        · by_cases hi : i = 0
          · subst hi; simp [M2, M, rI1, Matrix.updateRow_apply, Matrix.fromBlocks]
          · simp [M2, M, Matrix.updateRow_apply, hi, Matrix.fromBlocks,
              crossBlock4_row_ne_zero gpI JIE hi]
        · by_cases hi : i = 0
          · subst hi; simp [M2, M, rI1, Matrix.updateRow_apply, Matrix.fromBlocks]
          · simp [M2, M, Matrix.updateRow_apply, hi, Matrix.fromBlocks]
      rw [hM21_eq, Matrix.det_fromBlocks_zero₂₁]
      have hME0 : ME0.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 (by intro j; simp [ME0])
      rw [hME0, zero_mul]
    have hdet22 : (M2.updateRow (Sum.inr 0) rI2).det =
        -(gpE * gpI * JEI * JIE *
          feedbackPoly tRE tFE useE mE XE UE lam *
          feedbackPoly tRI tFI useI mI XI UI lam) := by
      let M22 := M2.updateRow (Sum.inr 0) rI2
      let σ : Equiv.Perm (Fin 4 ⊕ Fin 4) := Equiv.swap (Sum.inl 0) (Sum.inr 0)
      have hperm : (M22.submatrix σ id).det = (Equiv.Perm.sign σ : ℝ) * M22.det :=
        Matrix.det_permute σ M22
      have hsign : (Equiv.Perm.sign σ : ℝ) = -1 := by
        simp [σ]
      let NE : Matrix (Fin 4) (Fin 4) ℝ :=
        (lam • 1 - jac4 0 gpE taE tRE tFE useE mE XE UE).updateRow 0 ![0, -(gpI * JIE), 0, 0]
      let NI : Matrix (Fin 4) (Fin 4) ℝ :=
        (lam • 1 - jac4 0 gpI taI tRI tFI useI mI XI UI).updateRow 0 ![0, -(gpE * JEI), 0, 0]
      have hswap_eq : M22.submatrix σ id = Matrix.fromBlocks NE 0 0 NI := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · by_cases hi : i = 0
          · subst hi
            fin_cases j <;>
              simp [M22, M2, M, NE, σ, rI2, Matrix.updateRow_apply, Matrix.fromBlocks, crossBlock4]
          · simp [M22, M2, M, ME, NE, σ, Equiv.swap_apply_of_ne_of_ne, hi,
              Matrix.updateRow_apply, Matrix.fromBlocks]
            fin_cases i
            · exact absurd rfl hi
            · fin_cases j <;> simp [jac4]
            · fin_cases j <;> simp [jac4]
            · fin_cases j <;> simp [jac4]
        · by_cases hi : i = 0
          · subst hi
            simp [M22, M2, M, σ, rI2, Matrix.updateRow_apply, Matrix.fromBlocks]
          · simp [M22, M2, M, σ, Equiv.swap_apply_of_ne_of_ne, hi,
              Matrix.updateRow_apply, Matrix.fromBlocks, crossBlock4_row_ne_zero gpE JEI hi]
        · by_cases hi : i = 0
          · subst hi
            simp [M22, M2, M, σ, rE2, Matrix.updateRow_apply, Matrix.fromBlocks]
          · simp [M22, M2, M, σ, Equiv.swap_apply_of_ne_of_ne, hi,
              Matrix.updateRow_apply, Matrix.fromBlocks, crossBlock4_row_ne_zero gpI JIE hi]
        · by_cases hi : i = 0
          · subst hi
            fin_cases j <;>
              simp [M22, M2, M, NI, σ, rE2, Matrix.updateRow_apply, Matrix.fromBlocks, crossBlock4]
          · simp [M22, M2, M, MI, NI, σ, Equiv.swap_apply_of_ne_of_ne, hi,
              Matrix.updateRow_apply, Matrix.fromBlocks]
            fin_cases i
            · exact absurd rfl hi
            · fin_cases j <;> simp [jac4]
            · fin_cases j <;> simp [jac4]
            · fin_cases j <;> simp [jac4]
      rw [hswap_eq, hsign, Matrix.det_fromBlocks_zero₁₂] at hperm
      have hNE : NE.det = -(gpI * JIE) * feedbackPoly tRE tFE useE mE XE UE lam :=
        det_jac4_row0_replace gpE taE tRE tFE useE mE XE UE lam (-(gpI * JIE)) huseE
      have hNI : NI.det = -(gpE * JEI) * feedbackPoly tRI tFI useI mI XI UI lam :=
        det_jac4_row0_replace gpI taI tRI tFI useI mI XI UI lam (-(gpE * JEI)) huseI
      rw [hNE, hNI] at hperm
      linarith
    rw [hsplit1, hdet1, hsplit2, hdet21, hdet22]
    ring
  refine ⟨?_, ?_, hdet8, ?_, ?_⟩
  · intro Jself gp tauA tauR tauF use m X U lam huse
    refine ⟨hdet4 Jself gp tauA tauR tauF use m X U lam huse, ?_⟩
    have h0 := hdet4 Jself gp tauA tauR tauF use m X U 0 huse
    have hneg : ((0 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
        jac4 Jself gp tauA tauR tauF use m X U).det =
        (jac4 Jself gp tauA tauR tauF use m X U).det := by
      simp [Matrix.det_neg]
      norm_num
    rw [hneg] at h0
    rw [h0]
    unfold charPoly4 feedbackPoly
    ring
  · intro Jself gp tauA tauR tauF use m hta htR htF huse hm
    dsimp only
    have h1 := hdet4 Jself gp tauA tauR tauF use m (eqX tauR tauF use m) (eqU tauF use m) 1
      (ne_of_gt huse)
    rw [one_smul] at h1
    have hfb := feedbackPoly_at_one_eq hta htR htF huse hm
    have hformula : ((1 : Matrix (Fin 4) (Fin 4) ℝ) -
        jac4 Jself gp tauA tauR tauF use m (eqX tauR tauF use m) (eqU tauF use m)).det =
        (1 / tauA) * (1 / tauR + m * eqU tauF use m) * (1 / tauF + use * m) *
          (1 - gp * Jself * eqARationalDeriv tauA tauR tauF use m) := by
      rw [h1]
      unfold charPoly4
      rw [hfb]
      ring
    refine ⟨hformula, ?_⟩
    intro hgp hJ
    rw [hformula]
    have hUpos : 0 < eqU tauF use m := by unfold eqU; positivity
    have hdA : 0 < eqARationalDeriv tauA tauR tauF use m :=
      eqARationalDeriv_pos hta htR htF huse hm
    have hgdA : 0 < gp * eqARationalDeriv tauA tauR tauF use m := mul_pos hgp hdA
    have hfac : 0 < 1 - gp * Jself * eqARationalDeriv tauA tauR tauF use m := by
      have : gp * Jself * eqARationalDeriv tauA tauR tauF use m =
          Jself * (gp * eqARationalDeriv tauA tauR tauF use m) := by ring
      nlinarith
    positivity
  · intro JEE JEI JIE JII gpE gpI taE tRE tFE useE mE XE UE taI tRI tFI useI mI XI UI lam
      huseE huseI hor
    rw [hdet8 JEE JEI JIE JII gpE gpI taE tRE tFE useE mE XE UE taI tRI tFI useI mI XI UI lam
      huseE huseI]
    rcases hor with rfl | rfl <;> ring
  · intro JEE JEI JIE JII gpE gpI taE tRE tFE useE mE taI tRI tFI useI mI
      hgpE hgpI htaE htRE htFE huseE hmE htaI htRI htFI huseI hmI hJEI hJIE hJII hfoldE
    dsimp only
    have h8 := hdet8 JEE JEI JIE JII gpE gpI taE tRE tFE useE mE
      (eqX tRE tFE useE mE) (eqU tFE useE mE)
      taI tRI tFI useI mI (eqX tRI tFI useI mI) (eqU tFI useI mI) 1
      (ne_of_gt huseE) (ne_of_gt huseI)
    rw [one_smul] at h8
    rw [h8]
    have hfbE := feedbackPoly_at_one_eq htaE htRE htFE huseE hmE
    have hfbI := feedbackPoly_at_one_eq htaI htRI htFI huseI hmI
    have hUE : 0 < eqU tFE useE mE := by unfold eqU; positivity
    have hUI : 0 < eqU tFI useI mI := by unfold eqU; positivity
    have hdAE : 0 < eqARationalDeriv taE tRE tFE useE mE :=
      eqARationalDeriv_pos htaE htRE htFE huseE hmE
    have hdAI : 0 < eqARationalDeriv taI tRI tFI useI mI :=
      eqARationalDeriv_pos htaI htRI htFI huseI hmI
    have hPE_pos : 0 < feedbackPoly tRE tFE useE mE (eqX tRE tFE useE mE) (eqU tFE useE mE) 1 := by
      rw [hfbE]; positivity
    have hPI_pos : 0 < feedbackPoly tRI tFI useI mI (eqX tRI tFI useI mI) (eqU tFI useI mI) 1 := by
      rw [hfbI]; positivity
    have hCE_nn : 0 ≤ charPoly4 JEE gpE taE tRE tFE useE mE
        (eqX tRE tFE useE mE) (eqU tFE useE mE) 1 := by
      unfold charPoly4
      rw [hfbE]
      have hrew : 1 * (1 - (1 - 1 / taE)) * (1 - (1 - 1 / tRE - mE * eqU tFE useE mE)) *
          (1 - (1 - 1 / tFE - useE * mE)) -
          gpE * JEE * ((1 / taE) * (1 / tRE + mE * eqU tFE useE mE) * (1 / tFE + useE * mE) *
            eqARationalDeriv taE tRE tFE useE mE) =
          (1 / taE) * (1 / tRE + mE * eqU tFE useE mE) * (1 / tFE + useE * mE) *
            (1 - gpE * JEE * eqARationalDeriv taE tRE tFE useE mE) := by ring
      rw [hrew]
      have h1 : 0 ≤ 1 - gpE * JEE * eqARationalDeriv taE tRE tFE useE mE := by linarith
      positivity
    have hCI_nn : 0 ≤ charPoly4 JII gpI taI tRI tFI useI mI
        (eqX tRI tFI useI mI) (eqU tFI useI mI) 1 := by
      unfold charPoly4
      rw [hfbI]
      have hrew : 1 * (1 - (1 - 1 / taI)) * (1 - (1 - 1 / tRI - mI * eqU tFI useI mI)) *
          (1 - (1 - 1 / tFI - useI * mI)) -
          gpI * JII * ((1 / taI) * (1 / tRI + mI * eqU tFI useI mI) * (1 / tFI + useI * mI) *
            eqARationalDeriv taI tRI tFI useI mI) =
          (1 / taI) * (1 / tRI + mI * eqU tFI useI mI) * (1 / tFI + useI * mI) *
            (1 - gpI * JII * eqARationalDeriv taI tRI tFI useI mI) := by ring
      rw [hrew]
      have hgdI : 0 < gpI * eqARationalDeriv taI tRI tFI useI mI := mul_pos hgpI hdAI
      have h1 : 0 ≤ 1 - gpI * JII * eqARationalDeriv taI tRI tFI useI mI := by
        have : gpI * JII * eqARationalDeriv taI tRI tFI useI mI =
            JII * (gpI * eqARationalDeriv taI tRI tFI useI mI) := by ring
        nlinarith
      positivity
    have hcross : 0 < -(gpE * gpI * JEI * JIE *
        feedbackPoly tRE tFE useE mE (eqX tRE tFE useE mE) (eqU tFE useE mE) 1 *
        feedbackPoly tRI tFI useI mI (eqX tRI tFI useI mI) (eqU tFI useI mI) 1) := by
      have hneg : 0 < -JEI := by linarith
      have hrew : -(gpE * gpI * JEI * JIE *
          feedbackPoly tRE tFE useE mE (eqX tRE tFE useE mE) (eqU tFE useE mE) 1 *
          feedbackPoly tRI tFI useI mI (eqX tRI tFI useI mI) (eqU tFI useI mI) 1) =
          gpE * gpI * (-JEI) * JIE *
            feedbackPoly tRE tFE useE mE (eqX tRE tFE useE mE) (eqU tFE useE mE) 1 *
            feedbackPoly tRI tFI useI mI (eqX tRI tFI useI mI) (eqU tFI useI mI) 1 := by ring
      rw [hrew]
      positivity
    nlinarith [mul_nonneg hCE_nn hCI_nn]

/-! ### Theorem 3: Static-Synapse Dichotomy and Fast Inhibitory OSI Period Band -/

theorem solution_static_synapse_dichotomy_and_fast_osi_period :
    StatementStaticSynapseDichotomyAndFastOSIPeriod := by
  have hdet2 : ∀ Jself gp tauA lam : ℝ,
      (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - jacStatic Jself gp tauA).det =
        lam ^ 2 - (1 - 1 / tauA) * lam - gp * Jself := by
    intro Jself gp tauA lam
    rw [Matrix.det_fin_two]
    simp [jacStatic]
    ring
  refine ⟨hdet2, ?_, ?_, ?_⟩
  · intro Jself gp tauA hgp hJ hta
    refine ⟨by positivity, ?_, ?_⟩
    · intro z hz
      have hre := congrArg Complex.re hz
      have him := congrArg Complex.im hz
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
        sq] at hre him
      by_contra hne
      have hzr : 2 * z.re = 1 - 1 / tauA := by
        have hfac : z.im * (2 * z.re - (1 - 1 / tauA)) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact absurd h0 hne
        · linarith
      have hpos : 0 < z.im ^ 2 + ((1 - 1 / tauA) ^ 2 / 4 + gp * Jself) := by positivity
      have hzero : z.im ^ 2 + ((1 - 1 / tauA) ^ 2 / 4 + gp * Jself) = 0 := by
        nlinarith [hzr, hre]
      linarith
    · intro _
      have h1 := hdet2 Jself gp tauA 1
      rw [one_smul] at h1
      rw [h1]
      have hrew : (1 : ℝ) ^ 2 - (1 - 1 / tauA) * 1 - gp * Jself =
          (1 - gp * Jself * tauA) / tauA := by
        field_simp [ne_of_gt hta]
        ring
      rw [hrew, div_eq_zero_iff]
      constructor
      · rintro (h | h)
        · linarith
        · exact absurd h (ne_of_gt hta)
      · intro h
        left
        linarith
  · intro Jself gp tauA hgp hJ hta1
    have hta0 : 0 < tauA := by linarith
    have hinv_le : 1 / tauA ≤ 1 := (div_le_one hta0).mpr hta1
    have hinv_pos : 0 < 1 / tauA := by positivity
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hdet2 Jself gp tauA 1
      rw [one_smul] at h1
      rw [h1]
      nlinarith
    · have hneg := hdet2 Jself gp tauA (-1)
      rw [hneg]
      nlinarith
    · intro hcrit
      dsimp only
      set x := (1 - 1 / tauA) / 2
      have hx0 : 0 ≤ x := by dsimp [x]; linarith
      have hx_lt : x < 1 / 2 := by dsimp [x]; linarith
      have hx_neg1 : -1 ≤ x := by linarith
      have hx_le1 : x ≤ 1 := by linarith
      set theta := Real.arccos x
      have hcos : Real.cos theta = x := Real.cos_arccos hx_neg1 hx_le1
      have hcs := Real.sin_sq_add_cos_sq theta
      have hroot : (Complex.mk (Real.cos theta) (Real.sin theta)) ^ 2 -
          ((1 - 1 / tauA : ℝ) : ℂ) * Complex.mk (Real.cos theta) (Real.sin theta) -
          ((gp * Jself : ℝ) : ℂ) = 0 := by
        apply Complex.ext
        · simp only [sq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_re]
          have h2x : 1 - 1 / tauA = 2 * x := by dsimp [x]; ring
          rw [h2x, hcos]
          nlinarith [hcs, hcrit]
        · simp only [sq, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_im]
          have h2x : 1 - 1 / tauA = 2 * x := by dsimp [x]; ring
          rw [h2x, hcos]
          ring
      have hnorm : ‖Complex.mk (Real.cos theta) (Real.sin theta)‖ = 1 := by
        have hsq : ‖Complex.mk (Real.cos theta) (Real.sin theta)‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          dsimp only
          nlinarith [hcs]
        nlinarith [norm_nonneg (Complex.mk (Real.cos theta) (Real.sin theta))]
      have harccos_half : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
        rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
      have hlt_pi3 : Real.pi / 3 < theta := by
        rw [← harccos_half]
        exact Real.arccos_lt_arccos hx_neg1 hx_lt (by norm_num)
      have hle_pi2 : theta ≤ Real.pi / 2 := by
        rw [← Real.arccos_zero]
        exact Real.arccos_le_arccos hx0
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hth_pos : 0 < theta := by linarith
      refine ⟨hroot, hnorm, hlt_pi3, hle_pi2, ?_, ?_⟩
      · unfold staticOSIPeriod
        rw [le_div_iff₀ hth_pos]
        linarith
      · unfold staticOSIPeriod
        rw [div_lt_iff₀ hth_pos]
        linarith
  · intro ta1 ta2 hta1 hlt
    have hta1_pos : 0 < ta1 := by linarith
    have hta2_pos : 0 < ta2 := by linarith
    have hinv_lt : 1 / ta2 < 1 / ta1 := one_div_lt_one_div_of_lt hta1_pos hlt
    have hx1_ge : -1 ≤ (1 - 1 / ta1) / 2 := by
      have : 1 / ta1 ≤ 1 := (div_le_one hta1_pos).mpr hta1
      linarith
    have hx2_le : (1 - 1 / ta2) / 2 ≤ 1 := by
      have : 0 < 1 / ta2 := by positivity
      linarith
    have hth_lt : Real.arccos ((1 - 1 / ta2) / 2) < Real.arccos ((1 - 1 / ta1) / 2) :=
      Real.arccos_lt_arccos hx1_ge (by linarith) hx2_le
    have hth2_pos : 0 < Real.arccos ((1 - 1 / ta2) / 2) := by
      have hx2_lt : (1 - 1 / ta2) / 2 < 1 := by
        have : 0 < 1 / ta2 := by positivity
        linarith
      have hgt : Real.arccos 1 < Real.arccos ((1 - 1 / ta2) / 2) :=
        Real.arccos_lt_arccos (by linarith) hx2_lt (le_refl 1)
      simpa [Real.arccos_one] using hgt
    unfold staticOSIPeriod
    exact div_lt_div_of_pos_left (by positivity : 0 < 2 * Real.pi) hth2_pos hth_lt

/-! ### Theorem 4: Verbatim Audit of Section 2.3 Mean-Field Derivation Errata -/

theorem solution_mean_field_closure_and_finite_n_errata_audit :
    StatementMeanFieldClosureAndFiniteNErrataAudit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro tauR tauF use x0 u0 m
    dsimp only
    have h1 : bernoulliExpect m (0 * bernoulliExpect m (stochUNext tauF use u0 0) (stochUNext tauF use u0 1))
        (1 * bernoulliExpect m (stochUNext tauF use u0 0) (stochUNext tauF use u0 1)) =
        m * bernoulliExpect m (stochUNext tauF use u0 0) (stochUNext tauF use u0 1) := by
      unfold bernoulliExpect; ring
    have h2 : bernoulliExpect m
          (stochXNext tauR x0 u0 0 * stochUNext tauF use u0 0)
          (stochXNext tauR x0 u0 1 * stochUNext tauF use u0 1) -
        bernoulliExpect m (stochXNext tauR x0 u0 0) (stochXNext tauR x0 u0 1) *
        bernoulliExpect m (stochUNext tauF use u0 0) (stochUNext tauF use u0 1) =
        -(use * x0 * u0 * (1 - u0) * m * (1 - m)) := by
      unfold bernoulliExpect stochXNext stochUNext
      ring
    have h3 : bernoulliExpect m
          (0 * bernoulliExpect m (stochXNext tauR x0 u0 0 * stochUNext tauF use u0 0)
              (stochXNext tauR x0 u0 1 * stochUNext tauF use u0 1))
          (1 * bernoulliExpect m (stochXNext tauR x0 u0 0 * stochUNext tauF use u0 0)
              (stochXNext tauR x0 u0 1 * stochUNext tauF use u0 1)) -
        m * bernoulliExpect m (stochXNext tauR x0 u0 0) (stochXNext tauR x0 u0 1) *
        bernoulliExpect m (stochUNext tauF use u0 0) (stochUNext tauF use u0 1) =
        -(use * x0 * u0 * (1 - u0) * m ^ 2 * (1 - m)) := by
      unfold bernoulliExpect stochXNext stochUNext
      ring
    refine ⟨h1, h2, h3, ?_⟩
    intro huse hx0 hu0 hu1 hm0 hm1
    have hp1 : 0 < use * x0 * u0 * (1 - u0) * m * (1 - m) := by
      have : 0 < 1 - u0 := by linarith
      have : 0 < 1 - m := by linarith
      positivity
    have hp2 : 0 < use * x0 * u0 * (1 - u0) * m ^ 2 * (1 - m) := by
      have : 0 < 1 - u0 := by linarith
      have : 0 < 1 - m := by linarith
      positivity
    constructor <;> linarith
  · unfold bernoulliExpect stochXNext stochUNext
    norm_num
  · intro N i J0 A0 hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [Nat.cast_sub hN1, Nat.cast_one]
    constructor
    · unfold recurrentInputPrinted
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      field_simp [hNne]
      ring
    · intro hN2
      have hNm1 : (N : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      unfold recurrentInputCorrected
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      field_simp [hNm1]
  · intro beta h0 delta hbeta hdelta
    set E := Real.exp (-(2 * beta * h0))
    set D := Real.exp (-(2 * beta * delta))
    have hE_pos : 0 < E := Real.exp_pos _
    have hD_pos : 0 < D := Real.exp_pos _
    have hD_lt1 : D < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hplus : firingProb beta (h0 + delta) = (1 + E * D)⁻¹ := by
      rw [firingProb_eq_inv_one_add_exp]
      congr 2
      dsimp [E, D]
      rw [← Real.exp_add]
      congr 1; ring
    have hminus : firingProb beta (h0 - delta) = (1 + E / D)⁻¹ := by
      rw [firingProb_eq_inv_one_add_exp]
      congr 2
      dsimp [E, D]
      rw [← Real.exp_sub]
      congr 1; ring
    have hcenter : firingProb beta h0 = (1 + E)⁻¹ := firingProb_eq_inv_one_add_exp beta h0
    have hgap : (firingProb beta (h0 + delta) + firingProb beta (h0 - delta)) / 2 -
        firingProb beta h0 =
        E * (E - 1) * (1 - D) ^ 2 / (2 * (1 + E * D) * (D + E) * (1 + E)) := by
      rw [hplus, hminus, hcenter]
      have hd1 : 1 + E * D ≠ 0 := by positivity
      have hd2 : 1 + E / D ≠ 0 := by positivity
      have hd3 : D + E ≠ 0 := by positivity
      have hd4 : 1 + E ≠ 0 := by positivity
      field_simp [ne_of_gt hD_pos, hd1, hd2, hd3, hd4]
      ring
    have h1mD : 0 < (1 - D) ^ 2 := sq_pos_of_pos (by linarith)
    have hden : 0 < 2 * (1 + E * D) * (D + E) * (1 + E) := by positivity
    constructor
    · intro hh0
      have hEgt1 : 1 < E := Real.one_lt_exp_iff.mpr (by nlinarith)
      have hnum : 0 < E * (E - 1) * (1 - D) ^ 2 := mul_pos (mul_pos hE_pos (by linarith)) h1mD
      have hpos : 0 < E * (E - 1) * (1 - D) ^ 2 / (2 * (1 + E * D) * (D + E) * (1 + E)) :=
        div_pos hnum hden
      linarith
    · intro hh0
      have hElt1 : E < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hnum : E * (E - 1) * (1 - D) ^ 2 < 0 := by
        have h1 : 0 < E * (1 - E) * (1 - D) ^ 2 := mul_pos (mul_pos hE_pos (by linarith)) h1mD
        linarith
      have hneg : E * (E - 1) * (1 - D) ^ 2 / (2 * (1 + E * D) * (D + E) * (1 + E)) < 0 :=
        div_neg_of_neg_of_pos hnum hden
      linarith

/-! ### Helper lemmas for Quartic Routh-Hurwitz, Quartic Schur-Cohn & Bernstein Positivity -/

private lemma quartic_routh_hurwitz {a4 a3 a2 a1 a0 : ℝ}
    (hRH : IsQuarticHurwitz a4 a3 a2 a1 a0) {w : ℂ} (hw : 0 ≤ w.re) :
    quarticEval a4 a3 a2 a1 a0 w ≠ 0 := by
  rcases hRH with ⟨ha4, ha3, ha2, ha1, ha0, hH2, hH3⟩
  intro hzero
  set x := w.re
  set y := w.im
  have hre : a4 * x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 -
      (6 * a4 * x ^ 2 + 3 * a3 * x + a2) * y ^ 2 + a4 * y ^ 4 = 0 := by
    have hr := congrArg Complex.re hzero
    simp only [quarticEval, pow_succ, pow_zero, one_mul, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hr
    dsimp only [x, y]
    linarith
  have him : y * (4 * a4 * x ^ 3 + 3 * a3 * x ^ 2 + 2 * a2 * x + a1 -
      (4 * a4 * x + a3) * y ^ 2) = 0 := by
    have hi := congrArg Complex.im hzero
    simp only [quarticEval, pow_succ, pow_zero, one_mul, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at hi
    dsimp only [x, y]
    linarith
  rcases mul_eq_zero.mp him with hy0 | hy_eq
  · rw [hy0] at hre
    have hpos : 0 < a4 * x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 := by positivity
    linarith
  · set H2 := a3 * a2 - a4 * a1
    set H3 := a3 * a2 * a1 - a4 * a1 ^ 2 - a3 ^ 2 * a0
    have hH2_pos : 0 < H2 := by dsimp [H2]; linarith
    have hH3_pos : 0 < H3 := by dsimp [H3]; linarith
    have hlin : (4 * a4 * x + a3) * y ^ 2 =
        4 * a4 * x ^ 3 + 3 * a3 * x ^ 2 + 2 * a2 * x + a1 := by linarith
    have hid :
        -a3 ^ 2 * (4 * a4 * x + a3) ^ 2 *
          (a4 * x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 -
            (6 * a4 * x ^ 2 + 3 * a3 * x + a2) * y ^ 2 + a4 * y ^ 4) +
        a3 ^ 2 * (a4 * (4 * a4 * x + a3) * y ^ 2 +
            (a4 * (4 * a4 * x ^ 3 + 3 * a3 * x ^ 2 + 2 * a2 * x + a1) -
              (4 * a4 * x + a3) * (6 * a4 * x ^ 2 + 3 * a3 * x + a2))) *
          ((4 * a4 * x + a3) * y ^ 2 - (4 * a4 * x ^ 3 + 3 * a3 * x ^ 2 + 2 * a2 * x + a1)) =
        64 * a3 ^ 2 * a4 ^ 3 * x ^ 6 +
        96 * a3 ^ 3 * a4 ^ 2 * x ^ 5 +
        (32 * H2 * a3 * a4 ^ 2 + 32 * a1 * a3 * a4 ^ 3 + 48 * a3 ^ 4 * a4) * x ^ 4 +
        (32 * H2 * a3 ^ 2 * a4 + 32 * a1 * a3 ^ 2 * a4 ^ 2 + 8 * a3 ^ 5) * x ^ 3 +
        (4 * a4 * (H2 - a1 * a4) ^ 2 + 8 * H2 * a3 ^ 3 + 16 * H3 * a4 ^ 2 +
          12 * a1 * a3 ^ 3 * a4) * x ^ 2 +
        (2 * a3 * (H2 - a1 * a4) ^ 2 + 8 * H3 * a3 * a4 + 2 * a1 * a3 ^ 4) * x +
        H3 * a3 ^ 2 := by
      dsimp only [H2, H3]
      ring
    have hlhs0 :
        -a3 ^ 2 * (4 * a4 * x + a3) ^ 2 *
          (a4 * x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 -
            (6 * a4 * x ^ 2 + 3 * a3 * x + a2) * y ^ 2 + a4 * y ^ 4) +
        a3 ^ 2 * (a4 * (4 * a4 * x + a3) * y ^ 2 +
            (a4 * (4 * a4 * x ^ 3 + 3 * a3 * x ^ 2 + 2 * a2 * x + a1) -
              (4 * a4 * x + a3) * (6 * a4 * x ^ 2 + 3 * a3 * x + a2))) *
          ((4 * a4 * x + a3) * y ^ 2 - (4 * a4 * x ^ 3 + 3 * a3 * x ^ 2 + 2 * a2 * x + a1)) = 0 := by
      rw [hre, hlin]
      ring
    have hrhs_pos :
        0 < 64 * a3 ^ 2 * a4 ^ 3 * x ^ 6 +
        96 * a3 ^ 3 * a4 ^ 2 * x ^ 5 +
        (32 * H2 * a3 * a4 ^ 2 + 32 * a1 * a3 * a4 ^ 3 + 48 * a3 ^ 4 * a4) * x ^ 4 +
        (32 * H2 * a3 ^ 2 * a4 + 32 * a1 * a3 ^ 2 * a4 ^ 2 + 8 * a3 ^ 5) * x ^ 3 +
        (4 * a4 * (H2 - a1 * a4) ^ 2 + 8 * H2 * a3 ^ 3 + 16 * H3 * a4 ^ 2 +
          12 * a1 * a3 ^ 3 * a4) * x ^ 2 +
        (2 * a3 * (H2 - a1 * a4) ^ 2 + 8 * H3 * a3 * a4 + 2 * a1 * a3 ^ 4) * x +
        H3 * a3 ^ 2 := by
      have hsq : 0 ≤ (H2 - a1 * a4) ^ 2 := sq_nonneg _
      have hc2 : 0 ≤ 4 * a4 * (H2 - a1 * a4) ^ 2 + 8 * H2 * a3 ^ 3 + 16 * H3 * a4 ^ 2 +
          12 * a1 * a3 ^ 3 * a4 := by positivity
      have hc1 : 0 ≤ 2 * a3 * (H2 - a1 * a4) ^ 2 + 8 * H3 * a3 * a4 + 2 * a1 * a3 ^ 4 := by
        positivity
      have hc0 : 0 < H3 * a3 ^ 2 := by positivity
      positivity
    linarith

private lemma quartic_schur_cohn {c3 c2 c1 c0 : ℝ}
    (hSC : IsQuarticSchur c3 c2 c1 c0) {z : ℂ} (hz : monicQuarticEval c3 c2 c1 c0 z = 0) :
    ‖z‖ < 1 := by
  by_contra hge
  push Not at hge
  by_cases hz1 : z = 1
  · subst hz1
    have ha4 : 0 < 1 + c3 + c2 + c1 + c0 := hSC.1
    have hre := congrArg Complex.re hz
    simp only [monicQuarticEval, one_pow, mul_one, Complex.add_re, Complex.one_re,
      Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  · have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    set w : ℂ := (z + 1) / (z - 1)
    have hw_re : 0 ≤ w.re := by
      dsimp only [w]
      rw [Complex.div_re]
      have hden_pos : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.mpr hsub
      have hnum : (z + 1).re * (z - 1).re + (z + 1).im * (z - 1).im = Complex.normSq z - 1 := by
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im, Complex.normSq_apply]
        ring
      have hnsq : 1 ≤ Complex.normSq z := by
        rw [← Complex.sq_norm]
        nlinarith [norm_nonneg z]
      have hcomb : (z + 1).re * (z - 1).re / Complex.normSq (z - 1) +
          (z + 1).im * (z - 1).im / Complex.normSq (z - 1) =
          (Complex.normSq z - 1) / Complex.normSq (z - 1) := by
        rw [← add_div, hnum]
      rw [hcomb]
      exact div_nonneg (by linarith) (le_of_lt hden_pos)
    have hqw : quarticEval
        (1 + c3 + c2 + c1 + c0)
        (4 + 2 * c3 - 2 * c1 - 4 * c0)
        (6 - 2 * c2 + 6 * c0)
        (4 - 2 * c3 + 2 * c1 - 4 * c0)
        (1 - c3 + c2 - c1 + c0) w = 0 := by
      have hid : quarticEval
          (1 + c3 + c2 + c1 + c0)
          (4 + 2 * c3 - 2 * c1 - 4 * c0)
          (6 - 2 * c2 + 6 * c0)
          (4 - 2 * c3 + 2 * c1 - 4 * c0)
          (1 - c3 + c2 - c1 + c0) w =
          (16 : ℂ) / (z - 1) ^ 4 * monicQuarticEval c3 c2 c1 c0 z := by
        dsimp only [w, quarticEval, monicQuarticEval]
        push_cast
        field_simp [hsub]
        ring
      rw [hid, hz, mul_zero]
    exact quartic_routh_hurwitz hSC hw_re hqw

private lemma bernstein4_pos {s t b0 b1 b2 b3 b4 : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t)
    (h0 : 0 < b0) (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < b3) (h4 : 0 < b4) :
    0 < b0 * t ^ 4 + b1 * t ^ 3 * s + b2 * t ^ 2 * s ^ 2 + b3 * t * s ^ 3 + b4 * s ^ 4 := by
  have hmid : 0 ≤ b1 * t ^ 3 * s + b2 * t ^ 2 * s ^ 2 + b3 * t * s ^ 3 := by positivity
  by_cases htp : 0 < t
  · have : 0 < b0 * t ^ 4 := by positivity
    have : 0 ≤ b4 * s ^ 4 := by positivity
    linarith
  · have hsp : 0 < s := by linarith
    have : 0 < b4 * s ^ 4 := by positivity
    have : 0 ≤ b0 * t ^ 4 := by positivity
    linarith

private lemma bernstein5_pos {s t b0 b1 b2 b3 b4 b5 : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t)
    (h0 : 0 < b0) (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < b3) (h4 : 0 < b4) (h5 : 0 < b5) :
    0 < b0 * t ^ 5 + b1 * t ^ 4 * s + b2 * t ^ 3 * s ^ 2 +
        b3 * t ^ 2 * s ^ 3 + b4 * t * s ^ 4 + b5 * s ^ 5 := by
  have hmid : 0 ≤ b1 * t ^ 4 * s + b2 * t ^ 3 * s ^ 2 +
      b3 * t ^ 2 * s ^ 3 + b4 * t * s ^ 4 := by positivity
  by_cases htp : 0 < t
  · have : 0 < b0 * t ^ 5 := by positivity
    have : 0 ≤ b5 * s ^ 5 := by positivity
    linarith
  · have hsp : 0 < s := by linarith
    have : 0 < b5 * s ^ 5 := by positivity
    have : 0 ≤ b0 * t ^ 5 := by positivity
    linarith

private lemma fpJac4_complex_det_eq (p : SubnetworkParams) (m : ℝ) (huse : p.use ≠ 0) (z : ℂ) :
    let gp := 2 * p.beta * m * (1 - m)
    let U := eqU p.tauF p.use m
    let X := eqX p.tauR p.tauF p.use m
    let aA := 1 - 1 / p.tauA
    let aX := 1 - 1 / p.tauR - m * U
    let aU := 1 - 1 / p.tauF - p.use * m
    let rR := 1 - 1 / p.tauR
    let rF := 1 - 1 / p.tauF
    let k := gp * p.Jself * (X / p.use)
    let c3 := -(aA + aX + aU)
    let c2 := aA * aX + aA * aU + aX * aU - k * U
    let c1 := -(aA * aX * aU) - k * (p.use * m - U * (rR + rF))
    let c0 := -(k * rR * (U * rF - p.use * m))
    (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (fpJac4 p m).map Complex.ofReal).det =
      monicQuarticEval c3 c2 c1 c0 z := by
  dsimp only
  rw [det_fin4_expand]
  simp [fpJac4, jac4, monicQuarticEval]
  have huseC : (p.use : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huse
  field_simp [huseC]
  ring

private lemma eqU_paper_inh {m : ℝ} (hm : 0 ≤ m) :
    eqU 6 (1 / 10) m = (1 + 6 * m) / (2 * (3 * m + 5)) := by
  unfold eqU
  have hd1 : (1 + 6 * (1 / 10 : ℝ) * m) ≠ 0 := by linarith
  have hd2 : (3 * m + 5 : ℝ) ≠ 0 := by linarith
  field_simp [hd1, hd2]
  ring

private lemma eqX_paper_inh {m : ℝ} (hm : 0 ≤ m) :
    eqX 70 6 (1 / 10) m = (3 * m + 5) / (210 * m ^ 2 + 38 * m + 5) := by
  unfold eqX
  rw [eqU_paper_inh hm]
  have hd1 : (3 * m + 5 : ℝ) ≠ 0 := by linarith
  have hd2 : (210 * m ^ 2 + 38 * m + 5 : ℝ) ≠ 0 := by positivity
  have hd3 : 1 + 70 * ((1 + 6 * m) / (2 * (3 * m + 5))) * m ≠ 0 := by
    have : 0 ≤ 70 * ((1 + 6 * m) / (2 * (3 * m + 5))) * m := by positivity
    linarith
  field_simp [hd1, hd2, hd3]
  ring

private lemma schur_inh_printed_coeffs {m : ℝ} (hm : 0 ≤ m) :
    let U := (1 + 6 * m) / (2 * (3 * m + 5))
    let X := (3 * m + 5) / (210 * m ^ 2 + 38 * m + 5)
    let aA : ℝ := 1 - 1 / (25 / 2)
    let aX : ℝ := 1 - 1 / 70 - m * U
    let aU : ℝ := 1 - 1 / 6 - (1 / 10) * m
    let k : ℝ := 2 * (5 / 4) * m * (1 - m) * (-10) * (X / (1 / 10))
    let c3 := -(aA + aX + aU)
    let c2 := aA * aX + aA * aU + aX * aU - k * U
    let c1 := -(aA * aX * aU) - k * ((1 / 10) * m - U * ((1 - 1 / 70) + (1 - 1 / 6)))
    let c0 := -(k * (1 - 1 / 70) * (U * (1 - 1 / 6) - (1 / 10) * m))
    c3 = (3465 * m ^ 2 - 7578 * m - 14380) / (1050 * (3 * m + 5)) ∧
    c2 = (661500 * m ^ 5 - 36253980 * m ^ 4 - 9508644 * m ^ 3 +
          66209788 * m ^ 2 + 11836835 * m + 654925) /
          (10500 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5)) ∧
    c1 = (-14855400 * m ^ 5 + 214611660 * m ^ 4 + 174822084 * m ^ 3 -
          345286770 * m ^ 2 - 67601225 * m - 991875) /
          (52500 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5)) ∧
    c0 = (2070 * m ^ 4 - 15870 * m ^ 3 + 10925 * m ^ 2 + 2875 * m) /
          (28 * (210 * m ^ 2 + 38 * m + 5)) := by
  have hd1 : (3 * m + 5 : ℝ) ≠ 0 := by linarith
  have hd2 : (210 * m ^ 2 + 38 * m + 5 : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp [hd1, hd2]; ring)

private lemma schur_bounds_a432 {m : ℝ} (hm_lo : (3 / 200 : ℝ) < m) (hm_hi : m < 1 / 40) :
    let d1 := 3 * m + 5
    let d2 := 210 * m ^ 2 + 38 * m + 5
    let a4 := (31950 * m ^ 4 - 99330 * m ^ 3 + 178963 * m ^ 2 + 16385 * m + 50) / (52500 * d2)
    let a3 := (-8432100 * m ^ 5 - 38504160 * m ^ 4 - 7001334 * m ^ 3 +
        65797320 * m ^ 2 + 6003475 * m + 21875) / (26250 * d1 * d2)
    let a2 := (6324750 * m ^ 5 - 5663520 * m ^ 4 - 23043231 * m ^ 3 +
        41612462 * m ^ 2 + 10792540 * m + 132575) / (5250 * d1 * d2)
    0 < a4 ∧ a4 < 1 / 500 ∧ 17 / 100 < a3 ∧ a3 < 27 / 100 ∧ 2 < a2 := by
  have hm_pos : 0 < m := by linarith
  have hd1 : (0 : ℝ) < 3 * m + 5 := by linarith
  have hd2 : (0 : ℝ) < 210 * m ^ 2 + 38 * m + 5 := by positivity
  set s := m - 3 / 200
  set t := 1 / 40 - m
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hst : 0 < s + t := by dsimp [s, t]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hnum : 0 < 31950 * m ^ 4 - 99330 * m ^ 3 + 178963 * m ^ 2 + 16385 * m + 50 := by
      have h1 : 99330 * m ^ 3 < 178963 * m ^ 2 := by nlinarith [sq_pos_of_pos hm_pos]
      nlinarith [pow_pos hm_pos 4, sq_pos_of_pos hm_pos]
    positivity
  · rw [div_lt_iff₀ (by positivity)]
    have hb := bernstein4_pos hs ht hst (by norm_num : (0 : ℝ) < 8131302281 / 32000000)
      (by norm_num : (0 : ℝ) < 1353688079 / 1600000) (by norm_num : (0 : ℝ) < 638910299 / 640000)
      (by norm_num : (0 : ℝ) < 30396143 / 64000) (by norm_num : (0 : ℝ) < 3512009 / 51200)
    have hid : (1 / 100 : ℝ) ^ 4 * (1 / 500 * (52500 * (210 * m ^ 2 + 38 * m + 5)) -
        (31950 * m ^ 4 - 99330 * m ^ 3 + 178963 * m ^ 2 + 16385 * m + 50)) =
      (8131302281 / 32000000) * t ^ 4 + (1353688079 / 1600000) * t ^ 3 * s +
      (638910299 / 640000) * t ^ 2 * s ^ 2 + (30396143 / 64000) * t * s ^ 3 +
      (3512009 / 51200) * s ^ 4 := by dsimp only [s, t]; ring
    linarith [hb, hid]
  · rw [lt_div_iff₀ (by positivity)]
    have hb := bernstein5_pos hs ht hst (by norm_num : (0 : ℝ) < 777702978877 / 3200000000)
      (by norm_num : (0 : ℝ) < 44935181896571 / 640000000) (by norm_num : (0 : ℝ) < 3640646122677 / 12800000)
      (by norm_num : (0 : ℝ) < 5560669242883 / 12800000) (by norm_num : (0 : ℝ) < 1511462240161 / 5120000)
      (by norm_num : (0 : ℝ) < 77043171471 / 1024000)
    have hid : (1 / 100 : ℝ) ^ 5 * ((-8432100 * m ^ 5 - 38504160 * m ^ 4 - 7001334 * m ^ 3 +
        65797320 * m ^ 2 + 6003475 * m + 21875) -
        (17 / 100) * (26250 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5))) =
      (777702978877 / 3200000000) * t ^ 5 + (44935181896571 / 640000000) * t ^ 4 * s +
      (3640646122677 / 12800000) * t ^ 3 * s ^ 2 + (5560669242883 / 12800000) * t ^ 2 * s ^ 3 +
      (1511462240161 / 5120000) * t * s ^ 4 + (77043171471 / 1024000) * s ^ 5 := by dsimp only [s, t]; ring
    linarith [hb, hid]
  · rw [div_lt_iff₀ (by positivity)]
    have hb := bernstein5_pos hs ht hst (by norm_num : (0 : ℝ) < 237270117521123 / 3200000000)
      (by norm_num : (0 : ℝ) < 197150438803429 / 640000000) (by norm_num : (0 : ℝ) < 6208297009323 / 12800000)
      (by norm_num : (0 : ℝ) < 4457819657117 / 12800000) (by norm_num : (0 : ℝ) < 526954419839 / 5120000)
      (by norm_num : (0 : ℝ) < 5914808529 / 1024000)
    have hid : (1 / 100 : ℝ) ^ 5 * ((27 / 100) * (26250 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5)) -
        (-8432100 * m ^ 5 - 38504160 * m ^ 4 - 7001334 * m ^ 3 +
          65797320 * m ^ 2 + 6003475 * m + 21875)) =
      (237270117521123 / 3200000000) * t ^ 5 + (197150438803429 / 640000000) * t ^ 4 * s +
      (6208297009323 / 12800000) * t ^ 3 * s ^ 2 + (4457819657117 / 12800000) * t ^ 2 * s ^ 3 +
      (526954419839 / 5120000) * t * s ^ 4 + (5914808529 / 1024000) * s ^ 5 := by dsimp only [s, t]; ring
    linarith [hb, hid]
  · rw [lt_div_iff₀ (by positivity)]
    have hb := bernstein5_pos hs ht hst (by norm_num : (0 : ℝ) < 7920736649641 / 1280000000)
      (by norm_num : (0 : ℝ) < 161224927376299 / 1280000000) (by norm_num : (0 : ℝ) < 56928253940089 / 128000000)
      (by norm_num : (0 : ℝ) < 16393340823251 / 25600000) (by norm_num : (0 : ℝ) < 858851878333 / 2048000)
      (by norm_num : (0 : ℝ) < 212949971647 / 2048000)
    have hid : (1 / 100 : ℝ) ^ 5 * ((6324750 * m ^ 5 - 5663520 * m ^ 4 - 23043231 * m ^ 3 +
        41612462 * m ^ 2 + 10792540 * m + 132575) -
        2 * (5250 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5))) =
      (7920736649641 / 1280000000) * t ^ 5 + (161224927376299 / 1280000000) * t ^ 4 * s +
      (56928253940089 / 128000000) * t ^ 3 * s ^ 2 + (16393340823251 / 25600000) * t ^ 2 * s ^ 3 +
      (858851878333 / 2048000) * t * s ^ 4 + (212949971647 / 2048000) * s ^ 5 := by dsimp only [s, t]; ring
    linarith [hb, hid]

private lemma schur_bounds_a10 {m : ℝ} (hm_lo : (3 / 200 : ℝ) < m) (hm_hi : m < 1 / 40) :
    let d1 := 3 * m + 5
    let d2 := 210 * m ^ 2 + 38 * m + 5
    let a1 := (-38142900 * m ^ 5 + 317954160 * m ^ 4 + 488613834 * m ^ 3 -
        295732320 * m ^ 2 - 70765975 * m + 5228125) / (26250 * d1 * d2)
    let a0 := (29806650 * m ^ 5 - 502126560 * m ^ 4 - 203632929 * m ^ 3 +
        1020561410 * m ^ 2 + 193717525 * m + 9174000) / (52500 * d1 * d2)
    4 < a1 ∧ a1 < 6 ∧ 8 < a0 ∧ a0 < 10 := by
  have hd1 : (0 : ℝ) < 3 * m + 5 := by linarith
  have hd2 : (0 : ℝ) < 210 * m ^ 2 + 38 * m + 5 := by positivity
  set s := m - 3 / 200
  set t := 1 / 40 - m
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hst : 0 < s + t := by dsimp [s, t]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    have hb := bernstein5_pos hs ht hst (by norm_num : (0 : ℝ) < 3603721554893873 / 3200000000)
      (by norm_num : (0 : ℝ) < 2934664922664679 / 640000000) (by norm_num : (0 : ℝ) < 90114234341673 / 12800000)
      (by norm_num : (0 : ℝ) < 62337425128367 / 12800000) (by norm_num : (0 : ℝ) < 6812380111589 / 5120000)
      (by norm_num : (0 : ℝ) < 42347776779 / 1024000)
    have hid : (1 / 100 : ℝ) ^ 5 * ((-38142900 * m ^ 5 + 317954160 * m ^ 4 + 488613834 * m ^ 3 -
        295732320 * m ^ 2 - 70765975 * m + 5228125) -
        4 * (26250 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5))) =
      (3603721554893873 / 3200000000) * t ^ 5 + (2934664922664679 / 640000000) * t ^ 4 * s +
      (90114234341673 / 12800000) * t ^ 3 * s ^ 2 + (62337425128367 / 12800000) * t ^ 2 * s ^ 3 +
      (6812380111589 / 5120000) * t * s ^ 4 + (42347776779 / 1024000) * s ^ 5 := by dsimp only [s, t]; ring
    linarith [hb, hid]
  · rw [div_lt_iff₀ (by positivity)]
    have hb := bernstein5_pos hs ht hst (by norm_num : (0 : ℝ) < 1157234855106127 / 3200000000)
      (by norm_num : (0 : ℝ) < 1907047491335321 / 640000000) (by norm_num : (0 : ℝ) < 106864628298327 / 12800000)
      (by norm_num : (0 : ℝ) < 138032352871633 / 12800000) (by norm_num : (0 : ℝ) < 33955953088411 / 5120000)
      (by norm_num : (0 : ℝ) < 1616811823221 / 1024000)
    have hid : (1 / 100 : ℝ) ^ 5 * (6 * (26250 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5)) -
        (-38142900 * m ^ 5 + 317954160 * m ^ 4 + 488613834 * m ^ 3 -
          295732320 * m ^ 2 - 70765975 * m + 5228125)) =
      (1157234855106127 / 3200000000) * t ^ 5 + (1907047491335321 / 640000000) * t ^ 4 * s +
      (106864628298327 / 12800000) * t ^ 3 * s ^ 2 + (138032352871633 / 12800000) * t ^ 2 * s ^ 3 +
      (33955953088411 / 5120000) * t * s ^ 4 + (1616811823221 / 1024000) * s ^ 5 := by dsimp only [s, t]; ring
    linarith [hb, hid]
  · rw [lt_div_iff₀ (by positivity)]
    have hb := bernstein5_pos hs ht hst (by norm_num : (0 : ℝ) < 2600227254988479 / 6400000000)
      (by norm_num : (0 : ℝ) < 4177765033025897 / 1280000000) (by norm_num : (0 : ℝ) < 46303508728923 / 5120000)
      (by norm_num : (0 : ℝ) < 297217160857761 / 25600000) (by norm_num : (0 : ℝ) < 72839288140747 / 10240000)
      (by norm_num : (0 : ℝ) < 3459536925957 / 2048000)
    have hid : (1 / 100 : ℝ) ^ 5 * ((29806650 * m ^ 5 - 502126560 * m ^ 4 - 203632929 * m ^ 3 +
        1020561410 * m ^ 2 + 193717525 * m + 9174000) -
        8 * (52500 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5))) =
      (2600227254988479 / 6400000000) * t ^ 5 + (4177765033025897 / 1280000000) * t ^ 4 * s +
      (46303508728923 / 5120000) * t ^ 3 * s ^ 2 + (297217160857761 / 25600000) * t ^ 2 * s ^ 3 +
      (72839288140747 / 10240000) * t * s ^ 4 + (3459536925957 / 2048000) * s ^ 5 := by dsimp only [s, t]; ring
    linarith [hb, hid]
  · rw [div_lt_iff₀ (by positivity)]
    have hb := bernstein5_pos hs ht hst (by norm_num : (0 : ℝ) < 16443598385011521 / 6400000000)
      (by norm_num : (0 : ℝ) < 15189084622974103 / 1280000000) (by norm_num : (0 : ℝ) < 111279581383077 / 5120000)
      (by norm_num : (0 : ℝ) < 504261951142239 / 25600000) (by norm_num : (0 : ℝ) < 90234044659253 / 10240000)
      (by norm_num : (0 : ℝ) < 3177101474043 / 2048000)
    have hid : (1 / 100 : ℝ) ^ 5 * (10 * (52500 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5)) -
        (29806650 * m ^ 5 - 502126560 * m ^ 4 - 203632929 * m ^ 3 +
          1020561410 * m ^ 2 + 193717525 * m + 9174000)) =
      (16443598385011521 / 6400000000) * t ^ 5 + (15189084622974103 / 1280000000) * t ^ 4 * s +
      (111279581383077 / 5120000) * t ^ 3 * s ^ 2 + (504261951142239 / 25600000) * t ^ 2 * s ^ 3 +
      (90234044659253 / 10240000) * t * s ^ 4 + (3177101474043 / 2048000) * s ^ 5 := by dsimp only [s, t]; ring
    linarith [hb, hid]

private lemma schur_inh_printed_bounds {m : ℝ} (hm_lo : (3 / 200 : ℝ) < m) (hm_hi : m < 1 / 40) :
    let d1 := 3 * m + 5
    let d2 := 210 * m ^ 2 + 38 * m + 5
    let a4 := (31950 * m ^ 4 - 99330 * m ^ 3 + 178963 * m ^ 2 + 16385 * m + 50) / (52500 * d2)
    let a3 := (-8432100 * m ^ 5 - 38504160 * m ^ 4 - 7001334 * m ^ 3 +
        65797320 * m ^ 2 + 6003475 * m + 21875) / (26250 * d1 * d2)
    let a2 := (6324750 * m ^ 5 - 5663520 * m ^ 4 - 23043231 * m ^ 3 +
        41612462 * m ^ 2 + 10792540 * m + 132575) / (5250 * d1 * d2)
    let a1 := (-38142900 * m ^ 5 + 317954160 * m ^ 4 + 488613834 * m ^ 3 -
        295732320 * m ^ 2 - 70765975 * m + 5228125) / (26250 * d1 * d2)
    let a0 := (29806650 * m ^ 5 - 502126560 * m ^ 4 - 203632929 * m ^ 3 +
        1020561410 * m ^ 2 + 193717525 * m + 9174000) / (52500 * d1 * d2)
    IsQuarticHurwitz a4 a3 a2 a1 a0 := by
  obtain ⟨ha4_pos, ha4_lt, ha3_gt, ha3_lt, ha2_gt⟩ := schur_bounds_a432 hm_lo hm_hi
  obtain ⟨ha1_gt, ha1_lt, ha0_gt, ha0_lt⟩ := schur_bounds_a10 hm_lo hm_hi
  dsimp only [IsQuarticHurwitz]
  refine ⟨ha4_pos, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · have h32 := mul_lt_mul ha3_gt (le_of_lt ha2_gt) (by norm_num) (by linarith)
    have h41 := mul_lt_mul ha4_lt (le_of_lt ha1_lt) (by linarith) (by norm_num)
    linarith
  · have h32 := mul_lt_mul ha3_gt (le_of_lt ha2_gt) (by norm_num) (by linarith)
    have h1 := mul_lt_mul h32 (le_of_lt ha1_gt) (by norm_num) (by linarith)
    have ha1_sq : ((-38142900 * m ^ 5 + 317954160 * m ^ 4 + 488613834 * m ^ 3 -
        295732320 * m ^ 2 - 70765975 * m + 5228125) /
        (26250 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5))) ^ 2 < 36 := by
      have := mul_lt_mul ha1_lt (le_of_lt ha1_lt) (by linarith) (by norm_num)
      linarith
    have h2 := mul_lt_mul ha4_lt (le_of_lt ha1_sq) (by positivity) (by norm_num)
    have ha3_sq : ((-8432100 * m ^ 5 - 38504160 * m ^ 4 - 7001334 * m ^ 3 +
        65797320 * m ^ 2 + 6003475 * m + 21875) /
        (26250 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5))) ^ 2 < (27 / 100 : ℝ) ^ 2 := by
      have := mul_lt_mul ha3_lt (le_of_lt ha3_lt) (by linarith) (by norm_num)
      linarith
    have h3 := mul_lt_mul ha3_sq (le_of_lt ha0_lt) (by linarith) (by norm_num)
    linarith

private lemma schur_inh_printed_fig67 {m : ℝ} (hm_lo : (3 / 200 : ℝ) < m) (hm_hi : m < 1 / 40) :
    let p := paramsInhPrintedFig67
    let gp := 2 * p.beta * m * (1 - m)
    let U := eqU p.tauF p.use m
    let X := eqX p.tauR p.tauF p.use m
    let aA := 1 - 1 / p.tauA
    let aX := 1 - 1 / p.tauR - m * U
    let aU := 1 - 1 / p.tauF - p.use * m
    let rR := 1 - 1 / p.tauR
    let rF := 1 - 1 / p.tauF
    let k := gp * p.Jself * (X / p.use)
    let c3 := -(aA + aX + aU)
    let c2 := aA * aX + aA * aU + aX * aU - k * U
    let c1 := -(aA * aX * aU) - k * (p.use * m - U * (rR + rF))
    let c0 := -(k * rR * (U * rF - p.use * m))
    IsQuarticSchur c3 c2 c1 c0 := by
  have hm_nn : 0 ≤ m := by linarith
  have hd1 : (3 * m + 5 : ℝ) ≠ 0 := by linarith
  have hd2 : (210 * m ^ 2 + 38 * m + 5 : ℝ) ≠ 0 := by positivity
  obtain ⟨hc3, hc2, hc1, hc0⟩ := schur_inh_printed_coeffs hm_nn
  dsimp only [IsQuarticSchur, paramsInhPrintedFig67]
  rw [eqU_paper_inh hm_nn, eqX_paper_inh hm_nn]
  change IsQuarticHurwitz _ _ _ _ _
  rw [hc3, hc2, hc1, hc0]
  have hb := schur_inh_printed_bounds hm_lo hm_hi
  have e4 : 1 + (3465 * m ^ 2 - 7578 * m - 14380) / (1050 * (3 * m + 5)) +
      (661500 * m ^ 5 - 36253980 * m ^ 4 - 9508644 * m ^ 3 +
        66209788 * m ^ 2 + 11836835 * m + 654925) /
        (10500 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5)) +
      (-14855400 * m ^ 5 + 214611660 * m ^ 4 + 174822084 * m ^ 3 -
        345286770 * m ^ 2 - 67601225 * m - 991875) /
        (52500 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5)) +
      (2070 * m ^ 4 - 15870 * m ^ 3 + 10925 * m ^ 2 + 2875 * m) /
        (28 * (210 * m ^ 2 + 38 * m + 5)) =
      (31950 * m ^ 4 - 99330 * m ^ 3 + 178963 * m ^ 2 + 16385 * m + 50) /
        (52500 * (210 * m ^ 2 + 38 * m + 5)) := by field_simp [hd1, hd2]; ring
  have e3 : 4 + 2 * ((3465 * m ^ 2 - 7578 * m - 14380) / (1050 * (3 * m + 5))) -
      2 * ((-14855400 * m ^ 5 + 214611660 * m ^ 4 + 174822084 * m ^ 3 -
        345286770 * m ^ 2 - 67601225 * m - 991875) /
        (52500 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5))) -
      4 * ((2070 * m ^ 4 - 15870 * m ^ 3 + 10925 * m ^ 2 + 2875 * m) /
        (28 * (210 * m ^ 2 + 38 * m + 5))) =
      (-8432100 * m ^ 5 - 38504160 * m ^ 4 - 7001334 * m ^ 3 +
        65797320 * m ^ 2 + 6003475 * m + 21875) /
        (26250 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5)) := by field_simp [hd1, hd2]; ring
  have e2 : 6 - 2 * ((661500 * m ^ 5 - 36253980 * m ^ 4 - 9508644 * m ^ 3 +
        66209788 * m ^ 2 + 11836835 * m + 654925) /
        (10500 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5))) +
      6 * ((2070 * m ^ 4 - 15870 * m ^ 3 + 10925 * m ^ 2 + 2875 * m) /
        (28 * (210 * m ^ 2 + 38 * m + 5))) =
      (6324750 * m ^ 5 - 5663520 * m ^ 4 - 23043231 * m ^ 3 +
        41612462 * m ^ 2 + 10792540 * m + 132575) /
        (5250 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5)) := by field_simp [hd1, hd2]; ring
  have e1 : 4 - 2 * ((3465 * m ^ 2 - 7578 * m - 14380) / (1050 * (3 * m + 5))) +
      2 * ((-14855400 * m ^ 5 + 214611660 * m ^ 4 + 174822084 * m ^ 3 -
        345286770 * m ^ 2 - 67601225 * m - 991875) /
        (52500 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5))) -
      4 * ((2070 * m ^ 4 - 15870 * m ^ 3 + 10925 * m ^ 2 + 2875 * m) /
        (28 * (210 * m ^ 2 + 38 * m + 5))) =
      (-38142900 * m ^ 5 + 317954160 * m ^ 4 + 488613834 * m ^ 3 -
        295732320 * m ^ 2 - 70765975 * m + 5228125) /
        (26250 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5)) := by field_simp [hd1, hd2]; ring
  have e0 : 1 - (3465 * m ^ 2 - 7578 * m - 14380) / (1050 * (3 * m + 5)) +
      (661500 * m ^ 5 - 36253980 * m ^ 4 - 9508644 * m ^ 3 +
        66209788 * m ^ 2 + 11836835 * m + 654925) /
        (10500 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5)) -
      (-14855400 * m ^ 5 + 214611660 * m ^ 4 + 174822084 * m ^ 3 -
        345286770 * m ^ 2 - 67601225 * m - 991875) /
        (52500 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5)) +
      (2070 * m ^ 4 - 15870 * m ^ 3 + 10925 * m ^ 2 + 2875 * m) /
        (28 * (210 * m ^ 2 + 38 * m + 5)) =
      (29806650 * m ^ 5 - 502126560 * m ^ 4 - 203632929 * m ^ 3 +
        1020561410 * m ^ 2 + 193717525 * m + 9174000) /
        (52500 * (3 * m + 5) * (210 * m ^ 2 + 38 * m + 5)) := by field_simp [hd1, hd2]; ring
  rw [e4, e3, e2, e1, e0]
  exact hb

/-! ### Theorem 5: Quartic Stability, Slice Distance & Inhibitory Input Erratum Audit -/

theorem solution_inhibitory_input_erratum_and_quartic_stability :
    StatementInhibitoryInputErratumAndQuarticStability := by
  have hex_printed : ∃! m : ℝ, 0 < m ∧ m < 1 ∧ fixedPointMap1D paramsInhPrintedFig67 m = m :=
    existsUnique_fixedPoint1D (p := paramsInhPrintedFig67)
      (by norm_num [paramsInhPrintedFig67]) (by norm_num [paramsInhPrintedFig67])
      (by norm_num [paramsInhPrintedFig67]) (by norm_num [paramsInhPrintedFig67])
      (by norm_num [paramsInhPrintedFig67]) (by norm_num [paramsInhPrintedFig67])
  have hex_true : ∃! m : ℝ, 0 < m ∧ m < 1 ∧ fixedPointMap1D paramsInhTrueFig9 m = m :=
    existsUnique_fixedPoint1D (p := paramsInhTrueFig9)
      (by norm_num [paramsInhTrueFig9]) (by norm_num [paramsInhTrueFig9])
      (by norm_num [paramsInhTrueFig9]) (by norm_num [paramsInhTrueFig9])
      (by norm_num [paramsInhTrueFig9]) (by norm_num [paramsInhTrueFig9])
  refine ⟨fun _ _ _ _ _ hRH _ hw => quartic_routh_hurwitz hRH hw,
    fun _ _ _ _ hSC _ hz => quartic_schur_cohn hSC hz, ?_, hex_printed, ?_, hex_true, ?_⟩
  · intro k c x
    constructor
    · unfold euclidDistSq8
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hrest : ∑ i ∈ Finset.univ.erase k, (x i - Function.update x k c i) ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hne : i ≠ k := Finset.ne_of_mem_erase hi
        simp [Function.update_of_ne hne]
      rw [hrest, add_zero, Function.update_self]
    · intro y hy
      unfold euclidDistSq8
      calc (x k - c) ^ 2 = (x k - y k) ^ 2 := by rw [hy]
        _ ≤ ∑ i : Fin 8, (x i - y i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (x i - y i)) (Finset.mem_univ k)
  · intro m hm0 _ hfm
    have hanti := antitoneOn_fixedPointMap1D (p := paramsInhPrintedFig67)
      (by norm_num [paramsInhPrintedFig67]) (by norm_num [paramsInhPrintedFig67])
      (by norm_num [paramsInhPrintedFig67]) (by norm_num [paramsInhPrintedFig67])
      (by norm_num [paramsInhPrintedFig67]) (by norm_num [paramsInhPrintedFig67])
    have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he_gt27 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hf_lo : (3 / 200 : ℝ) < fixedPointMap1D paramsInhPrintedFig67 (3 / 200) := by
      unfold fixedPointMap1D paramsInhPrintedFig67 eqARational
      rw [firingProb_eq_inv_one_add_exp]
      have harg_lt : -(2 * (5 / 4 : ℝ) *
          (-10 * (25 / 2 * (3 / 200) * (1 + 6 * (3 / 200)) /
            (1 + (6 + 70) * (1 / 10) * (3 / 200) + 1 / 10 * 6 * 70 * (3 / 200) ^ 2)) + 1)) < 3 := by
        norm_num
      have hexp_lt : Real.exp (-(2 * (5 / 4 : ℝ) *
          (-10 * (25 / 2 * (3 / 200) * (1 + 6 * (3 / 200)) /
            (1 + (6 + 70) * (1 / 10) * (3 / 200) + 1 / 10 * 6 * 70 * (3 / 200) ^ 2)) + 1))) < 27 := by
        calc _ < Real.exp 3 := Real.exp_lt_exp.mpr harg_lt
          _ = Real.exp ((3 : ℕ) * (1 : ℝ)) := by norm_num
          _ = Real.exp 1 ^ 3 := Real.exp_nat_mul 1 3
          _ < 3 ^ 3 := pow_lt_pow_left₀ he_lt3 (le_of_lt (Real.exp_pos 1)) (by norm_num)
          _ = 27 := by norm_num
      rw [lt_inv_comm₀ (by norm_num) (by positivity)]
      linarith
    have hf_hi : fixedPointMap1D paramsInhPrintedFig67 (1 / 40) < 1 / 40 := by
      unfold fixedPointMap1D paramsInhPrintedFig67 eqARational
      rw [firingProb_eq_inv_one_add_exp]
      have harg_gt : (4 : ℝ) < -(2 * (5 / 4 : ℝ) *
          (-10 * (25 / 2 * (1 / 40) * (1 + 6 * (1 / 40)) /
            (1 + (6 + 70) * (1 / 10) * (1 / 40) + 1 / 10 * 6 * 70 * (1 / 40) ^ 2)) + 1)) := by
        norm_num
      have hexp_gt : (53 : ℝ) < Real.exp (-(2 * (5 / 4 : ℝ) *
          (-10 * (25 / 2 * (1 / 40) * (1 + 6 * (1 / 40)) /
            (1 + (6 + 70) * (1 / 10) * (1 / 40) + 1 / 10 * 6 * 70 * (1 / 40) ^ 2)) + 1))) := by
        calc (53 : ℝ) < (27 / 10 : ℝ) ^ 4 := by norm_num
          _ < Real.exp 1 ^ 4 := pow_lt_pow_left₀ he_gt27 (by norm_num) (by norm_num)
          _ = Real.exp ((4 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 4).symm
          _ = Real.exp 4 := by norm_num
          _ < _ := Real.exp_lt_exp.mpr harg_gt
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      linarith
    have hm_lo : (3 / 200 : ℝ) < m := by
      by_contra hle
      push Not at hle
      have := hanti (le_of_lt hm0) (by norm_num) hle
      linarith
    have hm_hi : m < 1 / 40 := by
      by_contra hge
      push Not at hge
      have := hanti (by norm_num) (le_of_lt hm0) hge
      linarith
    have hA_lt : eqARational paramsInhPrintedFig67.tauA paramsInhPrintedFig67.tauR
        paramsInhPrintedFig67.tauF paramsInhPrintedFig67.use m < 3 / 10 := by
      have hmono := strictMonoOn_eqARational (tauA := 25 / 2) (tauR := 70) (tauF := 6) (use := 1 / 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hlt := hmono (le_of_lt hm0) (by norm_num) hm_hi
      have hval : eqARational (25 / 2) 70 6 (1 / 10) (1 / 40) < 3 / 10 := by
        unfold eqARational; norm_num
      simpa [paramsInhPrintedFig67] using lt_trans hlt hval
    refine ⟨hm_lo, hm_hi, hA_lt, ?_⟩
    intro z hz
    rw [fpJac4_complex_det_eq paramsInhPrintedFig67 m (by norm_num [paramsInhPrintedFig67]) z] at hz
    exact quartic_schur_cohn (schur_inh_printed_fig67 hm_lo hm_hi) hz
  · intro m hm0 _ hfm
    have hanti := antitoneOn_fixedPointMap1D (p := paramsInhTrueFig9)
      (by norm_num [paramsInhTrueFig9]) (by norm_num [paramsInhTrueFig9])
      (by norm_num [paramsInhTrueFig9]) (by norm_num [paramsInhTrueFig9])
      (by norm_num [paramsInhTrueFig9]) (by norm_num [paramsInhTrueFig9])
    have hf_lo : (2 / 5 : ℝ) < fixedPointMap1D paramsInhTrueFig9 (2 / 5) := by
      unfold fixedPointMap1D paramsInhTrueFig9 eqARational
      rw [firingProb_eq_inv_one_add_exp]
      have harg_neg : -(2 * (5 / 4 : ℝ) *
          (-10 * (25 / 2 * (2 / 5) * (1 + 6 * (2 / 5)) /
            (1 + (6 + 70) * (1 / 10) * (2 / 5) + 1 / 10 * 6 * 70 * (2 / 5) ^ 2)) + 16)) < 0 := by
        norm_num
      have hexp_lt : Real.exp (-(2 * (5 / 4 : ℝ) *
          (-10 * (25 / 2 * (2 / 5) * (1 + 6 * (2 / 5)) /
            (1 + (6 + 70) * (1 / 10) * (2 / 5) + 1 / 10 * 6 * 70 * (2 / 5) ^ 2)) + 16))) < 1 :=
        Real.exp_lt_one_iff.mpr harg_neg
      rw [lt_inv_comm₀ (by norm_num) (by positivity)]
      linarith
    have hf_hi : fixedPointMap1D paramsInhTrueFig9 (1 / 2) < 1 / 2 := by
      unfold fixedPointMap1D paramsInhTrueFig9 eqARational
      rw [firingProb_eq_inv_one_add_exp]
      have harg_pos : (0 : ℝ) < -(2 * (5 / 4 : ℝ) *
          (-10 * (25 / 2 * (1 / 2) * (1 + 6 * (1 / 2)) /
            (1 + (6 + 70) * (1 / 10) * (1 / 2) + 1 / 10 * 6 * 70 * (1 / 2) ^ 2)) + 16)) := by
        norm_num
      have hexp_gt : 1 < Real.exp (-(2 * (5 / 4 : ℝ) *
          (-10 * (25 / 2 * (1 / 2) * (1 + 6 * (1 / 2)) /
            (1 + (6 + 70) * (1 / 10) * (1 / 2) + 1 / 10 * 6 * 70 * (1 / 2) ^ 2)) + 16))) :=
        Real.one_lt_exp_iff.mpr harg_pos
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      linarith
    have hm_lo : (2 / 5 : ℝ) < m := by
      by_contra hle
      push Not at hle
      have := hanti (le_of_lt hm0) (by norm_num) hle
      linarith
    have hm_hi : m < 1 / 2 := by
      by_contra hge
      push Not at hge
      have := hanti (by norm_num) (le_of_lt hm0) hge
      linarith
    have hmono := strictMonoOn_eqARational (tauA := 25 / 2) (tauR := 70) (tauF := 6) (use := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hA_gt : (3 / 2 : ℝ) < eqARational paramsInhTrueFig9.tauA paramsInhTrueFig9.tauR
        paramsInhTrueFig9.tauF paramsInhTrueFig9.use m := by
      have hlt := hmono (by norm_num) (le_of_lt hm0) hm_lo
      have hval : (3 / 2 : ℝ) < eqARational (25 / 2) 70 6 (1 / 10) (2 / 5) := by
        unfold eqARational; norm_num
      simpa [paramsInhTrueFig9] using lt_trans hval hlt
    have hA_lt : eqARational paramsInhTrueFig9.tauA paramsInhTrueFig9.tauR
        paramsInhTrueFig9.tauF paramsInhTrueFig9.use m < 17 / 10 := by
      have hlt := hmono (le_of_lt hm0) (by norm_num) hm_hi
      have hval : eqARational (25 / 2) 70 6 (1 / 10) (1 / 2) < 17 / 10 := by
        unfold eqARational; norm_num
      simpa [paramsInhTrueFig9] using lt_trans hlt hval
    have hdet_gt1 : 1 < (fpJac4 paramsInhTrueFig9 m).det := by
      have hdet_eq : (fpJac4 paramsInhTrueFig9 m).det =
          (2070 * m ^ 4 - 15870 * m ^ 3 + 10925 * m ^ 2 + 2875 * m) /
            (28 * (210 * m ^ 2 + 38 * m + 5)) := by
        unfold fpJac4 paramsInhTrueFig9
        have h0 := det_jac4_char (-10) (2 * (5 / 4) * m * (1 - m)) (25 / 2) 70 6 (1 / 10) m
          (eqX 70 6 (1 / 10) m) (eqU 6 (1 / 10) m) 0 (by norm_num)
        have hneg : ((0 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
            jac4 (-10) (2 * (5 / 4) * m * (1 - m)) (25 / 2) 70 6 (1 / 10) m
              (eqX 70 6 (1 / 10) m) (eqU 6 (1 / 10) m)).det =
            (jac4 (-10) (2 * (5 / 4) * m * (1 - m)) (25 / 2) 70 6 (1 / 10) m
              (eqX 70 6 (1 / 10) m) (eqU 6 (1 / 10) m)).det := by
          simp [Matrix.det_neg]
          norm_num
        rw [hneg] at h0
        rw [h0]
        unfold charPoly4 feedbackPoly
        rw [eqU_paper_inh (le_of_lt hm0), eqX_paper_inh (le_of_lt hm0)]
        have hd1 : (3 * m + 5 : ℝ) ≠ 0 := by linarith
        have hd2 : (210 * m ^ 2 + 38 * m + 5 : ℝ) ≠ 0 := by positivity
        field_simp [hd1, hd2]
        ring
      rw [hdet_eq, lt_div_iff₀ (by positivity)]
      set s := m - 2 / 5
      set t := 1 / 2 - m
      have hs : 0 ≤ s := by dsimp [s]; linarith
      have ht : 0 ≤ t := by dsimp [t]; linarith
      have hst : 0 < s + t := by dsimp [s, t]; linarith
      have hb := bernstein4_pos hs ht hst
        (by norm_num : (0 : ℝ) < 53614 / 125)
        (by norm_num : (0 : ℝ) < 79579 / 50)
        (by norm_num : (0 : ℝ) < 41623 / 20)
        (by norm_num : (0 : ℝ) < 21813 / 20)
        (by norm_num : (0 : ℝ) < 1379 / 8)
      have hid : (1 / 10 : ℝ) ^ 4 *
          ((2070 * m ^ 4 - 15870 * m ^ 3 + 10925 * m ^ 2 + 2875 * m) -
            1 * (28 * (210 * m ^ 2 + 38 * m + 5))) =
          (53614 / 125) * t ^ 4 + (79579 / 50) * t ^ 3 * s +
          (41623 / 20) * t ^ 2 * s ^ 2 + (21813 / 20) * t * s ^ 3 +
          (1379 / 8) * s ^ 4 := by
        dsimp only [s, t]; ring
      nlinarith
    refine ⟨hm_lo, hm_hi, hA_gt, hA_lt, hdet_gt1, ?_⟩
    rintro ⟨l1, l2, l3, l4, hprod, hl1, hl2, hl3, hl4⟩
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hprod
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
    have habs : |(fpJac4 paramsInhTrueFig9 m).det| = (fpJac4 paramsInhTrueFig9 m).det :=
      abs_of_pos (by linarith)
    rw [habs] at hnorm
    have hprod_le : ‖l1‖ * ‖l2‖ * ‖l3‖ * ‖l4‖ ≤ 1 := by
      have h12 : ‖l1‖ * ‖l2‖ ≤ 1 := mul_le_one₀ hl1 (norm_nonneg l2) hl2
      have h123 : ‖l1‖ * ‖l2‖ * ‖l3‖ ≤ 1 := mul_le_one₀ h12 (norm_nonneg l3) hl3
      exact mul_le_one₀ h123 (norm_nonneg l4) hl4
    linarith

end BioProblems.CrossFrequencyDynamicSynapses
