import BioProblems.Statements.AmyloidInflammationBifurcation
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Complex.Basic

/-!
# Formal Proofs for Bifurcations in Coupled Amyloid-β Aggregation–Inflammation Systems

Complete machine-verified proofs for the 5-ODE coupled Aβ aggregation–inflammation model
of Chakrabarti, Bakhtiari & Rezaei-Ghaleh (2024), *npj Systems Biology and Applications* 10:80
(`DOI:10.1038/s41540-024-00408-7`, `PMC11289389`), Eqs. (1)–(7) and Table 1.
-/

namespace BioProblems.AmyloidInflammationBifurcation

/-! ### Private helper lemmas for Hill response, integrating-factor bounds, and power monotonicity -/

private lemma hillResp_pos_and_lt_one {inflRef steep infl : ℝ}
    (href : 0 < inflRef) (hi : 0 < infl) :
    0 < hillResp inflRef steep infl ∧ hillResp inflRef steep infl < 1 := by
  unfold hillResp
  have h1 : 0 < inflRef ^ steep := Real.rpow_pos_of_pos href steep
  have h2 : 0 < infl ^ steep := Real.rpow_pos_of_pos hi steep
  have hden : 0 < inflRef ^ steep + infl ^ steep := by linarith only [h1, h2]
  refine ⟨div_pos h2 hden, ?_⟩
  rw [div_lt_one hden]
  linarith only [h1]

private lemma hillResp_nonneg_and_lt_one {inflRef steep infl : ℝ}
    (href : 0 < inflRef) (hs : 0 < steep) (hi : 0 ≤ infl) :
    0 ≤ hillResp inflRef steep infl ∧ hillResp inflRef steep infl < 1 := by
  by_cases h0 : infl = 0
  · subst h0
    unfold hillResp
    rw [Real.zero_rpow (ne_of_gt hs)]
    have h1 : 0 < inflRef ^ steep := Real.rpow_pos_of_pos href steep
    simp [zero_div]
  · have hpos : 0 < infl := lt_of_le_of_ne hi (Ne.symm h0)
    have h := hillResp_pos_and_lt_one (steep := steep) href hpos
    exact ⟨le_of_lt h.1, h.2⟩

private lemma hillResp_at_ref {inflRef steep : ℝ} (href : 0 < inflRef) :
    hillResp inflRef steep inflRef = 1 / 2 := by
  unfold hillResp
  have h1 : 0 < inflRef ^ steep := Real.rpow_pos_of_pos href steep
  have hne : inflRef ^ steep ≠ 0 := ne_of_gt h1
  field_simp [hne]
  ring

private lemma hillResp_zero {inflRef steep : ℝ} (hs : 0 < steep) :
    hillResp inflRef steep 0 = 0 := by
  unfold hillResp
  rw [Real.zero_rpow (ne_of_gt hs), zero_div]

private lemma hillResp_strictMonoOn {inflRef steep : ℝ} (href : 0 < inflRef) (hs : 0 < steep) :
    StrictMonoOn (hillResp inflRef steep) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold hillResp
  have hr : 0 < inflRef ^ steep := Real.rpow_pos_of_pos href steep
  have hxpow : 0 ≤ x ^ steep := Real.rpow_nonneg hx steep
  have hypow : 0 < y ^ steep := Real.rpow_pos_of_pos (lt_of_le_of_lt hx hxy) steep
  have hlt : x ^ steep < y ^ steep := Real.rpow_lt_rpow hx hxy hs
  have hd1 : 0 < inflRef ^ steep + x ^ steep := by linarith only [hr, hxpow]
  have hd2 : 0 < inflRef ^ steep + y ^ steep := by linarith only [hr, hypow]
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith only [hr, hlt]

private lemma hillResp_continuousOn {inflRef steep : ℝ} (href : 0 < inflRef) (hs : 0 < steep) :
    ContinuousOn (hillResp inflRef steep) (Set.Ici 0) := by
  unfold hillResp
  have hpow : ContinuousOn (fun x : ℝ => x ^ steep) (Set.Ici 0) := by
    intro x _
    exact (Real.continuousAt_rpow_const x steep (Or.inr (le_of_lt hs))).continuousWithinAt
  refine hpow.div (continuousOn_const.add hpow) ?_
  intro x hx
  have hr : 0 < inflRef ^ steep := Real.rpow_pos_of_pos href steep
  have hxpow : 0 ≤ x ^ steep := Real.rpow_nonneg hx steep
  linarith only [hr, hxpow]

private lemma hillResp_hasDerivAt {inflRef steep infl : ℝ}
    (href : 0 < inflRef) (hi : 0 < infl) :
    HasDerivAt (hillResp inflRef steep) (hillRespDeriv inflRef steep infl) infl := by
  have hr : 0 < inflRef ^ steep := Real.rpow_pos_of_pos href steep
  have hpow_pos : 0 < infl ^ steep := Real.rpow_pos_of_pos hi steep
  have hden : inflRef ^ steep + infl ^ steep ≠ 0 := by linarith only [hr, hpow_pos]
  have hnum : HasDerivAt (fun x : ℝ => x ^ steep) (steep * infl ^ (steep - 1)) infl :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hi))
  have hden_d : HasDerivAt (fun x : ℝ => inflRef ^ steep + x ^ steep)
      (0 + steep * infl ^ (steep - 1)) infl :=
    (hasDerivAt_const infl (inflRef ^ steep)).add hnum
  have hq : HasDerivAt (fun x : ℝ => x ^ steep / (inflRef ^ steep + x ^ steep))
      ((steep * infl ^ (steep - 1) * (inflRef ^ steep + infl ^ steep) -
        infl ^ steep * (0 + steep * infl ^ (steep - 1))) /
        (inflRef ^ steep + infl ^ steep) ^ 2) infl :=
    hnum.div hden_d hden
  have hpow_split : infl ^ (steep - 1) = infl ^ steep / infl := by
    rw [Real.rpow_sub hi, Real.rpow_one]
  have hd_eq :
      (steep * infl ^ (steep - 1) * (inflRef ^ steep + infl ^ steep) -
        infl ^ steep * (0 + steep * infl ^ (steep - 1))) /
        (inflRef ^ steep + infl ^ steep) ^ 2 =
      hillRespDeriv inflRef steep infl := by
    unfold hillRespDeriv hillResp
    rw [hpow_split]
    have hine : infl ≠ 0 := ne_of_gt hi
    field_simp [hden, hine]
    ring
  rw [← hd_eq]
  exact hq

private lemma kpRate_pos_and_le {P : AmyloidInflParams} (hP : OpenCoupledPos P)
    {infl : ℝ} (hi : 0 ≤ infl) :
    0 < kpRate P infl ∧ kpRate P infl ≤ P.kp0 := by
  rcases hP with ⟨hkp0, hkpinf0, hkpinfle, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, href, hs⟩
  have hr := hillResp_nonneg_and_lt_one href hs hi
  unfold kpRate rateMod
  constructor
  · have hrew : P.kp0 + (P.kpinf - P.kp0) * hillResp P.inflRef P.steep infl =
        P.kp0 * (1 - hillResp P.inflRef P.steep infl) + P.kpinf * hillResp P.inflRef P.steep infl := by
      ring
    rw [hrew]
    have h1 : 0 < P.kp0 * (1 - hillResp P.inflRef P.steep infl) :=
      mul_pos hkp0 (by linarith only [hr.2])
    have h2 : 0 ≤ P.kpinf * hillResp P.inflRef P.steep infl := mul_nonneg hkpinf0 hr.1
    linarith only [h1, h2]
  · nlinarith only [hkpinfle, hr.1]

private lemma kmRate_bounds {P : AmyloidInflParams} (hP : OpenCoupledPos P)
    {infl : ℝ} (hi : 0 ≤ infl) :
    P.km0 ≤ kmRate P infl ∧ kmRate P infl ≤ P.kminf ∧ 0 < kmRate P infl := by
  rcases hP with ⟨_, _, _, hkm0, hkmle, _, _, _, _, _, _, _, _, _, _, _, _, _, href, hs⟩
  have hr := hillResp_nonneg_and_lt_one href hs hi
  unfold kmRate rateMod
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [hkmle, hr.1]
  · nlinarith only [hkmle, hr.2]
  · nlinarith only [hkm0, hkmle, hr.1]

private lemma exp_integrating_bound (u u' : ℝ → ℝ) (A B t : ℝ)
    (hB : 0 < B) (ht : 0 ≤ t)
    (hderiv : ∀ s, HasDerivAt u (u' s) s)
    (hineq : ∀ s ∈ Set.Ioo 0 t, u' s ≤ A - B * u s) :
    u t ≤ u 0 * Real.exp (-B * t) + (A / B) * (1 - Real.exp (-B * t)) ∧
    (u 0 ≤ A / B → u t ≤ A / B) := by
  let g : ℝ → ℝ := fun s => Real.exp (B * s) * (u s - A / B)
  have hg_deriv : ∀ s, HasDerivAt g (Real.exp (B * s) * (u' s + B * u s - A)) s := by
    intro s
    have he : HasDerivAt (fun x : ℝ => Real.exp (B * x)) (Real.exp (B * s) * B) s := by
      have hl : HasDerivAt (fun x : ℝ => B * x) B s := by
        simpa using (hasDerivAt_id s).const_mul B
      exact hl.exp
    have hsub : HasDerivAt (fun x : ℝ => u x - A / B) (u' s) s := (hderiv s).sub_const (A / B)
    have hmul : HasDerivAt g
        ((Real.exp (B * s) * B) * (u s - A / B) + Real.exp (B * s) * u' s) s :=
      he.mul hsub
    have hd_eq : (Real.exp (B * s) * B) * (u s - A / B) + Real.exp (B * s) * u' s =
        Real.exp (B * s) * (u' s + B * u s - A) := by
      field_simp [ne_of_gt hB]
      ring
    rw [← hd_eq]
    exact hmul
  have hgt : g t ≤ g 0 := by
    by_cases ht0 : t = 0
    · rw [ht0]
    · have hlt : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      obtain ⟨c, hcIoo, hc⟩ := exists_deriv_eq_slope g hlt
        (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
      rw [(hg_deriv c).deriv] at hc
      have hdl : Real.exp (B * c) * (u' c + B * u c - A) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith only [hineq c hcIoo])
      have hslope : (g t - g 0) / (t - 0) ≤ 0 := by linarith only [hc, hdl]
      have hm := mul_nonpos_of_nonpos_of_nonneg hslope (le_of_lt hlt)
      have hdiv : (g t - g 0) / (t - 0) * t = g t - g 0 := by
        have htne : t ≠ 0 := ne_of_gt hlt
        rw [sub_zero, div_mul_cancel₀ _ htne]
      linarith only [hm, hdiv]
  have hbound : u t ≤ u 0 * Real.exp (-B * t) + (A / B) * (1 - Real.exp (-B * t)) := by
    simp only [g, mul_zero, Real.exp_zero, one_mul] at hgt
    have hexp_pos : 0 < Real.exp (-B * t) := Real.exp_pos _
    have hm := mul_le_mul_of_nonneg_left hgt (le_of_lt hexp_pos)
    have hcancel : Real.exp (-B * t) * (Real.exp (B * t) * (u t - A / B)) = u t - A / B := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -B * t + B * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hcancel] at hm
    linarith only [hm]
  refine ⟨hbound, ?_⟩
  intro hu0
  have hexp_pos : 0 < Real.exp (-B * t) := Real.exp_pos _
  nlinarith only [hbound, hu0, hexp_pos]

/-! ### Solution 1: Exact Mass Balance, Closed-System Conservation & Open-System Dissipativity -/

/-- **Solution 1a (Exact Aβ Mass Balance Identity, Eqs. 1, 2, 4)**:
    Summing Eqs. (1), (2), and (4) eliminates all aggregation pathways (primary nucleation,
    dissociation, oligomer conversion, elongation, and secondary nucleation), leaving only
    monomer generation `k_+(infl)` and weighted clearance `k_-(infl) (a_m + γ_o a_o + γ_f a_f)`. -/
theorem solution_mass_balance_identity (P : AmyloidInflParams)
    (hnc : 1 + P.nconv ≠ 0) (am ao afp af infl : ℝ) :
    rhsMonomer P am ao afp af infl + rhsOligomer P am ao af infl +
      rhsFibrilMass P am ao afp af infl =
    kpRate P infl - kmRate P infl * (am + P.go * ao + P.gf * af) := by
  unfold rhsMonomer rhsOligomer rhsFibrilMass
  field_simp [hnc]
  ring

/-- **Solution 1b (Closed-System Exact Mass Conservation & Open-System Dissipativity)**:
    1. In the closed system (`k_{+0} = k_{+∞} = k_{-0} = k_{-∞} = 0`), total Aβ mass
       `M(t) = a_m(t) + a_o(t) + a_f(t)` is an exact first integral (`M(t) = M(0)` for all `t`).
    2. In the open system (`OpenCoupledPos P`, uncoupled or coupled), any nonnegative solution
       satisfies the uniform exponential absorbing bounds for total Aβ mass `M(t)` and
       inflammation `infl(t)`, with positively invariant compact absorbing region
       `{M ≤ M_max, infl ≤ δ_max M_max / k_infl}`. -/
theorem solution_mass_conservation_and_dissipativity (P : AmyloidInflParams)
    (am ao afp af infl : ℝ → ℝ)
    (hdm : ∀ t, HasDerivAt am (rhsMonomer P (am t) (ao t) (afp t) (af t) (infl t)) t)
    (hdo : ∀ t, HasDerivAt ao (rhsOligomer P (am t) (ao t) (af t) (infl t)) t)
    (hdf : ∀ t, HasDerivAt af (rhsFibrilMass P (am t) (ao t) (afp t) (af t) (infl t)) t) :
    ((1 + P.nconv ≠ 0 ∧ P.kp0 = 0 ∧ P.kpinf = 0 ∧ P.km0 = 0 ∧ P.kminf = 0) →
      ∀ t : ℝ, am t + ao t + af t = am 0 + ao 0 + af 0) ∧
    ((OpenCoupledPos P ∧
      (∀ t, HasDerivAt infl (rhsInfl P (ao t) (af t) (infl t)) t) ∧
      (∀ t, 0 ≤ am t ∧ 0 ≤ ao t ∧ 0 ≤ af t ∧ 0 ≤ infl t)) →
      let M : ℝ → ℝ := fun t => am t + ao t + af t
      let gmin : ℝ := min 1 (min P.go P.gf)
      let Mmax : ℝ := P.kp0 / (gmin * P.km0)
      let dmax : ℝ := max P.deltaO P.deltaF
      ∀ t : ℝ, 0 ≤ t →
        M t ≤ M 0 * Real.exp (-(gmin * P.km0) * t) +
          Mmax * (1 - Real.exp (-(gmin * P.km0) * t)) ∧
        (M 0 ≤ Mmax → M t ≤ Mmax) ∧
        (M 0 ≤ Mmax →
          infl t ≤ infl 0 * Real.exp (-P.kinfl * t) +
            (dmax * Mmax / P.kinfl) * (1 - Real.exp (-P.kinfl * t))) ∧
        ((M 0 ≤ Mmax ∧ infl 0 ≤ dmax * Mmax / P.kinfl) →
          infl t ≤ dmax * Mmax / P.kinfl)) := by
  constructor
  · rintro ⟨hnc, hkp0, hkpinf, hkm0, hkminf⟩ t
    let M : ℝ → ℝ := fun s => am s + ao s + af s
    have hM0 : ∀ s, HasDerivAt M 0 s := by
      intro s
      have hd : HasDerivAt M
          (rhsMonomer P (am s) (ao s) (afp s) (af s) (infl s) +
           rhsOligomer P (am s) (ao s) (af s) (infl s) +
           rhsFibrilMass P (am s) (ao s) (afp s) (af s) (infl s)) s :=
        ((hdm s).add (hdo s)).add (hdf s)
      have hzero : rhsMonomer P (am s) (ao s) (afp s) (af s) (infl s) +
          rhsOligomer P (am s) (ao s) (af s) (infl s) +
          rhsFibrilMass P (am s) (ao s) (afp s) (af s) (infl s) = 0 := by
        rw [solution_mass_balance_identity P hnc]
        simp [kpRate, kmRate, rateMod, hkp0, hkpinf, hkm0, hkminf]
      rw [hzero] at hd
      exact hd
    have hconst : ∀ s, deriv M s = 0 := fun s => (hM0 s).deriv
    exact is_const_of_deriv_eq_zero (fun s => (hM0 s).differentiableAt) hconst t 0
  · rintro ⟨hP, hdi, hnn⟩
    dsimp only
    set M : ℝ → ℝ := fun s => am s + ao s + af s
    set gmin : ℝ := min 1 (min P.go P.gf)
    set Mmax : ℝ := P.kp0 / (gmin * P.km0)
    set dmax : ℝ := max P.deltaO P.deltaF
    have hP' := hP
    rcases hP' with ⟨_, _, _, hkm0, _, hgo, hgf, _, _, _, _, hnconv, _, _, _, hdeltaO, _, hkinfl, _, _⟩
    have hnc : 1 + P.nconv ≠ 0 := by linarith only [hnconv]
    have hgmin_pos : 0 < gmin := lt_min zero_lt_one (lt_min hgo hgf)
    have hrate_pos : 0 < gmin * P.km0 := mul_pos hgmin_pos hkm0
    have hM_deriv : ∀ s, HasDerivAt M
        (kpRate P (infl s) - kmRate P (infl s) * (am s + P.go * ao s + P.gf * af s)) s := by
      intro s
      have hd : HasDerivAt M
          (rhsMonomer P (am s) (ao s) (afp s) (af s) (infl s) +
           rhsOligomer P (am s) (ao s) (af s) (infl s) +
           rhsFibrilMass P (am s) (ao s) (afp s) (af s) (infl s)) s :=
        ((hdm s).add (hdo s)).add (hdf s)
      rw [solution_mass_balance_identity P hnc] at hd
      exact hd
    have hM_ineq : ∀ s,
        kpRate P (infl s) - kmRate P (infl s) * (am s + P.go * ao s + P.gf * af s) ≤
          P.kp0 - (gmin * P.km0) * M s := by
      intro s
      rcases hnn s with ⟨ham, hao, haf, hinfl⟩
      have hkp := kpRate_pos_and_le hP hinfl
      have hkm := kmRate_bounds hP hinfl
      have hg1 : gmin ≤ 1 := min_le_left _ _
      have hgo_le : gmin ≤ P.go := le_trans (min_le_right _ _) (min_le_left _ _)
      have hgf_le : gmin ≤ P.gf := le_trans (min_le_right _ _) (min_le_right _ _)
      have hcomb : gmin * M s ≤ am s + P.go * ao s + P.gf * af s := by
        change gmin * (am s + ao s + af s) ≤ am s + P.go * ao s + P.gf * af s
        nlinarith only [ham, hao, haf, hg1, hgo_le, hgf_le]
      have hMnn : 0 ≤ M s := by change 0 ≤ am s + ao s + af s; linarith only [ham, hao, haf]
      have hkm_mul : (gmin * P.km0) * M s ≤
          kmRate P (infl s) * (am s + P.go * ao s + P.gf * af s) := by
        calc (gmin * P.km0) * M s = P.km0 * (gmin * M s) := by ring
          _ ≤ kmRate P (infl s) * (gmin * M s) :=
              mul_le_mul_of_nonneg_right hkm.1 (mul_nonneg (le_of_lt hgmin_pos) hMnn)
          _ ≤ kmRate P (infl s) * (am s + P.go * ao s + P.gf * af s) :=
              mul_le_mul_of_nonneg_left hcomb (le_of_lt hkm.2.2)
      linarith only [hkp.2, hkm_mul]
    have hdmax_nn : 0 ≤ dmax := le_trans (le_of_lt hdeltaO) (le_max_left _ _)
    intro t ht
    have hMb := exp_integrating_bound M _ P.kp0 (gmin * P.km0) t hrate_pos ht hM_deriv
      (fun s _ => hM_ineq s)
    have hInfl_bound : M 0 ≤ Mmax →
        infl t ≤ infl 0 * Real.exp (-P.kinfl * t) +
          (dmax * Mmax / P.kinfl) * (1 - Real.exp (-P.kinfl * t)) ∧
        (infl 0 ≤ dmax * Mmax / P.kinfl → infl t ≤ dmax * Mmax / P.kinfl) := by
      intro hM0
      apply exp_integrating_bound infl (fun s => rhsInfl P (ao s) (af s) (infl s))
        (dmax * Mmax) P.kinfl t hkinfl ht hdi
      intro s hs
      have hMs : M s ≤ Mmax :=
        (exp_integrating_bound M _ P.kp0 (gmin * P.km0) s hrate_pos (le_of_lt hs.1) hM_deriv
          (fun z _ => hM_ineq z)).2 hM0
      rcases hnn s with ⟨ham, hao, haf, _⟩
      have hdo_le : P.deltaO ≤ dmax := le_max_left _ _
      have hdf_le : P.deltaF ≤ dmax := le_max_right _ _
      have hsrc : P.deltaO * ao s + P.deltaF * af s ≤ dmax * Mmax := by
        calc P.deltaO * ao s + P.deltaF * af s
            ≤ dmax * ao s + dmax * af s := by nlinarith only [hao, haf, hdo_le, hdf_le]
          _ ≤ dmax * (am s + ao s + af s) := by nlinarith only [ham, hdmax_nn]
          _ = dmax * M s := rfl
          _ ≤ dmax * Mmax := mul_le_mul_of_nonneg_left hMs hdmax_nn
      unfold rhsInfl
      linarith only [hsrc]
    refine ⟨hMb.1, hMb.2, fun hM0 => (hInfl_bound hM0).1,
      fun ⟨hM0, hi0⟩ => (hInfl_bound hM0).2 hi0⟩

/-! ### Solution 2: Full 5D Structural Obstruction (No Equilibrium & No Periodic Orbit) -/

/-- **Solution 2 (Structural Obstruction in the Full 5D System, Eqs. 1–5 with `j_2 > 0`)**:
    Because Eq. (3) omits fibril-particle clearance (`a_fp' = j_2 a_m^{n_conv} a_o`), the full
    5D open system with `OpenCoupledPos P` and `0 < P.j2` admits:
    1. **No nonnegative equilibrium** anywhere in `ℝ≥0^5`; and
    2. **No nonnegative periodic orbit / limit cycle** (`a_fp(T) = a_fp(0)` for `T > 0` is impossible).
    This explains both the slow fibril accumulation in Fig. 2f and the monotonically drifting
    oscillation period in Fig. 3a of Chakrabarti et al. (2024). -/
theorem solution_full_5d_no_equilibrium_and_no_periodic_orbit (P : AmyloidInflParams)
    (hP : OpenCoupledPos P) (hj2 : 0 < P.j2) :
    (∀ am ao afp af infl : ℝ, 0 ≤ am → 0 ≤ ao → 0 ≤ af → 0 ≤ infl →
      ¬ (rhsMonomer P am ao afp af infl = 0 ∧
         rhsOligomer P am ao af infl = 0 ∧
         rhsFibrilPart P am ao = 0)) ∧
    (∀ (am ao afp af infl : ℝ → ℝ) (T : ℝ), 0 < T →
      (∀ t, 0 ≤ am t ∧ 0 ≤ ao t ∧ 0 ≤ af t ∧ 0 ≤ infl t) →
      (∀ t, HasDerivAt am (rhsMonomer P (am t) (ao t) (afp t) (af t) (infl t)) t) →
      (∀ t, HasDerivAt ao (rhsOligomer P (am t) (ao t) (af t) (infl t)) t) →
      (∀ t, HasDerivAt afp (rhsFibrilPart P (am t) (ao t)) t) →
      afp T ≠ afp 0) := by
  have hP' := hP
  rcases hP' with ⟨_, _, _, _, _, _, _, hj1, hjm1, hn1, _, hnconv, _, hj4, hn2, _, _, _, _, _⟩
  constructor
  · intro am ao afp af infl ham hao haf hinfl ⟨hm0, ho0, hfp0⟩
    by_cases hmz : am = 0
    · subst hmz
      unfold rhsMonomer at hm0
      rw [Real.zero_rpow (ne_of_gt hn1), Real.zero_rpow (ne_of_gt hnconv),
        Real.zero_rpow (ne_of_gt hn2)] at hm0
      have hkp := (kpRate_pos_and_le hP hinfl).1
      have hjm : 0 ≤ P.jm1 * ao := mul_nonneg hjm1 hao
      linarith only [hm0, hkp, hjm]
    · have hmpos : 0 < am := lt_of_le_of_ne ham (Ne.symm hmz)
      by_cases hoz : ao = 0
      · subst hoz
        unfold rhsOligomer at ho0
        have ht1 : 0 < P.j1 * am ^ P.n1 := mul_pos hj1 (Real.rpow_pos_of_pos hmpos P.n1)
        have ht4 : 0 ≤ P.j4 * am ^ P.n2 * af :=
          mul_nonneg (mul_nonneg hj4 (le_of_lt (Real.rpow_pos_of_pos hmpos P.n2))) haf
        linarith only [ho0, ht1, ht4]
      · have hopos : 0 < ao := lt_of_le_of_ne hao (Ne.symm hoz)
        unfold rhsFibrilPart at hfp0
        have hpos : 0 < P.j2 * am ^ P.nconv * ao :=
          mul_pos (mul_pos hj2 (Real.rpow_pos_of_pos hmpos P.nconv)) hopos
        linarith only [hfp0, hpos]
  · intro am ao afp af infl T hT hnn hdm hdo hdfp hper
    -- Step 1: afp' >= 0 everywhere, so afp is monotone nondecreasing on [0, T]
    have hfp_mono : MonotoneOn afp (Set.Icc 0 T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      · exact fun x _ => (hdfp x).continuousAt.continuousWithinAt
      · exact fun x _ => (hdfp x).differentiableAt.differentiableWithinAt
      · intro x _
        rw [(hdfp x).deriv]
        unfold rhsFibrilPart
        rcases hnn x with ⟨ham, hao, _, _⟩
        exact mul_nonneg (mul_nonneg (le_of_lt hj2) (Real.rpow_nonneg ham P.nconv)) hao
    -- Step 2: afp(T) = afp(0) forces afp(t) = afp(0) on all of [0, T]
    have hfp_const : ∀ t ∈ Set.Icc 0 T, afp t = afp 0 := by
      intro t ht
      have h1 : afp 0 ≤ afp t := hfp_mono ⟨le_rfl, le_of_lt hT⟩ ht ht.1
      have h2 : afp t ≤ afp T := hfp_mono ht ⟨le_of_lt hT, le_rfl⟩ ht.2
      linarith only [h1, h2, hper]
    -- Step 3: On the open interval (0, T), afp' = 0 identically
    have hfp_deriv_zero : ∀ t ∈ Set.Ioo 0 T, rhsFibrilPart P (am t) (ao t) = 0 := by
      intro t ht
      have hev : afp =ᶠ[nhds t] fun _ => afp 0 := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact hfp_const s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have hd0 : HasDerivAt afp 0 t := (hasDerivAt_const t (afp 0)).congr_of_eventuallyEq hev
      exact (hdfp t).unique hd0
    -- Step 4: am(t) > 0 for every t in (0, T) (since am = 0 would be a local min with am' = 0 < k_+)
    have ham_pos : ∀ t ∈ Set.Ioo 0 T, 0 < am t := by
      intro t _
      rcases hnn t with ⟨ham, hao, _, hinfl⟩
      by_contra hle
      have hmz : am t = 0 := le_antisymm (not_lt.mp hle) ham
      have hmin : IsLocalMin am t := by
        filter_upwards with s
        rw [hmz]
        exact (hnn s).1
      have hd0 : rhsMonomer P (am t) (ao t) (afp t) (af t) (infl t) = 0 :=
        hmin.hasDerivAt_eq_zero (hdm t)
      rw [hmz] at hd0
      unfold rhsMonomer at hd0
      rw [Real.zero_rpow (ne_of_gt hn1), Real.zero_rpow (ne_of_gt hnconv),
        Real.zero_rpow (ne_of_gt hn2)] at hd0
      have hkp := (kpRate_pos_and_le hP hinfl).1
      have hjm : 0 ≤ P.jm1 * ao t := mul_nonneg hjm1 hao
      linarith only [hd0, hkp, hjm]
    -- Step 5: ao(t) = 0 for every t in (0, T)
    have hao_zero : ∀ t ∈ Set.Ioo 0 T, ao t = 0 := by
      intro t ht
      have h0 := hfp_deriv_zero t ht
      unfold rhsFibrilPart at h0
      have hpos : 0 < P.j2 * am t ^ P.nconv :=
        mul_pos hj2 (Real.rpow_pos_of_pos (ham_pos t ht) P.nconv)
      rcases mul_eq_zero.mp h0 with hleft | hright
      · linarith only [hpos, hleft]
      · exact hright
    -- Step 6: Evaluate at t1 = T / 2 in (0, T): ao' = 0 contradicts ao' >= j_1 am^{n_1} > 0!
    have ht1 : T / 2 ∈ Set.Ioo 0 T := ⟨by linarith only [hT], by linarith only [hT]⟩
    have hev_o : ao =ᶠ[nhds (T / 2)] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds ht1.1 ht1.2] with s hs
      exact hao_zero s hs
    have hdo_zero : rhsOligomer P (am (T / 2)) (ao (T / 2)) (af (T / 2)) (infl (T / 2)) = 0 :=
      (hdo (T / 2)).unique ((hasDerivAt_const (T / 2) (0 : ℝ)).congr_of_eventuallyEq hev_o)
    rw [hao_zero (T / 2) ht1] at hdo_zero
    unfold rhsOligomer at hdo_zero
    have hm1 : 0 < am (T / 2) := ham_pos (T / 2) ht1
    have ht_j1 : 0 < P.j1 * am (T / 2) ^ P.n1 := mul_pos hj1 (Real.rpow_pos_of_pos hm1 P.n1)
    have ht_j4 : 0 ≤ P.j4 * am (T / 2) ^ P.n2 * af (T / 2) :=
      mul_nonneg (mul_nonneg hj4 (le_of_lt (Real.rpow_pos_of_pos hm1 P.n2))) (hnn (T / 2)).2.2.1
    linarith only [hdo_zero, ht_j1, ht_j4]

/-! ### Solution 3: Audit of Published Eq. (5) Missing-Derivative Printing Erratum -/

/-- **Solution 3 (Published Eq. 5 Printing-Erratum Audit)**:
    In Chakrabarti et al. (2024), Eq. (5) is printed literally as
    `infl = δ_o a_o + δ_f a_f - k_infl infl` (omitting the time-derivative dot on the LHS,
    whereas Methods explicitly specifies an ODE `d(infl)/dt = δ_o a_o + δ_f a_f - k_infl infl`).
    1. Taking Eq. (5) literally as algebraic yields `infl_lit = (δ_o a_o + δ_f a_f)/(1 + k_infl)`,
       strictly smaller than the ODE steady state `infl_ODE = (δ_o a_o + δ_f a_f)/k_infl` by the
       exact factor `(1 + k_infl) / k_infl`.
    2. At Table 1's `k_infl = 0.01`, the discrepancy is an exact **101-fold** factor; on the
       Fig. 3b slice `k_infl = 0.001`, it is an exact **1001-fold** factor. -/
theorem solution_published_eq5_typo_audit (P : AmyloidInflParams)
    (hkinfl : 0 < P.kinfl) (ao af : ℝ) (hsrc : 0 < P.deltaO * ao + P.deltaF * af) :
    (publishedEq5LiteralInfl P ao af =
      P.deltaO * ao + P.deltaF * af - P.kinfl * publishedEq5LiteralInfl P ao af) ∧
    (rhsInfl P ao af (steadyStateInflODE P ao af) = 0) ∧
    (steadyStateInflODE P ao af / publishedEq5LiteralInfl P ao af = (1 + P.kinfl) / P.kinfl) ∧
    (publishedEq5LiteralInfl P ao af < steadyStateInflODE P ao af) ∧
    (∀ ao1 af1 : ℝ,
      steadyStateInflODE table1Params ao1 af1 = 101 * publishedEq5LiteralInfl table1Params ao1 af1) ∧
    (∀ ao2 af2 : ℝ,
      steadyStateInflODE (bioSliceParams 50) ao2 af2 =
        1001 * publishedEq5LiteralInfl (bioSliceParams 50) ao2 af2) := by
  have hk1 : 1 + P.kinfl ≠ 0 := by linarith only [hkinfl]
  have hk0 : P.kinfl ≠ 0 := ne_of_gt hkinfl
  have hsrc_ne : P.deltaO * ao + P.deltaF * af ≠ 0 := ne_of_gt hsrc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold publishedEq5LiteralInfl
    field_simp [hk1]
    ring
  · unfold rhsInfl steadyStateInflODE
    field_simp [hk0]
    ring
  · unfold steadyStateInflODE publishedEq5LiteralInfl
    field_simp [hk0, hk1, hsrc_ne]
  · unfold publishedEq5LiteralInfl steadyStateInflODE
    rw [div_lt_div_iff₀ (by linarith only [hkinfl]) hkinfl]
    nlinarith only [hsrc]
  · intro ao1 af1
    unfold steadyStateInflODE publishedEq5LiteralInfl table1Params
    norm_num
    ring
  · intro ao2 af2
    unfold steadyStateInflODE publishedEq5LiteralInfl bioSliceParams
    norm_num
    ring

/-! ### Solution 4: Exact Invariant 3D Pre-Fibrillar Reduction & Unique Positive Equilibrium -/

/-- **Solution 4 (Invariant 3D Pre-Fibrillar Reduction, Hill Derivative & Unique Equilibrium)**:
    When `j_2 = 0`:
    1. `{a_fp = 0, a_f = 0}` is an exact invariant 3D submanifold of Eqs. (1)–(5);
    2. `hillResp` satisfies `0 < resp(I) < 1`, `resp(infl_ref) = 1/2`, and exact analytic
       derivative `HasDerivAt (hillResp infl_ref steep) (hillRespDeriv infl_ref steep I) I`;
    3. For every admissible parameter set (`OpenCoupledPos P`, `P.j2 = 0`), there exists a
       **unique** strictly positive equilibrium `(a_m*, a_o*, I*) ∈ (0, ∞)^3`. -/
theorem solution_prefibrillar_3d_unique_equilibrium (P : AmyloidInflParams)
    (hP : OpenCoupledPos P) (hj2 : P.j2 = 0) :
    (∀ am ao infl : ℝ,
      rhsFibrilPart P am ao = 0 ∧ rhsFibrilMass P am ao 0 0 infl = 0) ∧
    (∀ infl : ℝ, 0 < infl →
      0 < hillResp P.inflRef P.steep infl ∧
      hillResp P.inflRef P.steep infl < 1 ∧
      hillResp P.inflRef P.steep P.inflRef = 1 / 2 ∧
      HasDerivAt (hillResp P.inflRef P.steep) (hillRespDeriv P.inflRef P.steep infl) infl) ∧
    (∃! q : ℝ × ℝ × ℝ, Is3DEquilibrium P q.1 q.2.1 q.2.2) := by
  have hP' := hP
  rcases hP' with ⟨hkp0, _, hkpinfle, hkm0, hkmle, hgo, _, hj1, hjm1, hn1,
    _, _, _, _, _, hdo, _, hkinfl, href, hs⟩
  refine ⟨?_, ?_, ?_⟩
  · intro am ao infl
    simp [rhsFibrilPart, rhsFibrilMass, hj2]
  · intro infl hinfl
    have hb := hillResp_pos_and_lt_one (steep := P.steep) href hinfl
    exact ⟨hb.1, hb.2, hillResp_at_ref href, hillResp_hasDerivAt href hinfl⟩
  · let amOfI : ℝ → ℝ := fun I => kpRate P I / kmRate P I - P.go * (P.kinfl / P.deltaO) * I
    have hcoeff_pos : 0 < P.go * (P.kinfl / P.deltaO) := mul_pos hgo (div_pos hkinfl hdo)
    have ham_anti : StrictAntiOn amOfI (Set.Ici 0) := by
      intro x hx y hy hxy
      change kpRate P y / kmRate P y - P.go * (P.kinfl / P.deltaO) * y <
        kpRate P x / kmRate P x - P.go * (P.kinfl / P.deltaO) * x
      have hrlt : hillResp P.inflRef P.steep x < hillResp P.inflRef P.steep y :=
        hillResp_strictMonoOn href hs hx hy hxy
      have hkp_le : kpRate P y ≤ kpRate P x := by
        unfold kpRate rateMod
        nlinarith only [hkpinfle, hrlt]
      have hkm_le : kmRate P x ≤ kmRate P y := by
        unfold kmRate rateMod
        nlinarith only [hkmle, hrlt]
      have hkpx_pos : 0 < kpRate P x := (kpRate_pos_and_le hP hx).1
      have hkmx_pos : 0 < kmRate P x := (kmRate_bounds hP hx).2.2
      have hkmy_pos : 0 < kmRate P y := (kmRate_bounds hP hy).2.2
      have hquot : kpRate P y / kmRate P y ≤ kpRate P x / kmRate P x := by
        rw [div_le_div_iff₀ hkmy_pos hkmx_pos]
        calc kpRate P y * kmRate P x ≤ kpRate P x * kmRate P x :=
              mul_le_mul_of_nonneg_right hkp_le (le_of_lt hkmx_pos)
          _ ≤ kpRate P x * kmRate P y :=
              mul_le_mul_of_nonneg_left hkm_le (le_of_lt hkpx_pos)
      nlinarith only [hquot, hcoeff_pos, hxy]
    have ham_cont : ContinuousOn amOfI (Set.Ici 0) := by
      have hrc := hillResp_continuousOn href hs
      have hkpc : ContinuousOn (kpRate P) (Set.Ici 0) :=
        continuousOn_const.add (continuousOn_const.mul hrc)
      have hkmc : ContinuousOn (kmRate P) (Set.Ici 0) :=
        continuousOn_const.add (continuousOn_const.mul hrc)
      have hq : ContinuousOn (fun I => kpRate P I / kmRate P I) (Set.Ici 0) :=
        hkpc.div hkmc (fun x hx => ne_of_gt (kmRate_bounds hP hx).2.2)
      exact hq.sub (continuousOn_const.mul continuousOn_id)
    have ham0 : amOfI 0 = P.kp0 / P.km0 := by
      simp [amOfI, kpRate, kmRate, rateMod, hillResp_zero hs]
    have ham0_pos : 0 < amOfI 0 := by rw [ham0]; exact div_pos hkp0 hkm0
    let Ihi : ℝ := (P.kp0 / P.km0) / (P.go * (P.kinfl / P.deltaO)) + 1
    have hIhi_pos : 0 < Ihi := by
      have hpos : 0 < (P.kp0 / P.km0) / (P.go * (P.kinfl / P.deltaO)) :=
        div_pos (div_pos hkp0 hkm0) hcoeff_pos
      dsimp only [Ihi]
      linarith only [hpos]
    have ham_Ihi_neg : amOfI Ihi < 0 := by
      have hkp_le := (kpRate_pos_and_le hP (le_of_lt hIhi_pos)).2
      have hkm_ge := (kmRate_bounds hP (le_of_lt hIhi_pos)).1
      have hkm_pos := (kmRate_bounds hP (le_of_lt hIhi_pos)).2.2
      have hq_le : kpRate P Ihi / kmRate P Ihi ≤ P.kp0 / P.km0 := by
        rw [div_le_div_iff₀ hkm_pos hkm0]
        calc kpRate P Ihi * P.km0 ≤ P.kp0 * P.km0 :=
              mul_le_mul_of_nonneg_right hkp_le (le_of_lt hkm0)
          _ ≤ P.kp0 * kmRate P Ihi :=
              mul_le_mul_of_nonneg_left hkm_ge (le_of_lt hkp0)
      have hlin : P.go * (P.kinfl / P.deltaO) * Ihi = P.kp0 / P.km0 + P.go * (P.kinfl / P.deltaO) := by
        dsimp only [Ihi]
        field_simp [ne_of_gt hcoeff_pos]
      change kpRate P Ihi / kmRate P Ihi - P.go * (P.kinfl / P.deltaO) * Ihi < 0
      linarith only [hq_le, hlin, hcoeff_pos]
    obtain ⟨Imax, hImax_mem, hImax_eq⟩ := intermediate_value_Icc' (le_of_lt hIhi_pos)
      (ham_cont.mono (fun x hx => hx.1)) ⟨le_of_lt ham_Ihi_neg, le_of_lt ham0_pos⟩
    have hImax_pos : 0 < Imax := by
      by_contra hle
      have h0 : Imax = 0 := le_antisymm (not_lt.mp hle) hImax_mem.1
      rw [h0] at hImax_eq
      linarith only [hImax_eq, ham0_pos]
    let G : ℝ → ℝ := fun I =>
      P.j1 * (amOfI I) ^ P.n1 - (P.jm1 + P.go * kmRate P I) * (P.kinfl / P.deltaO * I)
    have ham_nonneg_on : ∀ I ∈ Set.Icc 0 Imax, 0 ≤ amOfI I := by
      intro I hI
      by_cases hEq : I = Imax
      · rw [hEq, hImax_eq]
      · have hlt : I < Imax := lt_of_le_of_ne hI.2 hEq
        have := ham_anti hI.1 hImax_mem.1 hlt
        linarith only [this, hImax_eq]
    have hG_anti : StrictAntiOn G (Set.Icc 0 Imax) := by
      intro x hx y hy hxy
      change P.j1 * (amOfI y) ^ P.n1 - (P.jm1 + P.go * kmRate P y) * (P.kinfl / P.deltaO * y) <
        P.j1 * (amOfI x) ^ P.n1 - (P.jm1 + P.go * kmRate P x) * (P.kinfl / P.deltaO * x)
      have ham_lt : amOfI y < amOfI x := ham_anti hx.1 hy.1 hxy
      have hpow_lt : (amOfI y) ^ P.n1 < (amOfI x) ^ P.n1 :=
        Real.rpow_lt_rpow (ham_nonneg_on y hy) ham_lt hn1
      have hrlt : hillResp P.inflRef P.steep x < hillResp P.inflRef P.steep y :=
        hillResp_strictMonoOn href hs hx.1 hy.1 hxy
      have hkm_le : kmRate P x ≤ kmRate P y := by
        unfold kmRate rateMod
        nlinarith only [hkmle, hrlt]
      have hkmx : 0 < kmRate P x := (kmRate_bounds hP hx.1).2.2
      have hC_pos : 0 < P.jm1 + P.go * kmRate P x := by
        have : 0 < P.go * kmRate P x := mul_pos hgo hkmx
        linarith only [hjm1, this]
      have hC_le : P.jm1 + P.go * kmRate P x ≤ P.jm1 + P.go * kmRate P y := by
        nlinarith only [hgo, hkm_le]
      have hkd : 0 < P.kinfl / P.deltaO := div_pos hkinfl hdo
      have hstep1 : (P.jm1 + P.go * kmRate P x) * (P.kinfl / P.deltaO * x) <
          (P.jm1 + P.go * kmRate P x) * (P.kinfl / P.deltaO * y) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hxy hkd) hC_pos
      have hstep2 : (P.jm1 + P.go * kmRate P x) * (P.kinfl / P.deltaO * y) ≤
          (P.jm1 + P.go * kmRate P y) * (P.kinfl / P.deltaO * y) :=
        mul_le_mul_of_nonneg_right hC_le (mul_nonneg (le_of_lt hkd) hy.1)
      have hj1_lt : P.j1 * (amOfI y) ^ P.n1 < P.j1 * (amOfI x) ^ P.n1 :=
        mul_lt_mul_of_pos_left hpow_lt hj1
      linarith only [hj1_lt, hstep1, hstep2]
    have hG_cont : ContinuousOn G (Set.Icc 0 Imax) := by
      have hrc := hillResp_continuousOn href hs
      have hkmc : ContinuousOn (kmRate P) (Set.Icc 0 Imax) :=
        (continuousOn_const.add (continuousOn_const.mul hrc)).mono (fun x hx => hx.1)
      have hpowc : ContinuousOn (fun I => (amOfI I) ^ P.n1) (Set.Icc 0 Imax) := by
        intro x hx
        have hc1 : ContinuousWithinAt amOfI (Set.Icc 0 Imax) x :=
          (ham_cont.mono (fun z hz => hz.1)) x hx
        have hc2 : ContinuousAt (fun u : ℝ => u ^ P.n1) (amOfI x) :=
          Real.continuousAt_rpow_const (amOfI x) P.n1 (Or.inr (le_of_lt hn1))
        exact hc2.comp_continuousWithinAt hc1
      exact (continuousOn_const.mul hpowc).sub
        ((continuousOn_const.add (continuousOn_const.mul hkmc)).mul
          (continuousOn_const.mul continuousOn_id))
    have hG0_pos : 0 < G 0 := by
      dsimp only [G]
      rw [ham0, mul_zero, mul_zero, sub_zero]
      exact mul_pos hj1 (Real.rpow_pos_of_pos (div_pos hkp0 hkm0) P.n1)
    have hGmax_neg : G Imax < 0 := by
      dsimp only [G]
      rw [hImax_eq, Real.zero_rpow (ne_of_gt hn1), mul_zero, zero_sub]
      have hkm_m : 0 < kmRate P Imax := (kmRate_bounds hP hImax_mem.1).2.2
      have hC_pos : 0 < P.jm1 + P.go * kmRate P Imax := by
        have : 0 < P.go * kmRate P Imax := mul_pos hgo hkm_m
        linarith only [hjm1, this]
      have hkd : 0 < P.kinfl / P.deltaO * Imax := mul_pos (div_pos hkinfl hdo) hImax_pos
      have hprod : 0 < (P.jm1 + P.go * kmRate P Imax) * (P.kinfl / P.deltaO * Imax) :=
        mul_pos hC_pos hkd
      linarith only [hprod]
    obtain ⟨Istar, hIstar_mem, hIstar_eq⟩ := intermediate_value_Icc' (le_of_lt hImax_pos)
      hG_cont ⟨le_of_lt hGmax_neg, le_of_lt hG0_pos⟩
    have hIstar_pos : 0 < Istar := by
      by_contra hle
      have h0 : Istar = 0 := le_antisymm (not_lt.mp hle) hIstar_mem.1
      rw [h0] at hIstar_eq
      linarith only [hIstar_eq, hG0_pos]
    have hIstar_lt : Istar < Imax := by
      by_contra hge
      have hm : Istar = Imax := le_antisymm hIstar_mem.2 (not_lt.mp hge)
      rw [hm] at hIstar_eq
      linarith only [hIstar_eq, hGmax_neg]
    have ham_star_pos : 0 < amOfI Istar := by
      have := ham_anti hIstar_mem.1 hImax_mem.1 hIstar_lt
      linarith only [this, hImax_eq]
    let aoStar : ℝ := P.kinfl / P.deltaO * Istar
    have hao_star_pos : 0 < aoStar := mul_pos (div_pos hkinfl hdo) hIstar_pos
    have heq_star : Is3DEquilibrium P (amOfI Istar) aoStar Istar := by
      refine ⟨ham_star_pos, hao_star_pos, hIstar_pos, ?_, ?_, ?_⟩
      · have ho0 : rhsOligomer P (amOfI Istar) aoStar 0 Istar = 0 := by
          unfold rhsOligomer
          rw [hj2]
          dsimp only [G, aoStar] at hIstar_eq ⊢
          linarith only [hIstar_eq]
        have hsum : rhsMonomer P (amOfI Istar) aoStar 0 0 Istar +
            rhsOligomer P (amOfI Istar) aoStar 0 Istar =
            kpRate P Istar - kmRate P Istar * (amOfI Istar + P.go * aoStar) := by
          unfold rhsMonomer rhsOligomer
          rw [hj2]
          ring
        have hbal : kpRate P Istar - kmRate P Istar * (amOfI Istar + P.go * aoStar) = 0 := by
          dsimp only [amOfI, aoStar]
          have hkm_ne : kmRate P Istar ≠ 0 := ne_of_gt (kmRate_bounds hP hIstar_mem.1).2.2
          field_simp [hkm_ne]
          ring
        linarith only [ho0, hsum, hbal]
      · unfold rhsOligomer
        rw [hj2]
        dsimp only [G, aoStar] at hIstar_eq ⊢
        linarith only [hIstar_eq]
      · unfold rhsInfl
        dsimp only [aoStar]
        field_simp [ne_of_gt hdo]
        ring
    refine ⟨(amOfI Istar, aoStar, Istar), heq_star, ?_⟩
    rintro ⟨am, ao, I⟩ ⟨ham, hao, hI, hm0, ho0, hi0⟩
    have hao_eq : ao = P.kinfl / P.deltaO * I := by
      unfold rhsInfl at hi0
      field_simp [ne_of_gt hdo]
      linarith only [hi0]
    have ham_eq : am = amOfI I := by
      have hsum : rhsMonomer P am ao 0 0 I + rhsOligomer P am ao 0 I =
          kpRate P I - kmRate P I * (am + P.go * ao) := by
        unfold rhsMonomer rhsOligomer
        rw [hj2]
        ring
      have hbal : kpRate P I - kmRate P I * (am + P.go * ao) = 0 := by linarith only [hm0, ho0, hsum]
      have hkm_ne : kmRate P I ≠ 0 := ne_of_gt (kmRate_bounds hP (le_of_lt hI)).2.2
      dsimp only [amOfI]
      rw [hao_eq] at hbal
      field_simp [hkm_ne] at hbal ⊢
      linarith only [hbal]
    have hI_le : I ≤ Imax := by
      by_contra hgt
      have hlt := ham_anti hImax_mem.1 (le_of_lt hI) (not_le.mp hgt)
      linarith only [hlt, hImax_eq, ham, ham_eq]
    have hGI : G I = 0 := by
      unfold rhsOligomer at ho0
      rw [hj2] at ho0
      dsimp only [G]
      rw [← ham_eq, ← hao_eq]
      linarith only [ho0]
    have hI_eq : I = Istar := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hG_anti ⟨le_of_lt hI, hI_le⟩ hIstar_mem hlt
        linarith only [this, hGI, hIstar_eq]
      · have := hG_anti hIstar_mem ⟨le_of_lt hI, hI_le⟩ hgt
        linarith only [this, hGI, hIstar_eq]
    subst hI_eq
    simp [ham_eq, hao_eq, aoStar]

/-! ### Solution 5: Exact 3×3 Jacobian, Hopf Discriminant & Cubic Routh–Hurwitz Theorem -/

/-- **Solution 5a (Exact 3×3 Jacobian Characteristic Polynomial, Unconditional Non-Singularity,
    Exact Hopf Discriminant Factorization & Uncoupled Stability)**:
    For the exact 3×3 Jacobian `jac3D P am ao infl`:
    1. `det(λ I_3 - J) = λ^3 + c_1 λ^2 + c_2 λ + c_3` identically;
    2. `Δ_2 = c_1 c_2 - c_3 = (A + C)(M_{12} + (A + C + D)D) + (C + D) δ_o P_o - δ_o B P_m`;
    3. For all `OpenCoupledPos P` and `am, ao, infl > 0`: `c_1 > 0, c_2 > 0, c_3 > 0`, and
       `det(J) = -c_3 < 0` (ruling out ALL static zero-eigenvalue bifurcations);
    4. Whenever `P_m = 0` (in particular for the open uncoupled system `k_{+0} = k_{+∞},
       k_{-0} = k_{-∞}`, or for oligomer-clearance-only feedback), `Δ_2 > 0` strictly;
    5. At the Hopf locus `Δ_2 = 0`, the characteristic polynomial factors identically as
       `(λ + c_1)(λ^2 + c_2)` with eigenvalues `-c_1 < 0` and `±i √c_2`. -/
theorem solution_jacobian_and_hopf_discriminant (P : AmyloidInflParams)
    (am ao infl : ℝ) :
    (∀ lam : ℝ,
      Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - jac3D P am ao infl) =
        lam ^ 3 + charC1 P am infl * lam ^ 2 + charC2 P am ao infl * lam + charC3 P am ao infl) ∧
    (hopfDisc P am ao infl =
      (jacA P am infl + jacC P infl) *
        (minor12 P am infl + (jacA P am infl + jacC P infl + P.kinfl) * P.kinfl) +
      (jacC P infl + P.kinfl) * (P.deltaO * jacPo P ao infl) -
      P.deltaO * jacB P am * jacPm P am infl) ∧
    ((OpenCoupledPos P ∧ 0 < am ∧ 0 < ao ∧ 0 < infl) →
      0 < charC1 P am infl ∧
      0 < charC2 P am ao infl ∧
      0 < charC3 P am ao infl ∧
      Matrix.det (jac3D P am ao infl) < 0 ∧
      (jacPm P am infl = 0 → 0 < hopfDisc P am ao infl) ∧
      ((P.kp0 = P.kpinf ∧ P.km0 = P.kminf) → 0 < hopfDisc P am ao infl)) ∧
    (hopfDisc P am ao infl = 0 → ∀ lam : ℝ,
      lam ^ 3 + charC1 P am infl * lam ^ 2 + charC2 P am ao infl * lam + charC3 P am ao infl =
        (lam + charC1 P am infl) * (lam ^ 2 + charC2 P am ao infl)) := by
  have hchar : ∀ lam : ℝ,
      Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - jac3D P am ao infl) =
        lam ^ 3 + charC1 P am infl * lam ^ 2 + charC2 P am ao infl * lam + charC3 P am ao infl := by
    intro lam
    simp [Matrix.det_fin_three, jac3D, charC1, charC2, charC3, minor12, jacA, jacC]
    ring
  have hdisc : hopfDisc P am ao infl =
      (jacA P am infl + jacC P infl) *
        (minor12 P am infl + (jacA P am infl + jacC P infl + P.kinfl) * P.kinfl) +
      (jacC P infl + P.kinfl) * (P.deltaO * jacPo P ao infl) -
      P.deltaO * jacB P am * jacPm P am infl := by
    unfold hopfDisc charC1 charC2 charC3
    ring
  refine ⟨hchar, hdisc, ?_, ?_⟩
  · rintro ⟨hP, ham, hao, hinfl⟩
    have hP' := hP
    rcases hP' with ⟨_, _, hkpinfle, _, hkmle, hgo, _, hj1, hjm1, hn1,
      _, _, _, _, _, hdo, _, hkinfl, href, hs⟩
    have hkm : 0 < kmRate P infl := (kmRate_bounds hP (le_of_lt hinfl)).2.2
    have hB : 0 < jacB P am := by
      unfold jacB
      exact mul_pos (mul_pos hj1 hn1) (Real.rpow_pos_of_pos ham _)
    have hA : 0 < jacA P am infl := by unfold jacA; linarith only [hkm, hB]
    have hC : 0 < jacC P infl := by
      unfold jacC
      have : 0 < P.go * kmRate P infl := mul_pos hgo hkm
      linarith only [hjm1, this]
    have hM : 0 < minor12 P am infl := by
      unfold minor12
      have h1 : 0 < kmRate P infl * jacC P infl := mul_pos hkm hC
      have h2 : 0 < P.go * kmRate P infl * jacB P am := mul_pos (mul_pos hgo hkm) hB
      linarith only [h1, h2]
    have hr := hillResp_pos_and_lt_one (steep := P.steep) href hinfl
    have hrp : 0 < hillRespDeriv P.inflRef P.steep infl := by
      unfold hillRespDeriv
      exact mul_pos (mul_pos (div_pos hs hinfl) hr.1) (by linarith only [hr.2])
    have hPm : 0 ≤ jacPm P am infl := by
      unfold jacPm
      have h1 : 0 ≤ P.kp0 - P.kpinf := by linarith only [hkpinfle]
      have h2 : 0 ≤ (P.kminf - P.km0) * am := mul_nonneg (by linarith only [hkmle]) (le_of_lt ham)
      exact mul_nonneg (by linarith only [h1, h2]) (le_of_lt hrp)
    have hPo : 0 ≤ jacPo P ao infl := by
      unfold jacPo
      exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hgo) (by linarith only [hkmle]))
        (le_of_lt hao)) (le_of_lt hrp)
    have hc1 : 0 < charC1 P am infl := by unfold charC1; linarith only [hA, hC, hkinfl]
    have hc2 : 0 < charC2 P am ao infl := by
      unfold charC2
      have h1 : 0 < (jacA P am infl + jacC P infl) * P.kinfl := mul_pos (by linarith only [hA, hC]) hkinfl
      have h2 : 0 ≤ P.deltaO * jacPo P ao infl := mul_nonneg (le_of_lt hdo) hPo
      linarith only [hM, h1, h2]
    have hc3 : 0 < charC3 P am ao infl := by
      unfold charC3
      have h1 : 0 < minor12 P am infl * P.kinfl := mul_pos hM hkinfl
      have h2 : 0 ≤ P.deltaO * (jacA P am infl * jacPo P ao infl + jacB P am * jacPm P am infl) :=
        mul_nonneg (le_of_lt hdo) (add_nonneg (mul_nonneg (le_of_lt hA) hPo) (mul_nonneg (le_of_lt hB) hPm))
      linarith only [h1, h2]
    have hdet : Matrix.det (jac3D P am ao infl) < 0 := by
      have h0 := hchar 0
      simp only [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin] at h0
      norm_num at h0
      linarith only [h0, hc3]
    have hstab_pos : 0 < (jacA P am infl + jacC P infl) *
        (minor12 P am infl + (jacA P am infl + jacC P infl + P.kinfl) * P.kinfl) := by
      have h1 : 0 < jacA P am infl + jacC P infl := by linarith only [hA, hC]
      have h2 : 0 < (jacA P am infl + jacC P infl + P.kinfl) * P.kinfl :=
        mul_pos (by linarith only [hA, hC, hkinfl]) hkinfl
      exact mul_pos h1 (by linarith only [hM, h2])
    have hpo_term : 0 ≤ (jacC P infl + P.kinfl) * (P.deltaO * jacPo P ao infl) :=
      mul_nonneg (by linarith only [hC, hkinfl]) (mul_nonneg (le_of_lt hdo) hPo)
    refine ⟨hc1, hc2, hc3, hdet, ?_, ?_⟩
    · intro hPm0
      rw [hdisc, hPm0, mul_zero, sub_zero]
      linarith only [hstab_pos, hpo_term]
    · rintro ⟨heqp, heqm⟩
      have hPm0 : jacPm P am infl = 0 := by
        unfold jacPm
        rw [heqp, heqm]
        ring
      rw [hdisc, hPm0, mul_zero, sub_zero]
      linarith only [hstab_pos, hpo_term]
  · intro h0 lam
    unfold hopfDisc at h0
    have hc3 : charC3 P am ao infl = charC1 P am infl * charC2 P am ao infl := by linarith only [h0]
    rw [hc3]
    ring

/-- **Solution 5b (Complete Cubic Routh–Hurwitz Spectral Characterization)**:
    For any real cubic `z^3 + c_1 z^2 + c_2 z + c_3` with `c_1, c_2, c_3 > 0`:
    1. If it has three real roots `r_1, r_2, r_3`, then `(r_1 < 0 ∧ r_2 < 0 ∧ r_3 < 0) ↔ 0 < c_1 c_2 - c_3`.
    2. If it has one real root `r` and complex conjugate roots `α ± i β`, then
       `r < 0`, `c_1 c_2 - c_3 = -2 α ((r + α)^2 + β^2)`, and `(0 < c_1 c_2 - c_3 ↔ α < 0)`
       (with `c_1 c_2 - c_3 = 0 ↔ α = 0`, `c_1 c_2 - c_3 < 0 ↔ 0 < α`). -/
theorem solution_cubic_routh_hurwitz (c1 c2 c3 : ℝ)
    (hc1 : 0 < c1) (hc3 : 0 < c3) :
    (∀ r1 r2 r3 : ℝ,
      r1 + r2 + r3 = -c1 →
      r1 * r2 + r2 * r3 + r3 * r1 = c2 →
      r1 * r2 * r3 = -c3 →
      ((r1 < 0 ∧ r2 < 0 ∧ r3 < 0) ↔ 0 < c1 * c2 - c3)) ∧
    (∀ r α β : ℝ,
      r + 2 * α = -c1 →
      2 * r * α + (α ^ 2 + β ^ 2) = c2 →
      r * (α ^ 2 + β ^ 2) = -c3 →
      r < 0 ∧
      c1 * c2 - c3 = -2 * α * ((r + α) ^ 2 + β ^ 2) ∧
      (0 < c1 * c2 - c3 ↔ α < 0) ∧
      (c1 * c2 - c3 = 0 ↔ α = 0) ∧
      (c1 * c2 - c3 < 0 ↔ 0 < α)) := by
  constructor
  · intro r1 r2 r3 hs1 hs2 hs3
    have hvieta : c1 * c2 - c3 = -(r1 + r2) * (r2 + r3) * (r3 + r1) := by
      rw [show c1 = -(r1 + r2 + r3) by linarith only [hs1],
          show c2 = r1 * r2 + r2 * r3 + r3 * r1 by linarith only [hs2],
          show c3 = -(r1 * r2 * r3) by linarith only [hs3]]
      ring
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [hvieta]
      have ha : 0 < -(r1 + r2) := by linarith only [h1, h2]
      have hb : 0 < -(r2 + r3) := by linarith only [h2, h3]
      have hc : 0 < -(r3 + r1) := by linarith only [h3, h1]
      have hprod : 0 < -(r1 + r2) * -(r2 + r3) * -(r3 + r1) := mul_pos (mul_pos ha hb) hc
      linarith only [hprod]
    · intro hpos
      rw [hvieta] at hpos
      have hr1_ne : r1 ≠ 0 := by intro h; rw [h] at hs3; linarith only [hs3, hc3]
      have hr2_ne : r2 ≠ 0 := by intro h; rw [h] at hs3; linarith only [hs3, hc3]
      have hr3_ne : r3 ≠ 0 := by intro h; rw [h] at hs3; linarith only [hs3, hc3]
      have hno2 : ∀ a b c : ℝ, a + b + c = -c1 → -(a + b) * (b + c) * (c + a) > 0 →
          a < 0 → 0 < b → 0 < c → False := by
        intro a b c hsum hprod _ hb hc
        have hab : 0 < -(a + b) := by linarith only [hsum, hc1, hc]
        have hca : c + a < 0 := by linarith only [hsum, hc1, hb]
        have hbc : 0 < b + c := by linarith only [hb, hc]
        have hp : -(a + b) * (b + c) * (c + a) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hab hbc) hca
        linarith only [hp, hprod]
      rcases lt_or_gt_of_ne hr1_ne with h1 | h1 <;>
      rcases lt_or_gt_of_ne hr2_ne with h2 | h2 <;>
      rcases lt_or_gt_of_ne hr3_ne with h3 | h3
      · exact ⟨h1, h2, h3⟩
      · exfalso; have := mul_pos (mul_pos_of_neg_of_neg h1 h2) h3; linarith only [this, hs3, hc3]
      · exfalso
        have hprod : r1 * r2 * r3 = (r1 * r3) * r2 := by ring
        have := mul_pos (mul_pos_of_neg_of_neg h1 h3) h2
        linarith only [this, hprod, hs3, hc3]
      · exfalso; exact hno2 r1 r2 r3 hs1 hpos h1 h2 h3
      · exfalso
        have hprod : r1 * r2 * r3 = r1 * (r2 * r3) := by ring
        have := mul_pos h1 (mul_pos_of_neg_of_neg h2 h3)
        linarith only [this, hprod, hs3, hc3]
      · exfalso
        have hpos' : -(r2 + r3) * (r3 + r1) * (r1 + r2) > 0 := by linarith only [hpos]
        exact hno2 r2 r3 r1 (by linarith only [hs1]) hpos' h2 h3 h1
      · exfalso
        have hpos' : -(r3 + r1) * (r1 + r2) * (r2 + r3) > 0 := by linarith only [hpos]
        exact hno2 r3 r1 r2 (by linarith only [hs1]) hpos' h3 h1 h2
      · exfalso; have := mul_pos (mul_pos h1 h2) h3; linarith only [this, hs3, hc3]
  · intro r α β hs1 hs2 hs3
    have hmod_pos : 0 < α ^ 2 + β ^ 2 := by
      by_contra hle
      have h0 : α ^ 2 + β ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      rw [h0, mul_zero] at hs3
      linarith only [hs3, hc3]
    have hr_neg : r < 0 := by
      by_contra hge
      have h0 : 0 ≤ r * (α ^ 2 + β ^ 2) := mul_nonneg (not_lt.mp hge) (le_of_lt hmod_pos)
      linarith only [h0, hs3, hc3]
    have hid : c1 * c2 - c3 = -2 * α * ((r + α) ^ 2 + β ^ 2) := by
      rw [show c1 = -(r + 2 * α) by linarith only [hs1],
          show c2 = 2 * r * α + (α ^ 2 + β ^ 2) by linarith only [hs2],
          show c3 = -(r * (α ^ 2 + β ^ 2)) by linarith only [hs3]]
      ring
    have hfac_pos : 0 < (r + α) ^ 2 + β ^ 2 := by
      by_contra hle
      have h0 : (r + α) ^ 2 + β ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      have h1 : (r + α) ^ 2 = 0 := by
        have hsq1 : 0 ≤ (r + α) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ β ^ 2 := sq_nonneg _
        linarith only [h0, hsq1, hsq2]
      have hra : r + α = 0 := sq_eq_zero_iff.mp h1
      linarith only [hra, hs1, hc1, hr_neg]
    refine ⟨hr_neg, hid, ?_, ?_, ?_⟩
    · rw [hid]
      constructor <;> intro h <;> nlinarith only [h, hfac_pos]
    · rw [hid]
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h1 | h2
        · linarith only [h1]
        · linarith only [h2, hfac_pos]
      · intro h; rw [h]; ring
    · rw [hid]
      constructor <;> intro h <;> nlinarith only [h, hfac_pos]

/-! ### Solution 6: Universal Goodwin-Type Steepness Thresholds for Hopf Oscillations -/

/-- **Solution 6 (Universal Goodwin-Type Steepness Thresholds for Coupled Aβ–Inflammation)**:
    At any positive 3D equilibrium `Is3DEquilibrium P am ao infl` of the pre-fibrillar
    monomer–oligomer–inflammation system (`OpenCoupledPos P`, `P.j2 = 0`):
    1. **Exact loop-gain identities**:
       `δ_o B P_m = steep * k_infl * [(α r + β (1 - r)) n_1 k_- C + α r γ_o k_- B]` and
       `δ_o P_o = steep * k_infl * β (1 - r) γ_o k_-`,
       where `r = resp(I*)`, `α = (k_+ - k_{+∞})/k_+ ∈ [0, 1]`, `β = (k_- - k_{-0})/k_- ∈ [0, 1]`.
    2. **Universal sum-of-squares stabilizing bound**:
       `(A + C)(M_{12} + (A + C + D) D) ≥ 8 M_{12} D`.
    3. **Universal steepness threshold (all `γ_o > 0`)**:
       Whenever `steep * max(n_1, 1) ≤ 8`, `hopfDisc > 0` strictly (unconditional local
       asymptotic stability; hence `steep > 8` is strictly necessary for all `n_1 ≤ 1`,
       including Table 1's `n_1 = 0.8`).
    4. **Attenuated oligomer-clearance bound (`γ_o ≤ n_1 / 4`, including Table 1's `γ_o = 0.05, n_1 = 0.8`)**:
       Whenever `γ_o ≤ n_1 / 4` and `steep * n_1 ≤ 8`, `hopfDisc > 0` strictly (`steep > 10` at `n_1 = 0.8`).
    5. **Clearance-only coupling bound (`k_{+0} = k_{+∞}`)**:
       Whenever `k_{+0} = k_{+∞}` and `steep * n_1 * ((√ρ - 1) / (√ρ + 1)) ≤ 8` with
       `ρ = k_{-∞} / k_{-0}`, `hopfDisc > 0` strictly (`steep > 5(3 + √5) ≈ 26.18` at `n_1 = 0.8, ρ = 5`). -/
theorem solution_universal_goodwin_steepness_bound (P : AmyloidInflParams)
    (hP : OpenCoupledPos P) (hj2 : P.j2 = 0)
    (am ao infl : ℝ) (heq : Is3DEquilibrium P am ao infl) :
    let r := hillResp P.inflRef P.steep infl
    let kp := kpRate P infl
    let km := kmRate P infl
    let alpha := (kp - P.kpinf) / kp
    let beta := (km - P.km0) / km
    (P.deltaO * jacB P am * jacPm P am infl =
      P.steep * P.kinfl *
        ((alpha * r + beta * (1 - r)) * P.n1 * km * jacC P infl +
         alpha * r * P.go * km * jacB P am)) ∧
    (P.deltaO * jacPo P ao infl =
      P.steep * P.kinfl * beta * (1 - r) * P.go * km) ∧
    (8 * minor12 P am infl * P.kinfl ≤
      (jacA P am infl + jacC P infl) *
        (minor12 P am infl + (jacA P am infl + jacC P infl + P.kinfl) * P.kinfl)) ∧
    (P.steep * max P.n1 1 ≤ 8 → 0 < hopfDisc P am ao infl) ∧
    ((P.go ≤ P.n1 / 4 ∧ P.steep * P.n1 ≤ 8) → 0 < hopfDisc P am ao infl) ∧
    ((P.kp0 = P.kpinf ∧
      P.steep * P.n1 * ((Real.sqrt (P.kminf / P.km0) - 1) / (Real.sqrt (P.kminf / P.km0) + 1)) ≤ 8) →
      0 < hopfDisc P am ao infl) := by
  dsimp only
  have hP' := hP
  rcases hP' with ⟨_, hkpinf0, hkpinfle, hkm0, hkmle, hgo, _, hj1, hjm1, hn1,
    _, _, _, _, _, _, _, hkinfl, href, hs⟩
  rcases heq with ⟨ham, hao, hinfl, hm0, ho0, hi0⟩
  set r := hillResp P.inflRef P.steep infl
  set kp := kpRate P infl
  set km := kmRate P infl
  set alpha := (kp - P.kpinf) / kp
  set beta := (km - P.km0) / km
  have hr : 0 < r ∧ r < 1 := hillResp_pos_and_lt_one href hinfl
  have hkp_pos : 0 < kp := (kpRate_pos_and_le hP (le_of_lt hinfl)).1
  have hkm_b := kmRate_bounds hP (le_of_lt hinfl)
  have hkm_pos : 0 < km := hkm_b.2.2
  have hB_pos : 0 < jacB P am := mul_pos (mul_pos hj1 hn1) (Real.rpow_pos_of_pos ham _)
  have hA_pos : 0 < jacA P am infl := by unfold jacA; linarith only [hkm_pos, hB_pos]
  have hC_pos : 0 < jacC P infl := by
    unfold jacC
    have : 0 < P.go * km := mul_pos hgo hkm_pos
    linarith only [hjm1, this]
  have hM_pos : 0 < minor12 P am infl := by
    unfold minor12
    have h1 : 0 < km * jacC P infl := mul_pos hkm_pos hC_pos
    have h2 : 0 < P.go * km * jacB P am := mul_pos (mul_pos hgo hkm_pos) hB_pos
    linarith only [h1, h2]
  have hdo_ao : P.deltaO * ao = P.kinfl * infl := by
    unfold rhsInfl at hi0
    linarith only [hi0]
  have hkp_bal : kp = km * (am + P.go * ao) := by
    have hsum : rhsMonomer P am ao 0 0 infl + rhsOligomer P am ao 0 infl =
        kp - km * (am + P.go * ao) := by
      unfold rhsMonomer rhsOligomer
      rw [hj2]
      ring
    linarith only [hm0, ho0, hsum]
  have hB_eq : jacB P am * am = P.n1 * jacC P infl * ao := by
    unfold rhsOligomer at ho0
    rw [hj2] at ho0
    have hj1_eq : P.j1 * am ^ P.n1 = jacC P infl * ao := by
      unfold jacC
      linarith only [ho0]
    have hpow : am ^ (P.n1 - 1) * am = am ^ P.n1 := by
      rw [Real.rpow_sub ham, Real.rpow_one, div_mul_cancel₀ _ (ne_of_gt ham)]
    unfold jacB
    calc P.j1 * P.n1 * am ^ (P.n1 - 1) * am
        = P.n1 * (P.j1 * (am ^ (P.n1 - 1) * am)) := by ring
      _ = P.n1 * (P.j1 * am ^ P.n1) := by rw [hpow]
      _ = P.n1 * (jacC P infl * ao) := by rw [hj1_eq]
      _ = P.n1 * jacC P infl * ao := by ring
  have hkp_diff : (P.kp0 - P.kpinf) * (1 - r) = kp - P.kpinf := by
    change (P.kp0 - P.kpinf) * (1 - r) = (P.kp0 + (P.kpinf - P.kp0) * r) - P.kpinf
    ring
  have hkm_diff : (P.kminf - P.km0) * r = km - P.km0 := by
    change (P.kminf - P.km0) * r = (P.km0 + (P.kminf - P.km0) * r) - P.km0
    ring
  have halpha_eq : alpha * kp = kp - P.kpinf := div_mul_cancel₀ _ (ne_of_gt hkp_pos)
  have hbeta_eq : beta * km = km - P.km0 := div_mul_cancel₀ _ (ne_of_gt hkm_pos)
  have halpha_bounds : 0 ≤ alpha ∧ alpha ≤ 1 := by
    dsimp only [alpha]
    have hge : P.kpinf ≤ kp := by
      change P.kpinf ≤ P.kp0 + (P.kpinf - P.kp0) * r
      nlinarith only [hkpinfle, hr.2]
    refine ⟨div_nonneg (by linarith only [hge]) (le_of_lt hkp_pos), ?_⟩
    rw [div_le_one hkp_pos]
    linarith only [hkpinf0]
  have hbeta_bounds : 0 ≤ beta ∧ beta < 1 := by
    dsimp only [beta]
    refine ⟨div_nonneg (by linarith only [hkm_b.1]) (le_of_lt hkm_pos), ?_⟩
    rw [div_lt_one hkm_pos]
    linarith only [hkm0]
  -- Identity 1: exact δ_o B P_m
  have hPm_id : P.deltaO * jacB P am * jacPm P am infl =
      P.steep * P.kinfl *
        ((alpha * r + beta * (1 - r)) * P.n1 * km * jacC P infl +
         alpha * r * P.go * km * jacB P am) := by
    have h1 : P.deltaO * jacB P am * am = P.n1 * jacC P infl * (P.kinfl * infl) := by
      calc P.deltaO * jacB P am * am = P.deltaO * (jacB P am * am) := by ring
        _ = P.deltaO * (P.n1 * jacC P infl * ao) := by rw [hB_eq]
        _ = P.n1 * jacC P infl * (P.deltaO * ao) := by ring
        _ = P.n1 * jacC P infl * (P.kinfl * infl) := by rw [hdo_ao]
    have h2 : P.deltaO * jacB P am * (P.go * ao) = P.go * jacB P am * (P.kinfl * infl) := by
      calc P.deltaO * jacB P am * (P.go * ao) = P.go * jacB P am * (P.deltaO * ao) := by ring
        _ = P.go * jacB P am * (P.kinfl * infl) := by rw [hdo_ao]
    have hPm_mul : jacPm P am infl * infl =
        P.steep * (alpha * r * kp + beta * (1 - r) * km * am) := by
      unfold jacPm hillRespDeriv
      change ((P.kp0 - P.kpinf) + (P.kminf - P.km0) * am) * (P.steep / infl * r * (1 - r)) * infl =
        P.steep * (alpha * r * kp + beta * (1 - r) * km * am)
      have hne : infl ≠ 0 := ne_of_gt hinfl
      calc ((P.kp0 - P.kpinf) + (P.kminf - P.km0) * am) * (P.steep / infl * r * (1 - r)) * infl
          = P.steep * (((P.kp0 - P.kpinf) * (1 - r)) * r + ((P.kminf - P.km0) * r) * (1 - r) * am) := by
            field_simp [hne]
        _ = P.steep * ((kp - P.kpinf) * r + (km - P.km0) * (1 - r) * am) := by
            rw [hkp_diff, hkm_diff]
        _ = P.steep * ((alpha * kp) * r + (beta * km) * (1 - r) * am) := by
            rw [← halpha_eq, ← hbeta_eq]
        _ = P.steep * (alpha * r * kp + beta * (1 - r) * km * am) := by ring
    have hinfl_ne : infl ≠ 0 := ne_of_gt hinfl
    apply mul_right_cancel₀ hinfl_ne
    calc P.deltaO * jacB P am * jacPm P am infl * infl
        = P.deltaO * jacB P am * (jacPm P am infl * infl) := by ring
      _ = P.deltaO * jacB P am * (P.steep * (alpha * r * (km * (am + P.go * ao)) +
            beta * (1 - r) * km * am)) := by rw [hPm_mul, hkp_bal]
      _ = P.steep * ((alpha * r + beta * (1 - r)) * km * (P.deltaO * jacB P am * am) +
            alpha * r * km * (P.deltaO * jacB P am * (P.go * ao))) := by ring
      _ = P.steep * ((alpha * r + beta * (1 - r)) * km * (P.n1 * jacC P infl * (P.kinfl * infl)) +
            alpha * r * km * (P.go * jacB P am * (P.kinfl * infl))) := by rw [h1, h2]
      _ = P.steep * P.kinfl *
            ((alpha * r + beta * (1 - r)) * P.n1 * km * jacC P infl +
             alpha * r * P.go * km * jacB P am) * infl := by ring
  -- Identity 2: exact δ_o P_o
  have hPo_id : P.deltaO * jacPo P ao infl =
      P.steep * P.kinfl * beta * (1 - r) * P.go * km := by
    have hinfl_ne : infl ≠ 0 := ne_of_gt hinfl
    unfold jacPo hillRespDeriv
    change P.deltaO * (P.go * (P.kminf - P.km0) * ao * (P.steep / infl * r * (1 - r))) =
      P.steep * P.kinfl * beta * (1 - r) * P.go * km
    calc P.deltaO * (P.go * (P.kminf - P.km0) * ao * (P.steep / infl * r * (1 - r)))
        = P.go * ((P.kminf - P.km0) * r) * (P.deltaO * ao) * (P.steep / infl * (1 - r)) := by ring
      _ = P.go * (beta * km) * (P.kinfl * infl) * (P.steep / infl * (1 - r)) := by
          rw [hkm_diff, ← hbeta_eq, hdo_ao]
      _ = P.steep * P.kinfl * beta * (1 - r) * P.go * km := by
          field_simp [hinfl_ne]
  -- Inequality 3: exact universal sum-of-squares bound S(M + (S + D)D) >= 8 M D
  have hSOS : 8 * minor12 P am infl * P.kinfl ≤
      (jacA P am infl + jacC P infl) *
        (minor12 P am infl + (jacA P am infl + jacC P infl + P.kinfl) * P.kinfl) := by
    set S := jacA P am infl + jacC P infl
    set M := minor12 P am infl
    set D := P.kinfl
    have hS_pos : 0 < S := by linarith only [hA_pos, hC_pos]
    have hM_le_AC : M ≤ jacA P am infl * jacC P infl := by
      have hdiff : jacA P am infl * jacC P infl - M = jacB P am * P.jm1 := by
        unfold M minor12 jacA jacC; ring
      have hnn : 0 ≤ jacB P am * P.jm1 := mul_nonneg (le_of_lt hB_pos) hjm1
      linarith only [hdiff, hnn]
    have h4M : 4 * M ≤ S ^ 2 := by
      have hsq : 0 ≤ (jacA P am infl - jacC P infl) ^ 2 := sq_nonneg _
      have hid_sq : S ^ 2 - 4 * (jacA P am infl * jacC P infl) =
          (jacA P am infl - jacC P infl) ^ 2 := by dsimp only [S]; ring
      linarith only [hsq, hid_sq, hM_le_AC]
    by_cases hSD : S ≤ 8 * D
    · have hid : S * (M + (S + D) * D) - 8 * M * D =
          S * (S - 2 * D) ^ 2 / 4 + (8 * D - S) * (S ^ 2 / 4 - M) := by ring
      have h1 : 0 ≤ S * (S - 2 * D) ^ 2 / 4 := by positivity
      have h2 : 0 ≤ (8 * D - S) * (S ^ 2 / 4 - M) :=
        mul_nonneg (by linarith only [hSD]) (by linarith only [h4M])
      linarith only [hid, h1, h2]
    · have hSD_gt : 8 * D < S := not_le.mp hSD
      have hid : S * (M + (S + D) * D) - 8 * M * D = (S - 8 * D) * M + S * (S + D) * D := by ring
      have h1 : 0 ≤ (S - 8 * D) * M := mul_nonneg (by linarith only [hSD_gt]) (le_of_lt hM_pos)
      have h2 : 0 < S * (S + D) * D := mul_pos (mul_pos hS_pos (by linarith only [hS_pos, hkinfl])) hkinfl
      linarith only [hid, h1, h2]
  have hdisc := (solution_jacobian_and_hopf_discriminant P am ao infl).2.1
  have hPo_nn : 0 ≤ (jacC P infl + P.kinfl) * (P.deltaO * jacPo P ao infl) := by
    rw [hPo_id]
    have h1r : 0 ≤ 1 - r := by linarith only [hr.2]
    have hbt : 0 ≤ beta := hbeta_bounds.1
    have hfac : 0 ≤ P.steep * P.kinfl * beta * (1 - r) * P.go * km := by positivity
    exact mul_nonneg (by linarith only [hC_pos, hkinfl]) hfac
  have hcoef1_lt : alpha * r + beta * (1 - r) < 1 := by
    have h1 : alpha * r ≤ r := by nlinarith only [halpha_bounds.2, hr.1]
    have h2 : beta * (1 - r) < 1 - r := by nlinarith only [hbeta_bounds.2, hr.2]
    linarith only [h1, h2]
  have hcoef2_lt : alpha * r < 1 := by nlinarith only [halpha_bounds.2, hr.1, hr.2]
  refine ⟨hPm_id, hPo_id, hSOS, ?_, ?_, ?_⟩
  · -- Part 4: Universal bound steep * max(n_1, 1) <= 8 -> hopfDisc > 0
    intro hle
    have hPm_lt : P.deltaO * jacB P am * jacPm P am infl < 8 * minor12 P am infl * P.kinfl := by
      rw [hPm_id]
      have ht1_pos : 0 < P.n1 * km * jacC P infl := mul_pos (mul_pos hn1 hkm_pos) hC_pos
      have ht2_pos : 0 < P.go * km * jacB P am := mul_pos (mul_pos hgo hkm_pos) hB_pos
      have hinner : (alpha * r + beta * (1 - r)) * P.n1 * km * jacC P infl +
          alpha * r * P.go * km * jacB P am <
          max P.n1 1 * minor12 P am infl := by
        have h1 : (alpha * r + beta * (1 - r)) * (P.n1 * km * jacC P infl) <
            1 * (P.n1 * km * jacC P infl) := mul_lt_mul_of_pos_right hcoef1_lt ht1_pos
        have h2 : alpha * r * (P.go * km * jacB P am) <
            1 * (P.go * km * jacB P am) := mul_lt_mul_of_pos_right hcoef2_lt ht2_pos
        have hm1 : P.n1 ≤ max P.n1 1 := le_max_left _ _
        have hm2 : (1 : ℝ) ≤ max P.n1 1 := le_max_right _ _
        have hkmC : 0 < km * jacC P infl := mul_pos hkm_pos hC_pos
        have h3 : P.n1 * (km * jacC P infl) ≤ max P.n1 1 * (km * jacC P infl) :=
          mul_le_mul_of_nonneg_right hm1 (le_of_lt hkmC)
        have h4 : 1 * (P.go * km * jacB P am) ≤ max P.n1 1 * (P.go * km * jacB P am) :=
          mul_le_mul_of_nonneg_right hm2 (le_of_lt ht2_pos)
        have hM_def : minor12 P am infl = km * jacC P infl + P.go * km * jacB P am := rfl
        have h5 : max P.n1 1 * minor12 P am infl =
            max P.n1 1 * (km * jacC P infl) + max P.n1 1 * (P.go * km * jacB P am) := by
          rw [hM_def]; ring
        linarith only [h1, h2, h3, h4, h5]
      calc P.steep * P.kinfl *
            ((alpha * r + beta * (1 - r)) * P.n1 * km * jacC P infl +
             alpha * r * P.go * km * jacB P am)
          < P.steep * P.kinfl * (max P.n1 1 * minor12 P am infl) :=
            mul_lt_mul_of_pos_left hinner (mul_pos hs hkinfl)
        _ = (P.steep * max P.n1 1) * (minor12 P am infl * P.kinfl) := by ring
        _ ≤ 8 * (minor12 P am infl * P.kinfl) :=
            mul_le_mul_of_nonneg_right hle (le_of_lt (mul_pos hM_pos hkinfl))
        _ = 8 * minor12 P am infl * P.kinfl := by ring
    linarith only [hdisc, hSOS, hPo_nn, hPm_lt]
  · -- Part 5: Attenuated oligomer-clearance bound γ_o <= n_1 / 4 and steep * n_1 <= 8 -> hopfDisc > 0
    rintro ⟨hgo_le, hsn_le⟩
    have hstab_strong : 8 * km * jacC P infl * P.kinfl + 2 * km * jacB P am * P.kinfl ≤
        (jacA P am infl + jacC P infl) *
          (minor12 P am infl + (jacA P am infl + jacC P infl + P.kinfl) * P.kinfl) := by
      have hamgm : 8 * km * jacC P infl * P.kinfl ≤
          (km + jacC P infl) * (km * jacC P infl + (km + jacC P infl + P.kinfl) * P.kinfl) := by
        have hfac : (km + jacC P infl) * (km * jacC P infl + (km + jacC P infl + P.kinfl) * P.kinfl) =
            (km + jacC P infl) * (km + P.kinfl) * (jacC P infl + P.kinfl) := by ring
        rw [hfac]
        have hid : (km + jacC P infl) * (km + P.kinfl) * (jacC P infl + P.kinfl) -
            8 * km * jacC P infl * P.kinfl =
            km * (jacC P infl - P.kinfl) ^ 2 + jacC P infl * (P.kinfl - km) ^ 2 +
            P.kinfl * (km - jacC P infl) ^ 2 := by ring
        have hnn : 0 ≤ km * (jacC P infl - P.kinfl) ^ 2 + jacC P infl * (P.kinfl - km) ^ 2 +
            P.kinfl * (km - jacC P infl) ^ 2 := by positivity
        linarith only [hid, hnn]
      have hexcess : 2 * km * jacB P am * P.kinfl ≤
          (jacA P am infl + jacC P infl) *
            (minor12 P am infl + (jacA P am infl + jacC P infl + P.kinfl) * P.kinfl) -
          (km + jacC P infl) * (km * jacC P infl + (km + jacC P infl + P.kinfl) * P.kinfl) := by
        have hid : (jacA P am infl + jacC P infl) *
              (minor12 P am infl + (jacA P am infl + jacC P infl + P.kinfl) * P.kinfl) -
            (km + jacC P infl) * (km * jacC P infl + (km + jacC P infl + P.kinfl) * P.kinfl) -
            2 * km * jacB P am * P.kinfl =
            jacB P am * (km * jacC P infl + P.go * km * (km + jacB P am + jacC P infl) +
              (2 * jacC P infl + jacB P am + P.kinfl) * P.kinfl) := by
          unfold jacA minor12; ring
        have hnn : 0 ≤ jacB P am * (km * jacC P infl + P.go * km * (km + jacB P am + jacC P infl) +
            (2 * jacC P infl + jacB P am + P.kinfl) * P.kinfl) := by positivity
        linarith only [hid, hnn]
      linarith only [hamgm, hexcess]
    have hPm_lt : P.deltaO * jacB P am * jacPm P am infl <
        8 * km * jacC P infl * P.kinfl + 2 * km * jacB P am * P.kinfl := by
      rw [hPm_id]
      have ht1_pos : 0 < P.n1 * km * jacC P infl := mul_pos (mul_pos hn1 hkm_pos) hC_pos
      have ht2_pos : 0 < P.go * km * jacB P am := mul_pos (mul_pos hgo hkm_pos) hB_pos
      have hinner : (alpha * r + beta * (1 - r)) * P.n1 * km * jacC P infl +
          alpha * r * P.go * km * jacB P am <
          P.n1 * (km * jacC P infl + (1 / 4) * km * jacB P am) := by
        have h1 : (alpha * r + beta * (1 - r)) * (P.n1 * km * jacC P infl) <
            1 * (P.n1 * km * jacC P infl) := mul_lt_mul_of_pos_right hcoef1_lt ht1_pos
        have h2 : alpha * r * (P.go * km * jacB P am) <
            1 * (P.go * km * jacB P am) := mul_lt_mul_of_pos_right hcoef2_lt ht2_pos
        have h3 : P.go * (km * jacB P am) ≤ (P.n1 / 4) * (km * jacB P am) :=
          mul_le_mul_of_nonneg_right hgo_le (le_of_lt (mul_pos hkm_pos hB_pos))
        linarith only [h1, h2, h3]
      calc P.steep * P.kinfl *
            ((alpha * r + beta * (1 - r)) * P.n1 * km * jacC P infl +
             alpha * r * P.go * km * jacB P am)
          < P.steep * P.kinfl * (P.n1 * (km * jacC P infl + (1 / 4) * km * jacB P am)) :=
            mul_lt_mul_of_pos_left hinner (mul_pos hs hkinfl)
        _ = (P.steep * P.n1) * (P.kinfl * (km * jacC P infl + (1 / 4) * km * jacB P am)) := by ring
        _ ≤ 8 * (P.kinfl * (km * jacC P infl + (1 / 4) * km * jacB P am)) := by
            apply mul_le_mul_of_nonneg_right hsn_le
            positivity
        _ = 8 * km * jacC P infl * P.kinfl + 2 * km * jacB P am * P.kinfl := by ring
    linarith only [hdisc, hstab_strong, hPo_nn, hPm_lt]
  · -- Part 6: Clearance-only coupling bound (kp0 = kpinf -> alpha = 0)
    rintro ⟨hkp_eq, hcl_le⟩
    have halpha0 : alpha = 0 := by
      dsimp only [alpha, kp]
      unfold kpRate rateMod
      rw [hkp_eq]
      simp
    set rho := P.kminf / P.km0
    set u := Real.sqrt rho
    have hrho_ge1 : 1 ≤ rho := (one_le_div hkm0).mpr hkmle
    have hu_ge1 : 1 ≤ u := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hrho_ge1
    have hu_sq : u ^ 2 = rho := Real.sq_sqrt (by linarith only [hrho_ge1])
    have hbeta_r_eq : beta * (1 - r) = (u ^ 2 - 1) * r * (1 - r) / (1 + (u ^ 2 - 1) * r) := by
      change (P.km0 + (P.kminf - P.km0) * r - P.km0) / (P.km0 + (P.kminf - P.km0) * r) * (1 - r) =
        (u ^ 2 - 1) * r * (1 - r) / (1 + (u ^ 2 - 1) * r)
      have hden1 : P.km0 + (P.kminf - P.km0) * r ≠ 0 := ne_of_gt hkm_pos
      have hden2 : 1 + (u ^ 2 - 1) * r ≠ 0 := by
        rw [hu_sq]
        have : 0 ≤ (rho - 1) * r := mul_nonneg (by linarith only [hrho_ge1]) (le_of_lt hr.1)
        linarith only [this]
      rw [hu_sq]
      dsimp only [rho]
      field_simp [hden1, hden2, ne_of_gt hkm0]
      ring
    have hbeta_le : beta * (1 - r) ≤ (u - 1) / (u + 1) := by
      rw [hbeta_r_eq]
      have hd1 : 0 < u + 1 := by linarith only [hu_ge1]
      have hu2_ge1 : 1 ≤ u ^ 2 := by rw [hu_sq]; exact hrho_ge1
      have hd2 : 0 < 1 + (u ^ 2 - 1) * r := by
        have : 0 ≤ (u ^ 2 - 1) * r := mul_nonneg (by linarith only [hu2_ge1]) (le_of_lt hr.1)
        linarith only [this]
      have hdiff : (u - 1) / (u + 1) - (u ^ 2 - 1) * r * (1 - r) / (1 + (u ^ 2 - 1) * r) =
          (u - 1) * (r * (u + 1) - 1) ^ 2 / ((u + 1) * (1 + (u ^ 2 - 1) * r)) := by
        field_simp [ne_of_gt hd1, ne_of_gt hd2]
        ring
      have hnn : 0 ≤ (u - 1) * (r * (u + 1) - 1) ^ 2 / ((u + 1) * (1 + (u ^ 2 - 1) * r)) := by
        apply div_nonneg
        · exact mul_nonneg (by linarith only [hu_ge1]) (sq_nonneg _)
        · exact le_of_lt (mul_pos hd1 hd2)
      linarith only [hdiff, hnn]
    have hstab_strict : 8 * km * jacC P infl * P.kinfl <
        (jacA P am infl + jacC P infl) *
          (minor12 P am infl + (jacA P am infl + jacC P infl + P.kinfl) * P.kinfl) := by
      have h1 : 8 * km * jacC P infl * P.kinfl < 8 * minor12 P am infl * P.kinfl := by
        have hM_def : minor12 P am infl = km * jacC P infl + P.go * km * jacB P am := rfl
        have hpos : 0 < P.go * km * jacB P am := mul_pos (mul_pos hgo hkm_pos) hB_pos
        rw [hM_def]
        nlinarith only [hpos, hkinfl]
      linarith only [h1, hSOS]
    have hPm_le : P.deltaO * jacB P am * jacPm P am infl ≤ 8 * km * jacC P infl * P.kinfl := by
      rw [hPm_id, halpha0]
      have hsimp : P.steep * P.kinfl *
          ((0 * r + beta * (1 - r)) * P.n1 * km * jacC P infl +
           0 * r * P.go * km * jacB P am) =
          (P.steep * P.n1 * (beta * (1 - r))) * (km * jacC P infl * P.kinfl) := by ring
      rw [hsimp]
      have hprod_le : P.steep * P.n1 * (beta * (1 - r)) ≤ 8 := by
        calc P.steep * P.n1 * (beta * (1 - r))
            ≤ P.steep * P.n1 * ((u - 1) / (u + 1)) :=
              mul_le_mul_of_nonneg_left hbeta_le (le_of_lt (mul_pos hs hn1))
          _ ≤ 8 := hcl_le
      have hfac : 0 < km * jacC P infl * P.kinfl := mul_pos (mul_pos hkm_pos hC_pos) hkinfl
      calc (P.steep * P.n1 * (beta * (1 - r))) * (km * jacC P infl * P.kinfl)
          ≤ 8 * (km * jacC P infl * P.kinfl) := mul_le_mul_of_nonneg_right hprod_le (le_of_lt hfac)
        _ = 8 * km * jacC P infl * P.kinfl := by ring
    linarith only [hdisc, hstab_strict, hPo_nn, hPm_le]

/-! ### Solution 7: Exact Table-1/Fig. 3b Transverse Hopf Crossing & Sharpness Witness -/

/-- **Solution 7 (Exact Biological Slice Transverse Hopf Crossing & Universal Threshold Sharpness)**:
    1. On the exact Table 1 / Fig. 3b pre-fibrillar slice `bioSliceParams s` (parametrized by
       Hill steepness `s > 0`, with Table 1's `n_1 = 4/5, γ_o = 0.05, k_{-0} = 2.78×10^{-4},
       k_{-∞} = 5 k_{-0}, j_{-1} = 9.7×10^{-5}, δ_o = 8×10^5, k_infl = 10^{-3}, infl_ref = 0.005`),
       the equilibrium `(a_m*, a_o*, I*) = (10^{-10}, 6.25×10^{-12}, 0.005)` is independent of `s`,
       and there exists an exact critical Hopf steepness `s_c ∈ (33, 34)` with `Δ_2(s) = D_{2,0} - κ s`
       (`κ > 0`): locally stable (`Δ_2 > 0`) for `s < s_c` (e.g. `s = 8, 20`), exact Hopf bifurcation
       (`Δ_2 = 0`) at `s = s_c`, and Hopf-unstable (`Δ_2 < 0`) for `s > s_c` (e.g. Table 1's `s = 50`).
    2. **Sharpness of the universal threshold `8` for `n_1 = 4/5`**: `sharpnessParams` (`n_1 = 4/5`,
       `steep = 9`) satisfies `OpenCoupledPos`, has exact positive 3D equilibrium
       `(1/32, (5/128)(1000/1001), 2)`, and satisfies `hopfDisc < 0` (Hopf-unstable!). -/
theorem solution_bifurcation_regime_and_sharpness_witnesses :
    let amB : ℝ := (1 / 100 : ℝ) ^ (5 : ℕ)
    let aoB : ℝ := 1 / (16 * 10 ^ 10)
    let IB : ℝ := 1 / 200
    (∀ s : ℝ, 0 < s → OpenCoupledPos (bioSliceParams s) ∧ Is3DEquilibrium (bioSliceParams s) amB aoB IB) ∧
    (∃ sc : ℝ, 33 < sc ∧ sc < 34 ∧
      hopfDisc (bioSliceParams sc) amB aoB IB = 0 ∧
      (∀ s : ℝ, s < sc → 0 < hopfDisc (bioSliceParams s) amB aoB IB) ∧
      (∀ s : ℝ, sc < s → hopfDisc (bioSliceParams s) amB aoB IB < 0) ∧
      0 < hopfDisc (bioSliceParams 8) amB aoB IB ∧
      0 < hopfDisc (bioSliceParams 20) amB aoB IB ∧
      hopfDisc (bioSliceParams 50) amB aoB IB < 0) ∧
    (OpenCoupledPos sharpnessParams ∧
      Is3DEquilibrium sharpnessParams (1 / 32) (5 / 128 * (1000 / 1001)) 2 ∧
      hopfDisc sharpnessParams (1 / 32) (5 / 128 * (1000 / 1001)) 2 < 0) := by
  dsimp only
  set amB : ℝ := (1 / 100 : ℝ) ^ (5 : ℕ)
  set aoB : ℝ := 1 / (16 * 10 ^ 10)
  set IB : ℝ := 1 / 200
  have hpowB4 : amB ^ ((4 : ℝ) / 5) = (1 / 100 : ℝ) ^ (4 : ℕ) := by
    dsimp only [amB]
    rw [← Real.rpow_natCast ((1 / 100 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
    have h4 : ((5 : ℕ) : ℝ) * ((4 : ℝ) / 5) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast]
  have hpowBm1 : amB ^ ((4 : ℝ) / 5 - 1) = 100 := by
    dsimp only [amB]
    rw [← Real.rpow_natCast ((1 / 100 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
    have hm1 : ((5 : ℕ) : ℝ) * ((4 : ℝ) / 5 - 1) = -1 := by norm_num
    rw [hm1, Real.rpow_neg_one]
    norm_num
  have hrespB : ∀ s : ℝ, hillResp (1 / 200) s (1 / 200) = 1 / 2 := fun s =>
    hillResp_at_ref (steep := s) (by norm_num)
  have hrespDerivB : ∀ s : ℝ, hillRespDeriv (1 / 200) s (1 / 200) = 50 * s := by
    intro s
    unfold hillRespDeriv
    rw [hrespB s]
    ring
  have hdisc_aff : ∀ s : ℝ,
      hopfDisc (bioSliceParams s) amB aoB IB =
        hopfDisc (bioSliceParams 0) amB aoB IB -
          (hopfDisc (bioSliceParams 0) amB aoB IB - hopfDisc (bioSliceParams 1) amB aoB IB) * s := by
    intro s
    simp only [hopfDisc, charC1, charC2, charC3, minor12, jacA, jacB, jacC, jacPm, jacPo,
      kmRate, rateMod, bioSliceParams, IB, hrespB, hrespDerivB, hpowBm1]
    ring
  set D0 : ℝ := hopfDisc (bioSliceParams 0) amB aoB IB
  set kap : ℝ := hopfDisc (bioSliceParams 0) amB aoB IB - hopfDisc (bioSliceParams 1) amB aoB IB
  have hkap_val : 0 < kap := by
    dsimp only [kap]
    simp only [hopfDisc, charC1, charC2, charC3, minor12, jacA, jacB, jacC, jacPm, jacPo,
      kmRate, rateMod, bioSliceParams, amB, aoB, IB, hrespB, hrespDerivB, hpowBm1]
    norm_num
  have h33 : 0 < hopfDisc (bioSliceParams 33) amB aoB IB := by
    simp only [hopfDisc, charC1, charC2, charC3, minor12, jacA, jacB, jacC, jacPm, jacPo,
      kmRate, rateMod, bioSliceParams, amB, aoB, IB, hrespB, hrespDerivB, hpowBm1]
    norm_num
  have h34 : hopfDisc (bioSliceParams 34) amB aoB IB < 0 := by
    simp only [hopfDisc, charC1, charC2, charC3, minor12, jacA, jacB, jacC, jacPm, jacPo,
      kmRate, rateMod, bioSliceParams, amB, aoB, IB, hrespB, hrespDerivB, hpowBm1]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    refine ⟨?_, ?_⟩
    · unfold OpenCoupledPos bioSliceParams
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num, hs⟩
    · refine ⟨by dsimp only [amB]; norm_num, by dsimp only [aoB]; norm_num,
        by dsimp only [IB]; norm_num, ?_, ?_, ?_⟩
      · simp only [rhsMonomer, kpRate, kmRate, rateMod, bioSliceParams, IB, hrespB, hpowB4]
        dsimp only [amB, aoB]
        norm_num
      · simp only [rhsOligomer, kmRate, rateMod, bioSliceParams, IB, hrespB, hpowB4]
        dsimp only [amB, aoB]
        norm_num
      · simp only [rhsInfl, bioSliceParams, aoB, IB]
        norm_num
  · refine ⟨D0 / kap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hkap_val]
      have h33' := hdisc_aff 33
      linarith only [h33, h33']
    · rw [div_lt_iff₀ hkap_val]
      have h34' := hdisc_aff 34
      linarith only [h34, h34']
    · rw [hdisc_aff (D0 / kap)]
      field_simp [ne_of_gt hkap_val]
      ring
    · intro s hs
      rw [hdisc_aff s]
      have : kap * s < D0 := by rwa [lt_div_iff₀ hkap_val, mul_comm] at hs
      linarith only [this]
    · intro s hs
      rw [hdisc_aff s]
      have : D0 < kap * s := by rwa [div_lt_iff₀ hkap_val, mul_comm] at hs
      linarith only [this]
    · rw [hdisc_aff 8]
      have h33' := hdisc_aff 33
      nlinarith only [h33, h33', hkap_val]
    · rw [hdisc_aff 20]
      have h33' := hdisc_aff 33
      nlinarith only [h33, h33', hkap_val]
    · rw [hdisc_aff 50]
      have h34' := hdisc_aff 34
      nlinarith only [h34, h34', hkap_val]
  · have hpowS4 : (1 / 32 : ℝ) ^ ((4 : ℝ) / 5) = 1 / 16 := by
      have h32 : (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [h32, ← Real.rpow_natCast ((1 / 2 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
      have h4 : ((5 : ℕ) : ℝ) * ((4 : ℝ) / 5) = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4, Real.rpow_natCast]
      norm_num
    have hpowSm1 : (1 / 32 : ℝ) ^ ((4 : ℝ) / 5 - 1) = 2 := by
      have h32 : (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [h32, ← Real.rpow_natCast ((1 / 2 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
      have hm1 : ((5 : ℕ) : ℝ) * ((4 : ℝ) / 5 - 1) = -1 := by norm_num
      rw [hm1, Real.rpow_neg_one]
      norm_num
    have hrespS : hillResp 1 9 2 = 512 / 513 := by
      unfold hillResp
      have h9 : (9 : ℝ) = ((9 : ℕ) : ℝ) := by norm_num
      rw [h9, Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    have hrespDerivS : hillRespDeriv 1 9 2 = (9 / 2) * (512 / 513) * (1 - 512 / 513) := by
      unfold hillRespDeriv
      rw [hrespS]
    refine ⟨?_, ?_, ?_⟩
    · unfold OpenCoupledPos sharpnessParams
      norm_num
    · refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
      · simp only [rhsMonomer, kpRate, kmRate, rateMod, sharpnessParams, hrespS, hpowS4]
        norm_num
      · simp only [rhsOligomer, kmRate, rateMod, sharpnessParams, hrespS, hpowS4]
        norm_num
      · simp only [rhsInfl, sharpnessParams]
        norm_num
    · simp only [hopfDisc, charC1, charC2, charC3, minor12, jacA, jacB, jacC, jacPm, jacPo,
        kmRate, rateMod, sharpnessParams, hrespS, hrespDerivS, hpowSm1]
      norm_num

end BioProblems.AmyloidInflammationBifurcation
