import BioProblems.Statements.EflornithineInverse

open BioProblems.Statements.EflornithineInverse

namespace BioProblems.Proofs.EflornithineInverse

noncomputable section

/- PMC4791487 · 10.1007/s10928-016-9467-z
   Case Study 1, Fig. 2 and Eqs. (15)–(17). -/
theorem solution_balance (u c q v w p t j : ℝ) (hv : 0 < v) (hw : 0 < w) :
    v*(plasma u c q v p t j+j) + w*tissue q w p t = u-c*p := by
  unfold plasma tissue
  field_simp
  ring

theorem solution_inverse (u c q v p t j dp : ℝ) (hv : 0 < v) :
    plasma u c q v p t j = dp ↔ u = inputRate c q v p t j dp := by
  unfold plasma inputRate
  field_simp
  constructor <;> intro h <;> linarith

/-- One plasma value and slope cannot distinguish a shifted hidden tissue
concentration accompanied by a compensating input. This is a local statement. -/
theorem solution_hidden (u c q v p t j d : ℝ) :
    plasma (u-q*d) c q v p (t+d) j = plasma u c q v p t j := by
  unfold plasma
  ring

theorem solution_binding (k l s p b : ℝ) (hk : 0 < k) (hl : 0 < l) (hp : 0 ≤ p) :
    binding k l s p b = 0 ↔ b = occupancy k l s p := by
  unfold binding occupancy
  rw [eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

theorem solution_steady (u c q v w k l s p t b : ℝ)
    (hc : 0 < c) (hq : 0 < q) (hv : 0 < v) (hw : 0 < w)
    (hk : 0 < k) (hl : 0 < l) (hp : 0 ≤ p) :
    (plasma u c q v p t (binding k l s p b) = 0 ∧ tissue q w p t = 0 ∧
      binding k l s p b = 0) ↔ (p = u/c ∧ t = p ∧ b = occupancy k l s p) := by
  rw [solution_inverse _ _ _ _ _ _ _ _ hv, eq_div_iff hc.ne']
  unfold tissue inputRate
  constructor
  · rintro ⟨h,ht,hb⟩
    rw [sub_eq_zero] at ht
    have e := mul_left_cancel₀ (show q/w ≠ 0 by positivity) ht
    rw [← e,hb] at h
    exact ⟨by linarith, e.symm, (solution_binding _ _ _ _ _ hk hl hp).mp hb⟩
  · rintro ⟨h,heq,hb⟩
    subst t
    have he := (solution_binding _ _ _ _ _ hk hl hp).mpr hb
    rw [he]
    exact ⟨by linarith, by ring, rfl⟩

theorem solution_capacity (k l s p : ℝ) (hk : 0 < k) (hl : 0 < l) (hs : 0 < s)
    (hp : 0 ≤ p) : 0 ≤ occupancy k l s p ∧ occupancy k l s p < s := by
  unfold occupancy
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  linarith [mul_pos hs hl]

theorem solution_monotone (k l s p r : ℝ) (hk : 0 < k) (hl : 0 < l) (hs : 0 < s)
    (hp : 0 ≤ p) (hr : p < r) : occupancy k l s p < occupancy k l s r := by
  have := hp.trans hr.le
  unfold occupancy
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_pos (mul_pos (mul_pos hk hl) hs) (sub_pos.mpr hr)]

/-- With constant input, fix the plasma slope and the binding slope. Only the
tissue contribution to plasma curvature changes in the hidden-state shift. -/
theorem solution_curvature_gap (q v w p t d : ℝ) :
    q/v*(tissue q w p (t+d)-tissue q w p t) = -(q^2*d)/(v*w) := by
  unfold tissue
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem solution_curvature_resolves (q v w p t d : ℝ)
    (hq : 0 < q) (hv : 0 < v) (hw : 0 < w)
    (he : q/v*(tissue q w p (t+d)-tissue q w p t) = 0) : d = 0 := by
  rw [solution_curvature_gap, div_eq_zero_iff] at he
  rcases he with h|h
  · exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left (by positivity)
  · exact False.elim ((mul_pos hv hw).ne' h)

end

end BioProblems.Proofs.EflornithineInverse
