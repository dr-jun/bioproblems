import BioProblems.Statements.MarrowFeedbackThreshold

open BioProblems.Statements.MarrowFeedbackThreshold

namespace BioProblems.Proofs.MarrowFeedbackThreshold

noncomputable section

theorem solution_reduce (d a k K b z m : ℝ) (ha : 0 < a) (hk : 0 < k)
    (hK : 0 < K) (hm : 0 < m) :
    balance d a k K b z m ↔ d*k*K*m^7 = excess d a k b z := by
  unfold balance signal excess
  rw [eq_div_iff (by positivity)]
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_existence (d a k K b z : ℝ) (hd : 0 < d) (ha : 0 < a)
    (hk : 0 < k) (hK : 0 < K) :
    (∃! m : ℝ, 0 < m ∧ balance d a k K b z m) ↔ 0 < excess d a k b z := by
  have hw : 0 < d*k*K := by positivity
  constructor
  · rintro ⟨m,⟨hm,h⟩,_⟩
    rw [← (solution_reduce _ _ _ _ _ _ m ha hk hK hm).mp h]
    positivity
  · intro h
    let c := excess d a k b z/(d*k*K)
    have hc : 0 < c := div_pos h hw
    let m := c ^ (((7:ℕ):ℝ)⁻¹)
    have hm : 0 < m := Real.rpow_pos_of_pos hc _
    have he : m^7 = c := Real.rpow_inv_natCast_pow hc.le (by decide)
    have hf : d*k*K*m^7 = excess d a k b z := by
      rw [he, mul_div_cancel₀ _ hw.ne']
    refine ⟨m, ⟨hm, (solution_reduce _ _ _ _ _ _ m ha hk hK hm).mpr hf⟩, ?_⟩
    rintro x ⟨hx,hx'⟩
    have he' := (solution_reduce _ _ _ _ _ _ x ha hk hK hx).mp hx'
    exact (Odd.strictMono_pow (R := ℝ) (show Odd 7 by decide)).injective
      (mul_left_cancel₀ hw.ne' (he'.trans hf.symm))

theorem solution_delay (d a k b g t : ℝ) (hd : 0 < d) (ha : 0 < a)
    (hk : 0 < k) (hb : 0 < b) (hg : 0 < g) :
    0 < excess d a k b (gain g t) ↔
      t < Real.log (2*a*b/(d*(a+k)+a*b))/g := by
  unfold excess gain
  rw [lt_div_iff₀ hg, Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by positivity),
    Real.exp_neg, mul_comm t g]
  have he := Real.exp_pos (g*t)
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_order (d a k K b g t u m n : ℝ) (hd : 0 < d) (ha : 0 < a)
    (hk : 0 < k) (hK : 0 < K) (hb : 0 < b) (hg : 0 < g) (ht : t < u)
    (hm : 0 < m) (hn : 0 < n)
    (h : balance d a k K b (gain g t) m) (h' : balance d a k K b (gain g u) n) :
    n < m ∧ signal a k K m < signal a k K n := by
  have hlt : gain g u < gain g t := by
    unfold gain
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left ht hg))]
  have hp : n^7 < m^7 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ d*k*K by positivity)
    rw [(solution_reduce _ _ _ _ _ _ n ha hk hK hn).mp h',
      (solution_reduce _ _ _ _ _ _ m ha hk hK hm).mp h]
    unfold excess
    linarith [mul_lt_mul_of_pos_left hlt (mul_pos ha hb)]
  refine ⟨(Odd.strictMono_pow (R := ℝ) (show Odd 7 by decide)).lt_iff_lt.mp hp, ?_⟩
  exact div_lt_div_of_pos_left ha (by positivity) (mul_lt_mul_of_pos_left
    (add_lt_add_right (mul_lt_mul_of_pos_left hp hK) 1) hk)

end

end BioProblems.Proofs.MarrowFeedbackThreshold
