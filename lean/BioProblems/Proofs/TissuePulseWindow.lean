import BioProblems.Statements.TissuePulseWindow
open BioProblems.Statements.TissuePulseWindow

namespace BioProblems.Proofs.TissuePulseWindow

/- PMC12396768, §3 (7), §4.1 (4)–(16), Prop. 4.4, §4.2
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12396768.1/PMC12396768.1.xml -/

theorem solution_product (a b A B p q : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ Set.Ioo a A) (hq : q ∈ Set.Ioo b B) :
    p*q ∈ Set.Ioo (a*b) (A*B) :=
  ⟨mul_lt_mul_of_pos_right hp.1 hb |>.trans (mul_lt_mul_of_pos_left hq.1 (ha.trans hp.1)),
   (mul_lt_mul_of_pos_right hp.2 (hb.trans hq.1)).trans
    (mul_lt_mul_of_pos_left hq.2 ((ha.trans hp.1).trans hp.2))⟩

theorem solution_counterexample :
    (1:ℝ) < window 1 4 * window 1 4 ∧
    ¬ ∃ p q : ℝ, p ∈ Set.Ioo 1 (window 1 4) ∧ q ∈ Set.Ioo 1 (window 1 4) ∧ p*q = 1 := by
  constructor
  · norm_num [window]
  · rintro ⟨p,q,hp,hq,h⟩
    linarith [(solution_product _ _ _ _ _ _ zero_lt_one zero_lt_one hp hq).1]

theorem solution_corrected (a b A B K : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hA : a < A) (hB : b < B) :
    (∃ p q : ℝ, p ∈ Set.Ioo a A ∧ q ∈ Set.Ioo b B ∧ p*q = K) ↔
    a*b < K ∧ K < A*B := by
  constructor
  · rintro ⟨p,q,hp,hq,rfl⟩
    exact solution_product a b A B p q ha hb hp hq
  · rintro ⟨hl,hu⟩
    have h : 0 < K := (mul_pos ha hb).trans hl
    have hB' := hb.trans hB
    have gap : max a (K/B) < min A (K/b) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨hA,(lt_div_iff₀ hb).mpr hl⟩,
        (div_lt_iff₀ hB').mpr hu,div_lt_div_of_pos_left h hb hB⟩
    obtain ⟨p,l,u⟩ := exists_between gap
    obtain ⟨la,lb⟩ := max_lt_iff.mp l
    obtain ⟨ua,ub⟩ := lt_min_iff.mp u
    have hp := ha.trans la
    exact ⟨p,K/p,⟨la,ua⟩,⟨(lt_div_iff₀ hp).mpr (by linarith [(lt_div_iff₀ hb).mp ub]),
      (div_lt_iff₀ hp).mpr (by linarith [(div_lt_iff₀ hB').mp lb])⟩,mul_div_cancel₀ _ hp.ne'⟩

theorem solution_matching (H : ℝ → ℝ) (l u : ℝ) (hl : l ≤ u)
    (hc : ContinuousOn H (Set.Icc l u)) (hs : H l < l) (he : u < H u) :
    ∃ p ∈ Set.Icc l u, H p = p := by
  obtain ⟨p,hi,h⟩ := intermediate_value_Icc hl (hc.sub continuousOn_id)
    (show (0:ℝ) ∈ Set.Icc (H l - l) (H u - u) from
      ⟨sub_nonpos.mpr hs.le, sub_nonneg.mpr he.le⟩)
  exact ⟨p,hi,sub_eq_zero.mp h⟩

end BioProblems.Proofs.TissuePulseWindow
