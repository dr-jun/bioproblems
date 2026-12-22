import BioProblems.Statements.BanditControlReserve

namespace BioProblems.Proofs.BanditControlReserve

/- 1507.08025 · §§2–4, Controlled Gittins Index Approach and Tables 6–7 · https://arxiv.org/abs/1507.08025 -/
open BioProblems.Statements.BanditControlReserve

open Finset

theorem solution_update (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a/(a+b))*((a+1)/(a+b+1))+(b/(a+b))*(a/(a+b+1))=a/(a+b) := by
  field_simp
  ring

theorem solution_one_step (p d u v r s e : ℝ)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hd : 0 ≤ d) (hu : u ≤ r+e) (hv : v ≤ s+e) :
    step p d u v ≤ step p d r s + d*e := by
  have h : p*u+(1-p)*v ≤ p*r+(1-p)*s+e := by
    nlinarith [mul_le_mul_of_nonneg_left hu hp,
      mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hq)]
  unfold step
  linarith [mul_le_mul_of_nonneg_left h hd]

theorem solution_max (n : ℕ) (hn : 0 < n) (v : ℕ → ℝ) :
    ∃ i ∈ range n, ∀ j ∈ range n, v j ≤ v i :=
  exists_max_image (range n) v ⟨0,mem_range.mpr hn⟩

theorem solution_reserve_bound (t c p q y : ℝ) (hc : c ≤ t) (hy : y ≤ q) :
    reserve t c p y ≤ reserve t c p q := by
  unfold reserve
  exact add_le_add_right (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hc)) _

theorem solution_null (t c p : ℝ) : reserve t c p p = t*p := by unfold reserve; ring

theorem solution_reserve_cost (t c p q : ℝ) :
    t*q-reserve t c p q=c*(q-p) := by unfold reserve; ring

theorem solution_example :
    step (1/2) 1 (2/3) (1/2)>1 ∧ reserve 80 20 (3/10) (3/10) ≠ 23 ∧
    reserve 80 20 (3/10) (3/10) = 24 ∧ (349:ℝ)/1000 < 4/5 ∧ (4:ℝ)/5 < 925/1000 := by
  norm_num [step,reserve]

theorem solution_test_power (a b p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : a ≤ 1) (hv : b ≤ 1) (hp : 0 ≤ p) (hq : p ≤ 1) :
    0 ≤ p*a+(1-p)*b ∧ p*a+(1-p)*b ≤ 1 := by
  have hh := sub_nonneg.mpr hq
  constructor
  · exact add_nonneg (mul_nonneg hp ha) (mul_nonneg hh hb)
  · linarith [mul_le_mul_of_nonneg_left hu hp, mul_le_mul_of_nonneg_left hv hh]

end BioProblems.Proofs.BanditControlReserve
