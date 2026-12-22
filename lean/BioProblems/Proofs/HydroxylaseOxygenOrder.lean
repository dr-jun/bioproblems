import BioProblems.Statements.HydroxylaseOxygenOrder

noncomputable section
namespace BioProblems.Proofs.HydroxylaseOxygenOrder
open BioProblems.Statements.HydroxylaseOxygenOrder

theorem solution_fraction (x y k : ℝ) (hx : 0≤x) (hy : x<y) (hk : 0<k) :
    occ x k < occ y k := by
  have hh : 0<y := by linarith
  unfold occ
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr hy) hk]

theorem solution_unique (a b h : ℝ) (ha : 0<a) (hb : 0<b) :
    StrictAntiOn (flux a b h) (Set.Icc 0 h) := by
  intro x hx y hy hxy
  obtain ⟨hx₁,_⟩ := hx
  obtain ⟨_,hy₂⟩ := hy
  have e := solution_fraction x y 1 hx₁ hxy (by norm_num)
  have g := solution_fraction (h-y) (h-x) (1/10) (by linarith) (by linarith) (by norm_num)
  unfold flux
  exact sub_lt_sub (mul_lt_mul_of_pos_left g ha) (mul_lt_mul_of_pos_left e hb)

theorem solution_phd (a p x : ℝ) (ha : 0≤a) :
    a*(p-x)=x ↔ x=a*p/(1+a) := by
  rw [eq_div_iff (by positivity : 1+a≠0)]
  constructor <;> intro h <;> linarith

theorem solution_printed_hill :
    1<(10:ℝ)^4/(1^4+5^4) ∧ (10:ℝ)^4/(10^4+5^4)<1 := by norm_num

theorem solution_saturating (x k : ℝ) (hk : 0<k) :
    x^4/(x^4+k^4)<1 := by
  rw [div_lt_one (by positivity)]
  linarith [show 0<k^4 by positivity]

theorem solution_anoxia (x y : ℝ) :
    (4/10-x/100-2*x=0 ∧ 1/10000-8*y/1000=0) ↔
    x=40/201 ∧ y=1/80 := by constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

end BioProblems.Proofs.HydroxylaseOxygenOrder
