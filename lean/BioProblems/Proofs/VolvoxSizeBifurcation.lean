import BioProblems.Statements.VolvoxSizeBifurcation
open BioProblems.Statements.VolvoxSizeBifurcation

namespace BioProblems.Proofs.VolvoxSizeBifurcation

/- arXiv:2611.35435, Eq. full_system, parameter table, Results S is necessary for cell-fate bistability and Fig. 2 · https://arxiv.org/abs/2611.35435 -/
theorem solution_monotone (s t : ℝ) (hs : 0 ≤ s) (ht : s < t) : drive s < drive t := by
  have ht' : 0 < t := hs.trans_lt ht
  unfold drive
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [pow_lt_pow_left₀ ht hs (by norm_num : (3:ℕ)≠0)]

theorem solution_stationary (x y u : ℝ) (hy : 0 ≤ y) :
    1/100+u*(10+2*x^2/(1/4+x^2))/(1+8*y^3)-x=0 ↔
    (x-1/100)*(1+4*x^2)*(1+8*y^3)-u*(10+48*x^2)=0 := by
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_intersection (a b c d h j u : ℝ)
    (hx : a*j=u*b) (hy : c*h=u*d) :
    a*d*j=c*b*h := by linear_combination d*hx-b*hy

theorem solution_energy (a b r t : ℝ) (ha : 0<a) (hb : 0<b) :
    -a*r^2-b*t^2 ≤ 0 ∧ (-a*r^2-b*t^2=0 ↔ r=0 ∧ t=0) := by
  have hr := mul_nonneg ha.le (sq_nonneg r)
  have ht := mul_nonneg hb.le (sq_nonneg t)
  constructor
  · linarith
  constructor
  · intro he
    have h1 : r^2=0 := (mul_eq_zero.mp (by linarith : a*r^2=0)).resolve_left ha.ne'
    have h2 : t^2=0 := (mul_eq_zero.mp (by linarith : b*t^2=0)).resolve_left hb.ne'
    exact ⟨sq_eq_zero_iff.mp h1,sq_eq_zero_iff.mp h2⟩
  · rintro ⟨rfl,rfl⟩;ring

theorem solution_crossing (s H : ℝ) (hm : s ≤ 19/100) (hh : 0 ≤ H) :
    (0.036:ℝ)  ≤  0.055+0.9*drive H-0.1*s := by
  have hd : 0 ≤ drive H := by unfold drive; positivity
  linarith

theorem solution_H_turn (t : ℝ) (ht : (1331:ℝ)/1000 ≤ t) :
    729+54*t-519*t^2<0 := by nlinarith [sq_nonneg (t-1331/1000)]

theorem solution_symmetry (a b : ℝ) (hb : 0<b) (h : a/b=1000) :
    a=1000*b := (div_eq_iff hb.ne').mp h

theorem solution_endogenous (t : ℝ) :
    (27+2*t)*(27+48*t+21*t^2)-(27*t+t^2)*(48+42*t)=729+54*t-519*t^2 := by ring

theorem solution_restrict (H s : ℝ) (hh : 0 ≤ H)
    (h : (0.055:ℝ)+0.9*drive H-0.1*s=0) :
    11/20 ≤ s ∧ s<191/20 ∧ (1331:ℝ)/1000 ≤ 8*s^3 := by
  have he : 0 ≤ drive H := by unfold drive; positivity
  have hu : drive H < 1 := by
    unfold drive
    exact (div_lt_one (by positivity : 0<1+8*H^3)).mpr (by linarith)
  have hs : 11/20 ≤ s := by linarith
  refine ⟨hs, by linarith, ?_⟩
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11/20) hs 3]

theorem solution_bracket :
    drive 0.1884316 < 0.050805074 ∧ 0.050805075 < drive 0.1884317 := by norm_num [drive]

theorem solution_diagonal_derivative (x : ℝ) (hx : 0 ≤ x) :
    0 < 2400*x^4+900*x^2+2*x+125 := by positivity

end BioProblems.Proofs.VolvoxSizeBifurcation
