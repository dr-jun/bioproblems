import BioProblems.Statements.SkinPermeabilityPH

noncomputable section
namespace BioProblems.Proofs.SkinPermeabilityPH
open BioProblems.Statements.SkinPermeabilityPH

theorem solution_match (f g l v i : ℝ) (hg : 0<g) (hl : 0<l) (hv : 0<v)
    (h : l*(f-i)=v*i/g) : v*i/g=serial f g l v := by
  have e : l*(f-i)*g=v*i := (eq_div_iff hg.ne').mp h
  unfold serial
  field_simp
  linarith

theorem solution_receiver (f g h l v : ℝ) (hf : 0<f) (hg : 0≤g) (hh : g<h)
    (hl : 0<l) (hv : 0<v) : serial f h l v<serial f g l v := by
  unfold serial
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (add_lt_add_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hh hl) hv) _)

theorem solution_ratio (x k t : ℝ) (hx : 0<x) (hk : 0<k) (ht : 0<t) :
    k*frac (t*x)/(k*frac x)=t*(1+x)/(1+t*x) := by
  unfold frac
  field_simp

theorem solution_decade (x : ℝ) (hx : 0<x) :
    (2≤10*(1+x)/(1+10*x) ∧ 10*(1+x)/(1+10*x)≤4) ↔ 1/5≤x ∧ x≤4/5 := by
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem solution_saturation (s g l v : ℝ) (hs : 0<s) (hg : 0<g) (hl : 0<l)
    (hv : 0<v) : serial s g l v < s*v/g ∧
    serial s g l v/(s-serial s g l v*g/v)=l := by
  unfold serial
  constructor
  · rw [div_lt_div_iff₀ (by positivity) hg]
    field_simp
    linarith [mul_pos hs hv]
  · have ht : 0<s-s*l/(1+g*l/v)*g/v := by
      field_simp
      linarith [mul_pos hs hv]
    rw [div_eq_iff ht.ne']
    field_simp
    ring

theorem solution_typo :
    serial 1 (1/2) 1 1 ≠ serial 1 (1/4) 1 1 ∧
    serial 1 (1/4) 1 1=4/5 := by norm_num [serial]

theorem solution_nonident (p f g l v : ℝ) (hv : 0<v) (hl : 0<l)
    (hg : 0≤g) : serial f g l v=p ↔ f=p*(1/l+g/v) := by
  unfold serial
  rw [div_eq_iff (by positivity : 1+g*l/v≠0)]
  field_simp


theorem solution_pore_recovery (f g x y : ℝ) (h : f<g) :
    ∃! p : ℝ × ℝ, p.1+p.2*f=x ∧ p.1+p.2*g=y := by
  have h₁ : 0<g-f := by linarith
  refine ⟨(x-(y-x)/(g-f)*f,(y-x)/(g-f)),?_,?_⟩
  · dsimp
    constructor
    · ring
    · field_simp
      ring
  · rintro ⟨a,b⟩ ⟨u,v⟩
    dsimp at u v
    have e : b=(y-x)/(g-f) := by
      rw [eq_div_iff h₁.ne']
      linarith
    apply Prod.ext
    · dsimp; rw [← e]; linarith
    · exact e

theorem solution_inversion (x f : ℝ) (hx : 0<x) (hf : f<1) :
    frac x=f ↔ x=f/(1-f) := by
  rw [frac,div_eq_iff (by positivity : 1+x≠0),eq_div_iff (sub_pos.mpr hf).ne']
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.SkinPermeabilityPH
