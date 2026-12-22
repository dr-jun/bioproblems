import BioProblems.Statements.IodineActivityIntegral

noncomputable section
namespace BioProblems.Proofs.IodineActivityIntegral
open BioProblems.Statements.IodineActivityIntegral

theorem solution_integrand (a b u v t : ℝ) (hu : 0<u) (hv : 0<v) :
    HasDerivAt (tailFn a b u v) (-(a*Real.exp (-u*t)+b*Real.exp (-v*t))) t := by
  have h (c k : ℝ) (hk : 0<k) :
      HasDerivAt (fun x : ℝ => c/k*Real.exp (-k*x)) (-(c*Real.exp (-k*t))) t := by
    have hd : HasDerivAt (fun x : ℝ => -k*x) (-k) t := by
      simpa using (hasDerivAt_id' t).const_mul (-k)
    rw [show -(c*Real.exp (-k*t)) = c/k*(Real.exp (-k*t)*(-k)) by field_simp]
    exact hd.exp.const_mul (c/k)
  unfold tailFn
  rw [neg_add]
  exact (h a u hu).add (h b v hv)
theorem solution_area (a b u v : ℝ) : tailFn a b u v 0=area a b u v := by
  simp [tailFn,area]
theorem solution_mono_gap (a b u v : ℝ) (hu : 0<u) (hv : 0<v) :
    area a b u v * (a*u+b*v) - (a+b)^2 = a*b*(u-v)^2/(u*v) := by
  unfold area
  field_simp
  ring
theorem solution_strict_gap {a b u v : ℝ} (ha : 0<a) (hb : 0<b)
    (hu : 0<u) (hv : 0<v) (h : u≠v) :
    (a+b)^2/(a*u+b*v) < area a b u v := by
  rw [div_lt_iff₀ (by positivity)]
  apply sub_pos.mp
  rw [solution_mono_gap a b u v hu hv]
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  positivity
theorem solution_dose_contrast (a b r y m n : ℝ) (hm : 0 < m) (hn : 0<n) :
    a*r/m-b*y/n=(a-b)*r/m+b*(r-y)/m+b*y*(n-m)/(m*n) := by
  field_simp
  ring
theorem solution_initial_segment (t a b : ℝ) :
    a*t+(b-a)*t/2=t*(a+b)/2 := by ring
def interaction (fy fa my ma : ℝ) := (fy-my)-(fa-ma)
theorem solution_additive_criterion (fy fa my ma : ℝ) :
    interaction fy fa my ma=0 ↔ ∃ base age sex : ℝ,
      ma=base ∧ my=base+age ∧ fa=base+sex ∧ fy=base+age+sex := by
  unfold interaction
  constructor
  · exact fun h => ⟨ma,my-ma,fa-ma,rfl,by ring,by ring,by linarith⟩
  · rintro ⟨b,a,s,rfl,rfl,rfl,rfl⟩
    ring
theorem solution_age_sex :
    interaction 100 83 56 23= -16 ∧ interaction 90 74 47 21= -10 ∧
    (100:ℝ)*23≠83*56 ∧ (90:ℝ)*21≠74*47 := by norm_num [interaction]
theorem solution_rounding {fy fa my ma r : ℝ}
    (h1 : |fy|≤r) (h2 : |fa|≤r) (h3 : |my|≤r) (h4 : |ma|≤r) :
    |interaction fy fa my ma|≤4*r := by
  rw [abs_le] at h1 h2 h3 h4 ⊢
  unfold interaction
  constructor <;> linarith
theorem solution_integral_ambiguity (x y j k : ℝ) (h : 0<k) (d : 0<j) :
    let curve := fun t : ℝ => x+(y-x)*t/j+k*t*(j-t)
    let prim := fun t : ℝ => x*t+(y-x)*t^2/(2*j)+k*(j*t^2/2-t^3/3)
    curve 0=x ∧ curve j=y ∧ (∀ t : ℝ, HasDerivAt prim (curve t) t) ∧
      prim j-prim 0>j*(x+y)/2 := by
  dsimp
  refine ⟨by simp,by field_simp; ring,?_,?_⟩
  · intro t
    have ht := hasDerivAt_id' t
    have h2 := ht.pow 2
    have h3 := ht.pow 3
    have hd := ((ht.const_mul x).add ((h2.const_mul (y-x)).div_const (2*j))).add
      ((((h2.const_mul j).div_const 2).sub (h3.div_const 3)).const_mul k)
    convert hd using 1 <;> first | rfl | (norm_num; field_simp)
  · field_simp
    nlinarith [show 0<k*j^3 by positivity]

end BioProblems.Proofs.IodineActivityIntegral
