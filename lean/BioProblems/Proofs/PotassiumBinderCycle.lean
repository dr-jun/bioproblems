import BioProblems.Statements.PotassiumBinderCycle

noncomputable section
namespace BioProblems.Proofs.PotassiumBinderCycle
open BioProblems.Statements.PotassiumBinderCycle

theorem solution_potassium (q x y z u d g F b h c : ℝ) :
    (u-d*g-x-q)+(x-y-F*b)+(y-z)+z+(q-h*c) = mass u d g F b h c := by
  unfold mass
  ring
theorem solution_binder (w h v c q : ℝ) : w-h*v-q+(q-h*c)=w-h*(v+c) := by ring
theorem solution_difference (g G Z c C k l : ℝ) :
    k*g*(Z-c)-l*c-(k*G*(Z-C)-l*C)=k*(Z-c)*(g-G)-(k*G+l)*(c-C) := by ring
theorem solution_columns (d h F a b r s t u x y z : ℝ)
    (hx : 2*a*x=d) (hy : 2*r*y=b*x) (hz : 2*t*z=s*y) :
    -d+a*x = -d/2 ∧ -b*x+r*y-F*(1+x)= -b*x/2-F*(1+x) ∧
    -s*y+t*z= -s*y/2 ∧ (1+x+y)*u-(1+x+y+z)*u= -u*z ∧
    -h = (0:ℝ)-h := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
theorem solution_periodic_unique (r D : ℝ) (hr : r<1) (hd : 0≤D) (h : D≤r*D) :
    D=0 := by nlinarith
theorem solution_renal_zero (G C d h U : ℝ) (hd : 0<d) (hb : U=d*G+h*C) :
    G=(U-h*C)/d := by rw [eq_div_iff hd.ne']; nlinarith

end BioProblems.Proofs.PotassiumBinderCycle
