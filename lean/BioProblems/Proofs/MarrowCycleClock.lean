import BioProblems.Statements.MarrowCycleClock

noncomputable section
namespace BioProblems.Proofs.MarrowCycleClock
open BioProblems.Statements.MarrowCycleClock

theorem solution_conservation (a b c x y z : ℝ) :
    g1 a c x z + syn a b c x y z + g2 b c y z = c*z*(1-(x+y+z)) := by
  unfold g1 syn g2; ring

theorem solution_identify (a b c x y z h : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hs : x+y+z=1) (hc : h=c*z) :
    (g1 a c x z = 0 ∧ syn a b c x y z = 0 ∧ g2 b c y z = 0) ↔
    (a=h*(2-x)/x ∧ b=h*(1+z)/y ∧ c=h/z) := by
  rw [eq_div_iff hx.ne', eq_div_iff hy.ne',eq_div_iff hz.ne']
  subst h
  unfold g1 syn g2
  constructor
  · rintro ⟨h1,_,h3⟩
    exact ⟨by linarith, by linarith, rfl⟩
  · rintro ⟨h1,h2,_⟩
    exact ⟨by linarith, by linarith [congrArg (fun t => c*z*t) hs], by linarith⟩

theorem solution_clock_ambiguity (p a b c x y z : ℝ) :
    g1 (p*a) (p*c) x z = p*g1 a c x z ∧
    syn (p*a) (p*b) (p*c) x y z = p*syn a b c x y z ∧
    g2 (p*b) (p*c) y z = p*g2 b c y z := by
  unfold g1 syn g2
  exact ⟨by ring,by ring,by ring⟩

theorem solution_printed_brdU (a c : ℝ) (hc : 0<c) :
    a*0-c*1-c*1*0 < 0 := by linarith

theorem solution_labelled_mass (a c h x y z : ℝ) :
    (2*c*z-a*x-h*x)+(a*x+(h-c*z)-h*y)+(-c*z-h*z) = h*(1-(x+y+z)) := by ring

theorem solution_clock_unique (a b c h k : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hl : 0≤h) (hh : 0≤k)
    (h1 : (h+a)*(h+b)*(h+c) = 2*a*b*c)
    (h2 : (k+a)*(k+b)*(k+c) = 2*a*b*c) : h = k := by
  have mono : StrictMonoOn (fun x : ℝ => (x+a)*(x+b)*(x+c)) (Set.Ici 0) := by
    intro x hx y hy hxy
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    exact mul_lt_mul_of_pos_of_nonneg'
      (mul_lt_mul_of_pos_of_nonneg' (by linarith) (by linarith) (by positivity) (by positivity))
      (by linarith) (by positivity) (by positivity)
  exact mono.injOn hl hh (h1.trans h2.symm)

end BioProblems.Proofs.MarrowCycleClock
