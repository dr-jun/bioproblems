import BioProblems.Statements.PropofolCompartmentSpectrum
open BioProblems.Statements.PropofolCompartmentSpectrum

namespace BioProblems.Proofs.PropofolCompartmentSpectrum

/- Methods and Results, Eqs. (1)–(9) and parameter tables
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4355445.1/PMC4355445.1.xml -/

theorem solution_coalescence (V L a b r z h : ℝ) :
    impedance V L a b r r z = impedance V L (a+h) (b-h) r r z := by
  unfold impedance
  ring

theorem solution_conservation (I L a b p x y : ℝ) :
    I-L*p-a*p+a*x-b*p+b*y+(a*p-a*x)+(b*p-b*y)=I-L*p := by ring

theorem solution_dissipation (L a b p x y : ℝ) :
    p*(-L*p-a*p+a*x-b*p+b*y)+x*(a*p-a*x)+y*(b*p-b*y)=
      -(L*p^2+a*(p-x)^2+b*(p-y)^2) := by ring

theorem solution_residue (r q a : ℝ) (hp : r ≠ q) :
    (-r*a*(q-r))/(q-r) = -r*a := by
  rw [div_eq_iff (sub_ne_zero.mpr hp.symm)]

theorem solution_occupancy (K x : ℝ) (hk : 0<K) (hx : 0≤x) :
    (x/(K+x))/(1-x/(K+x))=x/K := by
  have h : 1-x/(K+x)=K/(K+x) := by field_simp; ring
  rw [h]
  field_simp

end BioProblems.Proofs.PropofolCompartmentSpectrum
