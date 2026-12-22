import BioProblems.Statements.MeristemDimerAsymmetry
open BioProblems.Statements.MeristemDimerAsymmetry

namespace BioProblems.Proofs.MeristemDimerAsymmetry

/- PMC6127332, Table/model equations for WUS–HAM and CLV3, Methods diffusion, Figs. 1–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6127332/ -/
theorem solution_reverse (k q r w v h j : ℝ) (hk : 0<k)
    (ha : 0<1+k*w+q*r*h*w) (hb : 0<1+k*v+q*r*j*v) :
    signal k q r v j < signal k q r w h ↔ v-w<q*r*w*v*(j-h) := by
  unfold signal
  rw [div_lt_div_iff₀ hb ha]
  constructor
  · intro he
    apply lt_of_mul_lt_mul_left _ hk.le
    linarith
  · intro he
    linarith [mul_lt_mul_of_pos_left he hk]

theorem solution_perturb :
    signal 1 1 1 2 2 < signal 1 1 1 1 1 ∧
    signal 1 1 1 1 0 < signal 1 1 1 2 0 := by norm_num [signal]

theorem solution_printed : (2:ℝ)*1-1 ≠ 0 ∧ 2*((1:ℝ)-1)=0 := by norm_num

theorem solution_flux (D x y : ℝ) :
    (D*y-x)+(D*x-y)=(D-1)*(x+y) ∧
    D*(y-x)+D*(x-y)=0 ∧ x*(D*(y-x))+y*(D*(x-y))= -D*(y-x)^2 := by
  refine ⟨?_,?_,?_⟩ <;> ring

theorem solution_binding (f b g h w d : ℝ) (hu : 0<b+g) (hb : f*h*w-(b+g)*d=0) :
    d=f/(b+g)*h*w := by
  field_simp
  linarith

end BioProblems.Proofs.MeristemDimerAsymmetry
