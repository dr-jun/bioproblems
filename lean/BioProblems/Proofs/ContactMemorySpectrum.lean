import BioProblems.Statements.ContactMemorySpectrum
open BioProblems.Statements.ContactMemorySpectrum

namespace BioProblems.Proofs.ContactMemorySpectrum

/- arXiv:1701.01225v1 · Two-state heading model, corr_francois, corr_params and inequalities · https://arxiv.org/abs/1701.01225v1 -/
theorem solution_discriminant (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < (u+v+a+b)^2-4*(u*v+u*b+v*a) := by
  rw [show (u+v+a+b)^2-4*(u*v+u*b+v*a)=(u-v+a-b)^2+4*a*b by ring]
  positivity
theorem solution_mean (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b) (h : v < u) :
    poly a b u v ((b*u+a*v)/(a+b)) < 0 := by
  have h1 : 0 < u-v := sub_pos.mpr h
  have eq : poly a b u v ((b*u+a*v)/(a+b)) = -(a*b*(u-v)^2/(a+b)^2) := by
    unfold poly; field_simp; ring
  rw [eq]; exact neg_neg_of_pos (by positivity)
theorem solution_spectrum (a b u v r s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : v < u) (hrs : r < s)
    (hp : ∀ z, poly a b u v z = (z-r)*(z-s)) :
    v < r ∧ r < u ∧ u < s ∧ 0 < ((b*u+a*v)/(a+b)-r)/(s-r) ∧
    ((b*u+a*v)/(a+b)-r)/(s-r) < 1 := by
  have hn : (u-r)*(u-s) < 0 := by rw [← hp]; unfold poly; nlinarith
  have hv : (v-r)*(v-s) > 0 := by rw [← hp]; unfold poly; nlinarith
  have h1 : r < u := by nlinarith
  have h2 : u < s := by nlinarith
  have h3 : v < r := by nlinarith
  have hm := solution_mean a b u v ha hb h
  rw [hp] at hm
  have h4 := sub_pos.mpr hrs
  refine ⟨h3,h1,h2,div_pos ?_ h4,(div_lt_one h4).2 ?_⟩ <;> nlinarith

end BioProblems.Proofs.ContactMemorySpectrum
