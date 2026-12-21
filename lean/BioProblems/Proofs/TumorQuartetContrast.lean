import BioProblems.Statements.TumorQuartetContrast
open BioProblems.Statements.TumorQuartetContrast

namespace BioProblems.Proofs.TumorQuartetContrast

/- PMC10691101 · IS and UEM definitions, Fig. 1, Theorems 1–4, Eqs. 1–16 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10691101/ -/
theorem solution_quartet (a b m f u v w : ℝ) :
    let k := (1-b)^2*(1-a)^2+b^2*a^2
    let h := 2*a*b*(1-a)*(1-b)
    (1-m)^4*((f+k*u+h*(v+w))-(f+k*v+h*(u+w))) =
      (1-m)^4*(1-a-b)^2*(u-v) := by
  dsimp
  ring
theorem solution_contrast (a b m x : ℝ) (hn : a+b≠1) (hm : m<1) (hx : 0<x) :
    0 < (1-m)^4*(1-a-b)^2*x := by
  have h1 : 1-a-b≠0 := by intro he; apply hn; linarith
  have h2 := sub_pos.mpr hm
  positivity
theorem solution_triple (a b m x y : ℝ) :
    (1-m)^3*((a^2*b-a*(1-a)*(1-b))*x+((1-a)*(1-b)^2-a*b*(1-b))*y)
      = triple a b m x y := by unfold triple; ring
theorem solution_reversal : (3/4:ℝ)+1/2 ≠1 ∧ triple (3/4) (1/2) 0 0 (1/4)<0 := by
  norm_num [triple]
theorem solution_corrected (a b m y : ℝ) (hb : b<1) (hm : m<1) (hy : 0<y) :
    0<triple a b m 0 y ↔ a+b<1 := by
  unfold triple
  rw [mul_zero,sub_zero,mul_pos_iff_of_pos_right (mul_pos (sub_pos.mpr hb) hy),
    mul_pos_iff_of_pos_left (pow_pos (sub_pos.mpr hm) 3)]
  constructor <;> intro h <;> linarith
theorem solution_general_test (a b m x y : ℝ) (hm : m<1) :
    triple a b m x y<0 ↔ (1-a-b)*((1-b)*y-a*x)<0 := by
  unfold triple
  rw [mul_assoc]
  have h := pow_pos (sub_pos.mpr hm) 3
  constructor
  · intro hn
    by_contra! hq
    exact (not_le.mpr hn) (mul_nonneg h.le hq)
  · intro hn
    exact mul_neg_of_pos_of_neg h hn
theorem solution_consistency_margin (u v U V e d : ℝ) (h1 : u-e≤U)
    (h2 : V≤v+e) (h3 : d≤u-v) (h4 : 2*e<d) : V<U := by linarith

end BioProblems.Proofs.TumorQuartetContrast
