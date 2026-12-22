import BioProblems.Statements.EpithelialGapCoupling
open BioProblems.Statements.EpithelialGapCoupling

namespace BioProblems.Proofs.EpithelialGapCoupling

/- PMC4510701 · Mathematical model (1)–(3), Fig. 6, Methods In silico model · https://pmc.ncbi.nlm.nih.gov/articles/PMC4510701/ -/
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem solution_superposition (u v : E) (F G : E → ℝ) (hu : solves u F) (hv : solves v G)
    (a b : ℝ) : solves (a • u+b • v) (fun z => a*F z+b*G z) := by
  intro z
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hu z, hv z]
theorem solution_unique (u v : E) (F : E → ℝ) (hu : solves u F) (hv : solves v F) :
    u = v := by
  have h : inner ℝ (u-v) (u-v) = 0 := by
    rw [inner_sub_left, hu _, hv _, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)
theorem solution_reciprocity (u v : E) (F G : E → ℝ) (hu : solves u F) (hv : solves v G) :
    F v=G u := by rw [← hu v, ← hv u, real_inner_comm]
theorem solution_work (u v : E) (F G : E → ℝ) (hu : solves u F) (hv : solves v G)
    (a b : ℝ) :
    0 ≤ a^2*F u+2*a*b*F v+b^2*G v := by
  have h : 0 ≤ inner ℝ (a • u + b • v) (a • u + b • v) := real_inner_self_nonneg
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, hu u, hu v, hv u, hv v,
    ← solution_reciprocity u v F G hu hv] at h
  linarith
theorem solution_force (f g k : ℝ) (hg : 0 < g) :
    0 < f-g*k ↔ k < f/g := by
  rw [lt_div_iff₀ hg]
  constructor <;> intro h <;> linarith
theorem solution_geometry (f g p q k l : ℝ) (hd : k ≠ l)
    (h1 : f-g*k=p-q*k) (h2 : f-g*l=p-q*l) : f=p ∧ g=q := by
  have h : (g-q)*(k-l)=0 := by linarith
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hd))
  subst q
  exact ⟨by linarith, rfl⟩
theorem solution_sign (t : ℝ) : t = -t ↔ t=0 := by constructor <;> intro h <;> linarith
theorem solution_gram (a b c : ℝ) (ha : 0<a)
    (h : ∀ x y : ℝ,0 ≤ x^2*a+2*x*y*b+y^2*c) : b^2 ≤ a*c := by
  have h' := h (-b) a
  exact le_of_mul_le_mul_left (by nlinarith : a*b^2 ≤ a*(a*c)) ha
theorem solution_moving (f g k1 k2 : ℝ) :
    (f-g*k2)-(f-g*k1) = -g*(k2-k1) := by ring
theorem solution_circle (f g r : ℝ) (hr : 0 < r) :
    f-g*(-1/r) = f+g/r := by
  field_simp
  ring
theorem solution_edge_rates (u : E) (F G : E → ℝ) (f g : ℝ)
    (h : solves u (fun z => f*F z+g*G z)) (hu : u ≠ 0) :
    0 < f*F u+g*G u := by
  rw [← show inner ℝ u u = f*F u+g*G u from h u]
  exact lt_of_le_of_ne real_inner_self_nonneg (Ne.symm fun hn => hu (inner_self_eq_zero.mp hn))
theorem solution_rate_recovery (a b c f g : ℝ) (h : a*c-b^2 ≠ 0) :
    (c*(a*f+b*g)-b*(b*f+c*g))/(a*c-b^2)=f ∧
    (a*(b*f+c*g)-b*(a*f+b*g))/(a*c-b^2)=g := by
  constructor <;> rw [div_eq_iff h] <;> ring

end BioProblems.Proofs.EpithelialGapCoupling
