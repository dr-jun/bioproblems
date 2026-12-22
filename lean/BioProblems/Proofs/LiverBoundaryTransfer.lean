import BioProblems.Statements.LiverBoundaryTransfer

namespace BioProblems.Proofs.LiverBoundaryTransfer

/- PMC2747734 · Methods, Finite element method, Results and registration error · https://pmc.ncbi.nlm.nih.gov/articles/PMC2747734/ -/
open BioProblems.Statements.LiverBoundaryTransfer

theorem solution_energy (k f u v : ℝ) (h : k*u=f) :
    energy k f v-energy k f u=k*(v-u)^2/2 := by
  rw [← h]
  unfold energy
  ring

theorem solution_sign : energy 1 1 1 < energy 1 1 (-1) ∧
    energy 1 (-1) (-1) < energy 1 (-1) 1 := by norm_num [energy]

theorem solution_stationary (l r f a b u : ℝ) (h : 0 < l+r) :
    l*(u-a)+r*(u-b)=f ↔ u=node l r f a b := by
  unfold node
  rw [eq_div_iff h.ne']
  constructor <;> intro he <;> nlinarith

theorem solution_uniform_scale (l r a b z : ℝ) (hz : 0 < z) :
    node (z*l) (z*r) 0 a b=node l r 0 a b := by
  unfold node
  rw [add_zero,add_zero,← mul_add,show z*l*a+z*r*b=z*(l*a+r*b) by ring,
    mul_div_mul_left _ _ hz.ne']

theorem solution_error (l r a b x y e : ℝ) (hl : 0 < l) (hr : 0 < r)
    (hx : |x-a| ≤ e) (hy : |y-b| ≤ e) :
    |node l r 0 x y-node l r 0 a b| ≤ e := by
  unfold node
  rw [← sub_div,abs_div,abs_of_pos (add_pos hl hr), div_le_iff₀ (by positivity)]
  rw [abs_le] at hx hy ⊢
  constructor <;> nlinarith

theorem solution_octahedron (mu l x d : ℝ) (h : 0 < l+4*mu) :
    (l+2*mu)*(d-x)-2*mu*x=0 ↔ x=elastic mu l d := by
  unfold elastic
  rw [eq_div_iff h.ne']
  constructor <;> intro he <;> nlinarith

theorem solution_poisson (d : ℝ) :
    elastic 1 23 d-elastic 1 10 d = 13*d/189 := by unfold elastic; ring

theorem solution_nullmode : ∀ u : ℝ, (u-u)^2=0 := by simp

theorem solution_material_domain :
    (45:ℝ)/100 < 10/(2*(10+1)) ∧ 10/(2*(10+1)) < (47:ℝ)/100 ∧
    (47:ℝ)/100 < 23/(2*(23+1)) ∧ 23/(2*(23+1)) < (49:ℝ)/100 := by norm_num

theorem solution_grid {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K : V →ₗ[ℝ] V) (hK : Function.Injective K) (u v b : V)
    (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x • (K u+b)=0) (k : y • (K v+b)=0) :
    u=v := by
  have a := (smul_eq_zero.mp h).resolve_left hx
  have c := (smul_eq_zero.mp k).resolve_left hy
  exact hK (add_right_cancel (a.trans c.symm))

end BioProblems.Proofs.LiverBoundaryTransfer
