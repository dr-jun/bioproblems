import BioProblems.Statements.DexCoexistenceSpectrum

/- 10.1371/journal.pcbi.1009504 • Eqs (1)–(10), Fig 5 and its discussion
   Table 2 positive base rates, signed drug effects, frozen time and original clearance system. Both destabilization and Hopf return, all boundaries including zero effective death, zero growth and vanishing discriminant. See the accompanying proof for the analytical steps. -/
namespace BioProblems.Proofs.DexCoexistenceSpectrum
open BioProblems.Statements.DexCoexistenceSpectrum
noncomputable section

theorem solution_positive_iff (r d b k l : ℝ) (hk : 0 < k) (hl : 0 < l) :
    (∃ x y, coexist r d b k l x y) ↔ 0 < d ∧ b*d < l*r := by
  constructor
  · rintro ⟨x,y,hx,hy,rfl,rfl⟩
    exact ⟨by positivity, by linarith [show 0 < l*k*y by positivity]⟩
  rintro ⟨hd, hr⟩
  have hx : 0 < d/l := by positivity
  have hy : 0 < r-b*(d/l) := by
    apply pos_of_mul_pos_left _ hl.le
    field_simp
    linarith
  refine ⟨d/l,(r-b*(d/l))/k,hx,by positivity,?_,?_⟩ <;> field_simp
  ring

theorem solution_no_hopf {b k l x y w : ℝ} (hb : 0 < b)
    (hw : w ≠ 0) : char b k l x y (↑w * Complex.I) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp [char,pow_two] at hi hr
  have hx : x = 0 := by
    by_contra hn
    simp [hb.ne', hn, hw] at hi
  subst x
  simp [hw] at hr

theorem solution_left_half_plane {b k l x y : ℝ} (hb : 0 < b)
    (hk : 0 < k) (hl : 0 < l) (hx : 0 < x) (hy : 0 < y)
    (z : ℂ) (h : char b k l x y z = 0) : z.re < 0 := by
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp [char,pow_two] at hi hr
  by_contra! hz
  have hp : 0 < 2*z.re+b*x := by positivity
  have hz' : z.im = 0 := (mul_eq_zero.mp
    (show (2*z.re+b*x)*z.im = 0 by linarith)).resolve_left hp.ne'
  rw [hz'] at hr
  linarith [sq_nonneg z.re, show 0 ≤ b*x*z.re by positivity,
    show 0 < k*l*x*y by positivity]

theorem solution_zero_boundary (b k l y : ℝ) (z : ℂ) :
    char b k l 0 y z = z^2 ∧ char b k l y 0 0 = 0 := by simp [char]

theorem solution_focus (r d b k l x y : ℝ)
    (hc : coexist r d b k l x y) (hl : 0 < l) :
    (b*x)^2-4*k*l*x*y < 0 ↔ r/d > b/l + (b/(2*l))^2 := by
  obtain ⟨hx,_,rfl,rfl⟩ := hc
  field_simp
  simp only [mul_neg_iff, hx, not_lt_of_ge hx.le, true_and, false_and, or_false]
  constructor <;> intro h <;> linarith

theorem solution_sign_audit :
    field 1 1 1 1 1 1 1 ≠ field 0 2 1 1 1 1 1 ∧
    (field 0 2 1 1 1 1 1).1 < (field 1 1 1 1 1 1 1).1 ∧
    (field 0 2 1 1 1 1 1).2 < (field 1 1 1 1 1 1 1).2 := by
  norm_num [field]

theorem solution_drug (r d b k l x y c e D : ℝ) :
    field (r-c*D) (d+e*D) b k l x y =
    ((field r d b k l x y).1-c*D*x,(field r d b k l x y).2-e*D*y) := by
  simp only [field, Prod.mk.injEq]
  constructor <;> ring

theorem solution_dulac {x y : ℝ} (hx : x ≠ 0) (hy : 0 < y)
    (r d b k l : ℝ) (hb : 0 < b) :
    (field r d b k l x y).1/(x*y) = (r-b*x-k*y)/y ∧
    (field r d b k l x y).2/(x*y) = (l*x-d)/x ∧ -b/y < 0 := by
  refine ⟨?_,?_,div_neg_of_neg_of_pos (neg_neg_of_pos hb) hy⟩ <;>
    simp only [field] <;> field_simp

/-- At the tumour-only equilibrium the two diagonal entries are
    -r and l*r/b-d. Both can be negative inside Table 2. -/
theorem solution_boundary_example :
    field 1 2 1 1 1 1 0 = (0,0) ∧ (-1:ℝ) < 0 ∧
    (1:ℝ)*1/1-2 < 0 ∧ field (-1) 1 1 1 1 0 0 = (0,0) := by
  norm_num [field]

theorem solution_boundary_criterion (r b l d : ℝ) (hb : 0 < b) :
    (-r < 0 ∧ l*(r/b)-d < 0) ↔ 0 < r ∧ l*r < d*b := by
  rw [neg_lt_zero,sub_neg,← mul_div_assoc,div_lt_iff₀ hb]

end
end BioProblems.Proofs.DexCoexistenceSpectrum
