import BioProblems.Statements.CypReciprocalResponse
open BioProblems.Statements.CypReciprocalResponse

namespace BioProblems.Proofs.CypReciprocalResponse

/- PMC3942699 · Results, A mathematical model for miRNA function, displayed formula m1, Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3942699/ -/
theorem solution_repression (a b x y : ℝ) (h : 0 < a+b*x) (k : 0 < a+b*y)
    (hxy : x < y) : eff a b y < eff a b x ↔ 0 < b := by
  unfold eff
  rw [one_div_lt_one_div k h]
  constructor
  · intro he
    by_contra! hn
    linarith [mul_le_mul_of_nonpos_left hxy.le hn]
  · intro hb
    linarith [mul_lt_mul_of_pos_left hxy hb]
theorem solution_unique (a b u v x y : ℝ) (h : x ≠ y)
    (hx : eff a b x=eff u v x) (hy : eff a b y=eff u v y) : a=u ∧ b=v := by
  simp only [eff,one_div,inv_inj] at hx hy
  have e : b=v := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    linarith
  subst v
  exact ⟨by linarith,rfl⟩
theorem solution_nonidentifiable (a b d x : ℝ) :
    eff a b x = eff (a+d*x) (b-d) x := by
  unfold eff
  congr 1
  ring
theorem solution_secants (a b x y z : ℝ) :
    ((a+b*z)-(a+b*x))*(y-x)=((a+b*y)-(a+b*x))*(z-x) := by ring
theorem solution_population :
    eff 1 1 0 = eff 1 0 0 ∧ eff 1 1 1 = eff 2 0 1 ∧ eff 1 1 2 = eff 3 0 2 := by norm_num [eff]

end BioProblems.Proofs.CypReciprocalResponse
