import BioProblems.Statements.ReceiverResistanceSplit
open BioProblems.Statements.ReceiverResistanceSplit

namespace BioProblems.Proofs.ReceiverResistanceSplit

/- PMC12958299 · Eqs. 1–18, reduced-resistances model · https://pmc.ncbi.nlm.nih.gov/articles/PMC12958299/ -/
theorem solution_increase (a b h k : ℝ)
    (hp : 0 < a*h+b) (hq : 0 < a*k+b) :
    perm a b h < perm a b k ↔ 0 < b*(k-h) := by
  unfold perm
  rw [div_lt_div_iff₀ hp hq]
  constructor <;> intro e <;> linarith

theorem solution_separate (a b c d h k : ℝ)
    (p : a*h+b ≠ 0) (q : c*h+d ≠ 0) (r : a*k+b ≠ 0) (t : c*k+d ≠ 0)
    (hu : h ≠ 0) (ku : k ≠ 0) (hk : h ≠ k)
    (m : perm a b h=perm c d h) (n : perm a b k=perm c d k) :
    a=c ∧ b=d := by
  have x := mul_left_cancel₀ hu ((div_eq_div_iff p q).mp m)
  have y := mul_left_cancel₀ ku ((div_eq_div_iff r t).mp n)
  have z : (a-c)*(h-k)=0 := by linear_combination y-x
  have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr hk))
  subst c
  exact ⟨rfl, by linarith⟩

theorem solution_flux (p q g u v : ℝ) :
    p*g+u=q*g+v ↔ (p-q)*g=v-u := by constructor <;> intro h <;> linarith

end BioProblems.Proofs.ReceiverResistanceSplit
