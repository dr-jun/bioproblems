import BioProblems.Statements.FibrilReorientation
open BioProblems.Statements.FibrilReorientation

namespace BioProblems.Proofs.FibrilReorientation

/- §§2.1–2.5, Eqs. (1)–(14), Results §§3.1–3.4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10705683.1/PMC10705683.1.xml -/

theorem solution_cancellation (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : -1 ≤ x) :
    normSq a b x=0 ↔ a=b ∧ x= -1 := by
  unfold normSq
  have h : 0 ≤ 2*a*b*(1+x) := mul_nonneg (by positivity) (by linarith)
  constructor
  · intro hz
    have e : a=b := by nlinarith [sq_nonneg (a-b)]
    exact ⟨e, by
      have he : 2*a*b*(1+x)=0 := by nlinarith [sq_nonneg (a-b)]
      have z := (mul_eq_zero.mp he).resolve_left (by positivity)
      linarith⟩
  · rintro ⟨rfl,rfl⟩
    ring

theorem solution_turn (a b x N : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : -1 < x) (hy : x < 1) (hn : 0 < N) (hs : N^2=normSq a b x) :
    x < (a*x+b)/N := by
  unfold normSq at hs
  rw [lt_div_iff₀ hn]
  have hp : 0 < a*b := by positivity
  have lo : a-b < N := by nlinarith [mul_pos hp (show 0 < x+1 by linarith)]
  have hi : N < a+b := by nlinarith [mul_pos hp (show 0 < 1-x by linarith)]
  have mid : a-N < b := by linarith
  rcases le_total a N with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy.le)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+1 by linarith)]

end BioProblems.Proofs.FibrilReorientation
