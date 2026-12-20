import BioProblems.Statements.MyelomaLineageSignal
open BioProblems.Statements.MyelomaLineageSignal

/- Sections III–IV, Eqs. (1)–(12).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4104531.1/PMC4104531.1.xml -/
namespace BioProblems.Proofs.MyelomaLineageSignal
noncomputable section

theorem solution_chain (n : ℕ) (f a loss outflow : ℕ → ℝ)
    (h : ∀ i, outflow (i+1)=flux (f i) (a i)) (h0 : outflow 0=0) :
    (∑ i ∈ Finset.range n, (net (f i) (a i)+outflow i-loss i)) + outflow n =
      ∑ i ∈ Finset.range n, (a i-loss i) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,h]
    unfold net flux at *
    linarith

theorem solution_switch (p x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1/2 < p*(1+x)/(1+y+x) ↔ y < (2*p-1)*(1+x) := by
  rw [lt_div_iff₀ (by positivity : 0 < 1+y+x)]
  constructor <;> intro h <;> linarith

theorem solution_invariant (p q s u v : ℝ) :
    q*(u+p*s)-p*(v+q*s)=q*u-p*v := by ring

end
end BioProblems.Proofs.MyelomaLineageSignal
