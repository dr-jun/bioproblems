import BioProblems.Statements.GraftCloneFragmentation
open BioProblems.Statements.GraftCloneFragmentation

namespace BioProblems.Proofs.GraftCloneFragmentation

/- PMC8351876, STAR Methods, Mathematical modeling, fragmentation and migration, Eqs. (S1)–(S10) · https://pmc.ncbi.nlm.nih.gov/articles/PMC8351876/ -/
theorem solution_fragment (k u : ℝ) :
    drift (k-1) u=u*(k-1)^2/2 := by unfold drift; ring

theorem solution_dispersion (x y u : ℝ) :
    drift x u+drift y u-2*drift ((x+y)/2) u=u*(x-y)^2/4 := by unfold drift;ring

theorem solution_counter :
    (1:ℝ)+3=2+2 ∧ drift 1 1+drift 3 1>2*drift 2 1 := by norm_num [drift]

theorem solution_conditional (s m n : ℝ) (hs : 0<s) :
    m/s=n ↔ m=n*s := div_eq_iff hs.ne'

theorem solution_rate (u a b c : ℝ) (hu : 0≤u) (ha : 0≤a) (hb : a≤b)
    (hc : c=u*a) : 0≤c ∧ c≤u*b := by
  rw [hc]
  exact ⟨mul_nonneg hu ha,mul_le_mul_of_nonneg_left hb hu⟩

theorem solution_unoccupied (m u : ℝ) (hm : 0 < m) (hu : 0<u) :
    0 < drift m u := by unfold drift; positivity

end BioProblems.Proofs.GraftCloneFragmentation
