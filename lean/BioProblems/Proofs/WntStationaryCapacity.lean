import BioProblems.Statements.WntStationaryCapacity
open BioProblems.Statements.WntStationaryCapacity

namespace BioProblems.Proofs.WntStationaryCapacity

/- PMC8341982 · Mathematical model, Eqs. (6a)–(18), Tables 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8341982/ -/
theorem solution_balance (b l f h t a : ℝ) :
    stationary b l f h t a ↔ b=l ∧ f=0 ∧ h=0 ∧ t=0 ∧ a=0 := by
  unfold stationary
  constructor
  · rintro ⟨h1,_,h3,h4,h5,_,h7⟩
    exact ⟨by linarith,h3,h4,by linarith,h7⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    simp

theorem solution_capacity (D z y d p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (mass : D = y+z+d) (h : p*y=q*d) :
    y=q*(D-z)/(p+q) ∧ (0<y ↔ z<D) := by
  have hy : y=q*(D-z)/(p+q) := by
    apply (eq_div_iff (by positivity : p+q ≠ 0)).2
    rw [mass]
    nlinarith
  refine ⟨hy,?_⟩
  rw [hy,lt_div_iff₀ (by positivity : 0<p+q),zero_mul,mul_pos_iff_of_pos_left hq,sub_pos]

theorem solution_correction (k x y c z b : ℝ) (hk : 0 < k) (hx : 0 < x)
    (hb : 0 < b) (h : k*x*y=c*z+b) :
    y-c*z/(k*x)=b/(k*x) ∧ c*z/(k*x)<y := by
  have he : y-c*z/(k*x)=b/(k*x) := by
    field_simp
    nlinarith
  exact ⟨he, sub_pos.mp (he.symm ▸ (by positivity : 0<b/(k*x)))⟩

theorem solution_nuclear (v u a T j : ℝ) (h : 0<v+j)
    (hc : v*u=j*a) (ht : u+a=T) :
    a=v*T/(v+j) := by
  apply (eq_div_iff h.ne').2
  rw [← ht]
  nlinarith

end BioProblems.Proofs.WntStationaryCapacity
