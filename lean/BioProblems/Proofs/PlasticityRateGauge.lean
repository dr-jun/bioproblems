import BioProblems.Statements.PlasticityRateGauge
open BioProblems.Statements.PlasticityRateGauge

namespace BioProblems.Proofs.PlasticityRateGauge

/- PMC11269952 · Methods, Eqs. 1–20 and subsequent multi-population models · https://pmc.ncbi.nlm.nih.gov/articles/PMC11269952/ -/
theorem solution_mass (m g v u w : ℝ) :
    change m g v u w + ((v-w)*(1-m)+u*m-(g*m+v*(1-m))*(1-m)) = 0 := by
  unfold change
  ring

theorem solution_eq20_counter :
    change 0 1 1 1 1 + ((1-1)*(1-0)+1*0-(1*0+1*(1-0))*0) = 1 := by
  norm_num [change]

theorem solution_quotient (M E r q : ℝ) (h : 0 < E+M) :
    ((E+M)*(q*E)-E*(r*M+q*E))/(E+M)^2 = (E/(E+M))*(M/(E+M))*(q-r) := by
  field_simp
  ring

theorem solution_eq4_counter :
    (1:ℝ)*1-1*(2*1+1*0) ≠ 1*0*(1-2) := by norm_num

theorem solution_eq11_leak (m r q a b u v : ℝ) :
    m*r*(1-a*(1-m))+(1-m)*q*(1-b*m)-
    (m*r*(1-u*(1-m))+(1-m)*q*(1-v*m)) = m*(1-m)*(r*(u-a)+q*(v-b)) := by ring

theorem solution_eq11_counter :
    (1/2:ℝ)*(1-1/2)*(1*(1-0)+1*(0-0)) = 1/4 := by norm_num

theorem solution_alias (m g v u w z : ℝ) :
    change m (g+z) v (u+(1-m)*z) w = change m g v u w := by
  unfold change
  ring

theorem solution_valid_pair (m : ℝ) :
    change m 2 1 (2*(1-m/2)) (1+m) = change m 1 1 1 (1+m) := by
  unfold change
  ring

theorem solution_boundary (g v u w : ℝ) :
    change 0 g v u w = w ∧ change 1 g v u w = -u := by simp [change]

theorem solution_identifiable (g v u w g' v' u' w' : ℝ)
    (h : ∀ m : ℝ, 0 ≤ m → m ≤ 1 → change m g v u w = change m g' v' u' w') :
    w = w' ∧ u = u' ∧ g-v = g'-v' := by
  have ha := h 0 (by norm_num) (by norm_num)
  have hb := h 1 (by norm_num) (by norm_num)
  have hc := h (1/2) (by norm_num) (by norm_num)
  unfold change at ha hb hc
  exact ⟨by linarith,by linarith,by linarith⟩

end BioProblems.Proofs.PlasticityRateGauge
