import BioProblems.Statements.HepaticSwitchSource
open BioProblems.Statements.HepaticSwitchSource

/- STAR Methods, bifurcation diagrams, three coupled equations, hysteresis and Wiener process.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC9437857.1/PMC9437857.1.xml -/
namespace BioProblems.Proofs.HepaticSwitchSource
noncomputable section

theorem solution_index (l k x z : ℝ) (hk : 0<k) (hx : 0≤x) (hz : 0≤z) :
    hill l k z-hill l k x=(l-1)*k*(z-x)/((k+z)*(k+x)) := by
  unfold hill
  field_simp
  ring

theorem solution_graph (l k x z : ℝ) (hk : 0<k) (hx : 0≤x) (hz : 0≤z) :
    hill l k z=hill l k x ↔ l=1 ∨ z=x := by
  rw [← sub_eq_zero, solution_index l k x z hk hx hz]
  have hn : (k+z)*(k+x) ≠ 0 := by positivity
  simp [div_eq_zero_iff,hn,mul_eq_zero,hk.ne',sub_eq_zero]

theorem solution_counterexample :
    hill (1/2) 1 2 ≠ hill (1/2) 1 1 ∧
    (6201:ℝ)>6200 ∧ (10000:ℝ)<11000 ∧ (11000:ℝ)<17500 := by
  norm_num [hill]

theorem solution_increment (dt f g : ℝ) (h : 0 ≤ dt) :
    (g*Real.sqrt dt)^2=g^2*dt ∧
    (dt*f+g*Real.sqrt dt + (dt*f-g*Real.sqrt dt))/2=dt*f := by
  rw [mul_pow,Real.sq_sqrt h]
  exact ⟨rfl,by ring⟩

end
end BioProblems.Proofs.HepaticSwitchSource
