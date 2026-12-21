import BioProblems.Statements.IronCommitmentBalance
open BioProblems.Statements.IronCommitmentBalance

namespace BioProblems.Proofs.IronCommitmentBalance

/- Methods, model development Eqs. (1)–(29), baseline steady-state equations (22)–(29)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12171892.1/PMC12171892.1.xml -/

theorem solution_split (K M E F : ℝ) (hm : 0<M) (he : 0<E) (hf : 0≤F) :
    platelet K M E F+erythroid K M E F=K := by
  unfold platelet erythroid
  rw [← add_div,div_eq_iff (by positivity)]
  ring

theorem solution_balance (K M E F G : ℝ) (hk : 0<K) (hm : 0<M)
    (he : 0<E) (hf : 0≤F) (ho : F<G) :
    platelet K M E G<platelet K M E F ∧ erythroid K M E F<erythroid K M E G := by
  have hg := hf.trans ho.le
  have h : platelet K M E G<platelet K M E F := by
    unfold platelet
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
  exact ⟨h, by linarith [solution_split K M E F hm he hf,solution_split K M E G hm he hg]⟩

theorem solution_initial (M E F H : ℝ) :
    H*(M+E)-(M+E*F)*H=E*H*(1-F) := by ring

theorem solution_red :
    (1:ℝ)/(1+1)/1-1/1 ≠ 0 ∧ (1:ℝ)/(1+1)/1-(1-1/(1+1))/1=0 := by
  norm_num

theorem solution_corrected (T R B : ℝ) (ht : 0<T) (hr : 0<R) :
    (B*T/(R+T))/T=(B-B*T/(R+T))/R := by
  field_simp
  ring

end BioProblems.Proofs.IronCommitmentBalance
