import BioProblems.Statements.CaputoTumorTrace

open BioProblems.Statements.CaputoTumorTrace

namespace BioProblems.Proofs.CaputoTumorTrace

noncomputable section

open Real

theorem solution_face : TargetFace := by
  intro a b c y
  unfold steady rate
  constructor
  · rintro ⟨h,_,_⟩
    have ha : a ≠ 1 := by rintro rfl; linarith
    exact ⟨ha,(eq_div_iff (sub_ne_zero.mpr ha)).mpr (by linarith)⟩
  · rintro ⟨ha,h⟩
    exact ⟨by linarith [(eq_div_iff (sub_ne_zero.mpr ha)).mp h], by ring, by ring⟩

theorem solution_guard :
    (1:ℝ) ≠ 0 ∧ ∀ y : ℝ, ¬ steady 1 1 1 (-1) y 0 := by
  exact ⟨by norm_num,fun y h => ((solution_face 1 1 1 y).mp h).1 rfl⟩

theorem solution_diagonal (a x y z : ℝ) :
    HasDerivAt (fun u => rate a u y z) (diag a x y z) x := by
  have h := hasDerivAt_id' x
  convert! ((((h.const_mul a).mul_const (1-y)).mul_const (1+z)).sub
    ((h.pow 2).mul_const y)) using 1
  unfold diag
  ring

theorem solution_trace : TargetTrace := by
  intro a b c x y z hx hy hz h
  have k (p u v w : ℝ) (hu : 0 < u) (e : rate p u v w = 0) : diag p u v w = -(u*v) := by
    apply mul_left_cancel₀ hu.ne'
    unfold diag
    unfold rate at e
    linarith
  unfold trJ
  rw [k _ _ _ _ hx h.1,k _ _ _ _ hy h.2.1,k _ _ _ _ hz h.2.2]
  have hn : 0 < x*y+y*z+z*x := by positivity
  refine ⟨by ring,by linarith,?_⟩
  intro p q hp he
  linarith

theorem solution_symmetric (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    steady a a a r r r ↔ r = √(a/(a+1)) := by
  have h : 0 < a+1 := by positivity
  have e : rate a r r r = r*(a-r^2*(a+1)) := by unfold rate; ring
  simp only [steady,e,and_self,mul_eq_zero_iff_left hr.ne',sub_eq_zero]
  rw [eq_comm, ← eq_div_iff h.ne', ← Real.sqrt_inj (sq_nonneg r) (by positivity),
    Real.sqrt_sq hr.le]

theorem solution_lifts (z : ℝ) (hz : elimZ z = 0) : fig (liftX z) (liftY z) z := by
  let x := liftX z
  let y := liftY z
  have e0 : 7455/10000*(1-y)*(1+z)-x*y = 0 := by
    calc
      _ = elimZ z * (462968983263623699455901963765525704060761445491*z^3/222725527926225364436301562401601891902910634296506622760000000000
            - 284615477724250940610337821901076288210027953221071*z^2/556813819815563411090753906004004729757276585741266556900000000000000
            - 17715025590436442301390063490672153016450068709*z/18875044739510624104771318847593380669738189347161578200000000000
            + 139002281930251040141221865069734470762592242416071/556813819815563411090753906004004729757276585741266556900000000000000) := by
          dsimp [x,y,liftX,liftY,elimZ]
          ring
      _ = 0 := by rw [hz,zero_mul]
  have e1 : 7367/10000*(1-z)*(1+x)-y*z = 0 := by
    calc
      _ = elimZ z * (-18677021894292784707747/1742434813859106858040938777430100000000000) := by
          dsimp [x,y,liftX,liftY,elimZ]
          ring
      _ = 0 := by rw [hz,zero_mul]
  have e2 : 5619/10000*(1-x)*(1+y)-z*x = 0 := by
    calc
      _ = elimZ z * (1388906949790871098367705891296577112182284336473*z^3/1189137896028966174246137546191147313950403813649261200000000000000
            - 853846433172752821831013465703228864630083859663213*z^2/2972844740072415435615343865477868284876009534123153000000000000000000
            - 53145076771309326904170190472016459049350206127*z/100774397968556455444587927643317568978847780817734000000000000000
            + 493498774601687176116912514505579718476517078553213/2972844740072415435615343865477868284876009534123153000000000000000000) := by
          dsimp [x,y,liftX,liftY,elimZ]
          ring
      _ = 0 := by rw [hz,zero_mul]

  change rate (7455/10000) x y z = 0 ∧ rate (7367/10000) y z x = 0 ∧
    rate (5619/10000) z x y = 0
  unfold rate
  exact ⟨by linear_combination x*e0,by linear_combination y*e1,by linear_combination z*e2⟩

private theorem band (l h : ℝ) (lh : l ≤ h)
    (hs : elimZ l ≤ 0 ∧ 0 ≤ elimZ h ∨ elimZ h ≤ 0 ∧ 0 ≤ elimZ l) : inBand l h := by
  have hc : ContinuousOn elimZ (Set.Icc l h) := by unfold elimZ; fun_prop
  have hm : (0:ℝ) ∈ elimZ '' (Set.Icc l h) := by
    rcases hs with h₁ | h₂
    · exact intermediate_value_Icc lh hc h₁
    · exact intermediate_value_Icc' lh hc h₂
  obtain ⟨z,hz,e⟩ := hm
  exact ⟨_,_,_,hz,solution_lifts z e⟩

/-- Four explicit points and five disjoint z intervals, none containing
the z coordinates of those four. The real count includes negative cells. -/
theorem solution_bands : TargetBands := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [fig,steady,rate]
  · norm_num [fig,steady,rate]
  · norm_num [fig,steady,rate]
  · norm_num [fig,steady,rate]
  all_goals apply band <;> norm_num [elimZ]

end

end BioProblems.Proofs.CaputoTumorTrace
