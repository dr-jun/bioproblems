import BioProblems.Statements.PsoriaticKeratinocyteBooleanNetwork
import BioProblems.Statements.PsoriasisAsyncRepair
open BioProblems.Statements.PsoriasisAsyncRepair

namespace BioProblems.Proofs.PsoriasisAsyncRepair

/- PMC8633970, Fig 3, Methods, Tables S2/S3, original GINsim 88-node step · https://doi.org/10.1016/j.isci.2021.103451 -/
open BioProblems.Statements.PsoriaticKeratinocyteBooleanNetwork
def repaired (s : PsoKCState) : PsoKCState :=
  { step s with FLG := rescue (step s).FLG s.VDR s.IL17R s.IL22R s.IFNGR s.TNFRSF1A s.STAT1 s.ERK1_2 }
theorem solution_validation (s : PsoKCState) (h : s.IL22R=true) : repaired s=step s := by
  simp [repaired,rescue,h]
theorem solution_marker_sink (s : PsoKCState) (b : Bool) :
    step {s with FLG:=b}=step s := by rfl
theorem solution_reachable (s : PsoKCState) (hs : IsFixedPoint s) (hv : s.VDR=true)
    (ha : s.IL17R=false) (hb : s.IL22R=false) (hc : s.IFNGR=false)
    (hd : s.TNFRSF1A=false) (he : s.STAT1=false) (hf : s.ERK1_2=false) :
    repaired s={s with FLG:=true} ∧ repaired {s with FLG:=true}={s with FLG:=true} := by
  unfold IsFixedPoint at hs
  have k : repaired s={s with FLG:=true} := by
    simp [repaired,hs,rescue,hv,ha,hb,hc,hd,he,hf]
  exact ⟨k,k⟩
def baseline : PsoKCState :=
  canonicalState ⟨false,false,false,false,false,false,true,false,false⟩ false
theorem solution_counter : step baseline=baseline ∧ baseline.FLG=false ∧
    repaired baseline={baseline with FLG:=true} ∧
    repaired {baseline with FLG:=true}={baseline with FLG:=true} := by
  exact ⟨rfl,rfl,rfl,rfl⟩
theorem solution_trap_bound (q : ℝ) (_hq : 0<q) (hu : q≤1)
    (x : ℕ → ℝ) (hx : x 0≤1) (hs : ∀ n, x (n+1)≤(1-q)*x n) :
    ∀ n, x n≤(1-q)^n := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ']
    exact (hs n).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hu))
theorem solution_cycle_weight :
    ((7+6+4+1+2+4+8+8+8+1:ℝ)/49)=1 ∧ ((4+4+8+8:ℝ)/49)<1 := by norm_num

end BioProblems.Proofs.PsoriasisAsyncRepair
