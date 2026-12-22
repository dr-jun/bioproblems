import BioProblems.Statements.EmbryoCountBalance

namespace BioProblems.Proofs.EmbryoCountBalance
open BioProblems.Statements.EmbryoCountBalance

theorem solution_recurrence (n d m h x : ℤ) :
    viable n (d+h) (m+x)=viable n d m+h-x := by unfold viable;ring

theorem solution_ambiguity (n d m p q : ℤ) :
    viable n d m=viable n p q ↔ ∃ h, p=d+h ∧ q=m+h := by
  unfold viable
  constructor
  · intro x
    exact ⟨p-d,by omega,by omega⟩
  · rintro ⟨h,hp,hq⟩
    omega

theorem solution_feasibility (v d m : ℤ) :
    m ≤ v+d ↔ 0 ≤ viable v d m := by unfold viable;omega

theorem solution_counts (v d m x : ℤ) (h : x=d-m)
    (hd : 0 ≤ d) (hm : 0 ≤ m) (hc : m ≤ v-d) :
    max 0 (-x) ≤ m ∧ 2*m ≤ v-x ∧ d=m+x := by
  rw [max_le_iff]
  omega

theorem solution_converse (v m x : ℤ) (hm : max 0 (-x) ≤ m) (hu : 2*m ≤ v-x) :
    0 ≤ m+x ∧ 0 ≤ m ∧ (m+x)+m ≤ v ∧ (m+x)-m=x := by
  rw [max_le_iff] at hm
  omega

theorem solution_conditional (g a b : ℝ) (hg : g=137.4-34.9) (ha : a=27.6-4.3)
    (hb : g=a+b) : b=79.2 := by linarith

theorem solution_weighting (p q a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a*p+b*q)/(a+b)-(p+q)/2=(a-b)*(p-q)/(2*(a+b)) := by
  field_simp
  ring

end BioProblems.Proofs.EmbryoCountBalance
