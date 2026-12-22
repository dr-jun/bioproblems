import BioProblems.Statements.TumourDamageFates
open BioProblems.Statements.TumourDamageFates

namespace BioProblems.Proofs.TumourDamageFates

/- PMC10093226, Table S1 p. 2, sections 2.1, 3.2–3.7 and Figs. 2–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10093226/ -/
theorem solution_KO_gate (sirt a k inp : Bool)
    (hk : k = false) (hi : inp = (k || a))
    (ha : a = arrestRule sirt k false inp) :
    sirt=true ∧ a=false := by
  subst k
  subst inp
  cases sirt <;> cases a <;> simp_all [arrestRule]

theorem solution_KO_no_fixed (a k inp sirt e w t g c rb m : Bool)
    (hk : k=false) (hi : inp=(k || a))
    (ha : a=arrestRule sirt k false inp)
    (hs : sirt=e) (hw : w=a)
    (ht : w=false → t=true)
    (hg : g=(t && !w))
    (hc : t=true → g=true → c=false)
    (hr : c=false → rb=true)
    (hm : rb=true → m=false)
    (he : rb=true → m=false → e=false) : False := by
  obtain ⟨hs1,ha0⟩ := solution_KO_gate sirt a k inp hk hi ha
  have hw0 := hw.trans ha0
  have ht1 := ht hw0
  have hg1 : g=true := by rw [hg,ht1,hw0]; rfl
  have hr1 := hr (hc ht1 hg1)
  have hf := he hr1 (hm hr1)
  simp [hs1,hf] at hs

theorem solution_latch (q b v u : Bool) (hb : b=(!q || v)) (hv : v=(b || (!q && u))) :
    (q=false → b=true ∧ v=true) ∧ (q=true → b=v) := by
  revert q b v u
  decide

theorem solution_extra_gate :
    arrestRule false false true true = true ∧
    (true && (!true || !true || false)) = false ∧
    ((!false || !false) && !false && !false) = true ∧
    (!(true && false))=true := by decide

end BioProblems.Proofs.TumourDamageFates
