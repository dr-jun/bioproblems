import BioProblems.Statements.RadiationDamageOrder
open BioProblems.Statements.RadiationDamageOrder

namespace BioProblems.Proofs.RadiationDamageOrder

/- PMC4711806 · Fig. 1, RD and TLK models, Eqs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4711806/ -/
theorem solution_RD (x y r a b c v w p q : ℝ) :
    (a*r-(v+p*r)*x)+(b*r-(w+q*r)*y+p*r*x)+(c*r+q*r*y)
      =(a+b+c)*r-v*x-w*y := by ring

theorem solution_TLK (x y r a b c v w p q f g h : ℝ) :
    (a*r-(v+p)*x-(f*x+h*y)*x)+(b*r-(w+q)*y-(g*y+h*x)*y)+
    (c*r+p*x+q*y)=(a+b+c)*r-loss x y v w f g h := by unfold loss; ring

theorem solution_closure (x y v a : ℝ) :
    loss x y v v a a a=v*(x+y)+a*(x+y)^2 := by unfold loss; ring

theorem solution_riccati (a b c z m n : ℝ)
    (hm : c=b*m+a*m^2) (hn : b= -a*(m+n)) (hz : z ≠ 1) :
    let w := (m-n*z)/(1-z)
    c-b*w-a*w^2 = -a*(m-n)^2*z/(1-z)^2 := by
  dsimp
  rw [hm,hn]
  have h : 1-z ≠ 0 := sub_ne_zero.mpr hz.symm
  field_simp
  ring

end BioProblems.Proofs.RadiationDamageOrder
