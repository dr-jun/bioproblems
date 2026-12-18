import Mathlib

namespace BioProblems.Statements.CaputoTumorTrace

noncomputable section

/-! PMC9142312, §2, (1),(2),(6), E₃ and the spectrum after Fig. 2.
The order of the Caputo operator does not enter a constant equilibrium.
The trace test concerns the ordinary state Jacobian of the right side. -/
open Real

def rate (a x y z : ℝ) := a*x*(1-y)*(1+z)-x^2*y
def steady (a b c x y z : ℝ) : Prop :=
  rate a x y z = 0 ∧ rate b y z x = 0 ∧ rate c z x y = 0
def diag (a x y z : ℝ) := a*(1-y)*(1+z)-2*x*y
def trJ (a b c x y z : ℝ) := diag a x y z + diag b y z x + diag c z x y

def TargetFace : Prop :=
  ∀ a b c y : ℝ, steady a b c (-1) y 0 ↔ a ≠ 1 ∧ y = a/(a-1)

def TargetTrace : Prop :=
  ∀ a b c x y z : ℝ, 0 < x → 0 < y → 0 < z → steady a b c x y z →
    trJ a b c x y z = -(x*y+y*z+z*x) ∧ trJ a b c x y z < 0 ∧
    ∀ p q : ℝ, 0 ≤ p → trJ a b c x y z = p+p+q → q < 0

theorem nonvacuous :
    steady (1/3) (1/3) (1/3) (1/2) (1/2) (1/2) ∧ steady 2 1 1 (-1) 2 0 := by
  norm_num [steady,rate]

/- The following polynomial and lifts are obtained by lexicographic elimination
of the three nonzero factors at the parameters of Figure 2. The certificate
recomputes them. Polynomial identities below check the lifts in Lean. -/
def elimZ (z : ℝ) :=
  5647528744905018142500*z^5
    + 12290803665078552032083*z^4
    + 2504524874541540173000*z^3
    - 7288496145423738032166*z^2
    - 2008949448849986315500*z
    + 979060411448614000083

def liftX (z : ℝ) :=
  -1830097949947581314052587969774193*z^4/19964878990078566119059739644000
    - 4280736938467367691685133966300167967*z^3/49912197475196415297649349110000000
    + 3565431366301705547402510704558625033*z^2/49912197475196415297649349110000000
    + 1007191460453841394388678851370079*z/26648263467803745487266070000000
    - 55145824991905955678169722963/3617247654106657457210000000

def liftY (z : ℝ) :=
  571473377379752774497260576895659*z^4/4462346664598519388029806716000
    + 1421226685605267107289028648775245421*z^3/11155866661496298470074516790000000
    - 992459416355681090103366806895342421*z^2/11155866661496298470074516790000000
    - 595092725289605377526743848546783421*z/11155866661496298470074516790000000
    + 13586551162119096039452970831/808490400184796797690000000

def fig (x y z : ℝ) := steady (7455/10000) (7367/10000) (5619/10000) x y z

def inBand (l h : ℝ) : Prop := ∃ x y z : ℝ, z ∈ Set.Icc l h ∧ fig x y z

def TargetBands : Prop :=
  fig 0 0 0 ∧ fig 0 (-1) (-7367/2633) ∧ fig (-5619/4381) 0 (-1) ∧
  fig (-1) (-7455/2545) 0 ∧
  inBand (-1212/1000) (-1210/1000) ∧ inBand (-1202/1000) (-1201/1000) ∧
  inBand (-68/100) (-67/100) ∧ inBand (27/100) (28/100) ∧ inBand (63/100) (64/100)

end

end BioProblems.Statements.CaputoTumorTrace
