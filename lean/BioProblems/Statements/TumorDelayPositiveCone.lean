import Mathlib

namespace BioProblems.Statements.TumorDelayPositiveCone

noncomputable section

/-! Dehingia et al., PMC8546790. Audit of (2.2)–(2.3), Theorem 3.1 and
(3.3)–(3.5). a,b,c,d denote a₁,a₂,a₃,a₄. Delay one, a=b=2 and c=d=1
in the first method-of-steps firstStep. Both x and y have constant histories. -/

open Real

def past (s : ℝ) := min 1 (1/4 - 3*s/2)
def path (t : ℝ) := 1 - 3/4*exp t
def rhsX (x yd zd : ℝ) := -x + yd*zd/(1+zd)
def rhsY (a b c x y : ℝ) := a*x-b*y+c
def rhsZ (d z yd zd : ℝ) := d*z-yd*zd

def TargetEscape : Prop :=
  Continuous past ∧ (∀ s ∈ Set.Icc (-1:ℝ) 0, 0 < past s) ∧ past 0 = path 0 ∧
  (∀ t ∈ Set.Icc (0:ℝ) (1/2),
    HasDerivAt (fun _ : ℝ => (1/2:ℝ)) (rhsX (1/2) 1 (past (t-1))) t ∧
    HasDerivAt (fun _ : ℝ => (1:ℝ)) (rhsY 2 2 1 (1/2) 1) t ∧
    HasDerivAt path (rhsZ 1 (path t) 1 (past (t-1))) t) ∧ path (1/2) < 0

/-- Constant delayed product P. At zero current burden the derivative is -P. -/
def firstStep (d P z₀ t : ℝ) := P/d + (z₀-P/d)*exp (d*t)
def TargetThreshold : Prop :=
  ∀ d P z₀ t : ℝ, 0 < d →
  firstStep d P z₀ 0 = z₀ ∧
  HasDerivAt (firstStep d P z₀) (d*firstStep d P z₀ t - P) t ∧
  (0 ≤ firstStep d P z₀ t ↔ P/d*(1-exp (-(d*t))) ≤ z₀)

def steady (a b c d x y z : ℝ) : Prop :=
  rhsX x y z = 0 ∧ rhsY a b c x y = 0 ∧ rhsZ d z y z = 0

def TargetEquilibria : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
  ¬ steady a b c d 0 0 0 ∧ steady a b c d 0 (c/b) 0 ∧
  ((∃ x y z, 0 < x ∧ 0 < y ∧ 0 < z ∧ steady a b c d x y z) ↔
    (b-a)*d < c ∧ c < b*d)

/-- λI−J from (3.3), with E standing for exp(-λΔ). Polynomial identity over ℂ. -/
def pencil (a b d y z l E : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![l+1, -z/(1+z)*E, -y/(1+z)^2*E; -a,l+b,0; 0,z*E,l-d+y*E]

def printed (a b d y z l E : ℂ) :=
  l^3 + (1+b-d+y*E)*l^2 + (b-d-b*d+(b*y+y-a*z/(1+z))*E)*l +
    (-b*d+(a*d*z/(1+z)+b*y)*E)

def TargetSpectrum : Prop :=
  ∀ a b d y z l E : ℂ, 1+z ≠ 0 →
  (pencil a b d y z l E).det = printed a b d y z l E - a*y*z^2*E^2/(1+z)^2

theorem nonvacuous :
    steady 2 2 1 1 (1/2) 1 1 ∧ past 0 = 1/4 ∧ past (-1) = 1 := by
  norm_num [steady, rhsX, rhsY, rhsZ, past]

end

end BioProblems.Statements.TumorDelayPositiveCone
