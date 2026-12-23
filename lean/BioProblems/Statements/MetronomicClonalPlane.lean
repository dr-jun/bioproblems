import Mathlib

namespace BioProblems.Statements.MetronomicClonalPlane

/- PMC8125381 · §§2.2, 3, Figs S3–S4 (cancers-13-02239-s001.zip, SHA256 98433fe85bf1710ab53f959d1908d446a32f828cd059f79cb6ebf2be4e6ec54e) · https://pmc.ncbi.nlm.nih.gov/articles/PMC8125381/ -/
def inPlane (x y : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1

noncomputable def fx (a u x y : ℝ) := a*x*(u-x-y)
noncomputable def fy (b l x y : ℝ) := b*y*(1-l*x-y)

theorem nonvacuous : inPlane (1/4) (1/2) ∧ fx 1 (3/4) (1/4) (1/2) = 0 ∧
    fy 1 2 (1/4) (1/2) = 0 := by norm_num [fx, fy, inPlane]

end BioProblems.Statements.MetronomicClonalPlane
