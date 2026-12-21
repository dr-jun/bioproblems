import Mathlib

namespace BioProblems.Statements.AktSuppBalance

/- PMC6354781, supplemental Tables S3–S4, reactions 6, 7, 17, 18 and species 9, 13, 15–17, 23, 31, 33, 34, 36 · https://doi.org/10.1016/j.isci.2019.01.015 -/
noncomputable def balance (u v w x y z j k a b c : ℝ) :=
  (j-w+k+a*c)+(-u-v+w-x-y-z)+v+x+(u-j)+(y-k)+(z-b*c)
theorem nonvacuous : balance 0 0 0 0 0 2 0 0 1 1 1=0 := by norm_num [balance]

end BioProblems.Statements.AktSuppBalance
