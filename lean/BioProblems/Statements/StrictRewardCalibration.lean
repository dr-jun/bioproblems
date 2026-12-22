import Mathlib

namespace BioProblems.Statements.StrictRewardCalibration

/- arXiv:2505.17285v1 · Assumptions I–V, DTR Fisher Consistency, product ψ, N1–N2, F1–F2, paragraph following Necessary conditions · https://arxiv.org/abs/2505.17285v1 -/
/- The three image points of a first-stage score. The two later score
   coordinates below denote conditional returns after each first action. -/
inductive Score where
  | one
  | two
  | exceptional
  deriving DecidableEq

noncomputable def encodeChoice (x y : ℝ) : Score :=
  if y < x then .one else if x < y then .two else .exceptional

def outcome (s : Score) (x y : ℝ) : ℝ :=
  match s with
  | .one => x
  | .two => y
  | .exceptional => y

noncomputable def reward (s : Score) (x y : ℝ) : ℝ :=
  match s with
  | .one => x + y
  | .two => 2*y
  | .exceptional => x

theorem nonvacuous :
    encodeChoice 1 0 = .one ∧ encodeChoice 0 1 = .two ∧ encodeChoice 0 0 = .exceptional := by
  norm_num [encodeChoice]

end BioProblems.Statements.StrictRewardCalibration
