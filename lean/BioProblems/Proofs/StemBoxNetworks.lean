import BioProblems.Statements.StemBoxNetworks
open BioProblems.Statements.StemBoxNetworks

namespace BioProblems.Proofs.StemBoxNetworks

/- arXiv:1107.0900, Modeling framework, S1/S2, General observations, Structural properties, Observations 1–2 and building blocks figure · https://arxiv.org/abs/1107.0900 -/
open Edge
theorem solution_first_faces (s a b : Edge) :
    (a ≠ activate ∧ b ≠ activate ∧ (s=activate ∨ a=inhibit) ∧
      (s=activate ∨ b=inhibit)) ↔ panelOne s a b := by
  unfold panelOne
  tauto

theorem solution_second_faces (s a b : Edge) :
    (b ≠ activate ∧ (s=activate ∨ a=activate) ∧
      (s=activate ∨ b=inhibit)) ↔ panelTwo s a b := by
  unfold panelTwo
  tauto

theorem solution_label : panelTwo activate activate absent ∧
    ¬ panelOne activate activate absent := by simp [panelOne,panelTwo]

theorem solution_face_conflict (l h k low high : ℝ) (hl : l < h) (hk : 0 < k)
    (p : low ≤ k*l) (q : k*h ≤ high) : ¬ high ≤ low := by
  linarith [mul_lt_mul_of_pos_left hl hk]

theorem solution_combinatorics :
    3^9 - (3*3^5-2*3^3) = (19008:ℕ) ∧
    6^3-(3*4-2) = (206:ℕ) ∧ 4*8^2-(4+6+6-2) = (242:ℕ) := by norm_num

end BioProblems.Proofs.StemBoxNetworks
