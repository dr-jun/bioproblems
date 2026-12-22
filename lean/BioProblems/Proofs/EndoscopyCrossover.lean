import BioProblems.Statements.EndoscopyCrossover
open BioProblems.Statements.EndoscopyCrossover

namespace BioProblems.Proofs.EndoscopyCrossover

/- PMC9575225 · Statistical analysis, Figs. 2–4 (independent crossover pairs), Results · https://pmc.ncbi.nlm.nih.gov/articles/PMC9575225/ -/
set_option maxRecDepth 4096 in
theorem solution_arrows :
    follows (levelsL.zip marksL) = true ∧ follows (levelsC.zip marksC) = true ∧
    crosses (levelsL.zip marksL)=[155,155,165,175,185,175,165] ∧
    crosses (levelsC.zip marksC)=[175,175,175,195,205,195,195] := by decide

theorem solution_reversal :
    follows [(15,true),(16,false)] = true ∧ follows [(15,false),(16,true)] = false ∧
    follows [(16,false),(15,true)] = true := by decide

theorem solution_aggregate :
    (crosses (levelsL.zip marksL)).sum=1175 ∧ (crosses (levelsC.zip marksC)).sum=1315 ∧
    ((crosses (levelsL.zip marksL)).map (fun x => x*x)).sum=197975 ∧
    ((crosses (levelsC.zip marksC)).map (fun x => x*x)).sum=247975 := by decide

theorem solution_statistics :
    (1175:ℝ)/700=47/28 ∧ (1315:ℝ)/700=263/140 ∧
    (197975-(1175:ℝ)^2/7)/60000=13/1050 ∧ (247975-(1315:ℝ)^2/7)/60000=11/700 ∧
    (263:ℝ)/140-47/28=1/5 ∧ (1:ℝ)/5 ≠ 24/100 ∧
    (1:ℝ)-1175/1315=28/263 ∧ (28:ℝ)/263 ≠ 128/1000 := by norm_num

theorem solution_rounding :
    (1675:ℝ)/1000 < 47/28 ∧ (47:ℝ)/28<1685/1000 ∧
    (1875:ℝ)/1000 < 263/140 ∧ (263:ℝ)/140 < 1885/1000 ∧
    ((105:ℝ)/1000)^2 < 13/1050 ∧ (13:ℝ)/1050 < (115/1000)^2 ∧
    ((125:ℝ)/1000)^2 < 11/700 ∧ (11:ℝ)/700 < (135/1000)^2 := by norm_num

end BioProblems.Proofs.EndoscopyCrossover
