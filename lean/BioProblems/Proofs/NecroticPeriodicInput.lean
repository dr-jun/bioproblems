import BioProblems.Statements.NecroticPeriodicInput

open BioProblems.Statements.NecroticPeriodicInput

/- Eqs. (1.1)–(1.5), (1.7), A1–A3, thm-1.1
   https://arxiv.org/src/2110.04688 -/
namespace BioProblems.Proofs.NecroticPeriodicInput
noncomputable section

theorem solution_monotone {d n : ℝ} {g : ℝ → ℝ} (hg : StrictMono g)
    (hd : -n ≤ g d) : Monotone (fun x => rate x (g x) d n) := by
  intro x y h
  simp only [rate]
  split_ifs with a b b
  · exact hg.monotone h
  · exact False.elim (b (a.trans_le h))
  · exact hd.trans (hg b).le
  · exact le_rfl

theorem solution_friction {a b p : ℝ} (ha : 0 < a) (hb : a < b) (hp : p < 0) :
    2*p/b > 2*p/a := by
  rw [gt_iff_lt,div_lt_div_iff₀ ha (ha.trans hb)]
  nlinarith

theorem solution_thin_shell {R m b f gap : ℝ} (hr : 0 < R) (hf : 0 < f)
    (h : R*m*f ≤ b*gap) : m ≤ b*gap/(R*f) := by
  apply (le_div_iff₀ (by positivity : 0 < R*f)).mpr
  linarith

theorem solution_contract {F : ℝ → ℝ} (hf : Antitone F) (x y : ℝ) :
    (x-y)*(F x-F y) ≤ 0 := by
  rcases le_total x y with h|h
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (hf h))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (hf h))

theorem solution_critical {q : ℝ → ℝ} (hc : Continuous q)
    (hd : ∀ x, q x < x) {a : ℕ → ℝ} (he : ∀ n, a (n+1) = q (a n)) :
    ¬ BddBelow (Set.range a) := by
  intro hb
  have ha : Antitone a := antitone_nat_of_succ_le fun n => by rw [he]; exact (hd _).le
  have ht := tendsto_atTop_ciInf ha hb
  have eq : q ∘ a = fun n => a (n+1) := funext fun n => (he n).symm
  have hp := (hc.tendsto _).comp ht
  rw [eq] at hp
  exact (hd _).ne (tendsto_nhds_unique hp (ht.comp (Filter.tendsto_add_atTop_nat 1)))

end
end BioProblems.Proofs.NecroticPeriodicInput
