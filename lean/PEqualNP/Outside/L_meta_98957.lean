import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98957

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.not, [15]⟩], 17⟩

private lemma fanIn : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma ordered (k : ℕ) (g : Gate) (hg : witness.gates[k]? = some g) :
    ∀ a ∈ g.inputs, a < 5 + k := by
  have hk : k < 13 := by
    by_contra hn
    have he : witness.gates[k]? = none := List.getElem?_eq_none (by simpa [witness] using (Nat.le_of_not_gt hn))
    rw [he] at hg
    cases hg
  interval_cases k <;> change some _ = some g at hg <;> cases hg <;> decide

private def input (a b c d e : Bool) : Fin 5 → Bool := ![a, b, c, d, e]

private lemma tables (a b c d e : Bool) :
    (witness.wires (List.ofFn (input a b c d e))).getD 17 false =
      (87495999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (input a b c d e)) ∧
    (witness.wires (List.ofFn (input a b c d e))).getD 16 false =
      (4294507688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (input a b c d e)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

private lemma asInput (x : Fin 5 → Bool) : input (x 0) (x 1) (x 2) (x 3) (x 4) = x := by
  funext i
  fin_cases i <;> rfl

end PEqualNP.Outside.L_meta_98957

theorem PEqualNP.Outside.L_meta_98957 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k) ∧ ∃ i j : ℕ, i < 5 + C.size ∧ j < 5 + C.size ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD i false = (87495999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD j false = (4294507688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98957.witness, PEqualNP.Outside.L_meta_98957.fanIn, by decide, PEqualNP.Outside.L_meta_98957.ordered, 17, 16, by decide, by decide, ?_, ?_⟩
  · intro x
    simpa only [PEqualNP.Outside.L_meta_98957.asInput] using (PEqualNP.Outside.L_meta_98957.tables (x 0) (x 1) (x 2) (x 3) (x 4)).1
  · intro x
    simpa only [PEqualNP.Outside.L_meta_98957.asInput] using (PEqualNP.Outside.L_meta_98957.tables (x 0) (x 1) (x 2) (x 3) (x 4)).2
