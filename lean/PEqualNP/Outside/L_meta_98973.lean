import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98973

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit where
  gates := [
    ⟨.or, [1, 2]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [5, 17]⟩,
    ⟨.or, [14, 18]⟩]
  output := 13

private theorem fanin : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

private theorem order (k : ℕ) (g : Gate) (hg : circuit.gates[k]? = some g) :
    ∀ a ∈ g.inputs, a < 6 + k := by
  have hk : k < 14 := by
    by_contra! hn
    rw [List.getElem?_eq_none (show circuit.gates.length ≤ k from hn)] at hg
    cases hg
  interval_cases k <;>
    (have he : _ = some g := hg
     change some _ = some g at he
     injection he with he
     subst g
     simp)

private def bits (a b c d e f : Bool) : Fin 6 → Bool :=
  ![a, b, c, d, e, f]

private theorem bits_eq (x : Fin 6 → Bool) :
    bits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = x := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem tables : ∀ a b c d e f : Bool,
    let x := bits a b c d e f
    (circuit.wires (List.ofFn x)).getD 13 false =
      (6293639738932330495 : ℕ).testBit (tableIndex x) ∧
    (circuit.wires (List.ofFn x)).getD 19 false =
      (18374403883641404416 : ℕ).testBit (tableIndex x) := by
  decide +kernel

private theorem first (x : Fin 6 → Bool) :
    (circuit.wires (List.ofFn x)).getD 13 false =
      (6293639738932330495 : ℕ).testBit (tableIndex x) := by
  simpa only [bits_eq] using (tables (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)).1

private theorem second (x : Fin 6 → Bool) :
    (circuit.wires (List.ofFn x)).getD 19 false =
      (18374403883641404416 : ℕ).testBit (tableIndex x) := by
  simpa only [bits_eq] using (tables (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)).2

end PEqualNP.Outside.L_meta_98973

theorem PEqualNP.Outside.L_meta_98973 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (6293639738932330495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18374403883641404416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  exact ⟨PEqualNP.Outside.L_meta_98973.circuit, PEqualNP.Outside.L_meta_98973.fanin, by decide,
    PEqualNP.Outside.L_meta_98973.order, 13, 19, by decide, by decide,
    PEqualNP.Outside.L_meta_98973.first, PEqualNP.Outside.L_meta_98973.second⟩
