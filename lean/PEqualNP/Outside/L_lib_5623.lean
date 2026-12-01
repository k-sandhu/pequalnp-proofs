import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_lib_5623

private def cubes : List (Fin 6 → Fin 3) :=
  [![0, 0, 0, 0, 0, 2],
   ![0, 0, 0, 1, 2, 0],
   ![1, 0, 1, 0, 0, 1],
   ![1, 0, 0, 1, 0, 1],
   ![2, 1, 1, 0, 0, 0],
   ![0, 1, 2, 0, 1, 0],
   ![1, 2, 0, 0, 2, 0],
   ![1, 0, 1, 0, 1, 0],
   ![1, 1, 0, 0, 2, 1],
   ![1, 0, 0, 0, 1, 1],
   ![0, 1, 1, 1, 2, 2],
   ![2, 1, 0, 1, 1, 1],
   ![0, 2, 1, 0, 1, 1],
   ![1, 1, 1, 2, 1, 1],
   ![1, 2, 2, 1, 1, 0],
   ![2, 0, 1, 1, 2, 1]]

private def tableBit (x : Fin 6 → Bool) : Bool :=
  Nat.testBit ((3949871563 : Nat) + (4242174505 : Nat) * 4294967296)
    (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)

private def covered (x : Fin 6 → Bool) : Bool :=
  cubes.any fun cube => (List.finRange 6).all fun i =>
    decide (cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))

private theorem checkTable :
    ∀ a b c d e f : Bool, tableBit ![a, b, c, d, e, f] = covered ![a, b, c, d, e, f] := by
  decide +kernel

private theorem allInputs (x : Fin 6 → Bool) : tableBit x = covered x := by
  have hx : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
    funext i
    fin_cases i <;> rfl
  rw [← hx]
  exact checkTable _ _ _ _ _ _

theorem witness :
    ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧
      ∀ x : Fin 6 → Bool, tableBit x = true ↔
        ∃ cube ∈ cover, ∀ i : Fin 6,
          cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0) := by
  refine ⟨cubes.toFinset, List.toFinset_card_le cubes, fun x => ?_⟩
  rw [allInputs x]
  simp only [covered, List.any_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq, List.mem_toFinset]

end PEqualNP.Outside.L_lib_5623

theorem PEqualNP.Outside.L_lib_5623 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3949871563 : Nat) + (4242174505 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  exact PEqualNP.Outside.L_lib_5623.witness
