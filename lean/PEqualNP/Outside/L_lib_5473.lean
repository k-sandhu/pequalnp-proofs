import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_lib_5473

private def cubes : List (Fin 6 → Fin 3) :=
  [![1, 0, 1, 0, 2, 2],
   ![1, 1, 0, 2, 2, 2],
   ![0, 0, 0, 2, 0, 2],
   ![0, 2, 0, 0, 1, 0],
   ![0, 0, 1, 1, 2, 0],
   ![1, 1, 2, 1, 2, 0],
   ![0, 1, 2, 0, 0, 1],
   ![2, 0, 2, 0, 1, 1],
   ![2, 2, 1, 0, 1, 1],
   ![0, 2, 0, 1, 2, 1],
   ![1, 0, 2, 0, 0, 0],
   ![1, 2, 1, 1, 0, 2],
   ![0, 1, 1, 1, 1, 2],
   ![2, 0, 2, 1, 0, 1]]

private def tableBit (x : Fin 6 → Bool) : Bool :=
  Nat.testBit ((3626875179 : Nat) + (1308344173 : Nat) * 4294967296)
    (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)

private def cubeMatches (x : Fin 6 → Bool) (cube : Fin 6 → Fin 3) : Bool :=
  decide (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))

private def input (a b c d e f : Bool) : Fin 6 → Bool := ![a, b, c, d, e, f]

private lemma checkInputs : ∀ a b c d e f : Bool,
    tableBit (input a b c d e f) = cubes.any (cubeMatches (input a b c d e f)) := by
  decide +kernel

private lemma checkInput (x : Fin 6 → Bool) : tableBit x = cubes.any (cubeMatches x) := by
  have hx : input (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = x := by
    funext i
    fin_cases i <;> rfl
  simpa only [hx] using checkInputs (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

lemma coverSpec : ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧
    ∀ x : Fin 6 → Bool, tableBit x = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0) := by
  classical
  refine ⟨cubes.toFinset, List.toFinset_card_le cubes, ?_⟩
  intro x
  rw [checkInput, List.any_eq_true]
  simp only [cubeMatches, decide_eq_true_eq, List.mem_toFinset]

end PEqualNP.Outside.L_lib_5473

theorem PEqualNP.Outside.L_lib_5473 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3626875179 : Nat) + (1308344173 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  exact PEqualNP.Outside.L_lib_5473.coverSpec
