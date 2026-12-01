import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_lib_5475

private def cubes : List (Fin 6 → Fin 3) :=
  [![0, 0, 1, 0, 0, 2],
   ![2, 0, 0, 0, 1, 0],
   ![0, 1, 2, 0, 1, 1],
   ![0, 0, 0, 1, 1, 1],
   ![1, 1, 2, 0, 0, 2],
   ![2, 0, 0, 1, 0, 0],
   ![1, 2, 1, 1, 0, 0],
   ![1, 1, 0, 2, 1, 0],
   ![1, 0, 1, 2, 1, 0],
   ![0, 1, 0, 1, 2, 0],
   ![1, 2, 0, 0, 0, 2],
   ![2, 0, 1, 2, 0, 1],
   ![0, 1, 2, 1, 0, 1],
   ![0, 0, 1, 0, 2, 1],
   ![1, 1, 2, 1, 1, 1],
   ![1, 1, 1, 0, 2, 1]]

private def index (x : Fin 6 → Bool) : Nat :=
  ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

private def cubeMatches (x : Fin 6 → Bool) (cube : Fin 6 → Fin 3) : Bool :=
  (List.finRange 6).all fun i => cube i == 2 || cube i == (if x i then 1 else 0)

private lemma cubeMatches_spec (x : Fin 6 → Bool) (cube : Fin 6 → Fin 3) :
    cubeMatches x cube = true ↔ ∀ i : Fin 6, cube i = 2 ∨ cube i = (if x i then 1 else 0) := by
  simp [cubeMatches, List.all_eq_true]

private lemma certificate :
    ∀ a b c d e f : Bool,
      Nat.testBit ((741058458 : Nat) + (2312402106 : Nat) * 4294967296)
          (index ![a, b, c, d, e, f]) = cubes.any (cubeMatches ![a, b, c, d, e, f]) := by
  decide +kernel

lemma exact_cover :
    ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool,
      Nat.testBit ((741058458 : Nat) + (2312402106 : Nat) * 4294967296) (index x) = true ↔
        ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0) := by
  have hcard : cubes.toFinset.card ≤ cubes.length := List.toFinset_card_le cubes
  refine ⟨cubes.toFinset, hcard.trans (show cubes.length ≤ 16 by decide), ?_⟩
  intro x
  have hx : (![x 0, x 1, x 2, x 3, x 4, x 5] : Fin 6 → Bool) = x := by
    funext i
    fin_cases i <;> rfl
  have h := certificate (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  rw [hx] at h
  rw [h]
  simp only [List.any_eq_true, List.mem_toFinset, cubeMatches_spec]

end PEqualNP.Outside.L_lib_5475

theorem PEqualNP.Outside.L_lib_5475 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((741058458 : Nat) + (2312402106 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  exact PEqualNP.Outside.L_lib_5475.exact_cover
