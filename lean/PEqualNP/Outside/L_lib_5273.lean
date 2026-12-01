import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin

namespace PEqualNP.Outside.L_lib_5273

private def cubes : List (Fin 6 → Fin 3) :=
  [![2, 2, 1, 0, 0, 0],
   ![0, 1, 2, 2, 0, 0],
   ![1, 1, 0, 0, 0, 2],
   ![0, 0, 0, 0, 1, 2],
   ![1, 2, 0, 1, 1, 0],
   ![0, 0, 2, 1, 1, 0],
   ![2, 1, 1, 2, 1, 0],
   ![2, 0, 0, 0, 2, 1],
   ![0, 2, 1, 0, 0, 2],
   ![0, 0, 0, 1, 0, 2],
   ![0, 1, 2, 0, 1, 1],
   ![1, 2, 1, 0, 1, 1]]

private def input (n : Fin 64) (i : Fin 6) : Bool :=
  n.val.testBit i.val

private def encode (x : Fin 6 → Bool) : Nat :=
  ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

private lemma encode_input : ∀ n : Fin 64, encode (input n) = n.val := by
  decide +kernel

private lemma input_surjective : Function.Surjective input := by
  apply ((Fintype.bijective_iff_injective_and_card input).2 ⟨?_, ?_⟩).2
  · intro a b h
    apply Fin.ext
    simpa only [encode_input] using congrArg encode h
  · rw [Fintype.card_fin, Fintype.card_pi_const]
    rfl

set_option maxRecDepth 4096 in
private lemma coverage : ∀ n : Fin 64,
    Nat.testBit ((3686876668 : Nat) + (15139163 : Nat) * 4294967296)
        (encode (input n)) = true ↔
      ∃ cube ∈ cubes.toFinset, ∀ i : Fin 6,
        cube i = (2 : Fin 3) ∨ cube i = (if input n i then 1 else 0) := by
  decide +kernel

private lemma exact_cover :
    ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 12 ∧ ∀ x : Fin 6 → Bool,
      Nat.testBit ((3686876668 : Nat) + (15139163 : Nat) * 4294967296)
          (encode x) = true ↔
        ∃ cube ∈ cover, ∀ i : Fin 6,
          cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0) := by
  refine ⟨cubes.toFinset, List.toFinset_card_le cubes, ?_⟩
  intro x
  obtain ⟨n, rfl⟩ := input_surjective x
  exact coverage n

end PEqualNP.Outside.L_lib_5273

theorem PEqualNP.Outside.L_lib_5273 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 12 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3686876668 : Nat) + (15139163 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  exact PEqualNP.Outside.L_lib_5273.exact_cover
