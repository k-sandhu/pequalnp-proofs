import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116186

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

private def witness : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 19]⟩,
    ⟨.or, [17, 20]⟩,
    ⟨.or, [18, 21]⟩], 22⟩

private theorem witness_basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

private theorem witness_readsBack : ReadsBack 10 witness := by
  have h : ∀ j : Fin 13, (gateAt witness j.val).inputs.all
      (fun i => decide (i < 10 + j.val)) = true := by decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_116186

theorem PEqualNP.Outside.L_meta_116186 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17144995 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116186.witness,
    PEqualNP.Outside.L_meta_116186.witness_basis,
    PEqualNP.Outside.L_meta_116186.witness_readsBack, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
