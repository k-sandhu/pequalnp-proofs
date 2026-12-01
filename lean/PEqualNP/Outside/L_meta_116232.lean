import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116232

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

private def witness : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.or, [17, 19]⟩], 20⟩

private theorem witness_basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

private theorem witness_readsBack : ReadsBack 10 witness := by
  have h : ∀ j : Fin 11, (gateAt witness j.val).inputs.all
      (fun i => decide (i < 10 + j.val)) = true := by decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_116232

theorem PEqualNP.Outside.L_meta_116232 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17271841 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116232.witness,
    PEqualNP.Outside.L_meta_116232.witness_basis,
    PEqualNP.Outside.L_meta_116232.witness_readsBack, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
