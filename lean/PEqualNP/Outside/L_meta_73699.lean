import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73699

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

private def witness : Circuit :=
  ⟨[⟨.or, [6, 7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 19]⟩,
    ⟨.or, [17, 20]⟩,
    ⟨.or, [18, 21]⟩,
    ⟨.not, [22]⟩], 23⟩

private theorem witness_basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

private theorem witness_readsBack : ReadsBack 10 witness := by
  have h : ∀ j : Fin 14, (gateAt witness j.val).inputs.all
      (fun i => decide (i < 10 + j.val)) = true := by decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_73699

theorem PEqualNP.Outside.L_meta_73699 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25935209 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73699.witness,
    PEqualNP.Outside.L_meta_73699.witness_basis,
    PEqualNP.Outside.L_meta_73699.witness_readsBack, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
