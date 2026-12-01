import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116254

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

private def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 20]⟩,
    ⟨.or, [19, 21]⟩], 22⟩

private theorem witness_basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

private theorem witness_readsBack : ReadsBack 10 witness := by
  have h : ∀ j : Fin 13, (gateAt witness j.val).inputs.all
      (fun i => decide (i < 10 + j.val)) = true := by decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_116254

theorem PEqualNP.Outside.L_meta_116254 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17278115 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116254.witness,
    PEqualNP.Outside.L_meta_116254.witness_basis,
    PEqualNP.Outside.L_meta_116254.witness_readsBack, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
