import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Hadamard

namespace PEqualNP.Outside.L_lib_7504

open scoped BigOperators

private lemma rankFactorization {K : Type} [Field K] {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) K) :
    ∃ (U : Matrix (Fin m) (Fin X.rank) K) (V : Matrix (Fin X.rank) (Fin n) K),
      X = U * V := by
  classical
  let S := Submodule.span K (Set.range X.col)
  let b : Module.Basis (Fin X.rank) K S :=
    Module.finBasisOfFinrankEq K S X.rank_eq_finrank_span_cols.symm
  let c (j : Fin n) : S := ⟨X.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨Matrix.of (fun i a => (b a : Fin m → K) i),
    Matrix.of (fun a j => b.repr (c j) a), ?_⟩
  apply Matrix.ext
  intro i j
  have h := congrArg (fun z : S => (z : Fin m → K) i) (b.sum_repr (c j))
  rw [Matrix.mul_apply]
  change X.col j i = _
  simpa only [Matrix.of_apply, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm, c] using h.symm

private lemma rankHadamard {K : Type} [Field K] {m n : ℕ}
    (X Y : Matrix (Fin m) (Fin n) K) :
    (X.hadamard Y).rank ≤ X.rank * Y.rank := by
  obtain ⟨U, V, hX⟩ := rankFactorization X
  obtain ⟨P, Q, hY⟩ := rankFactorization Y
  let W : Matrix (Fin m) (Fin X.rank × Fin Y.rank) K :=
    Matrix.of fun i a => U i a.1 * P i a.2
  let Z : Matrix (Fin X.rank × Fin Y.rank) (Fin n) K :=
    Matrix.of fun a j => V a.1 j * Q a.2 j
  have h : X.hadamard Y = W * Z := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.hadamard_apply, Matrix.mul_apply, W, Z, Matrix.of_apply]
    have hx := congrArg (fun T : Matrix (Fin m) (Fin n) K => T i j) hX
    have hy := congrArg (fun T : Matrix (Fin m) (Fin n) K => T i j) hY
    simp only [Matrix.mul_apply] at hx hy
    rw [hx, hy, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      mul_mul_mul_comm (U i a) (V a j) (P i b) (Q b j)
  rw [h]
  exact (Matrix.rank_mul_le_left W Z).trans (by
    simpa only [Fintype.card_prod, Fintype.card_fin] using W.rank_le_card_width)

private lemma rankSum {K : Type} [Field K] {m n : ℕ} {ι : Type}
    (s : Finset ι) (F : ι → Matrix (Fin m) (Fin n) K) :
    (∑ t ∈ s, F t).rank ≤ ∑ t ∈ s, (F t).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Matrix.rank_zero, le_refl]
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    refine le_trans ?_ (Nat.add_le_add_left ih _)
    let X := F t
    let Y := ∑ u ∈ s, F u
    change (X + Y).rank ≤ X.rank + Y.rank
    have h := LinearMap.rank_add_le X.mulVecLin Y.mulVecLin
    rw [← Matrix.mulVecLin_add] at h
    simpa only [Matrix.rank, LinearMap.rank, ← Submodule.finrank_eq_rank, ← Nat.cast_add,
      Nat.cast_le] using h

end PEqualNP.Outside.L_lib_7504

theorem PEqualNP.Outside.L_lib_7504 : ∀ {K : Type} [Field K] (m n k : ℕ)
  (D : Matrix (Fin m) (Fin n) K)
  (M : Fin k → Matrix (Fin m) (Fin n) K)
  (A : Fin k → Fin m → Bool) (B : Fin k → Fin n → Bool),
  (∀ (i : Fin m) (j : Fin n),
    Finset.univ.sum (fun t : Fin k => if A t i = true ∧ B t j = true then M t i j else 0) = 1) →
  D.rank ≤ Finset.univ.sum (fun t : Fin k =>
    (M t).rank * (Matrix.of fun (i : Fin m) (j : Fin n) =>
      if A t i = true ∧ B t j = true then D i j else 0).rank) := by
  intro K _ m n k D M A B h
  let E (t : Fin k) : Matrix (Fin m) (Fin n) K :=
    Matrix.of fun i j => if A t i = true ∧ B t j = true then D i j else 0
  have hD : D = ∑ t : Fin k, (M t).hadamard (E t) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.sum_apply]
    calc
      D i j = (∑ t : Fin k, if A t i = true ∧ B t j = true then M t i j else 0) * D i j := by
        rw [h i j, one_mul]
      _ = ∑ t : Fin k, (M t).hadamard (E t) i j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : A t i = true ∧ B t j = true
        · simp only [Matrix.hadamard_apply, E, Matrix.of_apply, if_pos ht]
        · simp only [Matrix.hadamard_apply, E, Matrix.of_apply, if_neg ht, zero_mul, mul_zero]
  calc
    D.rank = (∑ t : Fin k, (M t).hadamard (E t)).rank := congrArg Matrix.rank hD
    _ ≤ ∑ t : Fin k, ((M t).hadamard (E t)).rank :=
      L_lib_7504.rankSum Finset.univ _
    _ ≤ ∑ t : Fin k, (M t).rank * (E t).rank :=
      Finset.sum_le_sum fun t _ => L_lib_7504.rankHadamard (M t) (E t)
