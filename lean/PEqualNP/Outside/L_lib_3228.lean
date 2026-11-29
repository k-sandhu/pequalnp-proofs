import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_lib_3228

private abbrev Frame := Equiv.Perm (Fin 3)
private abbrev Board := Fin 3 → Fin 3 → Bool

private def Link (B : Board) (x y : Frame) : Prop :=
  ∀ i j : Fin 3, B i j = true → x i ≠ y j

private def Valid (B : Fin 6 → Board) (x y u v : Frame) : Prop :=
  Link (B 0) x u ∧ Link (B 1) u y ∧ Link (B 2) x v ∧
  Link (B 3) v y ∧ Link (B 4) u v ∧ Link (B 5) x y

private def board (w : Nat) : Board :=
  fun i j => w.testBit (3 * i.val + j.val)

private def frame : Fin 6 → Frame :=
  ![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
    (Equiv.swap 0 1).trans (Equiv.swap 0 2),
    (Equiv.swap 0 2).trans (Equiv.swap 0 1), Equiv.swap 0 2]

private theorem frame_distinct :
    ∀ a b : Fin 6, (∀ i : Fin 3, frame a i = frame b i) → a = b := by
  decide +kernel

private theorem frame_injective : Function.Injective frame := by
  intro a b h
  exact frame_distinct a b (fun i => congrArg (fun p : Frame => p i) h)

private noncomputable def frameEquiv : Fin 6 ≃ Frame :=
  Equiv.ofBijective frame (by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨frame_injective, ?_⟩
    rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    decide)

private def pack (b₀ b₁ b₂ b₃ b₄ b₅ : Bool) : Fin 64 :=
  Fin.ofNat 64 (b₀.toNat + 2 * b₁.toNat + 4 * b₂.toNat +
    8 * b₃.toNat + 16 * b₄.toNat + 32 * b₅.toNat)

private theorem pack_bits :
    ∀ (b₀ b₁ b₂ b₃ b₄ b₅ : Bool) (i : Fin 6),
      (pack b₀ b₁ b₂ b₃ b₄ b₅).val.testBit i.val =
        (![b₀, b₁, b₂, b₃, b₄, b₅] : Fin 6 → Bool) i := by
  decide +kernel

private noncomputable def key (S : Finset Frame) : Fin 64 := by
  classical
  let b := fun i : Fin 6 => decide (frame i ∈ S)
  exact pack (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)

private theorem key_bit (S : Finset Frame) (i : Fin 6) :
    (key S).val.testBit i.val = true ↔ frame i ∈ S := by
  classical
  unfold key
  rw [pack_bits]
  fin_cases i <;> simp

-- Each row gives the four arm boards, the private cross board and the direct board.
-- Rows are indexed by the six membership bits in the order of frame.
private def wireData : List (List Nat) := [
  [238, 0, 238, 0, 0, 7],
  [238, 0, 238, 0, 0, 38],
  [238, 0, 238, 0, 0, 22],
  [238, 0, 238, 0, 0, 6],
  [238, 0, 238, 0, 0, 37],
  [238, 0, 238, 0, 0, 36],
  [238, 0, 238, 0, 0, 84],
  [238, 0, 238, 0, 0, 68],
  [238, 0, 238, 0, 0, 13],
  [238, 0, 238, 0, 0, 140],
  [238, 0, 238, 0, 0, 24],
  [238, 0, 238, 0, 0, 12],
  [238, 0, 238, 0, 0, 5],
  [238, 0, 238, 0, 0, 132],
  [238, 0, 238, 0, 0, 20],
  [238, 0, 238, 0, 0, 4],
  [238, 0, 238, 0, 0, 19],
  [238, 0, 238, 0, 0, 98],
  [238, 0, 238, 0, 0, 18],
  [238, 0, 238, 0, 0, 66],
  [238, 0, 238, 0, 0, 48],
  [238, 0, 238, 0, 0, 96],
  [238, 0, 238, 0, 0, 80],
  [238, 0, 238, 0, 0, 64],
  [238, 0, 238, 0, 0, 273],
  [98, 98, 140, 140, 64, 0],
  [238, 0, 238, 0, 0, 272],
  [98, 136, 132, 273, 2, 0],
  [238, 0, 238, 0, 0, 17],
  [98, 272, 132, 98, 2, 0],
  [238, 0, 238, 0, 0, 16],
  [98, 272, 132, 98, 64, 0],
  [238, 0, 238, 0, 0, 11],
  [238, 0, 238, 0, 0, 40],
  [238, 0, 238, 0, 0, 266],
  [238, 0, 238, 0, 0, 10],
  [238, 0, 238, 0, 0, 161],
  [238, 0, 238, 0, 0, 160],
  [98, 84, 140, 266, 64, 0],
  [98, 264, 132, 161, 2, 0],
  [238, 0, 238, 0, 0, 9],
  [238, 0, 238, 0, 0, 136],
  [238, 0, 238, 0, 0, 264],
  [238, 0, 238, 0, 0, 8],
  [238, 0, 238, 0, 0, 129],
  [238, 0, 238, 0, 0, 128],
  [98, 80, 132, 266, 2, 0],
  [98, 264, 132, 161, 64, 0],
  [238, 0, 238, 0, 0, 3],
  [238, 0, 238, 0, 0, 34],
  [238, 0, 238, 0, 0, 258],
  [238, 0, 238, 0, 0, 2],
  [238, 0, 238, 0, 0, 33],
  [238, 0, 238, 0, 0, 32],
  [98, 160, 132, 84, 2, 0],
  [98, 160, 132, 84, 64, 0],
  [238, 0, 238, 0, 0, 257],
  [98, 96, 132, 140, 2, 0],
  [238, 0, 238, 0, 0, 256],
  [98, 136, 132, 273, 64, 0],
  [238, 0, 238, 0, 0, 1],
  [98, 96, 132, 140, 64, 0],
  [98, 80, 132, 266, 64, 0],
  [238, 0, 238, 0, 0, 0]
]

private def wire (s : Fin 64) (k : Fin 6) : Nat :=
  (wireData.getD s.val []).getD k.val 0

private noncomputable def design (S : Finset Frame) : Fin 6 → Board :=
  fun k => board (wire (key S) k)

private def linkCheck (w : Nat) (x y : Frame) : Bool :=
  !(board w 0 (y.symm (x 0))) &&
  !(board w 1 (y.symm (x 1))) &&
  !(board w 2 (y.symm (x 2)))

private theorem link_check (w : Nat) (x y : Frame) :
    linkCheck w x y = true ↔ Link (board w) x y := by
  have h : Link (board w) x y ↔
      ∀ i : Fin 3, board w i (y.symm (x i)) = false := by
    constructor
    · intro hl i
      cases he : board w i (y.symm (x i)) with
      | false => rfl
      | true => exact False.elim (hl i _ he (y.apply_symm_apply _).symm)
    · intro hl i j hb he
      have hj : j = y.symm (x i) := y.injective (he.symm.trans (y.apply_symm_apply _).symm)
      rw [hj, hl i] at hb
      contradiction
  rw [h]
  simp only [linkCheck, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨h₀, h₁⟩, h₂⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · intro hl
    exact ⟨⟨hl 0, hl 1⟩, hl 2⟩

private def goodPairs (s : Fin 64) (r : Fin 6) : List (Fin 6 × Fin 6) :=
  let x := frame 0
  let y := (frame r).symm
  if linkCheck (wire s 5) x y then
    let left := (List.finRange 6).filter
      (fun u => linkCheck (wire s 0) x (frame u) && linkCheck (wire s 1) (frame u) y)
    let right := (List.finRange 6).filter
      (fun v => linkCheck (wire s 2) x (frame v) && linkCheck (wire s 3) (frame v) y)
    left.flatMap fun u =>
      (right.filter (fun v => linkCheck (wire s 4) (frame u) (frame v))).map
        (fun v => (u, v))
  else []

private theorem good_pairs_spec (s : Fin 64) (r u v : Fin 6) :
    (u, v) ∈ goodPairs s r ↔
      Valid (fun k => board (wire s k)) (frame 0) (frame r).symm (frame u) (frame v) := by
  by_cases hd : linkCheck (wire s 5) (frame 0) (frame r).symm = true
  · have hd' := (link_check _ _ _).mp hd
    simp [goodPairs, hd, Valid, link_check, List.mem_flatMap, List.mem_filter,
      List.mem_map, hd', and_assoc, and_comm, and_left_comm]
  · have hd' := mt (link_check (wire s 5) (frame 0) (frame r).symm).2 hd
    simp [goodPairs, hd, Valid, hd']

set_option maxRecDepth 4096 in
private theorem good_count :
    ∀ (s : Fin 64) (r : Fin 6),
      (goodPairs s r).length = if s.val.testBit r.val then 1 else 0 := by
  decide +kernel

private theorem cross_wire :
    ∀ s : Fin 64, wire s 4 = 0 ∨ wire s 4 = 2 ∨ wire s 4 = 64 := by
  decide +kernel

private theorem cross_card (S : Finset Frame) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun e => design S 4 e.1 e.2 = true)).card ≤ 1 := by
  have hzero : ∀ a : Fin 3 × Fin 3, board 0 a.1 a.2 ≠ true := by decide +kernel
  have htwo : ∀ a : Fin 3 × Fin 3, board 2 a.1 a.2 = true → a = (0, 1) := by
    decide +kernel
  have hsixtyfour : ∀ a : Fin 3 × Fin 3, board 64 a.1 a.2 = true → a = (2, 0) := by
    decide +kernel
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' : board (wire (key S) 4) a.1 a.2 = true := (Finset.mem_filter.mp ha).2
  have hb' : board (wire (key S) 4) b.1 b.2 = true := (Finset.mem_filter.mp hb).2
  rcases cross_wire (key S) with he | he | he <;> rw [he] at ha' hb'
  · exact (hzero a ha').elim
  · exact (htwo a ha').trans (htwo b hb').symm
  · exact (hsixtyfour a ha').trans (hsixtyfour b hb').symm

private theorem link_relabel (B : Board) (x y z : Frame) :
    Link B (x.trans z) (y.trans z) ↔ Link B x y := by
  constructor
  · intro h i j hb he
    exact h i j hb (congrArg z he)
  · intro h i j hb he
    exact h i j hb (z.injective he)

private theorem valid_relabel (B : Fin 6 → Board) (x y u v z : Frame) :
    Valid B (x.trans z) (y.trans z) (u.trans z) (v.trans z) ↔ Valid B x y u v := by
  simp only [Valid, link_relabel]

private def denormalize (x : Frame) : Frame ≃ Frame where
  toFun p := p.trans x
  invFun p := p.trans x.symm
  left_inv p := by simp [Equiv.trans_assoc]
  right_inv p := by simp [Equiv.trans_assoc]

private theorem local_lifts (S : Finset Frame) (x y : Frame) :
    (x.trans y.symm ∈ S → ∃! d : Frame × Frame, Valid (design S) x y d.1 d.2) ∧
    (x.trans y.symm ∉ S → ∀ d : Frame × Frame, ¬Valid (design S) x y d.1 d.2) := by
  classical
  obtain ⟨r, hr⟩ := frameEquiv.surjective (x.trans y.symm)
  change frame r = x.trans y.symm at hr
  have hy : y.trans x.symm = (frame r).symm := by rw [hr]; rfl
  let f := frameEquiv.trans (denormalize x)
  let lifts := f.prodCongr f
  have hlift (d : Fin 6 × Fin 6) :
      d ∈ goodPairs (key S) r ↔ Valid (design S) x y (lifts d).1 (lifts d).2 := by
    rcases d with ⟨u, v⟩
    rw [good_pairs_spec, ← valid_relabel (design S) x y (lifts (u, v)).1 (lifts (u, v)).2 x.symm]
    change Valid (design S) (frame 0) (frame r).symm (frame u) (frame v) ↔
      Valid (design S) (x.trans x.symm) (y.trans x.symm)
        (((frame u).trans x).trans x.symm) (((frame v).trans x).trans x.symm)
    simp only [hy, Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] <;> rfl
  have hc : (goodPairs (key S) r).length = if x.trans y.symm ∈ S then 1 else 0 := by
    have hb := key_bit S r
    rw [hr] at hb
    rw [good_count]
    split <;> rename_i h
    · rw [if_pos (hb.mp h)]
    · rw [if_neg (mt hb.mpr h)]
  constructor
  · intro h
    rw [if_pos h] at hc
    obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp hc
    refine ⟨lifts d, (hlift d).mp (by simp [hd]), ?_⟩
    intro e he
    have hm := (hlift (lifts.symm e)).mpr (by simpa only [Equiv.apply_symm_apply] using he)
    have heq : lifts.symm e = d := by simpa [hd] using hm
    simpa only [Equiv.apply_symm_apply] using congrArg lifts heq
  · intro h d hd
    rw [if_neg h] at hc
    have hm := (hlift (lifts.symm d)).mpr (by simpa only [Equiv.apply_symm_apply] using hd)
    simp [List.length_eq_zero_iff.mp hc] at hm

private theorem global_count (n m : Nat) (s t : Fin m → Fin n) (allowed : Fin m → Finset Frame)
    (c : Fin n → Frame) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ((Finset.univ : Finset (Fin m → Frame × Frame)).filter (fun d =>
      ∀ i, Valid (design (allowed i)) (c (s i)) (c (t i)) (d i).1 (d i).2)).card =
    if ∀ i, (c (s i)).trans (c (t i)).symm ∈ allowed i then 1 else 0 := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  by_cases h : ∀ i, (c (s i)).trans (c (t i)).symm ∈ allowed i
  · rw [if_pos h, Finset.card_eq_one_iff_existsUnique]
    have hl (i : Fin m) := (local_lifts (allowed i) (c (s i)) (c (t i))).1 (h i)
    choose d hd hu using hl
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, ?_⟩
    intro d' hd'
    funext i
    exact hu i _ ((Finset.mem_filter.mp hd').2 i)
  · rw [if_neg h, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    apply h
    intro i
    by_contra hi
    exact (local_lifts (allowed i) (c (s i)) (c (t i))).2 hi (d i)
      ((Finset.mem_filter.mp hd).2 i)

end PEqualNP.Outside.L_lib_3228

theorem PEqualNP.Outside.L_lib_3228 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let P := Equiv.Perm (Fin 3)
let Board := Fin 3 → Fin 3 → Bool
let link := fun (B : Board) (x y : P) =>
  ∀ i j : Fin 3, B i j = true → x i ≠ y j
let valid := fun (B : Fin 6 → Board) (x y u v : P) =>
  link (B 0) x u ∧ link (B 1) u y ∧ link (B 2) x v ∧
  link (B 3) v y ∧ link (B 4) u v ∧ link (B 5) x y
∃ design : Finset P → Fin 6 → Board,
  (∀ S, ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
    (fun e => design S 4 e.1 e.2 = true)).card ≤ 1) ∧
  ∀ (n m : Nat) (s t : Fin m → Fin n) (allowed : Fin m → Finset P)
    (c : Fin n → P),
    ((Finset.univ : Finset (Fin m → P × P)).filter (fun d =>
      ∀ i, valid (design (allowed i)) (c (s i)) (c (t i)) (d i).1 (d i).2)).card =
    if ∀ i, (c (s i)).trans (c (t i)).symm ∈ allowed i then 1 else 0 := by
  dsimp only
  exact ⟨PEqualNP.Outside.L_lib_3228.design,
    PEqualNP.Outside.L_lib_3228.cross_card, PEqualNP.Outside.L_lib_3228.global_count⟩
