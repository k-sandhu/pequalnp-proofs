import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_642

private abbrev B := ZMod 2
private abbrev V (n : ℕ) := Fin n → B
private abbrev Y (m : ℕ) := Fin m → B

private lemma bit_cases (u : B) : u = 0 ∨ u = 1 := by
  have h := ZMod.val_lt u
  by_cases h0 : u.val = 0
  · exact Or.inl (ZMod.val_injective 2 h0)
  · exact Or.inr (ZMod.val_injective 2 (show u.val = 1 by omega))

private lemma bit_double (u : B) : u + u = 0 := by
  rcases bit_cases u with rfl | rfl <;> decide

private lemma bit_square (u : B) : u * u = u := by
  rcases bit_cases u with rfl | rfl <;> decide

private lemma val_lt (u : B) : u.val < 2 := ZMod.val_lt u

private def history {n : ℕ} (ask : ℕ → ℕ → V n) (x : V n) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * history ask x k + (dotProduct (ask k (history ask x k)) x).val

private lemma history_fold {n d : ℕ} (ask : ℕ → ℕ → V n) (x : V n) :
    history ask x d = (List.finRange d).foldl
      (fun h i => 2 * h + (dotProduct (ask i.val h) x).val) 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
    simp only [List.foldl_cons, List.foldl_nil, Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    rfl

private lemma history_div {n : ℕ} (ask : ℕ → ℕ → V n) (x : V n) (p k : ℕ) :
    history ask x (p+k) / 2^k = history ask x p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_comm (2^k), ← Nat.div_div_eq_div_mul]
    have hh : history ask x (p+k+1) / 2 = history ask x (p+k) := by
      simp only [history]
      have := val_lt (dotProduct (ask (p+k) (history ask x (p+k))) x)
      omega
    rw [Nat.add_succ, hh, ih]

private lemma history_eq_before {n : ℕ} {ask : ℕ → ℕ → V n} {x z : V n}
    {i j : ℕ} (hij : i ≤ j) (h : history ask x j = history ask z j) :
    history ask x i = history ask z i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  simpa only [history_div] using congrArg (fun t : ℕ => t / 2^k) h

private lemma history_read_eq {n : ℕ} {ask : ℕ → ℕ → V n} {x z : V n}
    {i j : ℕ} (hij : i < j) (h : history ask x j = history ask z j) :
    dotProduct (ask i (history ask x i)) x = dotProduct (ask i (history ask z i)) z := by
  have h0 := history_eq_before hij.le h
  have h1 := history_eq_before hij h
  simp only [history] at h1
  apply ZMod.val_injective 2
  omega

private def Solves {n : ℕ} (accept : V n → Bool) (d : ℕ) : Prop :=
  ∃ (ask : Fin d → ℕ → V n) (vote : ℕ → Bool), ∀ x : V n,
    vote ((List.finRange d).foldl (fun h i =>
      2 * h + (dotProduct (ask i h) x).val) 0) = accept x

private lemma solves_of_history {n d : ℕ} (accept : V n → Bool)
    (ask : ℕ → ℕ → V n)
    (h : ∀ x z, history ask x d = history ask z d → accept x = accept z) :
    Solves accept d := by
  classical
  refine ⟨fun i t => ask i.val t,
    fun t => decide (∃ z, history ask z d = t ∧ accept z = true), ?_⟩
  intro x
  rw [← history_fold]
  cases hx : accept x
  · apply decide_eq_false
    rintro ⟨z, hz, hza⟩
    rw [h z x hz, hx] at hza
    contradiction
  · exact decide_eq_true ⟨x, rfl, hx⟩

private lemma batch_solves {n p q : ℕ} (accept : V n → Bool)
    (first : Fin p → V n) (second : V n → Fin q → V n)
    (stable : ∀ x z, (∀ i, dotProduct (first i) x = dotProduct (first i) z) →
      ∀ j, second x j = second z j)
    (correct : ∀ x z, (∀ i, dotProduct (first i) x = dotProduct (first i) z) →
      (∀ j, dotProduct (second x j) x = dotProduct (second z j) z) →
      accept x = accept z) : Solves accept (p+q) := by
  classical
  -- The first batch history determines the vectors used in the second batch.
  let pre : ℕ → ℕ → V n := fun i _ => if h : i < p then first ⟨i,h⟩ else 0
  let rep : ℕ → V n := fun h =>
    if ex : ∃ x, history pre x p = h then ex.choose else 0
  have rep_spec (x : V n) : history pre (rep (history pre x p)) p = history pre x p := by
    have ex : ∃ z, history pre z p = history pre x p := ⟨x,rfl⟩
    simpa only [rep, dif_pos ex] using ex.choose_spec
  have pre_reads (x z : V n) (h : history pre x p = history pre z p) (i : Fin p) :
      dotProduct (first i) x = dotProduct (first i) z := by
    simpa only [pre, dif_pos i.isLt, Fin.eta] using history_read_eq i.isLt h
  let ask : ℕ → ℕ → V n := fun i h =>
    if hi : i < p then first ⟨i,hi⟩
    else if hj : i-p < q then second (rep (h / 2^(i-p))) ⟨i-p,hj⟩ else 0
  have agree (x : V n) (k : ℕ) (hk : k ≤ p) : history ask x k = history pre x k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkp : k < p := by omega
      simp only [history, ask, pre, dif_pos hkp, ih hkp.le]
  have later (x : V n) (j : Fin q) :
      ask (p+j.val) (history ask x (p+j.val)) = second x j := by
    have hn : ¬p+j.val < p := by omega
    simp only [ask, dif_neg hn, Nat.add_sub_cancel_left, dif_pos j.isLt,
      Fin.eta, history_div, agree x p le_rfl]
    exact stable _ _ (pre_reads _ _ (rep_spec x)) j
  apply solves_of_history accept ask
  intro x z h
  have hp : history pre x p = history pre z p := by
    rw [← agree x p le_rfl, ← agree z p le_rfl]
    exact history_eq_before (Nat.le_add_right p q) h
  apply correct x z (pre_reads _ _ hp)
  intro j
  have hj : p+j.val < p+q := Nat.add_lt_add_left j.isLt p
  simpa only [later] using history_read_eq hj h

private def dotLinear {n : ℕ} (v : V n) : V n →ₗ[B] B where
  toFun x := dotProduct v x
  map_add' x z := dotProduct_add v x z
  map_smul' s x := by simp [dotProduct_smul]

private lemma dotLinear_apply {n : ℕ} (v x : V n) : dotLinear v x = dotProduct v x := rfl

private def operandsLinear {n m : ℕ} (a b : Fin m → V n) : V n →ₗ[B] Y m × Y m :=
  (LinearMap.pi fun i => dotLinear (a i)).prod (LinearMap.pi fun i => dotLinear (b i))

private def outputs {n m : ℕ} (a b c : Fin m → V n) (l r e : Y m) (x : V n) (i : Fin m) :
    B := (dotProduct (a i) x+l i)*(dotProduct (b i) x+r i)+dotProduct (c i) x+e i

private abbrev Coord (m : ℕ) := Fin m ⊕ Fin m

private abbrev Cube (m : ℕ) := Coord m → B

private def pack (m : ℕ) : Cube m ≃ₗ[B] Y m × Y m :=
  LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin m) B B

private lemma expand_linear {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → B) →ₗ[B] B) (x : ι → B) :
    f x = ∑ j, x j * f (Pi.single j 1) := by
  have h : x = ∑ j, x j • Pi.single j 1 := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  conv_lhs => rw [h]
  simp [map_sum, smul_eq_mul]

private lemma sum_translate_zero {ι : Type} [DecidableEq ι] {s : Finset (ι → B)}
    (v : ι → B) (hv : v ≠ 0) (f : (ι → B) → B)
    (hm : ∀ x ∈ s, x+v ∈ s) (hf : ∀ x ∈ s, f (x+v) = f x) :
    ∑ x ∈ s, f x = 0 := by
  classical
  refine Finset.sum_involution (fun x _ => x+v) ?_ ?_ ?_ ?_
  · intro x hx
    rw [hf x hx, bit_double]
  · intro x hx _ h
    exact hv (add_left_cancel (show x+v = x+0 by simpa using h))
  · exact hm
  · intro x hx
    have hz : v+v = 0 := by
      funext i
      exact bit_double (v i)
    rw [add_assoc, hz, add_zero]

private lemma indicator_prod {m : ℕ} (f y : Y m) :
    (∏ i, (1 + f i + y i)) = if f = y then (1 : B) else 0 := by
  classical
  split_ifs with h
  · subst y
    simp [add_assoc, bit_double]
  · have he : ∃ i, f i ≠ y i := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i, hi⟩ := he
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases bit_cases (f i) with hf | hf <;> rcases bit_cases (y i) with hy | hy
    · exact (hi (hf.trans hy.symm)).elim
    · rw [hf, hy]
      decide
    · rw [hf, hy]
      decide
    · exact (hi (hf.trans hy.symm)).elim

private lemma cast_count {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : B) = ∑ x, if p x then (1 : B) else 0 := by
  rw [← Finset.sum_filter]
  simp

private lemma odd_iff_cast (k : ℕ) : Odd k ↔ (k : B) = 1 := by
  rw [Nat.odd_iff]
  constructor
  · intro h
    apply ZMod.val_injective 2
    rw [ZMod.val_natCast]
    exact h
  · intro h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast] at hv

private def termSupport {m : ℕ} (i : Fin m) : Option (Option (Coord m)) → Finset (Coord m)
  | none => {Sum.inl i, Sum.inr i}
  | some none => ∅
  | some (some j) => {j}

private def termValue {m : ℕ} (f : Fin m → Cube m →ₗ[B] B) (k : Y m)
    (x : Cube m) (i : Fin m) : Option (Option (Coord m)) → B
  | none => x (Sum.inl i) * x (Sum.inr i)
  | some none => k i
  | some (some j) => x j * f i (Pi.single j 1)

private lemma term_sum {m : ℕ} (f : Fin m → Cube m →ₗ[B] B) (k : Y m)
    (x : Cube m) (i : Fin m) :
    (∑ v, termValue f k x i v) = x (Sum.inl i) * x (Sum.inr i) + f i x + k i := by
  rw [Fintype.sum_option, Fintype.sum_option, expand_linear (f i) x]
  simp only [termValue]
  ac_rfl

private lemma nonleading_zero {m : ℕ} (f : Fin m → Cube m →ₗ[B] B) (k : Y m)
    (t : Fin m → Option (Option (Coord m))) (ht : t ≠ fun _ => none) :
    (∑ x, ∏ i, termValue f k x i (t i)) = 0 := by
  classical
  -- A term with an affine choice has fewer than two coordinates per pair in total.
  let s : Finset (Coord m) := Finset.univ.biUnion fun i => termSupport i (t i)
  have hlt : s.card < Fintype.card (Coord m) := by
    have hi : ∃ i, t i ≠ none := by
      by_contra! h
      exact ht (funext h)
    obtain ⟨i, hi⟩ := hi
    have hb (j : Fin m) : (termSupport j (t j)).card ≤ 2 := by
      cases t j with
      | none => simp [termSupport]
      | some v => cases v <;> simp [termSupport]
    have hs : (termSupport i (t i)).card < 2 := by
      cases h : t i with
      | none => exact (hi h).elim
      | some v => cases v <;> simp [termSupport]
    calc
      s.card ≤ ∑ i, (termSupport i (t i)).card := Finset.card_biUnion_le
      _ < ∑ _i : Fin m, (2 : ℕ) :=
        Finset.sum_lt_sum (fun j _ => hb j) ⟨i, Finset.mem_univ i, hs⟩
      _ = Fintype.card (Coord m) := by simp [Coord, mul_two]
  have hmissing : ∃ j : Coord m, j ∉ s := by
    by_contra! h
    have he : s = Finset.univ := Finset.eq_univ_of_forall h
    simp [he] at hlt
  obtain ⟨j, hj⟩ := hmissing
  let v : Cube m := Pi.single j 1
  have hv : v ≠ 0 := by
    intro h
    have h' := congrFun h j
    simpa [v] using h'
  refine sum_translate_zero v hv _ (fun x hx => Finset.mem_univ _) ?_
  intro x hx
  apply Finset.prod_congr rfl
  intro i hi
  have hm : j ∉ termSupport i (t i) := fun h => hj (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)
  have he (u : Coord m) (hu : u ∈ termSupport i (t i)) : (x+v) u = x u := by
    have hne : j ≠ u := fun h => hm (h ▸ hu)
    simp [v, Pi.single_apply, hne, Ne.symm hne]
  cases h : t i with
  | none =>
    rw [termValue, termValue, he _ (by simp [h, termSupport]),
      he _ (by simp [h, termSupport])]
  | some w =>
    cases w with
    | none => rfl
    | some u => rw [termValue, termValue, he _ (by simp [h, termSupport])]

private lemma leading_one {m : ℕ} :
    (∑ x : Cube m, ∏ i : Fin m, x (Sum.inl i) * x (Sum.inr i)) = 1 := by
  classical
  have h (x : Cube m) : (∏ i : Fin m, x (Sum.inl i) * x (Sum.inr i)) =
      if x = (1 : Cube m) then 1 else 0 := by
    rw [Finset.prod_mul_distrib, ← Fintype.prod_sum_type]
    split_ifs with he
    · subst x
      simp
    · have hz : ∃ i, x i = 0 := by
        by_contra! hn
        exact he (funext fun i => (bit_cases (x i)).resolve_left (hn i))
      obtain ⟨i, hi⟩ := hz
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  simp_rw [h]
  simp

private lemma quadratic_sum {m : ℕ} (f : Fin m → Cube m →ₗ[B] B) (k : Y m) :
    (∑ x, ∏ i, (x (Sum.inl i) * x (Sum.inr i) + f i x + k i)) = 1 := by
  classical
  simp_rw [← term_sum f k, Fintype.prod_sum]
  rw [Finset.sum_comm]
  let t₀ : Fin m → Option (Option (Coord m)) := fun _ => none
  rw [Finset.sum_eq_single t₀]
  · exact leading_one
  · intro t ht hn
    exact nonleading_zero f k t hn
  · simp

private lemma odd_fiber {n m : ℕ} (a b c : Fin m → V n) (l r e y : Y m)
    (offset : V n) (lift : (Y m × Y m) →ₗ[B] V n)
    (hlift : ∀ p, operandsLinear a b (lift p) = p) :
    Odd ((Finset.univ.filter fun p => outputs a b c l r e (offset + lift p) = y).card) := by
  classical
  let L := lift.comp (pack m).toLinearMap
  let A : Y m := fun i => dotProduct (a i) offset + l i
  let D : Y m := fun i => dotProduct (b i) offset + r i
  let f (i : Fin m) : Cube m →ₗ[B] B :=
    A i • LinearMap.proj (Sum.inr i) + D i • LinearMap.proj (Sum.inl i) +
      (dotLinear (c i)).comp L
  let k : Y m := fun i => A i * D i + dotProduct (c i) offset + e i + y i + 1
  have expand (x : Cube m) (i : Fin m) :
      1 + outputs a b c l r e (offset + lift (pack m x)) i + y i =
        x (Sum.inl i) * x (Sum.inr i) + f i x + k i := by
    have ha := congrArg (fun p : Y m × Y m => p.1 i) (hlift (pack m x))
    have hb := congrArg (fun p : Y m × Y m => p.2 i) (hlift (pack m x))
    change dotProduct (a i) (lift (pack m x)) = x (Sum.inl i) at ha
    change dotProduct (b i) (lift (pack m x)) = x (Sum.inr i) at hb
    simp only [outputs, dotProduct_add, ha, hb, f, k, A, D, L, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, dotLinear_apply, smul_eq_mul]
    ring
  rw [odd_iff_cast, cast_count]
  let g : Y m × Y m → B := fun p => if outputs a b c l r e (offset + lift p) = y then 1 else 0
  change (∑ p, g p) = 1
  have hg : (∑ x : Cube m, g (pack m x)) = ∑ p, g p :=
    Fintype.sum_equiv (pack m).toEquiv _ _ (fun _ => rfl)
  rw [← hg]
  simp only [g, ← indicator_prod, expand]
  exact quadratic_sum f k

private lemma history_add_eq {n d : ℕ} (ask : ℕ → ℕ → V n) (x w : V n)
    (h : ∀ i : Fin d, dotProduct (ask i.val (history ask x i.val)) w = 0) :
    history ask (x+w) d = history ask x d := by
  suffices ∀ k ≤ d, history ask (x+w) k = history ask x k from this d le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkd : k < d := by omega
    simp only [history, ih hkd.le, dotProduct_add, h ⟨k,hkd⟩, add_zero]

private lemma small_kernel {m d : ℕ} (F : Cube m →ₗ[B] V d) (hd : d < 2*m) :
    ∃ v : Cube m, v ≠ 0 ∧ F v = 0 := by
  classical
  have hn : ¬ Function.Injective F := by
    intro hinj
    have hc := Fintype.card_le_of_injective F hinj
    have hc' : 2^(2*m) ≤ 2^d := by
      simpa [Fintype.card_fun, ZMod.card, two_mul] using hc
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hd)) hc'
  by_contra! h
  apply hn
  intro u v huv
  have he : F (u-v) = 0 := by rw [map_sub, huv, sub_self]
  by_contra hne
  exact h _ (sub_ne_zero.mpr hne) he

private lemma lower_bound {n m d : ℕ} (a b c : Fin m → V n) (l r e y : Y m)
    (hs : Function.Surjective (operandsLinear a b))
    (hd : Solves (fun x => decide (outputs a b c l r e x = y)) d) : 2*m ≤ d := by
  classical
  by_contra! hdlt
  obtain ⟨lift, hlift⟩ := (operandsLinear a b).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  have hl (p : Y m × Y m) : operandsLinear a b (lift p) = p := by
    exact DFunLike.congr_fun hlift p
  obtain ⟨finiteAsk, vote, hvote⟩ := hd
  let ask : ℕ → ℕ → V n := fun i h => if hi : i < d then finiteAsk ⟨i,hi⟩ h else 0
  have hrun (x : V n) : vote (history ask x d) = decide (outputs a b c l r e x = y) := by
    rw [history_fold]
    simpa [ask] using hvote x
  let L := lift.comp (pack m).toLinearMap
  let s : Finset (Cube m) := Finset.univ.filter fun x => outputs a b c l r e (L x) = y
  let key : Cube m → ℕ := fun x => history ask (L x) d
  have hleaf (t : ℕ) : ∑ x ∈ s.filter (fun x => key x = t), (1 : B) = 0 := by
    let leaf := s.filter (fun x => key x = t)
    by_cases he : leaf.Nonempty
    · obtain ⟨base, hb⟩ := he
      have hbase : key base = t := (Finset.mem_filter.mp hb).2
      -- Translate by a nonzero direction annihilated by every query on this leaf.
      let F : Cube m →ₗ[B] V d := LinearMap.pi fun i =>
        (dotLinear (ask i.val (history ask (L base) i.val))).comp L
      obtain ⟨v, hv, hker⟩ := small_kernel F hdlt
      refine sum_translate_zero v hv _ ?_ (fun _ _ => rfl)
      intro x hx
      have hxkey : key x = t := (Finset.mem_filter.mp hx).2
      have hh : history ask (L x) d = history ask (L base) d := hxkey.trans hbase.symm
      have hread (i : Fin d) : dotProduct (ask i.val (history ask (L x) i.val)) (L v) = 0 := by
        rw [history_eq_before i.isLt.le hh]
        exact congrFun hker i
      have hk : key (x+v) = key x := by
        change history ask (L (x+v)) d = history ask (L x) d
        rw [map_add]
        exact history_add_eq ask (L x) (L v) hread
      have hxsol : outputs a b c l r e (L x) = y :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hzsol : outputs a b c l r e (L (x+v)) = y := by
        apply of_decide_eq_true
        rw [← hrun, show history ask (L (x+v)) d = history ask (L x) d from hk, hrun]
        exact decide_eq_true hxsol
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzsol⟩, hk.trans hxkey⟩
    · simp [show s.filter (fun x => key x = t) = ∅ from Finset.not_nonempty_iff_eq_empty.mp he]
  have hsum : ∑ x ∈ s, (1 : B) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem key hx)
      (fun _ => (1 : B))]
    simp only [hleaf, Finset.sum_const_zero]
  have hone : (s.card : B) = 1 := by
    have h := (odd_iff_cast _).mp (odd_fiber a b c l r e y 0 lift hl)
    rw [cast_count] at h
    rw [cast_count]
    change (∑ x : Cube m, if outputs a b c l r e (L x) = y then (1 : B) else 0) = 1
    rw [Fintype.sum_equiv (pack m).toEquiv _ (fun p =>
      if outputs a b c l r e (0 + lift p) = y then (1 : B) else 0) (fun x => by simp [L])]
    exact h
  have hzero : (s.card : B) = 0 := by simpa using hsum
  exact zero_ne_one (hzero.symm.trans hone)

private inductive OperandChoice where
  | left
  | right
  | both

private def selected {n : ℕ} (a b : V n) : OperandChoice → V n
  | .left => a
  | .right => b
  | .both => a+b

private def reduced {n : ℕ} (a b c : V n) (l r t : B) : OperandChoice → V n
  | .left => (t+l) • b + c
  | .right => (t+r) • a + c
  | .both => (t+1+r) • a + l • b + c

private def bias (l r e t : B) : OperandChoice → B
  | .left => (t+l)*r+e
  | .right => (t+r)*l+e
  | .both => l*r+e

private lemma reduced_correct {n : ℕ} (a b c x : V n) (l r e : B) (s : OperandChoice) :
    let t := dotProduct (selected a b s) x
    (dotProduct a x+l)*(dotProduct b x+r)+dotProduct c x+e =
      dotProduct (reduced a b c l r t s) x + bias l r e t s := by
  cases s with
  | left =>
    simp only [selected, reduced, bias, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  | right =>
    simp only [selected, reduced, bias, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  | both =>
    simp only [selected, reduced, bias, add_dotProduct, smul_dotProduct, smul_eq_mul]
    let u := dotProduct a x
    let v := dotProduct b x
    let w := dotProduct c x
    change (u+l)*(v+r)+w+e = ((u+v+1+r)*u+l*v+w)+(l*r+e)
    have huv : u*v = (u+v+1)*u := by
      calc
        u*v = u*v+(u*u+u) := by rw [bit_square, bit_double, add_zero]
        _ = (u+v+1)*u := by ring
    calc
      (u+l)*(v+r)+w+e = u*v+r*u+l*v+l*r+w+e := by ring
      _ = _ := by rw [huv]; ring

private lemma solve_selected {n m p : ℕ} (a b c : Fin m → V n) (l r e y : Y m)
    (s : Fin m → OperandChoice) (pick : Fin p → Fin m)
    (recover : ∀ x z : V n,
      (∀ i, dotProduct (selected (a (pick i)) (b (pick i)) (s (pick i))) x =
        dotProduct (selected (a (pick i)) (b (pick i)) (s (pick i))) z) →
      ∀ j, dotProduct (selected (a j) (b j) (s j)) x =
        dotProduct (selected (a j) (b j) (s j)) z) :
    Solves (fun x => decide (outputs a b c l r e x = y)) (p+m) := by
  let t (x : V n) (j : Fin m) := dotProduct (selected (a j) (b j) (s j)) x
  let next (x : V n) (j : Fin m) := reduced (a j) (b j) (c j) (l j) (r j) (t x j) (s j)
  apply batch_solves _ (fun i => selected (a (pick i)) (b (pick i)) (s (pick i))) next
  · intro x z h j
    have ht : t x j = t z j := recover x z h j
    simp only [next, ht]
  · intro x z h hnext
    have he : outputs a b c l r e x = outputs a b c l r e z := by
      funext j
      have ht : t x j = t z j := recover x z h j
      change (dotProduct (a j) x+l j)*(dotProduct (b j) x+r j)+dotProduct (c j) x+e j =
        (dotProduct (a j) z+l j)*(dotProduct (b j) z+r j)+dotProduct (c j) z+e j
      calc
        _ = dotProduct (next x j) x + bias (l j) (r j) (e j) (t x j) (s j) :=
          reduced_correct _ _ _ _ _ _ _ _
        _ = dotProduct (next z j) z + bias (l j) (r j) (e j) (t z j) (s j) := by
          rw [hnext j, ht]
        _ = _ := (reduced_correct _ _ _ _ _ _ _ _).symm
    rw [he]

private lemma row_dependence {n m : ℕ} (a b : Fin m → V n)
    (hn : ¬ Function.Surjective (operandsLinear a b)) :
    ∃ α β : Y m, (∃ j, α j ≠ 0 ∨ β j ≠ 0) ∧
      ∀ x : V n, (∑ i, (α i * dotProduct (a i) x + β i * dotProduct (b i) x)) = 0 := by
  classical
  let P := operandsLinear a b
  have hp : P.range < ⊤ := lt_top_iff_ne_top.mpr (fun h => hn (LinearMap.range_eq_top.mp h))
  obtain ⟨f, hf0, hfP⟩ := P.range.exists_le_ker_of_lt_top hp
  let φ := f.comp (pack m).toLinearMap
  let α : Y m := fun i => φ (Pi.single (Sum.inl i) 1)
  let β : Y m := fun i => φ (Pi.single (Sum.inr i) 1)
  refine ⟨α, β, ?_, ?_⟩
  · by_contra! h
    apply hf0
    apply LinearMap.ext
    intro p
    obtain ⟨x, rfl⟩ := (pack m).surjective p
    change φ x = 0
    rw [expand_linear φ x, Fintype.sum_sum_type]
    change (∑ i, x (Sum.inl i) * α i) + (∑ i, x (Sum.inr i) * β i) = 0
    simp [show ∀ i, α i = 0 from fun i => (h i).1,
      show ∀ i, β i = 0 from fun i => (h i).2]
  · intro x
    have h0 : f (P x) = 0 := hfP ⟨x, rfl⟩
    let z := (pack m).symm (P x)
    have hz : φ z = 0 := by simpa [φ, z] using h0
    rw [expand_linear φ z, Fintype.sum_sum_type] at hz
    rw [Finset.sum_add_distrib]
    have ha (i : Fin m) : z (Sum.inl i) = dotProduct (a i) x := rfl
    have hb (i : Fin m) : z (Sum.inr i) = dotProduct (b i) x := rfl
    simpa only [ha, hb, mul_comm (dotProduct _ _)] using hz

private def choice (u v : B) : OperandChoice :=
  if v = 0 then .left else if u = 0 then .right else .both

private def used (u v : B) : B := if u = 0 ∧ v = 0 then 0 else 1

private lemma choice_read {n : ℕ} (a b x : V n) (u v : B) :
    u * dotProduct a x + v * dotProduct b x =
      used u v * dotProduct (selected a b (choice u v)) x := by
  rcases bit_cases u with rfl | rfl <;> rcases bit_cases v with rfl | rfl <;>
    simp [used, choice, selected, add_dotProduct]

private lemma save_query {n m : ℕ} (a b c : Fin m → V n) (l r e y : Y m)
    (hn : ¬ Function.Surjective (operandsLinear a b)) :
    ∃ d < 2*m, Solves (fun x => decide (outputs a b c l r e x = y)) d := by
  classical
  obtain ⟨α, β, ⟨j,hj⟩, h⟩ := row_dependence a b hn
  cases m with
  | zero => exact Fin.elim0 j
  | succ m =>
    let s : Fin (m+1) → OperandChoice := fun i => choice (α i) (β i)
    let t (x : V n) (i : Fin (m+1)) := dotProduct (selected (a i) (b i) (s i)) x
    let u (i : Fin (m+1)) := used (α i) (β i)
    have hsum (x : V n) : (∑ i, u i * t x i) = 0 := by
      simpa only [choice_read, u, t, s] using h x
    have hu : u j = 1 := by
      apply if_neg
      exact fun h0 => hj.elim (fun h1 => h1 h0.1) (fun h1 => h1 h0.2)
    refine ⟨m+(m+1), by omega, solve_selected a b c l r e y s j.succAbove ?_⟩
    intro x z hr
    -- The dependence recovers the omitted answer from the other selected answers.
    have hother (i : Fin (m+1)) (hi : i ≠ j) : t x i = t z i := by
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      exact hr k
    have hsame : (∑ i ∈ Finset.univ.erase j, u i * t x i) =
        ∑ i ∈ Finset.univ.erase j, u i * t z i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hother i (Finset.mem_erase.mp hi).1]
    have hx := Finset.sum_erase_add Finset.univ (fun i => u i * t x i) (Finset.mem_univ j)
    have hz := Finset.sum_erase_add Finset.univ (fun i => u i * t z i) (Finset.mem_univ j)
    rw [hsum, hu, one_mul, hsame] at hx
    rw [hsum, hu, one_mul] at hz
    have hj' := add_left_cancel (hx.trans hz.symm)
    intro i
    by_cases hi : i = j
    · subst i
      exact hj'
    · exact hother i hi

private lemma full_result (n m : ℕ) (a b c : Fin m → V n) (l r e y : Y m) :
    Solves (fun x => decide (outputs a b c l r e x = y)) (2*m) ∧
    ((∀ d, Solves (fun x => decide (outputs a b c l r e x = y)) d → 2*m ≤ d) ↔
      Function.Surjective (operandsLinear a b)) ∧
    (∀ (offset : V n) (lift : (Y m × Y m) →ₗ[B] V n),
      (∀ p, operandsLinear a b (lift p) = p) →
      Odd ((Finset.univ.filter fun p => outputs a b c l r e (offset + lift p) = y).card)) := by
  refine ⟨?_, ⟨?_, fun hs d hd => lower_bound a b c l r e y hs hd⟩, odd_fiber a b c l r e y⟩
  · rw [two_mul]
    exact solve_selected a b c l r e y (fun _ => .left) id (fun _ _ h => h)
  · intro h
    by_contra hn
    obtain ⟨d, hd, hs⟩ := save_query a b c l r e y hn
    exact (not_le_of_gt hd) (h d hs)

end PEqualNP.Outside.L_lib_642

theorem PEqualNP.Outside.L_lib_642 : ∀ (n m : ℕ),
  let B := ZMod 2
  let V := Fin n → B
  let Y := Fin m → B
  ∀ (a b c : Fin m → V) (l r e y : Y),
    let operands : V → Y × Y := fun x =>
      ((fun i => dotProduct (a i) x), (fun i => dotProduct (b i) x))
    let output := fun (x : V) (j : Fin m) =>
      (dotProduct (a j) x+l j)*(dotProduct (b j) x+r j)+dotProduct (c j) x+e j
    let solve := fun (d : ℕ) =>
      ∃ (ask : Fin d → ℕ → V) (vote : ℕ → Bool), ∀ x : V,
        let trace := (List.finRange d).foldl (fun (h : ℕ) step =>
          2*h + (dotProduct (ask step h) x).val) 0
        vote trace = decide (output x = y)
    solve (2*m) ∧
    ((∀ d : ℕ, solve d → 2*m ≤ d) ↔ Function.Surjective operands) ∧
    (∀ (offset : V) (lift : (Y × Y) →ₗ[B] V),
      (∀ pair : Y × Y, operands (lift pair) = pair) →
      Odd ((Finset.univ.filter (fun coords : Y × Y => output (offset + lift coords) = y)).card)) := by
  exact PEqualNP.Outside.L_lib_642.full_result
