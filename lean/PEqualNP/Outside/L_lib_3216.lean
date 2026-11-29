import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.Outside.L_lib_3216

open scoped BigOperators

noncomputable def mix {V : Type} (R : V → Prop) (x y : V → Bool) : V → Bool :=
  fun v => @ite _ (R v) (Classical.propDecidable _) (x v) (y v)

noncomputable def residual {V : Type} (P : (V → Bool) → Prop) (R : V → Prop)
    (x : V → Bool) : (V → Bool) → Bool :=
  fun y => @decide (P (mix R x y)) (Classical.propDecidable _)

theorem mix_yes {V : Type} {R : V → Prop} {x y : V → Bool} {v : V} (h : R v) :
    mix R x y v = x v := if_pos h

theorem mix_no {V : Type} {R : V → Prop} {x y : V → Bool} {v : V} (h : ¬ R v) :
    mix R x y v = y v := if_neg h

theorem mix_self {V : Type} (R : V → Prop) (x : V → Bool) : mix R x x = x := by
  funext v
  by_cases h : R v
  · exact mix_yes h
  · exact mix_no h

theorem residual_true {V : Type} {P : (V → Bool) → Prop} {R : V → Prop}
    {x y : V → Bool} : residual P R x y = true ↔ P (mix R x y) := by
  simp only [residual, decide_eq_true_eq]

theorem bool_eq {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem xor_undo (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> rfl

theorem xor_undo_right (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem xor_both (a b c : Bool) :
    Bool.xor (Bool.xor a c) (Bool.xor b c) = Bool.xor a b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_congr_ne {a b c d : Bool} (h : a ≠ b) (h' : c ≠ d) :
    Bool.xor a c = Bool.xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem xor_shift (a b c d : Bool) :
    Bool.xor a (Bool.xor b (Bool.xor c d)) =
      Bool.xor (Bool.xor a (Bool.xor b c)) d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xor_replace (a b c d : Bool) :
    Bool.xor (Bool.xor a (Bool.xor b c)) (Bool.xor c d) =
      Bool.xor a (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def word {V I C : Type} (g : V → I) (c : V → C) (base : V → Bool)
    (r : I → Bool) (z : C → Bool) (v : V) : Bool :=
  Bool.xor (base v) (Bool.xor (r (g v)) (z (c v)))

def affine {V I C : Type} (g : V → I) (c : V → C) (base : V → Bool)
    (x : V → Bool) : Prop :=
  ∃ (r : I → Bool) (z : C → Bool), x = word g c base r z

def splitAt {V C : Type} (R : V → Prop) (c : V → C) (j : C) : Prop :=
  (∃ v, c v = j ∧ R v) ∧ (∃ v, c v = j ∧ ¬ R v)

theorem grouped {n : Nat} {C : Type} [Finite C] (c : Fin n → C) :
    ∃ pos : Fin n ≃ Fin n, ∀ (t : Nat) (a b : C),
      splitAt (fun v => (pos v).val < t) c a →
      splitAt (fun v => (pos v).val < t) c b → a = b := by
  classical
  letI : Fintype C := Fintype.ofFinite C
  let rank := Fintype.equivFin C
  let key : Fin n → Lex (Fin (Fintype.card C) × Fin n) := fun v => toLex (rank (c v), v)
  have hk : Function.Injective key := by
    intro a b h
    exact congrArg (fun w => (ofLex w).2) h
  let s := Finset.univ.image key
  have hs : s.card = n := by simp [s, Finset.card_image_of_injective _ hk]
  let e : Fin n ≃ s := Equiv.ofBijective
    (fun v => ⟨key v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩) (by
      constructor
      · intro a b h
        exact hk (congrArg Subtype.val h)
      · intro w
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp w.property
        exact ⟨v, Subtype.ext hv⟩)
  let iso := s.orderIsoOfFin hs
  let pos := e.trans iso.symm.toEquiv
  have hmono (v w : Fin n) (h : (pos v).val ≤ (pos w).val) :
      rank (c v) ≤ rank (c w) := by
    have h' : e v ≤ e w := by
      have he := iso.monotone (show pos v ≤ pos w from h)
      change iso (iso.symm (e v)) ≤ iso (iso.symm (e w)) at he
      simpa only [OrderIso.apply_symm_apply] using he
    change key v ≤ key w at h'
    change toLex (rank (c v), v) ≤ toLex (rank (c w), w) at h'
    rcases Prod.Lex.toLex_le_toLex.mp h' with hlt | ⟨he, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq he
  refine ⟨pos, ?_⟩
  rintro t a b ⟨⟨v, hv, hvR⟩, ⟨w, hw, hwR⟩⟩ ⟨⟨v', hv', hv'R⟩, ⟨w', hw', hw'R⟩⟩
  apply rank.injective
  apply le_antisymm
  · have hh := hmono v w' (by omega)
    simpa only [hv, hw'] using hh
  · have hh := hmono v' w (by omega)
    simpa only [hv', hw] using hh

theorem normalize {V I C : Type} (g : V → I) (c : V → C) (base : V → Bool)
    (R : V → Prop) (hu : ∀ a b, splitAt R c a → splitAt R c b → a = b)
    (x : V → Bool) :
    (∃ (r : I → Bool) (z : C → Bool), ∀ v, R v → x v = word g c base r z v) →
    ∃ (r : I → Bool) (z : C → Bool),
      (∀ v, R v → x v = word g c base r z v) ∧
      ∀ j, splitAt R c j → z j = false := by
  classical
  rintro ⟨r, z, h⟩
  by_cases hsplit : ∃ j, splitAt R c j
  · obtain ⟨j, hj⟩ := hsplit
    refine ⟨fun i => Bool.xor (r i) (z j), fun a => Bool.xor (z a) (z j), ?_, ?_⟩
    · intro v hv
      simpa only [word, xor_both] using h v hv
    · intro a ha
      rw [hu a j ha hj]
      simp
  · exact ⟨r, z, h, fun j hj => (hsplit ⟨j, hj⟩).elim⟩

theorem switch_word {V I C : Type} {g : V → I} {c : V → C} {base : V → Bool}
    {R : V → Prop} {x x' y : V → Bool} {r : I → Bool} {z z' : C → Bool}
    (hx : ∀ v, R v → x v = word g c base r z v)
    (hx' : ∀ v, R v → x' v = word g c base r z' v)
    (hz : ∀ j, splitAt R c j → z j = false)
    (hz' : ∀ j, splitAt R c j → z' j = false)
    (h : affine g c base (mix R x y)) : affine g c base (mix R x' y) := by
  classical
  obtain ⟨r₀, z₀, h₀⟩ := h
  let m : C → Bool := fun j =>
    if ∃ v, c v = j ∧ R v then Bool.xor (z j) (z' j) else false
  refine ⟨r₀, fun j => Bool.xor (z₀ j) (m j), ?_⟩
  funext v
  have hv₀ := congrFun h₀ v
  change mix R x y v = word g c base r₀ z₀ v at hv₀
  change mix R x' y v =
    Bool.xor (base v) (Bool.xor (r₀ (g v)) (Bool.xor (z₀ (c v)) (m (c v))))
  rw [xor_shift]
  change mix R x' y v = Bool.xor (word g c base r₀ z₀ v) (m (c v))
  rw [← hv₀]
  by_cases hv : R v
  · rw [mix_yes hv, mix_yes hv, hx v hv, hx' v hv]
    simp only [m, if_pos (show ∃ w, c w = c v ∧ R w from ⟨v, rfl, hv⟩), word, xor_replace]
  · rw [mix_no hv, mix_no hv]
    by_cases he : ∃ w, c w = c v ∧ R w
    · have hh : splitAt R c (c v) := ⟨he, v, rfl, hv⟩
      simp [m, he, hz _ hh, hz' _ hh]
    · simp [m, he]

theorem upper_affine {V I C : Type} [Finite V] [Fintype I]
    (g : V → I) (c : V → C) (base : V → Bool) (R : V → Prop)
    (hu : ∀ a b, splitAt R c a → splitAt R c b → a = b) :
    (Set.range (residual (affine g c base) R)).ncard ≤ 2 ^ Fintype.card I + 1 := by
  classical
  let T := Set.range (residual (affine g c base) R)
  letI : Fintype T := Fintype.ofFinite T
  let rep : T → V → Bool := fun a => Classical.choose a.property
  have hrep (a : T) : residual (affine g c base) R (rep a) = a.val :=
    Classical.choose_spec a.property
  let Good (x : V → Bool) := ∃ (r : I → Bool) (z : C → Bool),
    (∀ v, R v → x v = word g c base r z v) ∧
    ∀ j, splitAt R c j → z j = false
  have bad (a : T) (h : ¬ Good (rep a)) (y : V → Bool) : a.val y = false := by
    rw [← hrep a]
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨r, z, he⟩ := residual_true.mp ht
    apply h
    apply normalize g c base R hu
    exact ⟨r, z, fun v hv => (mix_yes hv).symm.trans (congrFun he v)⟩
  let code : T → Option (I → Bool) := fun a =>
    if h : Good (rep a) then some (Classical.choose h) else none
  have hinj : Function.Injective code := by
    intro a b he
    apply Subtype.ext
    by_cases ha : Good (rep a) <;> by_cases hb : Good (rep b)
    · have hr : Classical.choose ha = Classical.choose hb := by simpa [code, ha, hb] using he
      obtain ⟨za, hxa, hza⟩ := Classical.choose_spec ha
      obtain ⟨zb, hxb, hzb⟩ := Classical.choose_spec hb
      rw [hr] at hxa
      rw [← hrep a, ← hrep b]
      funext y
      apply bool_eq
      rw [residual_true, residual_true]
      exact ⟨switch_word hxa hxb hza hzb, switch_word hxb hxa hzb hza⟩
    · simp [code, ha, hb] at he
    · simp [code, ha, hb] at he
    · funext y
      exact (bad a ha y).trans (bad b hb y).symm
  have hc := Fintype.card_le_of_injective code hinj
  rw [← Nat.card_eq_fintype_card] at hc
  simpa [T, Fintype.card_option, Fintype.card_fun] using hc

def proper {V : Type} (J : SimpleGraph V) (f : V → Bool) : Prop :=
  ∀ u v, J.Adj u v → f u ≠ f v

theorem delta_walk {V : Type} {J : SimpleGraph V} {f₀ f : V → Bool}
    (h₀ : proper J f₀) (hf : proper J f) {u v : V} (p : J.Walk u v) :
    Bool.xor (f₀ u) (f u) = Bool.xor (f₀ v) (f v) := by
  induction p with
  | nil => rfl
  | cons ha _ ih => exact (xor_congr_ne (h₀ _ _ ha) (hf _ _ ha)).trans ih

theorem graph_affine {n h k : Nat} (J : SimpleGraph (Fin n ⊕ Fin h))
    (g : Fin n → Fin k) (f₀ : (Fin n ⊕ Fin h) → Bool) (h₀ : proper J f₀)
    (x : Fin n → Bool) :
    (∃ (flip : Fin k → Bool) (f : (Fin n ⊕ Fin h) → Bool),
      (∀ v, f (Sum.inl v) = Bool.xor (x v) (flip (g v))) ∧ proper J f) ↔
    affine g (fun v => J.connectedComponentMk (Sum.inl v)) (fun v => f₀ (Sum.inl v)) x := by
  constructor
  · rintro ⟨r, f, he, hf⟩
    let z : J.ConnectedComponent → Bool :=
      SimpleGraph.ConnectedComponent.lift (fun u => Bool.xor (f₀ u) (f u))
        (fun _ _ p _ => delta_walk h₀ hf p)
    refine ⟨r, z, ?_⟩
    funext v
    change x v = Bool.xor (f₀ (Sum.inl v))
      (Bool.xor (r (g v)) (Bool.xor (f₀ (Sum.inl v)) (f (Sum.inl v))))
    rw [he v]
    generalize f₀ (Sum.inl v) = a
    generalize r (g v) = b
    generalize x v = d
    cases a <;> cases b <;> cases d <;> rfl
  · rintro ⟨r, z, he⟩
    let f := fun u => Bool.xor (f₀ u) (z (J.connectedComponentMk u))
    refine ⟨r, f, ?_, ?_⟩
    · intro v
      rw [he]
      change Bool.xor (f₀ (Sum.inl v)) (z (J.connectedComponentMk (Sum.inl v))) =
        Bool.xor (Bool.xor (f₀ (Sum.inl v))
          (Bool.xor (r (g v)) (z (J.connectedComponentMk (Sum.inl v))))) (r (g v))
      generalize f₀ (Sum.inl v) = a
      generalize r (g v) = b
      generalize z (J.connectedComponentMk (Sum.inl v)) = d
      cases a <;> cases b <;> cases d <;> rfl
    · intro u v ha heq
      have hc := SimpleGraph.ConnectedComponent.sound ha.reachable
      change Bool.xor (f₀ u) (z (J.connectedComponentMk u)) =
        Bool.xor (f₀ v) (z (J.connectedComponentMk v)) at heq
      rw [hc] at heq
      have hh := congrArg (fun b => Bool.xor b (z (J.connectedComponentMk v))) heq
      exact h₀ u v ha (by simpa only [xor_undo_right] using hh)

theorem residual_congr {V : Type} {P Q : (V → Bool) → Prop}
    (h : ∀ x, P x ↔ Q x) (R : V → Prop) : residual P R = residual Q R := by
  funext x y
  exact bool_eq (residual_true.trans ((h _).trans residual_true.symm))

theorem upper_graph {n h k : Nat} (g : Fin n → Fin k) (J : SimpleGraph (Fin n ⊕ Fin h)) :
    let P := fun x : Fin n → Bool =>
      ∃ (flip : Fin k → Bool) (f : (Fin n ⊕ Fin h) → Bool),
        (∀ v, f (Sum.inl v) = Bool.xor (x v) (flip (g v))) ∧ proper J f
    ∃ pos : Fin n ≃ Fin n, ∀ t : Nat,
      (Set.range (residual P (fun v => (pos v).val < t))).ncard ≤ 2 ^ k + 1 := by
  classical
  dsimp only
  by_cases hJ : ∃ f, proper J f
  · obtain ⟨f₀, hf₀⟩ := hJ
    let c := fun v : Fin n => J.connectedComponentMk (Sum.inl v)
    obtain ⟨pos, hpos⟩ := grouped c
    refine ⟨pos, fun t => ?_⟩
    rw [residual_congr (graph_affine J g f₀ hf₀) _]
    simpa using upper_affine g c (fun v => f₀ (Sum.inl v)) _ (hpos t)
  · refine ⟨Equiv.refl _, fun t => ?_⟩
    have he : residual (fun x : Fin n → Bool =>
        ∃ (r : Fin k → Bool) (f : (Fin n ⊕ Fin h) → Bool),
          (∀ v, f (Sum.inl v) = Bool.xor (x v) (r (g v))) ∧ proper J f)
        (fun v => v.val < t) = fun _ _ => false := by
      funext x y
      apply Bool.eq_false_iff.mpr
      rintro ht
      obtain ⟨_, f, _, hf⟩ := residual_true.mp ht
      exact hJ ⟨f, hf⟩
    change (Set.range (residual _ (fun v : Fin n => v.val < t))).ncard ≤ _
    rw [he, Set.range_const, Set.ncard_singleton]
    exact Nat.succ_le_succ (Nat.zero_le _)

abbrev Params (d q : Nat) := (Fin d → Bool) × (Fin q → Bool)

def rowBits {d q : Nat} (p : Params d q) : Fin (d + 1) → Bool :=
  Fin.cases false p.1

def rectWord {d q : Nat} (base : Fin (d + 1) × Fin q → Bool) (p : Params d q) :=
  word Prod.fst Prod.snd base (rowBits p) p.2

def rectFamily {d q : Nat} (base : Fin (d + 1) × Fin q → Bool)
    (x : Fin (d + 1) × Fin q → Bool) : Prop :=
  ∃ p : Params d q, x = rectWord base p

def fullColumn {k q : Nat} (R : Fin k × Fin q → Prop) : Prop :=
  ∃ j, ∀ i, R (i, j)

noncomputable def seenColumns {k q : Nat} (R : Fin k × Fin q → Prop) : Finset (Fin q) :=
  Finset.univ.filter fun j => @decide (∃ i, R (i, j)) (Classical.propDecidable _) = true

theorem mem_seen {k q : Nat} {R : Fin k × Fin q → Prop} {j : Fin q} :
    j ∈ seenColumns R ↔ ∃ i, R (i, j) := by
  simp only [seenColumns, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]

noncomputable def missedColumns {k q : Nat} (R : Fin k × Fin q → Prop) : Finset (Fin q) :=
  Finset.univ \ seenColumns R

theorem mem_missed {k q : Nat} {R : Fin k × Fin q → Prop} {j : Fin q} :
    j ∈ missedColumns R ↔ ∀ i, ¬ R (i, j) := by
  simp only [missedColumns, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_seen, not_exists]

noncomputable def freeRows {d q : Nat} (R : Fin (d + 1) × Fin q → Prop) :
    Finset (Fin d) := by
  classical
  exact if fullColumn R then ∅ else Finset.univ

noncomputable def freeCode {d q : Nat} (R : Fin (d + 1) × Fin q → Prop)
    (p : Params d q) : (↥(freeRows R) ⊕ ↥(missedColumns R)) → Bool :=
  Sum.elim (fun i => p.1 i.val) (fun j => p.2 j.val)

theorem rowBits_zero {d q : Nat} (p : Params d q) : rowBits p 0 = false := rfl

theorem xor_cancel_left {a b c : Bool} (h : Bool.xor a b = Bool.xor a c) : b = c := by
  simpa only [xor_undo] using congrArg (Bool.xor a) h

theorem recover_params {d q : Nat} {R : Fin (d + 1) × Fin q → Prop}
    {base : Fin (d + 1) × Fin q → Bool} {p p' : Params d q}
    (ha : ∀ v, R v → rectWord base p v = rectWord base p' v)
    (hc : freeCode R p = freeCode R p') : p = p' := by
  classical
  have hxor (i : Fin (d + 1)) (j : Fin q) (h : R (i, j)) :
      Bool.xor (rowBits p i) (p.2 j) = Bool.xor (rowBits p' i) (p'.2 j) :=
    xor_cancel_left (ha (i, j) h)
  have hr : p.1 = p'.1 := by
    funext i
    by_cases hf : fullColumn R
    · obtain ⟨j, hj⟩ := hf
      have h0 := hxor 0 j (hj 0)
      simp only [rowBits_zero, Bool.false_xor] at h0
      have hi := hxor i.succ j (hj i.succ)
      rw [h0] at hi
      change Bool.xor (p.1 i) (p'.2 j) = Bool.xor (p'.1 i) (p'.2 j) at hi
      simpa only [xor_undo_right] using congrArg (fun b => Bool.xor b (p'.2 j)) hi
    · have hi : i ∈ freeRows R := by simp [freeRows, hf]
      exact congrFun hc (Sum.inl ⟨i, hi⟩)
  apply Prod.ext hr
  funext j
  by_cases hj : j ∈ missedColumns R
  · exact congrFun hc (Sum.inr ⟨j, hj⟩)
  · obtain ⟨i, hi⟩ := not_forall.mp (fun h => hj (mem_missed.mpr h))
    have he := hxor i j (of_not_not hi)
    have hri : rowBits p i = rowBits p' i := by simp only [rowBits, hr]
    rw [hri] at he
    exact xor_cancel_left he

theorem cell_mix_left {V : Type} {R : V → Prop} {x y x' : V → Bool}
    (h : mix R x y = x') {v : V} (hv : R v) : x v = x' v :=
  (mix_yes hv).symm.trans (congrFun h v)

theorem cell_mix_right {V : Type} {R : V → Prop} {x y x' : V → Bool}
    (h : mix R x y = x') {v : V} (hv : ¬ R v) : y v = x' v :=
  (mix_no hv).symm.trans (congrFun h v)

theorem live_count {d q : Nat} (R : Fin (d + 1) × Fin q → Prop)
    (base : Fin (d + 1) × Fin q → Bool) :
    let T := Set.range (fun p : Params d q => residual (rectFamily base) R (rectWord base p))
    2 ^ (d + q) ≤ T.ncard *
      2 ^ ((freeRows R).card + (missedColumns R).card +
        ((freeRows (fun v => ¬ R v)).card + (missedColumns (fun v => ¬ R v)).card)) := by
  classical
  dsimp only
  let F := fun p : Params d q => residual (rectFamily base) R (rectWord base p)
  let T := Set.range F
  letI : Fintype T := Fintype.ofFinite T
  let image : Params d q → T := fun p => ⟨F p, p, rfl⟩
  let repr : T → Params d q := fun a => Classical.choose a.property
  have hrepr (a : T) : F (repr a) = a.val := Classical.choose_spec a.property
  have accept_mix (p : Params d q) :
      rectFamily base (mix R (rectWord base p) (rectWord base (repr (image p)))) := by
    apply residual_true.mp
    change F p (rectWord base (repr (image p))) = true
    have he : F (repr (image p)) = F p := hrepr (image p)
    rw [← he]
    apply residual_true.mpr
    rw [mix_self]
    exact ⟨_, rfl⟩
  let middle : Params d q → Params d q := fun p => Classical.choose (accept_mix p)
  have hmiddle (p : Params d q) :
      mix R (rectWord base p) (rectWord base (repr (image p))) = rectWord base (middle p) :=
    Classical.choose_spec (accept_mix p)
  let E := fun p : Params d q =>
    (image p, freeCode R p, freeCode (fun v => ¬ R v) (middle p))
  have hi : Function.Injective E := by
    intro p p' he
    have h₁ : image p = image p' := congrArg Prod.fst he
    have h₂ : freeCode R p = freeCode R p' := congrArg (fun a => a.2.1) he
    have h₃ : freeCode (fun v => ¬ R v) (middle p) =
        freeCode (fun v => ¬ R v) (middle p') := congrArg (fun a => a.2.2) he
    have hm : middle p = middle p' := by
      apply recover_params (R := fun v => ¬ R v) (base := base) _ h₃
      intro v hv
      rw [← cell_mix_right (hmiddle p) hv, ← cell_mix_right (hmiddle p') hv, h₁]
    apply recover_params (base := base) _ h₂
    intro v hv
    rw [cell_mix_left (hmiddle p) hv, cell_mix_left (hmiddle p') hv, hm]
  have h := Fintype.card_le_of_injective E hi
  have ht : Fintype.card T = T.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  simpa only [Params, Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_bool, Fintype.card_fin, ht, pow_add] using h

noncomputable def parity {k : Nat} (i : Fin k) : Bool :=
  @decide (i.val % 2 = 1) (Classical.propDecidable _)

theorem parity_step {k : Nat} {i j : Fin k} (h : i.val + 1 = j.val) :
    parity i ≠ parity j := by
  intro he
  have he' : (i.val % 2 = 1) ↔ (j.val % 2 = 1) := by
    simpa only [parity, decide_eq_true_eq] using
      (show parity i = true ↔ parity j = true by rw [he])
  omega

def chainAccept {k q : Nat} (x : Fin k × Fin q → Bool) : Prop :=
  ∃ flip : Fin k → Bool, ∀ u v : Fin k × Fin q,
    u.2 = v.2 → u.1.val + 1 = v.1.val →
    Bool.xor (x u) (flip u.1) ≠ Bool.xor (x v) (flip v.1)

theorem chain_family {d q : Nat} (x : Fin (d + 1) × Fin q → Bool) :
    chainAccept x ↔ rectFamily (fun v => parity v.1) x := by
  constructor
  · rintro ⟨flip, h⟩
    let delta := fun (i : Fin (d + 1)) (j : Fin q) =>
      Bool.xor (parity i) (Bool.xor (x (i, j)) (flip i))
    have hd (i : Fin (d + 1)) (j : Fin q) : delta i j = delta 0 j := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have hp : i.castSucc.val + 1 = i.succ.val := rfl
        exact (xor_congr_ne (parity_step hp)
          (h (i.castSucc, j) (i.succ, j) rfl hp)).symm.trans ih
    let p : Params d q :=
      (fun i => Bool.xor (flip i.succ) (flip 0), fun j => Bool.xor (delta 0 j) (flip 0))
    have hr (i : Fin (d + 1)) : rowBits p i = Bool.xor (flip i) (flip 0) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [rowBits]
      · rfl
    refine ⟨p, ?_⟩
    funext v
    obtain ⟨i, j⟩ := v
    change x (i, j) = Bool.xor (parity i) (Bool.xor (rowBits p i) (p.2 j))
    rw [hr]
    change x (i, j) = Bool.xor (parity i)
      (Bool.xor (Bool.xor (flip i) (flip 0)) (Bool.xor (delta 0 j) (flip 0)))
    rw [xor_both, ← hd i j]
    change x (i, j) = Bool.xor (parity i)
      (Bool.xor (flip i) (Bool.xor (parity i) (Bool.xor (x (i, j)) (flip i))))
    generalize parity i = a
    generalize flip i = b
    generalize x (i, j) = c
    cases a <;> cases b <;> cases c <;> rfl
  · rintro ⟨p, rfl⟩
    refine ⟨rowBits p, ?_⟩
    intro u v hcol hrow
    have hfix (a b c : Bool) : Bool.xor (Bool.xor a (Bool.xor b c)) b = Bool.xor a c := by
      cases a <;> cases b <;> cases c <;> rfl
    change Bool.xor (Bool.xor (parity u.1) (Bool.xor (rowBits p u.1) (p.2 u.2))) (rowBits p u.1) ≠
      Bool.xor (Bool.xor (parity v.1) (Bool.xor (rowBits p v.1) (p.2 v.2))) (rowBits p v.1)
    rw [hfix, hfix, hcol]
    intro he
    apply parity_step hrow
    simpa only [xor_undo_right] using congrArg (fun b => Bool.xor b (p.2 v.2)) he

noncomputable def cells {V : Type} [Fintype V] (R : V → Prop) : Finset V :=
  @Finset.filter _ R (fun _ => Classical.propDecidable _) Finset.univ

theorem mem_cells {V : Type} [Fintype V] {R : V → Prop} {v : V} :
    v ∈ cells R ↔ R v := by
  simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and]

theorem cells_compl {V : Type} [Fintype V] (R : V → Prop) :
    (cells R).card + (cells (fun v => ¬ R v)).card = Fintype.card V := by
  classical
  have hu : cells R ∪ cells (fun v => ¬ R v) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, mem_cells, Finset.mem_univ, iff_true]
    exact em (R v)
  have hd : Disjoint (cells R) (cells (fun v => ¬ R v)) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact (mem_cells.mp hv') (mem_cells.mp hv)
  rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]

theorem cut_card {V : Type} [Fintype V] {n t : Nat} (pos : V ≃ Fin n) (ht : t ≤ n) :
    (cells (fun v => (pos v).val < t)).card = t := by
  classical
  let s := cells (fun v => (pos v).val < t)
  have he : s.map pos.toEmbedding = Finset.univ.filter (fun i : Fin n => i.val < t) := by
    ext i
    simp only [s, Finset.mem_map, mem_cells, Finset.mem_filter, Finset.mem_univ,
      true_and, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · exact fun hi => ⟨pos.symm i, by simpa only [pos.apply_symm_apply] using hi, pos.apply_symm_apply i⟩
  change s.card = t
  rw [← Finset.card_map pos.toEmbedding, he, Fin.card_filter_val_lt, min_eq_right ht]

theorem cells_bound {k q : Nat} (R : Fin k × Fin q → Prop) :
    (cells R).card ≤ k * (seenColumns R).card := by
  classical
  have h : cells R ⊆ (Finset.univ : Finset (Fin k)) ×ˢ seenColumns R := by
    intro v hv
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_seen.mpr ⟨v.1, mem_cells.mp hv⟩⟩
  simpa only [Finset.card_product, Finset.card_univ, Fintype.card_fin] using Finset.card_le_card h

theorem cells_full_when_unsplit {k q : Nat} (R : Fin k × Fin q → Prop)
    (hs : seenColumns R ∩ seenColumns (fun v => ¬ R v) = ∅) :
    (cells R).card = k * (seenColumns R).card := by
  classical
  have hh : cells R = (Finset.univ : Finset (Fin k)) ×ˢ seenColumns R := by
    ext v
    simp only [mem_cells, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · exact fun hv => mem_seen.mpr ⟨v.1, hv⟩
    · intro hv
      by_contra hn
      have hm : v.2 ∈ seenColumns R ∩ seenColumns (fun v => ¬ R v) :=
        Finset.mem_inter.mpr ⟨hv, mem_seen.mpr ⟨v.1, hn⟩⟩
      simpa only [hs, Finset.notMem_empty] using hm
  rw [hh, Finset.card_product, Finset.card_univ, Fintype.card_fin]

theorem free_count {d q : Nat} (R : Fin (d + 1) × Fin q → Prop)
    (hk : 2 ≤ d + 1) (hq : 6 * (d + 1) ≤ q)
    (ha : (cells R).card = (d + 1) * (q - 2 * (d + 1)) + 1)
    (hb : (cells (fun v => ¬ R v)).card + 1 = (d + 1) * (2 * (d + 1))) :
    (d + 1) + ((freeRows R).card + (missedColumns R).card +
      ((freeRows (fun v => ¬ R v)).card + (missedColumns (fun v => ¬ R v)).card)) ≤ d + q := by
  classical
  let k := d + 1
  let a := seenColumns R
  let b := seenColumns (fun v => ¬ R v)
  let s := a ∩ b
  have hu : a ∪ b = Finset.univ := by
    ext j
    simp only [a, b, Finset.mem_union, mem_seen, Finset.mem_univ, iff_true]
    by_cases h : R (0, j)
    · exact Or.inl ⟨0, h⟩
    · exact Or.inr ⟨0, h⟩
  have hjoin := Finset.card_union_add_card_inter a b
  change (a ∪ b).card + s.card = a.card + b.card at hjoin
  rw [hu, Finset.card_univ, Fintype.card_fin] at hjoin
  have hmiss (S : Fin (d + 1) × Fin q → Prop) :
      (missedColumns S).card + (seenColumns S).card = q := by
    have hle : (seenColumns S).card ≤ q := by simpa using Finset.card_le_univ (seenColumns S)
    unfold missedColumns
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hma : (missedColumns R).card + a.card = q := hmiss R
  have hmb : (missedColumns (fun v => ¬ R v)).card + b.card = q := hmiss _
  have hpos : 1 ≤ s.card := by
    by_contra! hs
    have hz : s = ∅ := Finset.card_eq_zero.mp (by omega)
    have he : (cells R).card = k * a.card := cells_full_when_unsplit R hz
    change (cells R).card = k * (q - 2 * k) + 1 at ha
    change 2 ≤ k at hk
    have hlt : q - 2 * k < a.card := by
      by_contra! hh
      have hh' := Nat.mul_le_mul_left k hh
      omega
    have hh := Nat.mul_le_mul_left k (show q - 2 * k + 1 ≤ a.card by omega)
    rw [Nat.mul_succ] at hh
    omega
  by_cases hfull : fullColumn R ∧ fullColumn (fun v => ¬ R v)
  · simp only [freeRows, if_pos hfull.1, if_pos hfull.2, Finset.card_empty, zero_add]
    omega
  · have hlower : 2 * k - 1 ≤ s.card := by
      have hcases : ¬fullColumn R ∨ ¬fullColumn (fun v => ¬ R v) := by tauto
      have hcapacity : (cells (fun v => ¬ R v)).card ≤ k * s.card := by
        rcases hcases with hn | hn
        · have hs : a ⊆ s := by
            intro j hj
            refine Finset.mem_inter.mpr ⟨hj, mem_seen.mpr ?_⟩
            by_contra! hh
            exact hn ⟨j, hh⟩
          have hle := (cells_bound R).trans (Nat.mul_le_mul_left k (Finset.card_le_card hs))
          have hq' : 2 * k ≤ q - 2 * k := by
            change 6 * k ≤ q at hq
            omega
          have hh := Nat.mul_le_mul_left k hq'
          change (cells R).card = k * (q - 2 * k) + 1 at ha
          change (cells (fun v => ¬ R v)).card + 1 = k * (2 * k) at hb
          change (cells R).card ≤ k * s.card at hle
          omega
        · have hs : b ⊆ s := by
            intro j hj
            refine Finset.mem_inter.mpr ⟨mem_seen.mpr ?_, hj⟩
            by_contra! hh
            exact hn ⟨j, hh⟩
          exact (cells_bound (fun v => ¬ R v)).trans
            (Nat.mul_le_mul_left k (Finset.card_le_card hs))
      change 2 ≤ k at hk
      change (cells (fun v => ¬ R v)).card + 1 = k * (2 * k) at hb
      have heq : k * (2 * k - 1) + k = k * (2 * k) := by
        rw [← Nat.mul_succ]
        congr 1
      exact Nat.le_of_mul_le_mul_left (c := k) (by omega) (by omega)
    have hr (S : Fin (d + 1) × Fin q → Prop) : (freeRows S).card ≤ d := by
      simpa using Finset.card_le_univ (freeRows S)
    have hra := hr R
    have hrb := hr (fun v => ¬ R v)
    dsimp only [k] at hlower
    omega

noncomputable def row {k q : Nat} (R : Fin k × Fin q → Prop) (i : Fin k) :
    Finset (Fin q) := cells (fun j => R (i, j))

theorem sum_rows {k q : Nat} (R : Fin k × Fin q → Prop) :
    (cells R).card = ∑ i : Fin k, (row R i).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  let e : Fin q ↪ Fin k × Fin q := ⟨fun j => (i, j), fun _ _ h => congrArg Prod.snd h⟩
  have he : (row R i).map e = (cells R).filter (fun v => v.1 = i) := by
    ext v
    rcases v with ⟨a, b⟩
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨j, hj, he⟩
      change (i, j) = (a, b) at he
      injection he with ha hb
      subst a
      subst b
      exact ⟨mem_cells.mpr ((mem_cells (R := fun c => R (i, c))).mp hj), rfl⟩
    · rintro ⟨h, he⟩
      change a = i at he
      subst a
      exact ⟨b, (mem_cells (R := fun c => R (i, c))).mpr (mem_cells.mp h), rfl⟩
  rw [← he, Finset.card_map]

def rectangle {k q : Nat} (R : Fin k × Fin q → Prop) : Prop :=
  ∃ (i i' : Fin k) (j j' : Fin q),
    i ≠ i' ∧ j ≠ j' ∧ R (i, j) ∧ R (i, j') ∧ R (i', j) ∧ R (i', j')

theorem read_rectangle {k q : Nat} (R : Fin k × Fin q → Prop)
    (hk : 2 ≤ k) (hq : 6 * k ≤ q)
    (hb : (cells (fun v => ¬ R v)).card + 1 = k * (2 * k)) :
    rectangle R := by
  classical
  by_contra hn
  let B := fun v => ¬ R v
  have hsum := sum_rows B
  change (cells B).card + 1 = k * (2 * k) at hb
  obtain ⟨i, hi⟩ : ∃ i : Fin k, (row B i).card < 2 * k := by
    by_contra! hh
    have he : (∑ _ : Fin k, 2 * k) ≤ ∑ i : Fin k, (row B i).card :=
      Finset.sum_le_sum (fun i _ => hh i)
    rw [← hsum] at he
    have hc : (∑ _ : Fin k, 2 * k) = k * (2 * k) := by
      calc
        _ = (Finset.univ : Finset (Fin k)).card * (2 * k) :=
          Finset.sum_const_nat (fun _ _ => rfl)
        _ = _ := by rw [Finset.card_univ, Fintype.card_fin]
    rw [hc] at he
    omega
  have hother (i' : Fin k) (hne : i' ≠ i) : q - 2 * k ≤ (row B i').card := by
    by_contra! hh
    have hinter : (row R i ∩ row R i').card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro j hj j' hj'
      by_contra hne'
      obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hj
      obtain ⟨h₃, h₄⟩ := Finset.mem_inter.mp hj'
      exact hn ⟨i, i', j, j', Ne.symm hne, hne',
        (mem_cells (R := fun c => R (i, c))).mp h₁,
        (mem_cells (R := fun c => R (i, c))).mp h₃,
        (mem_cells (R := fun c => R (i', c))).mp h₂,
        (mem_cells (R := fun c => R (i', c))).mp h₄⟩
    have hunion : (row R i ∪ row R i').card ≤ q := by
      simpa using Finset.card_le_univ (row R i ∪ row R i')
    have hjoin := Finset.card_union_add_card_inter (row R i) (row R i')
    have hci := cells_compl (fun j => R (i, j))
    have hci' := cells_compl (fun j => R (i', j))
    rw [Fintype.card_fin] at hci hci'
    change (row R i).card + (row B i).card = q at hci
    change (row R i').card + (row B i').card = q at hci'
    omega
  have hlo : (∑ _ ∈ Finset.univ.erase i, (q - 2 * k)) ≤
      ∑ j ∈ Finset.univ.erase i, (row B j).card := by
    apply Finset.sum_le_sum
    intro j hj
    exact hother j (Finset.mem_erase.mp hj).1
  have ha : (∑ j ∈ Finset.univ.erase i, (row B j).card) + (row B i).card =
      ∑ j : Fin k, (row B j).card :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  rw [← hsum] at ha
  have hc : (Finset.univ.erase i).card = k - 1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hconst : (∑ _ ∈ Finset.univ.erase i, (q - 2 * k)) = (k - 1) * (q - 2 * k) := by
    calc
      _ = (Finset.univ.erase i).card * (q - 2 * k) :=
        Finset.sum_const_nat (fun _ _ => rfl)
      _ = _ := by rw [hc]
  rw [hconst] at hlo
  have he : k * (2 * k) ≤ (k - 1) * (q - 2 * k) := calc
    k * (2 * k) ≤ (2 * (k - 1)) * (2 * k) := Nat.mul_le_mul_right _ (by omega)
    _ = (k - 1) * (4 * k) := by ring
    _ ≤ (k - 1) * (q - 2 * k) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem xor_rectangle (a b c d : Bool) :
    Bool.xor (Bool.xor a c) (Bool.xor a d) = Bool.xor (Bool.xor b c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem rejected {d q : Nat} {R : Fin (d + 1) × Fin q → Prop}
    (base : Fin (d + 1) × Fin q → Bool) (h : rectangle R) :
    (fun _ => false) ∈ Set.range (residual (rectFamily base) R) := by
  classical
  obtain ⟨i, i', j, j', hi, hj, h₁, h₂, h₃, h₄⟩ := h
  let mark := fun v : Fin (d + 1) × Fin q => decide (v = (i, j))
  let x := fun v => Bool.xor (base v) (mark v)
  refine ⟨x, ?_⟩
  funext y
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨p, hp⟩ := residual_true.mp ht
  have read (v : Fin (d + 1) × Fin q) (hv : R v) :
      Bool.xor (rowBits p v.1) (p.2 v.2) = mark v :=
    (xor_cancel_left (cell_mix_left hp hv)).symm
  have e₁ := read (i, j) h₁
  have e₂ := read (i, j') h₂
  have e₃ := read (i', j) h₃
  have e₄ := read (i', j') h₄
  have hm₁ : mark (i, j) = true := by simp [mark]
  have hm₂ : mark (i, j') = false := by simp [mark, Ne.symm hj]
  have hm₃ : mark (i', j) = false := by simp [mark, Ne.symm hi]
  have hm₄ : mark (i', j') = false := by simp [mark, Ne.symm hi]
  rw [hm₁] at e₁
  rw [hm₂] at e₂
  rw [hm₃] at e₃
  rw [hm₄] at e₄
  have he := xor_rectangle (rowBits p i) (rowBits p i') (p.2 j) (p.2 j')
  rw [e₁, e₂, e₃, e₄] at he
  cases he

theorem lower_rectangle {d q : Nat} (R : Fin (d + 1) × Fin q → Prop)
    (base : Fin (d + 1) × Fin q → Bool)
    (hk : 2 ≤ d + 1) (hq : 6 * (d + 1) ≤ q)
    (ha : (cells R).card = (d + 1) * (q - 2 * (d + 1)) + 1)
    (hb : (cells (fun v => ¬ R v)).card + 1 = (d + 1) * (2 * (d + 1))) :
    2 ^ (d + 1) + 1 ≤ (Set.range (residual (rectFamily base) R)).ncard := by
  classical
  let T := Set.range (fun p : Params d q => residual (rectFamily base) R (rectWord base p))
  let m := (freeRows R).card + (missedColumns R).card +
    ((freeRows (fun v => ¬ R v)).card + (missedColumns (fun v => ¬ R v)).card)
  have he : d + 1 + m ≤ d + q := free_count R hk hq ha hb
  have hc : 2 ^ (d + q) ≤ T.ncard * 2 ^ m := live_count R base
  have hl : 2 ^ (d + 1) ≤ T.ncard := by
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ m) _ (by positivity)
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) he).trans hc
  have hz : (fun _ => false) ∉ T := by
    rintro ⟨p, hp⟩
    have hs : residual (rectFamily base) R (rectWord base p) (rectWord base p) = true := by
      apply residual_true.mpr
      rw [mix_self]
      exact ⟨p, rfl⟩
    change residual (rectFamily base) R (rectWord base p) = (fun _ => false) at hp
    rw [hp] at hs
    cases hs
  have hsub : insert (fun _ => false) T ⊆ Set.range (residual (rectFamily base) R) := by
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | ⟨p, rfl⟩
    · exact rejected base (read_rectangle R hk hq hb)
    · exact ⟨rectWord base p, rfl⟩
  have hf := Set.ncard_le_ncard hsub
  rw [Set.ncard_insert_of_notMem hz] at hf
  omega

theorem lower_chain {d q : Nat} (hk : 2 ≤ d + 1) (hq : 6 * (d + 1) ≤ q)
    (pos : Fin (d + 1) × Fin q ≃ Fin ((d + 1) * q)) :
    2 ^ (d + 1) + 1 ≤
      (Set.range (residual chainAccept (fun v =>
        (pos v).val < (d + 1) * (q - 2 * (d + 1)) + 1))).ncard := by
  classical
  let k := d + 1
  let t := k * (q - 2 * k) + 1
  let R := fun v => (pos v).val < t
  have ht : t ≤ k * q := by
    change 2 ≤ k at hk
    have hle := Nat.mul_le_mul_left k (show q - 2 * k + 1 ≤ q by omega)
    rw [Nat.mul_succ] at hle
    dsimp only [t]
    omega
  have ha : (cells R).card = t := cut_card pos ht
  have hb := cells_compl R
  rw [ha, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hb
  have hsum : k * (q - 2 * k) + k * (2 * k) = k * q := by
    rw [← Nat.mul_add]
    congr 1
    change 6 * k ≤ q at hq
    omega
  have hb' : (cells (fun v => ¬ R v)).card + 1 = k * (2 * k) := by
    change t + (cells (fun v => ¬ R v)).card = k * q at hb
    dsimp only [t] at hb
    omega
  rw [residual_congr chain_family]
  exact lower_rectangle R (fun v => parity v.1) hk hq ha hb'

end PEqualNP.Outside.L_lib_3216

theorem PEqualNP.Outside.L_lib_3216 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let width := fun {V : Type} {n : Nat} (accept : (V → Bool) → Prop)
    (pos : V ≃ Fin n) (t : Nat) =>
  (Set.range (fun x : V → Bool => fun y : V → Bool =>
    decide (accept (fun v => if (pos v).val < t then x v else y v)))).ncard
∀ k : Nat, 2 ≤ k →
  (∀ n h : Nat, ∀ (g : Fin n → Fin k) (J : SimpleGraph (Fin n ⊕ Fin h)),
    let accept := fun x : Fin n → Bool =>
      ∃ (flip : Fin k → Bool) (f : (Fin n ⊕ Fin h) → Bool),
        (∀ v, f (Sum.inl v) = Bool.xor (x v) (flip (g v))) ∧
        ∀ u v, J.Adj u v → f u ≠ f v
    ∃ pos : Fin n ≃ Fin n, ∀ t : Nat, width accept pos t ≤ 2^k + 1) ∧
  (∀ q : Nat, 6*k ≤ q →
    let V := Fin k × Fin q
    let accept := fun x : V → Bool => ∃ flip : Fin k → Bool,
      ∀ u v : V, u.2 = v.2 → u.1.val + 1 = v.1.val →
        Bool.xor (x u) (flip u.1) ≠ Bool.xor (x v) (flip v.1)
    ∀ pos : V ≃ Fin (k*q),
      2^k + 1 ≤ width accept pos (k*(q-2*k)+1)) := by
  intro width k hk
  constructor
  · intro n h g J
    exact PEqualNP.Outside.L_lib_3216.upper_graph g J
  · intro q hq V accept pos
    cases k with
    | zero => omega
    | succ d => exact PEqualNP.Outside.L_lib_3216.lower_chain hk hq pos
