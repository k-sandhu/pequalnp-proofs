import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Choose

namespace PEqualNP.Outside.L_meta_61182

private def Majority {A : Type} (m : A → A → A → A) : Prop :=
  ∀ a b, m a a b = a ∧ m a b a = a ∧ m b a a = a

private def Reads {X A : Type} (m : X → X → X → X) (f : X → A) : Prop :=
  (∀ x y z, f x = f y → f (m x y z) = f x) ∧
  (∀ x y z, f x = f z → f (m x y z) = f x) ∧
  (∀ x y z, f y = f z → f (m x y z) = f y)

private def Closed {X : Type} (m : X → X → X → X) (S : X → Prop) : Prop :=
  ∀ x y z, S x → S y → S z → S (m x y z)

private def Full {X I : Type} (bit : X → I → Nat) (S : X → Prop) : Prop :=
  ∀ w : I → Bool, ∃ x, S x ∧ ∀ i, bit x i = (w i).toNat

private theorem full_of_pairs {I X : Type} [DecidableEq I] [Fintype I]
    {m : X → X → X → X} {S : X → Prop} {bit : X → I → Nat}
    (cl : Closed m S) (rd : ∀ i, Reads m (fun x => bit x i))
    (hne : ∃ x, S x)
    (one : ∀ i (a : Bool), ∃ x, S x ∧ bit x i = a.toNat)
    (two : ∀ i j, i ≠ j → ∀ a b : Bool,
      ∃ x, S x ∧ bit x i = a.toNat ∧ bit x j = b.toNat) :
    Full bit S := by
  intro w
  have h (s : Finset I) : ∃ x, S x ∧ ∀ i ∈ s, bit x i = (w i).toNat := by
    refine Finset.strongInductionOn s ?_
    intro s ih
    by_cases large : 2 < s.card
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp large
      obtain ⟨x, hx, ex⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
      obtain ⟨y, hy, ey⟩ := ih (s.erase b) (Finset.erase_ssubset hb)
      obtain ⟨z, hz, ez⟩ := ih (s.erase c) (Finset.erase_ssubset hc)
      refine ⟨m x y z, cl x y z hx hy hz, ?_⟩
      intro i hi
      by_cases ia : i = a
      · subst i
        have ey' := ey a (Finset.mem_erase.mpr ⟨hab, ha⟩)
        have ez' := ez a (Finset.mem_erase.mpr ⟨hac, ha⟩)
        exact ((rd a).2.2 x y z (ey'.trans ez'.symm)).trans ey'
      have ex' := ex i (Finset.mem_erase.mpr ⟨ia, hi⟩)
      by_cases ib : i = b
      · subst i
        have ez' := ez b (Finset.mem_erase.mpr ⟨hbc, hb⟩)
        exact ((rd b).2.1 x y z (ex'.trans ez'.symm)).trans ex'
      have ey' := ey i (Finset.mem_erase.mpr ⟨ib, hi⟩)
      exact ((rd i).1 x y z (ex'.trans ey'.symm)).trans ex'
    · by_cases he : s.Nonempty
      · obtain ⟨a, ha⟩ := he
        by_cases he' : (s.erase a).Nonempty
        · obtain ⟨b, hb⟩ := he'
          have hba := (Finset.mem_erase.mp hb).1
          obtain ⟨x, hx, ea, eb⟩ := two a b hba.symm (w a) (w b)
          refine ⟨x, hx, fun i hi => ?_⟩
          by_cases hia : i = a
          · simpa [hia] using ea
          by_cases hib : i = b
          · simpa [hib] using eb
          exact (large (Finset.two_lt_card.mpr
            ⟨a, ha, b, (Finset.mem_erase.mp hb).2, i, hi, hba.symm, (fun e => hia e.symm), (fun e => hib e.symm)⟩)).elim
        · obtain ⟨x, hx, ex⟩ := one a (w a)
          refine ⟨x, hx, fun i hi => ?_⟩
          have hi' : i = a := by
            by_contra hn
            exact he' ⟨i, Finset.mem_erase.mpr ⟨hn, hi⟩⟩
          simpa [hi'] using ex
      · obtain ⟨x, hx⟩ := hne
        exact ⟨x, hx, fun i hi => (he ⟨i, hi⟩).elim⟩
  obtain ⟨x, hx, hw⟩ := h Finset.univ
  exact ⟨x, hx, fun i => hw i (Finset.mem_univ i)⟩

private theorem preserve_word {X I : Type} {m : X → X → X → X}
    {bit : X → I → Nat} (rd : ∀ i, Reads m (fun x => bit x i))
    {x y z : X} {w v : I → Bool}
    (hx : ∀ i, bit x i = (w i).toNat)
    (hy : ∀ i, bit y i = (!(w i)).toNat)
    (hz : ∀ i, bit z i = (v i).toNat) :
    (∀ i, bit (m x y z) i = (v i).toNat) ∧
    (∀ i, bit (m x z y) i = (v i).toNat) ∧
    (∀ i, bit (m y x z) i = (v i).toNat) ∧
    (∀ i, bit (m y z x) i = (v i).toNat) ∧
    (∀ i, bit (m z x y) i = (v i).toNat) ∧
    (∀ i, bit (m z y x) i = (v i).toNat) := by
  have p (i : I) : bit x i = bit z i ∨ bit y i = bit z i := by
    rw [hx, hy, hz]
    cases w i <;> cases v i <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> rw [← hz i] <;>
    rcases p i with e | e <;>
    first
    | exact (rd i).1 _ _ _ e.symm
    | exact (rd i).2.1 _ _ _ e.symm
    | exact ((rd i).1 _ _ _ e).trans e
    | exact ((rd i).2.1 _ _ _ e).trans e
    | exact ((rd i).2.2 _ _ _ e).trans e
    | exact (rd i).2.2 _ _ _ e.symm

private theorem three_values (a b c d : Fin 3) (ha : a ≠ d) (hb : b ≠ d) (hc : c ≠ d) :
    a = b ∨ a = c ∨ b = c := by
  revert a b c d
  decide

private theorem nat_bool (n : Nat) (h : n < 2) : ∃ b : Bool, b.toNat = n := by
  by_cases hn : n = 0
  · exact ⟨false, hn.symm⟩
  · exact ⟨true, by change 1 = n; omega⟩

private theorem permutations (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ c = 1 ∧ b = 2) ∨
    (b = 0 ∧ a = 1 ∧ c = 2) ∨ (b = 0 ∧ c = 1 ∧ a = 2) ∨
    (c = 0 ∧ a = 1 ∧ b = 2) ∨ (c = 0 ∧ b = 1 ∧ a = 2) := by
  revert a b c
  decide

private theorem avoid {op : Fin 3 → Fin 3 → Fin 3 → Fin 3} (maj : Majority op)
    {a b c d : Fin 3} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (r : op 0 1 2 ≠ c) :
    op a b d ≠ c ∨ op a d b ≠ c ∨ op b a d ≠ c ∨
    op b d a ≠ c ∨ op d a b ≠ c ∨ op d b a ≠ c := by
  by_cases dc : d = c
  · subst d
    rcases permutations a b c ab ac bc with h | h | h | h | h | h <;>
      obtain ⟨h1, h2, h3⟩ := h
    · exact Or.inl (by rw [h1, h2, h3]; simpa only [h1, h2, h3] using r)
    · exact Or.inr (Or.inl (by rw [h1, h2, h3]; simpa only [h1, h2, h3] using r))
    · exact Or.inr (Or.inr (Or.inl (by rw [h1, h2, h3]; simpa only [h1, h2, h3] using r)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h1, h2, h3]; simpa only [h1, h2, h3] using r))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h1, h2, h3]; simpa only [h1, h2, h3] using r)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h1, h2, h3]; simpa only [h1, h2, h3] using r)))))
  · left
    rcases three_values a b d c ac bc dc with e | e | e
    · exact (ab e).elim
    · rw [← e, (maj a b).2.1]
      exact ac
    · rw [← e, (maj b a).2.2]
      exact bc

private theorem exclude_value {X I : Type} {m : X → X → X → X}
    {S : X → Prop} {bit : X → I → Nat} {get : X → Fin 3}
    {op : Fin 3 → Fin 3 → Fin 3 → Fin 3}
    (cl : Closed m S) (rd : ∀ i, Reads m (fun x => bit x i))
    (full : Full bit S) (bounded : ∀ x, S x → ∀ i, bit x i < 2) (maj : Majority op)
    (eqm : ∀ x y z, get (m x y z) = op (get x) (get y) (get z)) :
    ∃ c : Fin 3, Full bit (fun x => S x ∧ get x ≠ c) := by
  classical
  let r := op 0 1 2
  by_cases hr : ∃ x, S x ∧ get x = r
  · obtain ⟨x, hx, ex⟩ := hr
    choose w hw using fun i => nat_bool (bit x i) (bounded x hx i)
    obtain ⟨y, hy, ey⟩ := full (fun i => !(w i))
    by_cases hxy : get x = get y
    · obtain ⟨c, hc⟩ : ∃ c : Fin 3, get x ≠ c := by
        have h : ∀ a : Fin 3, ∃ c : Fin 3, a ≠ c := by decide
        exact h _
      refine ⟨c, fun v => ?_⟩
      obtain ⟨z, hz, ez⟩ := full v
      refine ⟨m x y z, ⟨cl x y z hx hy hz, ?_⟩, (preserve_word rd (fun i => (hw i).symm) ey ez).1⟩
      rw [eqm, ← hxy, (maj _ _).1]
      exact hc
    · obtain ⟨c, hcx, hcy⟩ : ∃ c : Fin 3, get x ≠ c ∧ get y ≠ c := by
        have h : ∀ a b : Fin 3, ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by decide
        exact h _ _
      refine ⟨c, fun v => ?_⟩
      obtain ⟨z, hz, ez⟩ := full v
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := preserve_word rd (fun i => (hw i).symm) ey ez
      have hrc : op 0 1 2 ≠ c := by
        change r ≠ c
        rwa [← ex]
      rcases avoid maj hxy hcx hcy (d := get z) hrc with e | e | e | e | e | e
      · exact ⟨m x y z, ⟨cl x y z hx hy hz, (eqm _ _ _) ▸ e⟩, p1⟩
      · exact ⟨m x z y, ⟨cl x z y hx hz hy, (eqm _ _ _) ▸ e⟩, p2⟩
      · exact ⟨m y x z, ⟨cl y x z hy hx hz, (eqm _ _ _) ▸ e⟩, p3⟩
      · exact ⟨m y z x, ⟨cl y z x hy hz hx, (eqm _ _ _) ▸ e⟩, p4⟩
      · exact ⟨m z x y, ⟨cl z x y hz hx hy, (eqm _ _ _) ▸ e⟩, p5⟩
      · exact ⟨m z y x, ⟨cl z y x hz hy hx, (eqm _ _ _) ▸ e⟩, p6⟩
  · exact ⟨r, fun w => by
      obtain ⟨x, hx, hw⟩ := full w
      exact ⟨x, ⟨hx, fun e => hr ⟨x, hx, e⟩⟩, hw⟩⟩

private theorem unique_coord {X I : Type} {m : X → X → X → X}
    {S : X → Prop} {bit : X → I → Nat} {get : X → Fin 3}
    {op : Fin 3 → Fin 3 → Fin 3 → Fin 3}
    (cl : Closed m S) (rd : ∀ i, Reads m (fun x => bit x i))
    (full : Full bit S) (bounded : ∀ x, S x → ∀ i, bit x i < 2) (maj : Majority op)
    (eqm : ∀ x y z, get (m x y z) = op (get x) (get y) (get z)) :
    ∃ Q : X → Prop, (∀ x, Q x → S x) ∧ Closed m Q ∧ Full bit Q ∧
      (∃ c, ∀ x, Q x → get x ≠ c) ∧
      ∀ x y, Q x → Q y → (∀ i, bit x i = bit y i) → get x = get y := by
  classical
  obtain ⟨c, full'⟩ := exclude_value cl rd full bounded maj eqm
  let S' := fun x => S x ∧ get x ≠ c
  have cl' : Closed m S' := by
    intro x y z hx hy hz
    refine ⟨cl x y z hx.1 hy.1 hz.1, ?_⟩
    rw [eqm]
    rcases three_values (get x) (get y) (get z) c hx.2 hy.2 hz.2 with e | e | e
    · rw [← e, (maj _ _).1]
      exact hx.2
    · rw [← e, (maj _ _).2.1]
      exact hx.2
    · rw [← e, (maj _ _).2.2]
      exact hy.2
  by_cases h : ∃ (x y : X) (w : I → Bool), S' x ∧ S' y ∧ get x = get y ∧
    (∀ i, bit x i = (w i).toNat) ∧ (∀ i, bit y i = (!(w i)).toNat)
  · obtain ⟨x, y, w, hx, hy, he, hw, hw'⟩ := h
    refine ⟨fun z => S' z ∧ get z = get x, fun z hz => hz.1.1, ?_, ?_,
      ⟨c, fun z hz => hz.1.2⟩, fun u v hu hv _ => hu.2.trans hv.2.symm⟩
    · intro u v z hu hv hz
      refine ⟨cl' u v z hu.1 hv.1 hz.1, ?_⟩
      rw [eqm, hu.2, hv.2, (maj _ _).1]
    · intro v
      obtain ⟨z, hz, ez⟩ := full' v
      refine ⟨m x y z, ⟨cl' x y z hx hy hz, ?_⟩, (preserve_word rd hw hw' ez).1⟩
      rw [eqm, ← he, (maj _ _).1]
  · refine ⟨S', fun x hx => hx.1, cl', full', ⟨c, fun x hx => hx.2⟩, ?_⟩
    intro x y hx hy hb
    by_contra hne
    choose w hw using fun i => nat_bool (bit x i) (bounded x hx.1 i)
    obtain ⟨z, hz, ez⟩ := full' (fun i => !(w i))
    rcases three_values (get x) (get y) (get z) c hx.2 hy.2 hz.2 with e | e | e
    · exact hne e
    · exact h ⟨x, z, w, hx, hz, e, fun i => (hw i).symm, ez⟩
    · exact h ⟨y, z, w, hy, hz, e, fun i => (hb i).symm.trans (hw i).symm, ez⟩

private theorem thin {C X I : Type} [Fintype C] [DecidableEq C]
    {m : X → X → X → X} {S : X → Prop} {bit : X → I → Nat}
    {get : C → X → Fin 3} {op : C → Fin 3 → Fin 3 → Fin 3 → Fin 3}
    (cl : Closed m S) (rd : ∀ i, Reads m (fun x => bit x i))
    (full : Full bit S) (bounded : ∀ x, S x → ∀ i, bit x i < 2)
    (maj : ∀ c, Majority (op c))
    (eqm : ∀ c x y z, get c (m x y z) = op c (get c x) (get c y) (get c z)) :
    ∃ Q : X → Prop, (∀ x, Q x → S x) ∧ Closed m Q ∧ Full bit Q ∧
      ∀ c, (∃ d, ∀ x, Q x → get c x ≠ d) ∧
        ∀ x y, Q x → Q y → (∀ i, bit x i = bit y i) → get c x = get c y := by
  have h (s : Finset C) :
      ∃ Q : X → Prop, (∀ x, Q x → S x) ∧ Closed m Q ∧ Full bit Q ∧
        ∀ c ∈ s, (∃ d, ∀ x, Q x → get c x ≠ d) ∧
          ∀ x y, Q x → Q y → (∀ i, bit x i = bit y i) → get c x = get c y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨S, fun _ hx => hx, cl, full, by simp⟩
    | @insert c s hc ih =>
      obtain ⟨Q, sub, cq, fq, hq⟩ := ih
      obtain ⟨W, sub', cw, fw, two, uniq⟩ :=
        unique_coord cq rd fq (fun x hx => bounded x (sub x hx)) (maj c) (eqm c)
      refine ⟨W, fun x hx => sub x (sub' x hx), cw, fw, ?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact ⟨two, uniq⟩
      · obtain ⟨⟨e, he⟩, hu⟩ := hq d hd
        exact ⟨⟨e, fun x hx => he x (sub' x hx)⟩,
          fun x y hx hy => hu x y (sub' x hx) (sub' y hy)⟩
  obtain ⟨Q, sub, cq, fq, hq⟩ := h Finset.univ
  exact ⟨Q, sub, cq, fq, fun c => hq c (Finset.mem_univ c)⟩

private theorem forward {P I : Type} [Fintype P] [Fintype I] [DecidableEq P]
    [DecidableEq I] (G : SimpleGraph P) (cap : P → Nat) (L B : I → P)
    (lp : (i : I) → Fin (cap (L i))) (rp : (i : I) → Fin (cap (B i)))
    (A : (v : P) → (Fin (cap v) → Fin 3) → Prop)
    (R : (u v : P) → (Fin (cap u) → Fin 3) → (Fin (cap v) → Fin 3) → Prop)
    (op : (v : P) → Fin (cap v) → Fin 3 → Fin 3 → Fin 3 → Fin 3)
    (maj : ∀ v t, Majority (op v t))
    (cl : Closed (fun x y z v t => op v t (x v t) (y v t) (z v t))
      (fun x => (∀ v, A v (x v)) ∧ ∀ u v, G.Adj u v → R u v (x u) (x v)))
    (hne : ∃ x : (v : P) → Fin (cap v) → Fin 3, (∀ v, A v (x v)) ∧ ∀ u v, G.Adj u v → R u v (x u) (x v))
    (bound : ∀ x : (v : P) → Fin (cap v) → Fin 3, (∀ v, A v (x v)) ∧ (∀ u v, G.Adj u v → R u v (x u) (x v)) →
      ∀ i, (x (L i) (lp i)).val < 2 ∧ (x (B i) (rp i)).val = (x (L i) (lp i)).val)
    (one : ∀ i (a : Bool), ∃ x : (v : P) → Fin (cap v) → Fin 3,
      ((∀ v, A v (x v)) ∧ ∀ u v, G.Adj u v → R u v (x u) (x v)) ∧
      (x (L i) (lp i)).val = a.toNat)
    (two : ∀ i j, i ≠ j → ∀ a b : Bool, ∃ x : (v : P) → Fin (cap v) → Fin 3,
      ((∀ v, A v (x v)) ∧ ∀ u v, G.Adj u v → R u v (x u) (x v)) ∧
      (x (L i) (lp i)).val = a.toNat ∧ (x (L j) (lp j)).val = b.toNat) :
    letI : ∀ X : Prop, Decidable X := Classical.propDecidable
    ∃ T : I → Finset P,
      (∀ v, (Finset.univ.filter (fun i => v ∈ T i)).card ≤ cap v) ∧
      ∀ i, L i ∈ T i ∧ B i ∈ T i ∧
        ∀ U : Finset P, L i ∈ U → B i ∉ U →
          ∃ u ∈ T i, ∃ v ∈ T i, u ∈ U ∧ v ∉ U ∧ G.Adj u v := by
  classical
  let X := (v : P) → Fin (cap v) → Fin 3
  let S (x : X) := (∀ v, A v (x v)) ∧ ∀ u v, G.Adj u v → R u v (x u) (x v)
  let bit (x : X) (i : I) := (x (L i) (lp i)).val
  let m (x y z : X) : X := fun v t => op v t (x v t) (y v t) (z v t)
  have rd (i : I) : Reads m (fun x => bit x i) := by
    have hm := maj (L i) (lp i)
    refine ⟨?_, ?_, ?_⟩ <;> intro x y z e <;>
      change (op (L i) (lp i) (x (L i) (lp i)) (y (L i) (lp i)) (z (L i) (lp i))).val = _
    · have h : x (L i) (lp i) = y (L i) (lp i) := Fin.ext e
      rw [← h, (hm _ _).1]
    · have h : x (L i) (lp i) = z (L i) (lp i) := Fin.ext e
      rw [← h, (hm _ _).2.1]
    · have h : y (L i) (lp i) = z (L i) (lp i) := Fin.ext e
      rw [← h, (hm _ _).2.2]
  have f : Full bit S := full_of_pairs cl rd hne one two
  let get (c : Sigma fun v : P => Fin (cap v)) (x : X) := x c.1 c.2
  obtain ⟨Q, sub, cq, fq, hq⟩ := thin (S := S) (get := get) (m := m) cl rd f
    (fun x hx i => (bound x hx i).1) (fun c => maj c.1 c.2) (fun _ _ _ _ => rfl)
  obtain ⟨base, hbase, ebase⟩ := fq (fun _ => false)
  let e (i j : I) : Bool := decide (j = i)
  choose flip hf ef using fun i => fq (e i)
  have ef' (i j : I) : bit (flip i) j = if j = i then 1 else 0 := by
    by_cases h : j = i <;> simp [ef, e, h]
  have disjoint (v : P) (t : Fin (cap v)) (i j : I) (ij : i ≠ j)
      (hi : flip i v t ≠ base v t) (hj : flip j v t ≠ base v t) : False := by
    obtain ⟨⟨d, hd⟩, uniq⟩ := hq ⟨v, t⟩
    have same : flip i v t = flip j v t := by
      rcases three_values (flip i v t) (flip j v t) (base v t) d
        (hd _ (hf i)) (hd _ (hf j)) (hd _ hbase) with he | he | he
      · exact he
      · exact (hi he).elim
      · exact (hj he).elim
    have eqword (a : I) : bit (m (flip i) (flip j) base) a = bit base a := by
      by_cases ai : a = i
      · have aj : a ≠ j := fun he => ij (ai.symm.trans he)
        have h : bit (flip j) a = bit base a := by simp [ef', aj, ebase]
        exact (rd a).2.2 _ _ _ h |>.trans h
      · have h : bit (flip i) a = bit base a := by simp [ef', ai, ebase]
        exact (rd a).2.1 _ _ _ h |>.trans h
    have h := uniq _ _ (cq _ _ _ (hf i) (hf j) hbase) hbase eqword
    change op v t (flip i v t) (flip j v t) (base v t) = base v t at h
    rw [← same, (maj _ _ _ _).1] at h
    exact hi h
  let T (i : I) := Finset.univ.filter (fun v => flip i v ≠ base v)
  have memT (i : I) (v : P) : v ∈ T i ↔ flip i v ≠ base v := by simp [T]
  refine ⟨T, ?_, ?_⟩
  · intro v
    let J := Finset.univ.filter (fun i => v ∈ T i)
    have diff (i : J) : ∃ t, flip i.val v t ≠ base v t := by
      by_contra hn
      apply (memT i.val v).mp (Finset.mem_filter.mp i.property).2
      funext t
      exact not_not.mp (fun h => hn ⟨t, h⟩)
    choose port hp using diff
    have inj : Function.Injective port := by
      intro i j eq
      apply Subtype.ext
      by_contra hne'
      exact disjoint v (port i) i.val j.val hne' (hp i) (by simpa only [eq] using hp j)
    have h := Fintype.card_le_of_injective port inj
    rw [Fintype.card_coe, Fintype.card_fin] at h
    change (Finset.univ.filter (fun i : I => v ∈ T i)).card ≤ cap v at h
    rw [← Finset.filter_congr_decidable (Finset.univ : Finset I)
      (fun i => v ∈ T i) (fun _ => Classical.propDecidable _)] at h
    exact h
  · intro i
    have onei : bit (flip i) i = 1 := by simp [ef']
    have zeroi : bit base i = 0 := ebase i
    have leftDiff : L i ∈ T i := (memT i _).mpr (fun eq => by
      have h := congrArg (fun f : Fin (cap (L i)) → Fin 3 => (f (lp i)).val) eq
      change bit (flip i) i = bit base i at h
      omega)
    have rightOne := (bound (flip i) (sub _ (hf i)) i).2.trans onei
    have rightZero := (bound base (sub _ hbase) i).2.trans zeroi
    have rightDiff : B i ∈ T i := (memT i _).mpr (fun eq => by
      have h := congrArg (fun f : Fin (cap (B i)) → Fin 3 => (f (rp i)).val) eq
      exact Nat.one_ne_zero (rightOne.symm.trans (h.trans rightZero)))
    refine ⟨leftDiff, rightDiff, fun U hl hr => ?_⟩
    by_contra noedge
    let x : X := fun v => if v ∈ U then flip i v else base v
    have localOK (v) : A v (x v) := by
      by_cases h : v ∈ U
      · simpa [x, h] using (sub _ (hf i)).1 v
      · simpa [x, h] using (sub _ hbase).1 v
    have edgeOK (u v) (h : G.Adj u v) : R u v (x u) (x v) := by
      by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
      · simpa [x, hu, hv] using (sub _ (hf i)).2 u v h
      · by_cases eu : u ∈ T i
        · have ev : v ∉ T i := fun h' => noedge ⟨u, eu, v, h', hu, hv, h⟩
          have eqv := not_not.mp (fun h' => ev ((memT i v).mpr h'))
          simpa only [x, if_pos hu, if_neg hv, ← eqv] using (sub _ (hf i)).2 u v h
        · have equ := not_not.mp (fun h' => eu ((memT i u).mpr h'))
          simpa only [x, if_pos hu, if_neg hv, equ] using (sub _ hbase).2 u v h
      · by_cases ev : v ∈ T i
        · have eu : u ∉ T i := fun h' => noedge ⟨v, ev, u, h', hv, hu, h.symm⟩
          have equ := not_not.mp (fun h' => eu ((memT i u).mpr h'))
          simpa only [x, if_neg hu, if_pos hv, ← equ] using (sub _ (hf i)).2 u v h
        · have eqv := not_not.mp (fun h' => ev ((memT i v).mpr h'))
          simpa only [x, if_neg hu, if_pos hv, eqv] using (sub _ hbase).2 u v h
      · simpa [x, hu, hv] using (sub _ hbase).2 u v h
    have bad := (bound x ⟨localOK, edgeOK⟩ i).2
    dsimp [x] at bad
    rw [if_neg hr, if_pos hl] at bad
    change (base (B i) (rp i)).val = bit (flip i) i at bad
    omega

private theorem allocate {P I : Type} [Fintype I] [DecidableEq I]
    (cap : P → Nat) (f : I ⊕ I → P) (hf : Function.Injective f)
    (T : I → Finset P) (idx : I ⊕ I → I)
    (req : (s : I ⊕ I) → Fin (cap (f s)))
    (mem : ∀ s, f s ∈ T (idx s))
    (enough : letI : ∀ X : Prop, Decidable X := Classical.propDecidable
      ∀ v, (Finset.univ.filter (fun i => v ∈ T i)).card ≤ cap v) :
    ∃ slot : (v : P) → {i : I // v ∈ T i} ↪ Fin (cap v),
      ∀ s, slot (f s) ⟨idx s, mem s⟩ = req s := by
  classical
  have h (v : P) :
      ∃ e : {i : I // v ∈ T i} ↪ Fin (cap v),
        ∀ (s : I ⊕ I) (hs : f s = v),
          e ⟨idx s, hs ▸ mem s⟩ = hs ▸ req s := by
    have hc : Fintype.card {i : I // v ∈ T i} ≤ Fintype.card (Fin (cap v)) := by
      rw [Fintype.card_subtype, Fintype.card_fin]
      rw [← Finset.filter_congr_decidable (Finset.univ : Finset I)
        (fun i => v ∈ T i) (fun _ => Classical.propDecidable _)]
      exact enough v
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    by_cases ht : ∃ s, f s = v
    · obtain ⟨s₀, hs₀⟩ := ht
      let a : Fin (cap v) := e ⟨idx s₀, hs₀ ▸ mem s₀⟩
      let b : Fin (cap v) := hs₀ ▸ req s₀
      refine ⟨e.trans (Equiv.swap a b).toEmbedding, fun s hs => ?_⟩
      have he : s = s₀ := hf (hs.trans hs₀.symm)
      subst s
      exact Equiv.swap_apply_left a b
    · exact ⟨e, fun s hs => (ht ⟨s, hs⟩).elim⟩
  choose slot hs using h
  exact ⟨slot, fun s => hs (f s) s rfl⟩

private def binary (b : Bool) : Fin 3 := ⟨b.toNat, by cases b <;> decide⟩

private def pickMajority (a b c : Fin 3) : Fin 3 :=
  if a = b ∨ a = c then a else b

private theorem pick_majority : Majority pickMajority := by
  intro a b
  by_cases e : b = a <;> simp [pickMajority, e]

private theorem backward {P I : Type} [Fintype P] [Fintype I] [DecidableEq P]
    [DecidableEq I] (G : SimpleGraph P) (cap : P → Nat) (L B : I → P)
    (lp : (i : I) → Fin (cap (L i))) (rp : (i : I) → Fin (cap (B i)))
    (inj : Function.Injective (Sum.elim L B))
    (T : I → Finset P)
    (enough : letI : ∀ X : Prop, Decidable X := Classical.propDecidable
      ∀ v, (Finset.univ.filter (fun i => v ∈ T i)).card ≤ cap v)
    (cuts : ∀ i, L i ∈ T i ∧ B i ∈ T i ∧
      ∀ U : Finset P, L i ∈ U → B i ∉ U →
        ∃ u ∈ T i, ∃ v ∈ T i, u ∈ U ∧ v ∉ U ∧ G.Adj u v) :
    ∃ (A : (v : P) → (Fin (cap v) → Fin 3) → Prop)
      (R : (u v : P) → (Fin (cap u) → Fin 3) → (Fin (cap v) → Fin 3) → Prop)
      (op : (v : P) → Fin (cap v) → Fin 3 → Fin 3 → Fin 3 → Fin 3),
      let ok := fun x : (v : P) → Fin (cap v) → Fin 3 =>
        (∀ v, A v (x v)) ∧ (∀ u v, G.Adj u v → R u v (x u) (x v))
      (∀ v t, Majority (op v t)) ∧
      Closed (fun x y z v t => op v t (x v t) (y v t) (z v t)) ok ∧
      (∃ x, ok x) ∧
      (∀ x, ok x → ∀ i, (x (L i) (lp i)).val < 2 ∧
        (x (B i) (rp i)).val = (x (L i) (lp i)).val) ∧
      (∀ i (a : Bool), ∃ x, ok x ∧ (x (L i) (lp i)).val = a.toNat) ∧
      (∀ i j, i ≠ j → ∀ a b : Bool,
        ∃ x, ok x ∧ (x (L i) (lp i)).val = a.toNat ∧ (x (L j) (lp j)).val = b.toNat) := by
  classical
  let req : (s : I ⊕ I) → Fin (cap (Sum.elim L B s))
    | Sum.inl i => lp i
    | Sum.inr i => rp i
  have mem (s : I ⊕ I) : Sum.elim L B s ∈ T (Sum.elim id id s) := by
    cases s with
    | inl i => exact (cuts i).1
    | inr i => exact (cuts i).2.1
  obtain ⟨slot, hs⟩ := allocate cap (Sum.elim L B) inj T (Sum.elim id id) req mem enough
  have leftSlot (i : I) : slot (L i) ⟨i, (cuts i).1⟩ = lp i := hs (Sum.inl i)
  have rightSlot (i : I) : slot (B i) ⟨i, (cuts i).2.1⟩ = rp i := hs (Sum.inr i)
  let Label (v : P) := Fin (cap v) → Fin 3
  let X := (v : P) → Label v
  let A (v : P) (x : Label v) := ∀ t, (x t).val < 2
  let R (u v : P) (x : Label u) (y : Label v) :=
    ∀ i (hu : u ∈ T i) (hv : v ∈ T i), x (slot u ⟨i, hu⟩) = y (slot v ⟨i, hv⟩)
  let S (x : X) := (∀ v, A v (x v)) ∧ (∀ u v, G.Adj u v → R u v (x u) (x v))
  let bit (x : X) (i : I) := (x (L i) (lp i)).val
  have full : Full bit S := by
    intro w
    let x : X := fun v t =>
      if h : ∃ j : {i : I // v ∈ T i}, slot v j = t
      then binary (w (Classical.choose h).val) else 0
    have readAt (v : P) (i : I) (hi : v ∈ T i) : x v (slot v ⟨i, hi⟩) = binary (w i) := by
      have h : ∃ j : {i : I // v ∈ T i}, slot v j = slot v ⟨i, hi⟩ := ⟨⟨i, hi⟩, rfl⟩
      have e := (slot v).injective (Classical.choose_spec h)
      simp only [x, dif_pos h, e]
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro v t
      change (x v t).val < 2
      dsimp only [x]
      split
      · rename_i h
        change (w (Classical.choose h).val).toNat < 2
        cases w (Classical.choose h).val <;> decide
      · decide
    · intro u v _ i hu hv
      exact (readAt u i hu).trans (readAt v i hv).symm
    · intro i
      change (x (L i) (lp i)).val = (w i).toNat
      rw [← leftSlot i, readAt]
      rfl
  refine ⟨A, R, fun _ _ => pickMajority, fun _ _ => pick_majority, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z hx hy hz
    change S (fun v t => pickMajority (x v t) (y v t) (z v t))
    constructor
    · intro v t
      change (pickMajority (x v t) (y v t) (z v t)).val < 2
      unfold pickMajority
      split
      · exact hx.1 v t
      · exact hy.1 v t
    · intro u v h i hu hv
      change pickMajority (x u _) (y u _) (z u _) = pickMajority (x v _) (y v _) (z v _)
      rw [hx.2 u v h i hu hv, hy.2 u v h i hu hv, hz.2 u v h i hu hv]
  · obtain ⟨x, hx, _⟩ := full (fun _ => false)
    exact ⟨x, hx⟩
  · intro x hx i
    refine ⟨hx.1 _ _, ?_⟩
    let U := Finset.univ.filter (fun v => ∃ h : v ∈ T i, x v (slot v ⟨i, h⟩) = x (L i) (lp i))
    have memU (v : P) : v ∈ U ↔ ∃ h : v ∈ T i, x v (slot v ⟨i, h⟩) = x (L i) (lp i) := by
      simp [U]
    have hL : L i ∈ U := (memU _).mpr ⟨(cuts i).1, by rw [leftSlot]⟩
    have hB : B i ∈ U := by
      by_contra hn
      obtain ⟨u, hu, v, hv, uU, vU, adj⟩ := (cuts i).2.2 U hL hn
      obtain ⟨hu', eu⟩ := (memU u).mp uU
      exact vU ((memU v).mpr ⟨hv, (hx.2 u v adj i hu hv).symm.trans eu⟩)
    obtain ⟨h, he⟩ := (memU _).mp hB
    rw [show slot (B i) ⟨i, h⟩ = rp i from rightSlot i] at he
    exact congrArg Fin.val he
  · intro i a
    obtain ⟨x, hx, he⟩ := full (fun _ => a)
    exact ⟨x, hx, he i⟩
  · intro i j hij a b
    obtain ⟨x, hx, he⟩ := full (fun u => if u = i then a else b)
    exact ⟨x, hx, by simpa using he i, by simpa [hij.symm] using he j⟩

end PEqualNP.Outside.L_meta_61182

theorem PEqualNP.Outside.L_meta_61182 : letI : ∀ X : Prop, Decidable X := Classical.propDecidable
∀ n k : Nat, let P := Fin n
  let I := Fin k
  ∀ (G : SimpleGraph P) (cap : P → Nat) (L B : I → P)
    (leftPort : (i : I) → Fin (cap (L i))) (rightPort : (i : I) → Fin (cap (B i))),
    Function.Injective (Sum.elim L B) →
    let Label := fun v : P => Fin (cap v) → Fin 3
    let H := (v : P) → Label v
    let left := fun (x : H) i => (x (L i) (leftPort i)).val
    let right := fun (x : H) i => (x (B i) (rightPort i)).val
    (∃ (A : (v : P) → Label v → Prop) (R : (u v : P) → Label u → Label v → Prop)
      (op : (v : P) → Fin (cap v) → Fin 3 → Fin 3 → Fin 3 → Fin 3),
      let ok := fun x : H => (∀ v, A v (x v)) ∧ (∀ u v, G.Adj u v → R u v (x u) (x v))
      (∀ v t a b, op v t a a b = a ∧ op v t a b a = a ∧ op v t b a a = a) ∧
      (∀ x y z, ok x → ok y → ok z →
        ok (fun v t => op v t (x v t) (y v t) (z v t))) ∧
      (∃ x, ok x) ∧
      (∀ x, ok x → ∀ i, left x i < 2 ∧ right x i = left x i) ∧
      (∀ i (a : Bool), ∃ x, ok x ∧ left x i = a.toNat) ∧
      (∀ i j, i ≠ j → ∀ a b : Bool, ∃ x, ok x ∧ left x i = a.toNat ∧ left x j = b.toNat)) ↔
    ∃ T : I → Finset P,
      (∀ v, (Finset.univ.filter (fun i => v ∈ T i)).card ≤ cap v) ∧
      ∀ i, L i ∈ T i ∧ B i ∈ T i ∧
        ∀ U : Finset P, L i ∈ U → B i ∉ U →
          ∃ u ∈ T i, ∃ v ∈ T i, u ∈ U ∧ v ∉ U ∧ G.Adj u v := by
  dsimp only
  intro n k G cap L B lp rp inj
  constructor
  · rintro ⟨A, R, op, maj, cl, hne, bound, one, two⟩
    exact PEqualNP.Outside.L_meta_61182.forward G cap L B lp rp A R op maj cl hne bound one two
  · rintro ⟨T, enough, cuts⟩
    exact PEqualNP.Outside.L_meta_61182.backward G cap L B lp rp inj T enough cuts
