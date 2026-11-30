import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2113

noncomputable section

abbrev Board (a b : Nat) := Finset (Fin a × Fin b)
abbrev Site (a b : Nat) := Sum (Fin a) (Fin b)
abbrev Mask (a b : Nat) := Finset (Site a b)
abbrev Pin (a b : Nat) := Site a b → Option Bool
abbrev Reply (a b : Nat) := Option (Mask a b × Mask a b)

def family {a b : Nat} (D : Board a b) (u : Pin a b) : Finset (Mask a b) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (Mask a b)).filter (fun W =>
    (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
    ∀ i j, (i,j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W)

def answer {a b : Nat} (D : Board a b) (u : Pin a b) : Reply a b :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let fam := family D u
  if fam.Nonempty then some (
    (Finset.univ : Mask a b).filter (fun v => ∀ W ∈ fam, v ∈ W),
    (Finset.univ : Mask a b).filter (fun v => ∃ W ∈ fam, v ∈ W))
  else none

def satisfies {a b : Nat} (D : Board a b) (u : Pin a b) (W : Mask a b) : Prop :=
  (∀ v, (u v = some true → v ∈ W) ∧ (u v = some false → v ∉ W)) ∧
  ∀ i j, (i,j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W

lemma mem_family {a b : Nat} (D : Board a b) (u : Pin a b) (W : Mask a b) :
    W ∈ family D u ↔ satisfies D u W := by
  classical
  unfold family satisfies
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hD⟩
    refine ⟨fun v => ?_, hD⟩
    specialize h v
    cases h with
    | inl hn => simp [hn]
    | inr hs =>
      by_cases hv : v ∈ W <;> simp_all
  · rintro ⟨h, hD⟩
    refine ⟨fun v => ?_, hD⟩
    cases hv : u v with
    | none => exact Or.inl rfl
    | some t =>
      cases t
      · exact Or.inr (by simp [(h v).2 hv])
      · exact Or.inr (by simp [(h v).1 hv])

def lower {a b : Nat} (D : Board a b) (u : Pin a b) : Mask a b :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter fun
    | Sum.inl i => u (.inl i) = some true
    | Sum.inr j => u (.inr j) = some true ∨ ∃ i, u (.inl i) = some true ∧ (i,j) ∉ D

def upper {a b : Nat} (D : Board a b) (u : Pin a b) : Mask a b :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter fun
    | Sum.inl i => u (.inl i) ≠ some false ∧ ∀ j, u (.inr j) = some false → (i,j) ∈ D
    | Sum.inr j => u (.inr j) ≠ some false

def compatible {a b : Nat} (D : Board a b) (u : Pin a b) : Prop :=
  ∀ i j, u (.inl i) = some true → u (.inr j) = some false → (i,j) ∈ D

lemma lower_left {a b : Nat} (D : Board a b) (u : Pin a b) (i : Fin a) :
    Sum.inl i ∈ lower D u ↔ u (.inl i) = some true := by simp [lower]

lemma lower_right {a b : Nat} (D : Board a b) (u : Pin a b) (j : Fin b) :
    Sum.inr j ∈ lower D u ↔
      u (.inr j) = some true ∨ ∃ i, u (.inl i) = some true ∧ (i,j) ∉ D := by simp [lower]

lemma upper_left {a b : Nat} (D : Board a b) (u : Pin a b) (i : Fin a) :
    Sum.inl i ∈ upper D u ↔
      u (.inl i) ≠ some false ∧ ∀ j, u (.inr j) = some false → (i,j) ∈ D := by simp [upper]

lemma upper_right {a b : Nat} (D : Board a b) (u : Pin a b) (j : Fin b) :
    Sum.inr j ∈ upper D u ↔ u (.inr j) ≠ some false := by simp [upper]

lemma lower_mem {a b : Nat} {D : Board a b} {u : Pin a b} (h : compatible D u) :
    lower D u ∈ family D u := by
  rw [mem_family]
  constructor
  · intro v
    cases v with
    | inl i => simp only [lower_left]; exact ⟨id, by aesop⟩
    | inr j =>
      simp only [lower_right]
      refine ⟨Or.inl, fun hj hm => ?_⟩
      rcases hm with ht | ⟨i, hi, hd⟩
      · simp_all
      · exact hd (h i j hi hj)
  · intro i j hd hi
    exact (lower_right D u j).2 (Or.inr ⟨i, (lower_left D u i).1 hi, hd⟩)

lemma upper_mem {a b : Nat} {D : Board a b} {u : Pin a b} (h : compatible D u) :
    upper D u ∈ family D u := by
  rw [mem_family]
  constructor
  · intro v
    cases v with
    | inl i =>
      simp only [upper_left]
      exact ⟨fun hi => ⟨by simp [hi], fun j => h i j hi⟩, fun hi hm => hm.1 hi⟩
    | inr j => simp only [upper_right]; exact ⟨by aesop, fun hj hm => hm hj⟩
  · intro i j hd hi
    exact (upper_right D u j).2 (fun hj => hd ((upper_left D u i).1 hi |>.2 j hj))

lemma bounds {a b : Nat} {D : Board a b} {u : Pin a b} {W : Mask a b}
    (hW : W ∈ family D u) : lower D u ⊆ W ∧ W ⊆ upper D u := by
  obtain ⟨hp, he⟩ := (mem_family D u W).1 hW
  constructor
  · intro v hv
    cases v with
    | inl i => exact (hp _).1 ((lower_left D u i).1 hv)
    | inr j =>
      rcases (lower_right D u j).1 hv with hj | ⟨i, hi, hd⟩
      · exact (hp _).1 hj
      · exact he i j hd ((hp _).1 hi)
  · intro v hv
    cases v with
    | inl i =>
      refine (upper_left D u i).2 ⟨fun hi => (hp _).2 hi hv, fun j hj => ?_⟩
      by_contra hd
      exact (hp _).2 hj (he i j hd hv)
    | inr j => exact (upper_right D u j).2 (fun hj => (hp _).2 hj hv)

lemma compatible_of_mem {a b : Nat} {D : Board a b} {u : Pin a b} {W : Mask a b}
    (hW : W ∈ family D u) : compatible D u := by
  obtain ⟨hp, he⟩ := (mem_family D u W).1 hW
  intro i j hi hj
  by_contra hd
  exact (hp _).2 hj (he i j hd ((hp _).1 hi))

lemma answer_of_compatible {a b : Nat} {D : Board a b} {u : Pin a b}
    (h : compatible D u) : answer D u = some (lower D u, upper D u) := by
  classical
  unfold answer
  rw [if_pos ⟨_, lower_mem h⟩]
  congr 2
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hv => hv _ (lower_mem h), fun hv _ hW => (bounds hW).1 hv⟩
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hW, hv⟩ => (bounds hW).2 hv, fun hv => ⟨_, upper_mem h, hv⟩⟩

lemma answer_of_incompatible {a b : Nat} {D : Board a b} {u : Pin a b}
    (h : ¬ compatible D u) : answer D u = none := by
  classical
  unfold answer
  exact if_neg (fun ⟨_, hW⟩ => h (compatible_of_mem hW))

def onePin {a b : Nat} (v : Site a b) : Pin a b := fun k =>
  if k = v then some (match v with | .inl _ => true | .inr _ => false) else none

def pinWidth {a b : Nat} (u : Pin a b) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ : Mask a b).filter (fun v => (u v).isSome)).card

lemma onePin_width {a b : Nat} (v : Site a b) : pinWidth (onePin v) = 1 := by
  classical
  unfold pinWidth
  calc
    _ = ({v} : Mask a b).card := by
      congr 1
      ext k
      by_cases h : k = v <;> simp [onePin, h]
    _ = 1 := Finset.card_singleton _

lemma onePin_left {a b : Nat} (D D' : Board a b) (i : Fin a)
    (h : answer D (onePin (Sum.inl i)) = answer D' (onePin (Sum.inl i))) :
    ∀ j, (i,j) ∈ D ↔ (i,j) ∈ D' := by
  have hc (B : Board a b) : compatible B (onePin (Sum.inl i)) := by
    intro k j hk hj
    simp [onePin] at hj
  rw [answer_of_compatible (hc D), answer_of_compatible (hc D')] at h
  have hlow : lower D (onePin (Sum.inl i)) = lower D' (onePin (Sum.inl i)) := congrArg Prod.fst (Option.some.inj h)
  intro j
  have hf (B : Board a b) : Sum.inr j ∈ lower B (onePin (Sum.inl i)) ↔ (i,j) ∉ B := by
    simp [lower_right, onePin, ite_eq_left_iff]
  have hh : (i,j) ∉ D ↔ (i,j) ∉ D' := by rw [← hf D, ← hf D', hlow]
  exact not_iff_not.mp hh

lemma onePin_right {a b : Nat} (D D' : Board a b) (j : Fin b)
    (h : answer D (onePin (Sum.inr j)) = answer D' (onePin (Sum.inr j))) :
    ∀ i, (i,j) ∈ D ↔ (i,j) ∈ D' := by
  have hc (B : Board a b) : compatible B (onePin (Sum.inr j)) := by
    intro i k hi hk
    simp [onePin] at hi
  rw [answer_of_compatible (hc D), answer_of_compatible (hc D')] at h
  have hupp : upper D (onePin (Sum.inr j)) = upper D' (onePin (Sum.inr j)) := congrArg Prod.snd (Option.some.inj h)
  intro i
  have hf (B : Board a b) : Sum.inl i ∈ upper B (onePin (Sum.inr j)) ↔ (i,j) ∈ B := by
    simp [upper_left, onePin, ite_eq_left_iff]
  rw [← hf D, ← hf D', hupp]

def sensitive {a b : Nat} (u : Pin a b) (p : Fin a × Fin b) : Prop :=
  (u (.inl p.1) = some true ∨ u (.inr p.2) = some false) ∧
    (∀ i, u (.inl i) = some true → i = p.1) ∧
    (∀ j, u (.inr j) = some false → j = p.2)

lemma sensitive_unique {a b : Nat} {u : Pin a b} {p q : Fin a × Fin b}
    (hp : sensitive u p) (hq : sensitive u q)
    (hl : p.1 = q.1 → p = q) (hr : p.2 = q.2 → p = q) : p = q := by
  rcases hp.1 with h | h
  · exact hl (hq.2.1 _ h)
  · exact hr (hq.2.2 _ h)

lemma singleton_irrelevant {a b : Nat} (u : Pin a b) (i : Fin a) (j : Fin b)
    (hs : ¬ sensitive u (i,j)) : answer ({(i,j)} : Board a b) u = answer ∅ u := by
  classical
  by_cases hc : compatible (∅ : Board a b) u
  · have hc' : compatible ({(i,j)} : Board a b) u := by
      intro k l hk hl
      exact False.elim (Finset.notMem_empty _ (hc k l hk hl))
    rw [answer_of_compatible hc', answer_of_compatible hc]
    congr 2
    · ext v
      cases v with
      | inl k => simp only [lower_left]
      | inr l =>
        simp only [lower_right, Finset.notMem_empty, not_false_eq_true, and_true]
        refine or_congr_right (⟨fun ⟨k, hk, _⟩ => ⟨k, hk⟩, ?_⟩)
        rintro ⟨k, hk⟩
        by_cases hkl : (k,l) ∈ ({(i,j)} : Board a b)
        · obtain ⟨hiEq, hjEq⟩ := Prod.mk.inj (Finset.mem_singleton.mp hkl)
          subst k
          subst l
          have hl (v : Fin b) (hv : u (.inr v) = some false) : v = j :=
            False.elim (Finset.notMem_empty _ (hc i v hk hv))
          have hother : ∃ k' : Fin a, u (.inl k') = some true ∧ k' ≠ i := by
            by_contra! hn
            exact hs ⟨Or.inl hk, hn, hl⟩
          obtain ⟨k', hk', hne⟩ := hother
          exact ⟨k', hk', by simpa using hne⟩
        · exact ⟨k, hk, hkl⟩
    · ext v
      cases v with
      | inr l => simp only [upper_right]
      | inl k =>
        simp only [upper_left]
        refine and_congr_right (fun _ => ⟨?_, ?_⟩)
        · intro hf l hl
          have hkl := hf l hl
          obtain ⟨hiEq, hjEq⟩ := Prod.mk.inj (Finset.mem_singleton.mp hkl)
          subst k
          subst l
          exact False.elim (hs ⟨Or.inr hl,
            fun v hv => False.elim (Finset.notMem_empty _ (hc v j hv hl)),
            fun v hv => (Prod.mk.inj (Finset.mem_singleton.mp (hf v hv))).2⟩)
        · intro hf l hl
          exact False.elim (Finset.notMem_empty _ (hf l hl))
  · rw [answer_of_incompatible hc]
    apply answer_of_incompatible
    intro hc'
    obtain ⟨k, l, hk, hl, _⟩ : ∃ k l, u (.inl k) = some true ∧
        u (.inr l) = some false ∧ (k,l) ∉ (∅ : Board a b) := by
      unfold compatible at hc
      push Not at hc
      exact hc
    obtain ⟨hiEq, hjEq⟩ := Prod.mk.inj (Finset.mem_singleton.mp (hc' k l hk hl))
    subst k
    subst l
    exact hs ⟨Or.inl hk, fun v hv => (Prod.mk.inj (Finset.mem_singleton.mp (hc' v j hv hl))).1,
      fun v hv => (Prod.mk.inj (Finset.mem_singleton.mp (hc' i v hk hv))).2⟩


-- Finite Hall proof from Mathlib, Copyright 2021 Alena Gusakov, Bhavik Mehta, Kyle Miller.
-- Licensed under the Apache License, Version 2.0.
open Finset

universe u v

namespace HallMarriageTheorem

variable {ι : Type u} {α : Type v} [DecidableEq α] {t : ι → Finset α}

section Fintype

variable [Fintype ι]

theorem hall_cond_of_erase {x : ι} (a : α)
    (ha : ∀ s : Finset ι, s.Nonempty → s ≠ univ → #s < #(s.biUnion t))
    (s' : Finset { x' : ι | x' ≠ x }) : #s' ≤ #(s'.biUnion fun x' => (t x').erase a) := by
  have := Classical.decEq ι
  specialize ha (s'.image fun z => z.1)
  rw [image_nonempty, Finset.card_image_of_injective s' Subtype.coe_injective] at ha
  by_cases! he : s'.Nonempty
  · have ha' : #s' < #(s'.biUnion fun x => t x) := by
      convert ha he fun h => by simpa [← h] using mem_univ x using 2
      ext x
      simp only [mem_image, mem_biUnion, SetCoe.exists, exists_and_right,
        exists_eq_right]
    rw [← erase_biUnion]
    by_cases hb : a ∈ s'.biUnion fun x => t x
    · rw [card_erase_of_mem hb]
      exact Nat.le_sub_one_of_lt ha'
    · rw [erase_eq_of_notMem hb]
      exact Nat.le_of_lt ha'
  · subst s'
    simp


theorem hall_hard_inductive_step_A {n : ℕ} (hn : Fintype.card ι = n + 1)
    (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t))
    (ih :
      ∀ {ι' : Type u} [Fintype ι'] (t' : ι' → Finset α),
        Fintype.card ι' ≤ n →
          (∀ s' : Finset ι', #s' ≤ #(s'.biUnion t')) →
            ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x)
    (ha : ∀ s : Finset ι, s.Nonempty → s ≠ univ → #s < #(s.biUnion t)) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (hn.symm ▸ Nat.succ_pos _)
  have := Classical.decEq ι

  let x := Classical.arbitrary ι
  have tx_ne : (t x).Nonempty := by
    rw [← Finset.card_pos]
    calc
      0 < 1 := Nat.one_pos
      _ ≤ #(.biUnion {x} t) := ht {x}
      _ = (t x).card := by rw [Finset.singleton_biUnion]
  choose y hy using tx_ne

  let ι' := { x' : ι | x' ≠ x }
  let t' : ι' → Finset α := fun x' => (t x').erase y
  have card_ι' : Fintype.card ι' = n :=
    calc
      Fintype.card ι' = Fintype.card ι - 1 := Set.card_ne_eq _
      _ = n := by rw [hn, Nat.add_succ_sub_one, add_zero]
  rcases ih t' card_ι'.le (hall_cond_of_erase y ha) with ⟨f', hfinj, hfr⟩

  refine ⟨fun z => if h : z = x then y else f' ⟨z, h⟩, ?_, ?_⟩
  · rintro z₁ z₂
    have key : ∀ {x}, y ≠ f' x := by
      intro x h
      simpa [t', ← h] using hfr x
    by_cases h₁ : z₁ = x <;> by_cases h₂ : z₂ = x <;>
      simp [h₁, h₂, hfinj.eq_iff, key, key.symm]
  · intro z
    simp only
    split_ifs with hz
    · rwa [hz]
    · specialize hfr ⟨z, hz⟩
      rw [mem_erase] at hfr
      exact hfr.2

theorem hall_cond_of_restrict {ι : Type u} {t : ι → Finset α} {s : Finset ι}
    (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t)) (s' : Finset (s : Set ι)) :
    s'.card ≤ #(s'.biUnion fun a' => t a') := by
  classical
    rw [← card_image_of_injective s' Subtype.coe_injective]
    convert ht (s'.image fun z => z.1) using 1
    apply congr_arg
    ext y
    simp

theorem hall_cond_of_compl {ι : Type u} {t : ι → Finset α} {s : Finset ι}
    (hus : #s = #(s.biUnion t)) (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t))
    (s' : Finset (sᶜ : Set ι)) : #s' ≤ #(s'.biUnion fun x' => t x' \ s.biUnion t) := by
  have := Classical.decEq ι
  have disj : Disjoint s (s'.image fun z => z.1) := by
    simp only [disjoint_left, not_exists, mem_image, SetCoe.exists, exists_and_right,
      exists_eq_right]
    intro x hx hc _
    exact absurd hx hc
  have : #s' = #(s ∪ s'.image fun z => z.1) - #s := by
    simp [disj, card_image_of_injective _ Subtype.coe_injective, Nat.add_sub_cancel_left]
  rw [this, hus]
  refine (Nat.sub_le_sub_right (ht _) _).trans ?_
  rw [← card_sdiff_of_subset]
  · gcongr
    intro t
    simp only [mem_biUnion, mem_sdiff, not_exists, mem_image, and_imp, mem_union,
      exists_imp]
    rintro x (hx | ⟨x', hx', rfl⟩) rat hs
    · exact False.elim <| (hs x) <| And.intro hx rat
    · use x', hx', rat, hs
  · apply biUnion_subset_biUnion_of_subset_left
    apply subset_union_left


theorem hall_hard_inductive_step_B {n : ℕ} (hn : Fintype.card ι = n + 1)
    (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t))
    (ih :
      ∀ {ι' : Type u} [Fintype ι'] (t' : ι' → Finset α),
        Fintype.card ι' ≤ n →
          (∀ s' : Finset ι', #s' ≤ #(s'.biUnion t')) →
            ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x)
    (s : Finset ι) (hs : s.Nonempty) (hns : s ≠ univ) (hus : #s = #(s.biUnion t)) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  have := Classical.decEq ι

  rw [Nat.add_one] at hn
  have card_ι'_le : Fintype.card s ≤ n := by
    apply Nat.le_of_lt_succ
    calc
      Fintype.card s = #s := Fintype.card_coe _
      _ < Fintype.card ι := (card_lt_iff_ne_univ _).mpr hns
      _ = n.succ := hn
  let t' : s → Finset α := fun x' => t x'
  rcases ih t' card_ι'_le (hall_cond_of_restrict ht) with ⟨f', hf', hsf'⟩

  set ι'' := (s : Set ι)ᶜ
  let t'' : ι'' → Finset α := fun a'' => t a'' \ s.biUnion t
  have card_ι''_le : Fintype.card ι'' ≤ n := by
    simp_rw [ι'', ← Nat.lt_succ_iff, ← hn, ← Finset.coe_compl, coe_sort_coe]
    rwa [Fintype.card_coe, card_compl_lt_iff_nonempty]
  rcases ih t'' card_ι''_le (hall_cond_of_compl hus ht) with ⟨f'', hf'', hsf''⟩

  have f''_notMem_biUnion : ∀ (x'') (hx'' : x'' ∉ s), f'' ⟨x'', hx''⟩ ∉ s.biUnion t := by
    intro x'' hx''
    have h := hsf'' ⟨x'', hx''⟩
    rw [mem_sdiff] at h
    exact h.2
  have im_disj :
      ∀ (x' x'' : ι) (hx' : x' ∈ s) (hx'' : x'' ∉ s), f' ⟨x', hx'⟩ ≠ f'' ⟨x'', hx''⟩ := by
    grind
  refine ⟨fun x => if h : x ∈ s then f' ⟨x, h⟩ else f'' ⟨x, h⟩, ?_, ?_⟩
  · refine hf'.dite _ hf'' (@fun x x' => im_disj x x' _ _)
  · intro x
    simp only
    split_ifs with h
    · exact hsf' ⟨x, h⟩
    · exact sdiff_subset (hsf'' ⟨x, h⟩)

end Fintype

variable [Finite ι]


theorem hall_hard_inductive (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t)) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  cases nonempty_fintype ι
  generalize hn : Fintype.card ι = m
  induction m using Nat.strongRecOn generalizing ι with | ind n ih => _
  rcases n with (_ | n)
  · rw [Fintype.card_eq_zero_iff] at hn
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  · have ih' : ∀ (ι' : Type u) [Fintype ι'] (t' : ι' → Finset α), Fintype.card ι' ≤ n →
        (∀ s' : Finset ι', #s' ≤ #(s'.biUnion t')) →
        ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x := by
      intro ι' _ _ hι' ht'
      exact ih _ (Nat.lt_succ_of_le hι') ht' _ rfl
    by_cases! h : ∀ s : Finset ι, s.Nonempty → s ≠ univ → #s < #(s.biUnion t)
    · refine hall_hard_inductive_step_A hn ht (@fun ι' => ih' ι') h
    · rcases h with ⟨s, sne, snu, sle⟩
      exact hall_hard_inductive_step_B hn ht (@fun ι' => ih' ι')
        s sne snu (Nat.le_antisymm (ht _) sle)

end HallMarriageTheorem



abbrev Batch (n : Nat) (X : Type) := Fin n → Option X
abbrev Transcript (k n : Nat) (X : Type) := Fin k → Batch n X
abbrev State (B : Type) := B → Nat → Nat → Prop

def count {X : Type} [Fintype X] (p : X → Prop) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter p).card

def asked {n : Nat} {Q : Type} (q : Batch n Q) : Nat :=
  count fun j => (q j).isSome

def lost {n : Nat} {Q A : Type} (q : Batch n Q) (r : Batch n A) : Nat :=
  count fun j => (q j).isSome ∧ (r j).isNone

def changed {n : Nat} {B Q A : Type} (read : B → Q → A)
    (D : B) (q : Batch n Q) (r : Batch n A) : Nat :=
  count fun j => (r j).isSome ∧ ∃ u, q j = some u ∧ r j ≠ some (read D u)

def admissible {n : Nat} {Q A : Type} (q : Batch n Q) (r : Batch n A) : Prop :=
  ∀ j, q j = none → r j = none

def update {n : Nat} {B Q A : Type} (read : B → Q → A)
    (S : State B) (q : Batch n Q) (r : Batch n A) : State B :=
  fun D p l => S D (changed read D q r + p) (lost q r + l)

-- A batch is chosen before its replies, and the state records which boards fit the remaining costs.
def game {B Q A : Type} (read : B → Q → A) (legal : Q → Prop) (n : Nat) :
    Nat → State B → Nat → Prop
  | 0, S, _ => ∃ out, ∀ D, S D 0 0 → out = D
  | k+1, S, cap =>
    ∃ q : Batch n Q, (∀ j u, q j = some u → legal u) ∧ asked q ≤ cap ∧
      ∀ r : Batch n A, admissible q r → game read legal n k (update read S q r) (cap - asked q)

def policy {B Q A : Type} (read : B → Q → A) (legal : Q → Prop) (n k : Nat)
    (S : State B) (cap : Nat) : Prop :=
  ∃ (f : Fin k → Fin n → Transcript k n A → Option Q) (out : Transcript k n A → B),
    (∀ i j t u, f i j t = some u → legal u) ∧
    (∀ i j s t, (∀ h : Fin k, h < i → ∀ v, s h v = t h v) → f i j s = f i j t) ∧
    (∀ t, (Finset.univ.sum fun i => asked (fun j => f i j t)) ≤ cap) ∧
    ∀ D t, (∀ i, admissible (fun j => f i j t) (t i)) →
      S D (Finset.univ.sum fun i => changed read D (fun j => f i j t) (t i))
        (Finset.univ.sum fun i => lost (fun j => f i j t) (t i)) → out t = D

lemma count_prod {X Y : Type} [Fintype X] [Fintype Y] (p : X × Y → Prop) :
    count p = Finset.univ.sum (fun x => count (fun y => p (x,y))) := by
  classical
  let F := Finset.univ.filter p
  have he : ∀ x : X, (F.filter (fun xy => xy.1 = x)).card =
      count (fun y => p (x,y)) := by
    intro x
    unfold count
    let emb : Y ↪ X × Y := ⟨fun y => (x,y), fun _ _ h => (Prod.mk.inj h).2⟩
    have hset : F.filter (fun xy => xy.1 = x) =
        (Finset.univ.filter (fun y => p (x,y))).map emb := by
      ext ⟨a,b⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, rfl⟩
        exact ⟨b, hp, rfl⟩
      · rintro ⟨y, hp, he⟩
        change (x,y) = (a,b) at he
        cases he
        exact ⟨hp, rfl⟩
    rw [hset, Finset.card_map]
  change F.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (by simp)]
  exact Finset.sum_congr rfl (fun x _ => he x)

lemma game_iff_policy {B Q A : Type} (read : B → Q → A) (legal : Q → Prop)
    (n k : Nat) (S : State B) (cap : Nat) :
    game read legal n k S cap ↔ policy read legal n k S cap := by
  classical
  induction k generalizing S cap with
  | zero =>
    constructor
    · rintro ⟨out, ho⟩
      exact ⟨fun i => Fin.elim0 i, fun _ => out, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, by simp, fun D t _ h => ho D (by simpa using h)⟩
    · rintro ⟨f, out, _, _, _, hf⟩
      let t : Transcript 0 n A := fun i => Fin.elim0 i
      exact ⟨out t, fun D h => hf D t (fun i => Fin.elim0 i) (by simpa using h)⟩
  | succ k ih =>
    constructor
    · rintro ⟨q, hq, hcap, hrest⟩
      have cont (r : Batch n A) {hr : admissible q r} :=
        (ih (update read S q r) (cap - asked q)).1 (hrest r hr)
      have allCont (r : Batch n A) :
          ∃ (f : Fin k → Fin n → Transcript k n A → Option Q)
            (out : Transcript k n A → B),
            (∀ i j t u, f i j t = some u → legal u) ∧
            (∀ i j s t, (∀ h : Fin k, h < i → ∀ v, s h v = t h v) → f i j s = f i j t) ∧
            (∀ t, (Finset.univ.sum fun i => asked (fun j => f i j t)) ≤ cap - asked q) ∧
            (admissible q r → ∀ D t, (∀ i, admissible (fun j => f i j t) (t i)) →
              update read S q r D
                (Finset.univ.sum fun i => changed read D (fun j => f i j t) (t i))
                (Finset.univ.sum fun i => lost (fun j => f i j t) (t i)) → out t = D) := by
        by_cases hr : admissible q r
        · obtain ⟨f, out, hl, ht, hb, hd⟩ := cont r (hr := hr)
          exact ⟨f, out, hl, ht, hb, fun _ => hd⟩
        · have emptyAd : admissible q (fun _ => none : Batch n A) := fun _ _ => rfl
          obtain ⟨f, out, _, _, _, _⟩ := cont _ (hr := emptyAd)
          refine ⟨fun _ _ _ => none, out, by simp, by simp, ?_, fun hh => (hr hh).elim⟩
          simp [asked, count]
      choose f out hl ht hb hd using allCont
      refine ⟨fun i j t => Fin.cases (q j) (fun h => f (t 0) h j (Fin.tail t)) i,
        fun t => out (t 0) (Fin.tail t), ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun h => ?_) i
        · simpa using hq
        · intro j t u hu
          exact hl (t 0) h j (Fin.tail t) u hu
      · intro i
        refine Fin.cases ?_ (fun h => ?_) i
        · simp
        · intro j s t hst
          have hzero : s 0 = t 0 := funext (hst 0 (Fin.succ_pos h))
          simp only [Fin.cases_succ, hzero]
          apply ht
          intro x hx v
          exact hst x.succ (Fin.succ_lt_succ_iff.mpr hx) v
      · intro t
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ]
        change asked q + (Finset.univ.sum fun i => asked (fun j => f (t 0) i j (Fin.tail t))) ≤ cap
        have hb' := hb (t 0) (Fin.tail t)
        omega
      · intro D t ha hS
        apply hd (t 0) (ha 0) D (Fin.tail t) (fun i => ha i.succ)
        simpa only [update, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.tail] using hS
    · rintro ⟨f, out, hl, ht, hb, hd⟩
      let q : Batch n Q := fun j => f 0 j (fun _ _ => none)
      have hq (t : Transcript (k+1) n A) (j : Fin n) : f 0 j t = q j :=
        ht 0 j _ _ (fun h hh => (Fin.not_lt_zero h hh).elim)
      have hcap : asked q ≤ cap := by
        have hh := hb (fun _ _ => none)
        rw [Fin.sum_univ_succ] at hh
        exact (Nat.le_add_right _ _).trans hh
      refine ⟨q, fun j u hu => hl 0 j _ u hu, hcap, ?_⟩
      intro r hr
      apply (ih _ _).2
      refine ⟨fun i j t => f i.succ j (Fin.cons r t), fun t => out (Fin.cons r t),
        fun i j t u => hl i.succ j _ u, ?_, ?_, ?_⟩
      · intro i j s t hst
        apply ht
        intro h
        refine Fin.cases ?_ (fun x => ?_) h
        · simp
        · intro hx v
          simpa only [Fin.cons_succ] using hst x (Fin.succ_lt_succ_iff.mp hx) v
      · intro t
        have h := hb (Fin.cons r t)
        rw [Fin.sum_univ_succ] at h
        simp only [hq] at h
        change asked q + (Finset.univ.sum fun i : Fin k => asked (fun j => f i.succ j (Fin.cons r t))) ≤ cap at h
        change (Finset.univ.sum fun i : Fin k => asked (fun j => f i.succ j (Fin.cons r t))) ≤ cap - asked q
        omega
      · intro D t ha hS
        apply hd D (Fin.cons r t)
        · intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · simpa only [hq, Fin.cons_zero] using hr
          · simpa only [Fin.cons_succ] using ha i
        · simpa only [update, Fin.sum_univ_succ, hq, Fin.cons_zero, Fin.cons_succ] using hS



def score {a b : Nat} (s : Board a b) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if (s.image Prod.fst).card = s.card ∧ (s.image Prod.snd).card = s.card then s.card else 0

def matchSize {a b : Nat} (H : Board a b) : Nat := H.powerset.sup score

def isMatching {a b : Nat} (M : Board a b) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (M.image Prod.fst).card = M.card ∧ (M.image Prod.snd).card = M.card

lemma card_le_matchSize {a b : Nat} {H M : Board a b} (hM : M ⊆ H)
    (hm : isMatching M) : M.card ≤ matchSize H := by
  have hs : score M = M.card := by
    unfold isMatching at hm
    unfold score
    exact if_pos hm
  rw [← hs]
  exact Finset.le_sup (f := score) (Finset.mem_powerset.mpr hM)

lemma matching_attains {a b : Nat} (H : Board a b) :
    ∃ M ⊆ H, isMatching M ∧ M.card = matchSize H := by
  have hh : H.powerset.Nonempty := ⟨∅, by simp⟩
  obtain ⟨M, hM, he⟩ := Finset.exists_mem_eq_sup H.powerset hh score
  change matchSize H = score M at he
  by_cases hm : isMatching M
  · refine ⟨M, Finset.mem_powerset.mp hM, hm, ?_⟩
    unfold isMatching at hm
    simpa only [score, if_pos hm] using he.symm
  · refine ⟨∅, Finset.empty_subset _, by simp [isMatching], ?_⟩
    unfold isMatching at hm
    simpa only [score, if_neg hm, Finset.card_empty] using he.symm

def neighborhood {a b : Nat} (H : Board a b) (S : Finset (Fin a)) : Finset (Fin b) :=
  S.biUnion fun i => Finset.univ.filter fun j => (i,j) ∈ H

lemma mem_neighborhood {a b : Nat} {H : Board a b} {S : Finset (Fin a)} {j : Fin b} :
    j ∈ neighborhood H S ↔ ∃ i ∈ S, (i,j) ∈ H := by
  simp [neighborhood]

def covers {a b : Nat} (C : Mask a b) (H : Board a b) : Prop :=
  ∀ i j, (i,j) ∈ H → Sum.inl i ∈ C ∨ Sum.inr j ∈ C

lemma small_cover {a b : Nat} {H : Board a b} (hH : H.Nonempty) :
    ∃ C : Mask a b, covers C H ∧ C.card ≤ matchSize H := by
  classical
  obtain ⟨p, hp⟩ := hH
  -- Padding by the largest neighborhood deficit makes Hall applicable to all left vertices.
  let deficiency (S : Finset (Fin a)) : Nat := S.card - (neighborhood H S).card
  let all := (Finset.univ : Finset (Fin a)).powerset
  let d := all.sup deficiency
  have hm : ∃ S : Finset (Fin a), d = deficiency S ∧ (neighborhood H S).card ≤ S.card := by
    by_cases h0 : d = 0
    · exact ⟨∅, by simp [h0, deficiency, neighborhood], by simp [neighborhood]⟩
    · obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup all ⟨∅, by simp [all]⟩ deficiency
      change d = S.card - (neighborhood H S).card at hS
      exact ⟨S, hS, by omega⟩
  obtain ⟨S, hd, hNS⟩ := hm
  let L : Fin a ↪ Site a b := ⟨Sum.inl, Sum.inl_injective⟩
  let R : Fin b ↪ Site a b := ⟨Sum.inr, Sum.inr_injective⟩
  let C : Mask a b := (Finset.univ \ S).map L ∪ (neighborhood H S).map R
  refine ⟨C, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i ∈ S
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨j, mem_neighborhood.mpr ⟨i, hi, hij⟩, rfl⟩))
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, by simp [hi], rfl⟩))
  let real : Fin b ↪ Sum (Fin b) (Fin d) := ⟨Sum.inl, Sum.inl_injective⟩
  let dummy : Fin d ↪ Sum (Fin b) (Fin d) := ⟨Sum.inr, Sum.inr_injective⟩
  let ds := (Finset.univ : Finset (Fin d)).map dummy
  let t (i : Fin a) := (neighborhood H {i}).map real ∪ ds
  have dis (X : Finset (Fin b)) : Disjoint (X.map real) ds := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hy
    change Sum.inr k = (Sum.inl j : Sum (Fin b) (Fin d)) at hk
    cases hk
  have cardDs : ds.card = d := by simp [ds]
  have hall : ∀ U : Finset (Fin a), U.card ≤ (U.biUnion t).card := by
    intro U
    by_cases he : U = ∅
    · simp [he]
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hU : U.biUnion t = (neighborhood H U).map real ∪ ds := by
        ext x
        simp only [t, Finset.mem_biUnion, Finset.mem_union, Finset.mem_map,
          mem_neighborhood, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi, ⟨j, ⟨k, he, hk⟩, rfl⟩ | hx⟩
          subst k
          · exact Or.inl ⟨j, ⟨i, hi, hk⟩, rfl⟩
          · exact Or.inr hx
        · rintro (⟨j, ⟨i, hi, hj⟩, rfl⟩ | hx)
          · exact ⟨i, hi, Or.inl ⟨j, ⟨i, rfl, hj⟩, rfl⟩⟩
          · exact ⟨i₀, hi₀, Or.inr hx⟩
      have hu : deficiency U ≤ d := Finset.le_sup (f := deficiency) (by simp [all])
      rw [hU, Finset.card_union_of_disjoint (dis _), Finset.card_map, cardDs]
      change U.card - (neighborhood H U).card ≤ d at hu
      omega
  obtain ⟨f, hf, hft⟩ := HallMarriageTheorem.hall_hard_inductive hall
  let G := Finset.univ.filter fun i : Fin a => ∃ j : Fin b, f i = Sum.inl j
  let jval (i : Fin a) : Fin b := match f i with | .inl j => j | .inr _ => p.2
  have hjval {i : Fin a} (hi : i ∈ G) : f i = Sum.inl (jval i) := by
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
    simp [jval, hj]
  let M := G.image fun i => (i,jval i)
  have hMH : M ⊆ H := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp (hft i) with ht | ht
    · obtain ⟨j, hj, he⟩ := Finset.mem_map.mp ht
      have hj' : j = jval i := Sum.inl.inj (he.trans (hjval hi))
      obtain ⟨k, hk, hkj⟩ := mem_neighborhood.mp hj
      have hk' : k = i := Finset.mem_singleton.mp hk
      simpa [hj', hk'] using hkj
    · obtain ⟨k, _, he⟩ := Finset.mem_map.mp ht
      have heq : Sum.inr k = Sum.inl (jval i) := he.trans (hjval hi)
      cases heq
  have hcard : M.card = G.card := Finset.card_image_of_injective _
    (fun _ _ he => (Prod.mk.inj he).1)
  have hmatch : isMatching M := by
    unfold isMatching
    simp only [M, Finset.image_image, Function.comp_def, Finset.image_id', hcard, and_self, true_and]
    letI : DecidableEq (Fin b) := fun x y => Classical.propDecidable (x = y)
    refine Finset.card_image_of_injOn ?_
    intro i hi k hk he
    exact hf ((hjval hi).trans ((congrArg Sum.inl he).trans (hjval hk).symm))
  have hbad : (Finset.univ \ G).card ≤ d := by
    rw [← Finset.card_image_of_injective (Finset.univ \ G) hf]
    apply Nat.le_trans _ cardDs.le
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hng := (Finset.mem_sdiff.mp hi).2
    cases he : f i with
    | inl j => exact (hng (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, he⟩)).elim
    | inr k => exact Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hbad
  have hdis : Disjoint ((Finset.univ \ S).map L) ((neighborhood H S).map R) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hy
    change Sum.inr j = (Sum.inl i : Site a b) at hj
    cases hj
  have hCS : C.card = a - S.card + (neighborhood H S).card := by
    simp [C, Finset.card_union_of_disjoint hdis,
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hSle : S.card ≤ a := by simpa using Finset.card_le_card (Finset.subset_univ S)
  have hGle : G.card ≤ a := by simpa using Finset.card_le_card (Finset.subset_univ G)
  have hmax := card_le_matchSize hMH hmatch
  change d = S.card - (neighborhood H S).card at hd
  omega



def win {I : Type} [Fintype I] : Nat → (I → Nat) → Nat → Nat → Nat → Prop :=
  Nat.rec (motive := fun _ => (I → Nat) → Nat → Nat → Nat → Prop)
    (fun g E _ _ => ∀ i, E < g i)
    (fun _ prev g E Z cap => ∃ r : I → Nat, Finset.univ.sum r ≤ cap ∧
      ∀ l v : I → Nat, (∀ i, l i ≤ r i ∧ v i ≤ r i-l i ∧ 2*v i ≤ g i+(r i-l i)) →
      Finset.univ.sum l ≤ Z → Finset.univ.sum v ≤ E →
      prev (fun i => g i+(r i-l i)-2*v i) (E-Finset.univ.sum v)
        (Z-Finset.univ.sum l) (cap-Finset.univ.sum r))

lemma count_le_card {X : Type} [Fintype X] {p : X → Prop} {s : Finset X}
    (h : ∀ x, p x → x ∈ s) : count p ≤ s.card := by
  apply Finset.card_le_card
  simpa [Finset.subset_iff, count] using h

def fiber {I : Type} {n : Nat} (tag : Fin n → Option I) (i : I) : Finset (Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter fun j => tag j = some i

lemma mem_fiber {I : Type} {n : Nat} (tag : Fin n → Option I) (i : I) (j : Fin n) :
    j ∈ fiber tag i ↔ tag j = some i := by simp [fiber]

lemma sum_fiber {I X : Type} [Fintype I] {n : Nat}
    (q : Batch n X) (τ : X → Option I) :
    (Finset.univ.sum fun i => (fiber (fun j => (q j).bind τ) i).card) ≤ asked q := by
  classical
  let tag := fun j => (q j).bind τ
  rw [← Finset.card_biUnion]
  · unfold asked count
    apply Finset.card_le_card
    intro j hj
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
    have he := (mem_fiber tag i j).mp hi
    have hq : (q j).isSome := by
      cases hh : q j <;> simp_all [tag]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hq
  · intro i _ k _ hne
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact hne (Option.some.inj ((mem_fiber tag i j).mp hj |>.symm.trans ((mem_fiber tag k j).mp hk)))

lemma lower_batch {I B Q A : Type} [Fintype I] {n : Nat}
    (read : B → Q → A) (base : B) (single : I → B) (τ : Q → Option I)
    (stable : ∀ u i, τ u ≠ some i → read (single i) u = read base u)
    (q : Batch n Q) (l v : I → Nat)
    (hlv : ∀ i, l i ≤ (fiber (fun j => (q j).bind τ) i).card ∧
      v i ≤ (fiber (fun j => (q j).bind τ) i).card - l i) :
    ∃ ans : Batch n A, admissible q ans ∧ lost q ans ≤ Finset.univ.sum l ∧
      changed read base q ans ≤ Finset.univ.sum v ∧
      ∀ i, changed read (single i) q ans ≤ (Finset.univ.sum v - v i) +
        ((fiber (fun j => (q j).bind τ) i).card - l i - v i) := by
  classical
  let tag := fun j => (q j).bind τ
  let F := fiber tag
  have lossExists (i : I) := Finset.exists_subset_card_eq (hlv i).1
  choose L hL cardL using lossExists
  have downExists (i : I) : ∃ V ⊆ F i \ L i, V.card = v i := by
    apply Finset.exists_subset_card_eq
    rw [Finset.card_sdiff_of_subset (hL i), cardL i]
    exact (hlv i).2
  choose V hV cardV using downExists
  let LL := Finset.univ.biUnion L
  let VV := Finset.univ.biUnion V
  have cardLL : LL.card ≤ Finset.univ.sum l := by
    exact Finset.card_biUnion_le.trans (by simp only [cardL]; exact le_rfl)
  have cardVV : VV.card ≤ Finset.univ.sum v := by
    exact Finset.card_biUnion_le.trans (by simp only [cardV]; exact le_rfl)
  have inLL (i : I) : L i ⊆ LL := fun j hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
  have inVV (i : I) : V i ⊆ VV := fun j hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
  have tagV {i : I} {j : Fin n} (hj : j ∈ V i) : tag j = some i :=
    (mem_fiber tag i j).mp (Finset.mem_sdiff.mp (hV i hj)).1
  let ans : Batch n A := fun j => (q j).bind fun u =>
    if j ∈ LL then none else
      some (match τ u with
        | none => read base u
        | some i => if j ∈ V i then read (single i) u else read base u)
  refine ⟨ans, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [ans, hj]
  · apply Nat.le_trans _ cardLL
    apply count_le_card
    rintro j ⟨hq, hr⟩
    by_contra hj
    cases he : q j <;> simp_all [ans]
  · apply Nat.le_trans _ cardVV
    apply count_le_card
    rintro j ⟨hr, u, hq, hne⟩
    have hn : j ∉ LL := by
      intro h
      simp [ans, hq, h] at hr
    cases ht : τ u with
    | none => exact (hne (by simp [ans, hn, hq, ht])).elim
    | some k =>
      by_cases hv : j ∈ V k
      · exact inVV k hv
      · exact (hne (by simp [ans, hn, hq, ht, hv])).elim
  · intro i
    -- A singleton disagrees on its own surviving up replies and on down replies elsewhere.
    let A := (F i \ L i) \ V i
    have cardA : A.card = (F i).card - l i - v i := by
      rw [Finset.card_sdiff_of_subset (hV i), Finset.card_sdiff_of_subset (hL i), cardL, cardV]
    have hh : ((VV \ V i) ∪ A).card ≤ (Finset.univ.sum v - v i) + A.card := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_sdiff_of_subset (inVV i), cardV]
      exact Nat.add_le_add_right (Nat.sub_le_sub_right cardVV _) _
    rw [← cardA]
    apply Nat.le_trans _ hh
    apply count_le_card
    rintro j ⟨hr, u, hq, hne⟩
    have hn : j ∉ LL := by
      intro h
      simp [ans, hq, h] at hr
    cases ht : τ u with
    | none =>
      have he := stable u i (by simp [ht])
      exact (hne (by simp [ans, hn, hq, ht, he])).elim
    | some k =>
      by_cases hi : k = i
      · subst k
        have hf : j ∈ F i := (mem_fiber tag i j).mpr (by simp [tag, hq, ht])
        have hd : j ∉ V i := by
          intro hd
          exact hne (by simp [ans, hn, hq, ht, hd])
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hf, fun h => hn (inLL i h)⟩, hd⟩)
      · have he := stable u i (by simpa [ht] using hi)
        by_cases hv : j ∈ V k
        · have hd : j ∉ V i := fun h => hi (Option.some.inj ((tagV hv).symm.trans (tagV h)))
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨inVV k hv, hd⟩)
        · exact (hne (by simp [ans, hn, hq, ht, hv, he])).elim

lemma game_lower {I B Q A : Type} [Fintype I]
    (read : B → Q → A) (legal : Q → Prop) (n : Nat)
    (base : B) (single : I → B) (distinct : ∀ i, base ≠ single i)
    (τ : Q → Option I) (stable : ∀ u i, τ u ≠ some i → read (single i) u = read base u) :
    ∀ k S cap g E Z target, game read legal n k S cap → cap ≤ target →
      (∀ p l, p ≤ E → l ≤ Z → S base p l) →
      (∀ i p l, p + g i ≤ E → l ≤ Z → S (single i) p l) →
      win k g E Z target := by
  classical
  intro k
  induction k with
  | zero =>
    rintro S cap g E Z target ⟨out, hout⟩ _ hb hs
    intro i
    by_contra! he
    have hb' := hout base (hb 0 0 (Nat.zero_le _) (Nat.zero_le _))
    have hs' := hout (single i) (hs i 0 0 (by simpa using he) (Nat.zero_le _))
    exact distinct i (hb'.symm.trans hs')
  | succ k ih =>
    rintro S cap g E Z target ⟨q, hq, hcap, hgame⟩ htarget hb hs
    let r := fun i => (fiber (fun j => (q j).bind τ) i).card
    have hrs : Finset.univ.sum r ≤ asked q := sum_fiber q τ
    refine ⟨r, hrs.trans (hcap.trans htarget), ?_⟩
    intro l v hlv hZ hE
    obtain ⟨ans, hadm, hl, hbase, hsingle⟩ := lower_batch read base single τ stable q l v
      (fun i => ⟨(hlv i).1, (hlv i).2.1⟩)
    apply ih _ (cap - asked q) _ _ _ _ (hgame ans hadm)
    · omega
    · intro p d hp hd
      apply hb <;> omega
    · intro i p d hp hd
      have hv : v i ≤ Finset.univ.sum v :=
        Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hi := hlv i
      have hc := hsingle i
      change l i ≤ r i ∧ v i ≤ r i - l i ∧ 2 * v i ≤ g i + (r i - l i) at hi
      change changed read (single i) q ans ≤ _ + (r i - l i - v i) at hc
      apply hs i <;> omega



def kept {A : Type} (xs : List (Option A)) : Nat := xs.countP Option.isSome

def erased {A : Type} (xs : List (Option A)) : Nat := xs.countP Option.isNone

def errors {A : Type} [DecidableEq A] (a : A) (xs : List (Option A)) : Nat :=
  xs.countP (fun x => x.isSome && decide (x ≠ some a))

def mismatch {A : Type} [DecidableEq A] (x : Option A) (g : Nat) (a : A) : Nat :=
  if x = some a then 0 else g

-- Keep a single symbol and its multiplicity. Each unequal pair uses one replacement for any candidate.
def cancel {A : Type} [DecidableEq A] (x : Option A) (g : Nat) :
    List (Option A) → Option A × Nat × Nat
  | [] => (x, g, 0)
  | none :: xs => cancel x g xs
  | some b :: xs =>
      if g = 0 then cancel (some b) 1 xs
      else if x = some b then cancel x (g+1) xs
      else let res := cancel x (g-1) xs
           (res.1, res.2.1, res.2.2 + 1)

lemma kept_erased {A : Type} (xs : List (Option A)) : kept xs + erased xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp [kept, erased, List.countP_cons] at * <;> omega

lemma cancel_spec {A : Type} [DecidableEq A] (a : A) (x : Option A) (g : Nat)
    (xs : List (Option A)) :
    let res := cancel x g xs
    res.2.2 ≤ kept xs ∧
      res.2.1 + 2 * res.2.2 = g + kept xs ∧
      res.2.2 + mismatch res.1 res.2.1 a ≤ mismatch x g a + errors a xs := by
  dsimp only
  induction xs generalizing x g with
  | nil => simp [cancel, kept, errors]
  | cons r xs ih =>
    cases r with
    | none => simpa [cancel, kept, errors, List.countP_cons] using ih x g
    | some b =>
      have hk : kept (some b :: xs) = kept xs + 1 := by simp [kept, List.countP_cons]
      have he0 (he : b = a) : errors a (some b :: xs) = errors a xs := by
        simp [errors, List.countP_cons, he]
      have he1 (he : b ≠ a) : errors a (some b :: xs) = errors a xs + 1 := by
        simp [errors, List.countP_cons, he]
      rw [hk]
      by_cases hg : g = 0
      · subst g
        simp only [cancel, if_pos rfl, if_true]
        obtain ⟨hv, hb, hm⟩ := ih (some b) 1
        refine ⟨by omega, by omega, ?_⟩
        have hz : mismatch x 0 a = 0 := by simp [mismatch]
        rw [hz, zero_add]
        by_cases he : b = a
        · rw [he0 he]
          simpa [mismatch, he] using hm
        · rw [he1 he]
          simpa [mismatch, he, Nat.add_comm] using hm
      · by_cases hx : x = some b
        · simp only [cancel, if_neg hg, if_pos hx]
          obtain ⟨hv, hb, hm⟩ := ih x (g+1)
          refine ⟨by omega, by omega, ?_⟩
          by_cases he : b = a
          · rw [he0 he]
            simpa [mismatch, hx, he] using hm
          · rw [he1 he]
            simpa [mismatch, hx, he, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hm
        · simp only [cancel, if_neg hg, if_neg hx]
          obtain ⟨hv, hb, hm⟩ := ih x (g-1)
          refine ⟨by omega, by omega, ?_⟩
          by_cases he : b = a
          · have hxa : x ≠ some a := by simpa [he] using hx
            rw [he0 he]
            simp only [mismatch, if_neg hxa] at hm ⊢
            omega
          · rw [he1 he]
            by_cases hxa : x = some a
            · simp only [mismatch, if_pos hxa] at hm ⊢
              omega
            · simp only [mismatch, if_neg hxa] at hm ⊢
              omega



lemma count_congr {X : Type} [Fintype X] {p q : X → Prop} (h : ∀ x, p x ↔ q x) :
    count p = count q :=
  congrArg count (funext fun x => propext (h x))

lemma count_embedding {X Y : Type} [Fintype X] [Fintype Y] (f : X ↪ Y) (p : Y → Prop)
    (h : ∀ y, p y → ∃ x, f x = y) : count p = count (fun x => p (f x)) := by
  classical
  unfold count
  rw [← Finset.card_map f]
  congr 1
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hy => by obtain ⟨x, rfl⟩ := h y hy; exact ⟨x, hy, rfl⟩,
    fun ⟨x, hx, he⟩ => he ▸ hx⟩

lemma count_sigma {I : Type} [Fintype I] {r : I → Nat} (p : (Σ i, Fin (r i)) → Prop) :
    count p = Finset.univ.sum (fun i => count (fun j => p ⟨i,j⟩)) := by
  classical
  unfold count
  simp only [Finset.card_filter]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]

lemma count_ofFn {A : Type} {n : Nat} (f : Fin n → A) (p : A → Bool) :
    (List.ofFn f).countP p = count (fun j => p (f j) = true) := by
  rw [List.countP_ofFn]
  unfold count
  congr 1
  ext j
  simp only [Finset.mem_filter]

lemma count_true {X : Type} [Fintype X] : count (fun _ : X => True) = Fintype.card X := by
  simp [count]

lemma game_constant {B Q A : Type} (read : B → Q → A) (legal : Q → Prop) (n : Nat)
    (out : B) : ∀ k (S : State B) cap, (∀ D p d, S D p d → out = D) → game read legal n k S cap := by
  intro k
  induction k with
  | zero => exact fun S cap h => ⟨out, fun D => h D 0 0⟩
  | succ k ih =>
    intro S cap h
    refine ⟨fun _ => none, by simp, by simp [asked, count], ?_⟩
    exact fun r hr => ih _ _ (fun D p d hD => h D _ _ hD)

lemma game_upper {I B Q A : Type} [Fintype I] [DecidableEq A] (read : B → Q → A)
    (legal : Q → Prop) (n : Nat) (query : I → Q) (hlegal : ∀ i, legal (query i))
    (valid : B → Prop) (defaultOut : B)
    (separates : ∀ D D', valid D → valid D' →
      (∀ i, read D (query i) = read D' (query i)) → D = D') :
    ∀ k S cap (x : I → Option A) g E Z, win k g E Z cap → cap ≤ n →
      (∀ D p d, S D p d → valid D ∧ d ≤ Z ∧
        p + Finset.univ.sum (fun i => mismatch (x i) (g i) (read D (query i))) ≤ E) →
      game read legal n k S cap := by
  classical
  intro k
  induction k with
  | zero =>
    intro S cap x g E Z hwin _ hS
    have hu : ∀ D D', S D 0 0 → S D' 0 0 → D = D' := by
      intro D D' hD hD'
      obtain ⟨hv, _, hE⟩ := hS D 0 0 hD
      obtain ⟨hv', _, hE'⟩ := hS D' 0 0 hD'
      apply separates D D' hv hv'
      have agrees (T : B) (ht : 0 + Finset.univ.sum
          (fun i => mismatch (x i) (g i) (read T (query i))) ≤ E) (i : I) :
          x i = some (read T (query i)) := by
        by_contra hn
        have hs := Finset.single_le_sum
          (f := fun j => mismatch (x j) (g j) (read T (query j)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hi := hwin i
        have he : mismatch (x i) (g i) (read T (query i)) = g i := if_neg hn
        rw [he] at hs
        omega
      intro i
      exact Option.some.inj ((agrees D hE i).symm.trans (agrees D' hE' i))
    by_cases hex : ∃ D, S D 0 0
    · obtain ⟨D, hD⟩ := hex
      exact ⟨D, fun D' hD' => hu D D' hD hD'⟩
    · exact ⟨defaultOut, fun D hD => (hex ⟨D, hD⟩).elim⟩
  | succ k ih =>
    rintro S cap x g E Z ⟨r, hrc, hwin⟩ hcap hS
    let P := Σ i, Fin (r i)
    have hcard : Fintype.card P = Finset.univ.sum r := by simp [P, Fintype.card_sigma]
    let em : P ↪ Fin n := (Fintype.equivFin P).toEmbedding.trans
      (Fin.castLEEmb (hcard.le.trans (hrc.trans hcap)))
    let q : Batch n Q := fun j =>
      if h : ∃ p : P, em p = j then some (query h.choose.1) else none
    have qs (p : P) : q (em p) = some (query p.1) := by
      have h : ∃ p' : P, em p' = em p := ⟨p, rfl⟩
      have he : h.choose = p := em.injective h.choose_spec
      simp [q, dif_pos h, he]
    have rangeQ (j : Fin n) (h : (q j).isSome) : ∃ p : P, em p = j := by
      by_contra hn
      simp [q, hn] at h
    have askedQ : asked q = Finset.univ.sum r := by
      unfold asked
      rw [count_embedding em _ rangeQ, ← hcard, ← count_true]
      apply count_congr
      simp [qs]
    refine ⟨q, ?_, askedQ ▸ hrc, ?_⟩
    · intro j u hu
      obtain ⟨p, rfl⟩ := rangeQ j (by simp [hu])
      rw [qs] at hu
      exact Option.some.inj hu ▸ hlegal p.1
    · intro ans hadm
      let xs (i : I) := List.ofFn fun j : Fin (r i) => ans (em ⟨i,j⟩)
      let l := fun i => erased (xs i)
      let c := fun i => cancel (x i) (g i) (xs i)
      let v := fun i => (c i).2.2
      let x' := fun i => (c i).1
      let g' := fun i => (c i).2.1
      have hlost : lost q ans = Finset.univ.sum l := by
        unfold lost
        rw [count_embedding em _ (fun j h => rangeQ j h.1), count_sigma]
        apply Finset.sum_congr rfl
        intro i _
        simp only [l, xs, erased, count_ofFn, qs, Option.isSome_some, true_and]
      have hchanged (D : B) : changed read D q ans =
          Finset.univ.sum (fun i => errors (read D (query i)) (xs i)) := by
        unfold changed
        have hrange (j : Fin n) (h : (ans j).isSome ∧
            ∃ u, q j = some u ∧ ans j ≠ some (read D u)) : ∃ p : P, em p = j := by
          obtain ⟨_, u, hu, _⟩ := h
          exact rangeQ j (by simp [hu])
        rw [count_embedding em _ hrange, count_sigma]
        apply Finset.sum_congr rfl
        intro i _
        simp only [xs, errors, count_ofFn, qs]
        apply count_congr
        intro j
        simp
      have hlen (i : I) : kept (xs i) + l i = r i := by
        simpa [l, xs] using kept_erased (xs i)
      have hspec (D : B) (i : I) :
          v i + mismatch (x' i) (g' i) (read D (query i)) ≤
            mismatch (x i) (g i) (read D (query i)) + errors (read D (query i)) (xs i) :=
        (cancel_spec (read D (query i)) (x i) (g i) (xs i)).2.2
      have hb (D : B) (i : I) : v i ≤ kept (xs i) ∧ g' i + 2 * v i = g i + kept (xs i) := by
        obtain ⟨h₁, h₂, _⟩ := cancel_spec (read D (query i)) (x i) (g i) (xs i)
        exact ⟨h₁, h₂⟩
      have hg' : g' = (fun i => g i + (r i - l i) - 2*v i) := by
        funext i
        have hh := (hb defaultOut i).2
        have hl := hlen i
        omega
      have casesFit (D : B) (p d : Nat) (h : update read S q ans D p d) :
          valid D ∧ lost q ans + d ≤ Z ∧
          (Finset.univ.sum v) + (p + Finset.univ.sum (fun i =>
            mismatch (x' i) (g' i) (read D (query i)))) ≤ E := by
        obtain ⟨hD, hd, hp⟩ := hS _ _ _ h
        have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I))
          (fun i _ => hspec D i)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hchanged D] at hs
        change Finset.univ.sum v + (Finset.univ.sum fun i =>
          mismatch (x' i) (g' i) (read D (query i))) ≤
          (Finset.univ.sum fun i => mismatch (x i) (g i) (read D (query i))) +
            changed read D q ans at hs
        exact ⟨hD, hd, by omega⟩
      by_cases hl : Finset.univ.sum l ≤ Z
      · by_cases hv : Finset.univ.sum v ≤ E
        · have hw := hwin l v (fun i => by
            obtain ⟨h₁, h₂⟩ := hb defaultOut i
            have h₃ := hlen i
            exact ⟨by omega, by omega, by omega⟩) hl hv
          rw [← hg', ← askedQ] at hw
          apply ih _ _ x' g' _ _ hw (Nat.sub_le _ _ |>.trans hcap)
          intro D p d h
          obtain ⟨hD, hd, hp⟩ := casesFit D p d h
          rw [hlost] at hd
          exact ⟨hD, by omega, by omega⟩
        · have impossible : ∀ D p d, ¬ update read S q ans D p d := by
            intro D p d h
            have hh := (casesFit D p d h).2.2
            omega
          exact game_constant read legal n defaultOut _ _ _ (fun D p d h => (impossible D p d h).elim)
      · have impossible : ∀ D p d, ¬ update read S q ans D p d := by
          intro D p d h
          have hh := (casesFit D p d h).2.1
          rw [hlost] at hh
          omega
        exact game_constant read legal n defaultOut _ _ _ (fun D p d h => (impossible D p d h).elim)



lemma game_indistinct {B Q A : Type} (read : B → Q → A) (legal : Q → Prop) (n : Nat)
    (D D' : B) (same : ∀ u, legal u → read D u = read D' u) :
    ∀ k (S : State B) cap, game read legal n k S cap → S D 0 0 → S D' 0 0 → D = D' := by
  intro k
  induction k with
  | zero =>
    rintro S cap ⟨out, ho⟩ hd hd'
    exact (ho D hd).symm.trans (ho D' hd')
  | succ k ih =>
    rintro S cap ⟨q, hq, hcap, hg⟩ hd hd'
    let r : Batch n A := fun j => (q j).map (read D)
    have ha : admissible q r := fun j hj => by simp [r, hj]
    have hl : lost q r = 0 := by
      have hfalse (j : Fin n) : ¬ ((q j).isSome ∧ (r j).isNone) := by
        cases e : q j <;> simp [r, e]
      unfold lost
      rw [count_congr (q := fun _ => False) (fun j => iff_false_intro (hfalse j))]
      simp [count]
    have hc (T : B) (ht : ∀ u, legal u → read D u = read T u) : changed read T q r = 0 := by
      have hfalse (j : Fin n) : ¬ ((r j).isSome ∧
          ∃ u, q j = some u ∧ r j ≠ some (read T u)) := by
        cases e : q j with
        | none => simp [r, e]
        | some u => simp [r, e, ht u (hq j u e)]
      simp [changed, count, hfalse]
    apply ih _ _ (hg r ha)
    · simpa [update, hl, hc D (fun _ _ => rfl)] using hd
    · simpa [update, hl, hc D' same] using hd'

lemma pins_of_zero_width {a b : Nat} {u : Pin a b} (hu : pinWidth u ≤ 0) :
    ∀ v, u v = none := by
  unfold pinWidth at hu
  have hz := Finset.card_eq_zero.mp (Nat.le_zero.mp hu)
  intro v
  have ht : ¬ (u v).isSome := by
    intro h
    have hm' : v ∈ (@Finset.filter _ (fun v => (u v).isSome)
        (fun P => Classical.propDecidable _) (Finset.univ : Mask a b)) := by
      simp [h]
    simpa [hz] using hm'
  simpa using ht

lemma answer_unpinned {a b : Nat} (D : Board a b) {u : Pin a b}
    (hu : ∀ v, u v = none) : answer D u = some (∅, Finset.univ) := by
  have hc : compatible D u := by simp [compatible, hu]
  rw [answer_of_compatible hc]
  congr 2
  · ext v
    cases v <;> simp [lower_left, lower_right, hu]
  · ext v
    cases v <;> simp [upper_left, upper_right, hu]

def initial {a b : Nat} (H : Board a b) (e z : Nat) : State (Board a b) :=
  fun D p d => D ⊆ H ∧ p ≤ e ∧ d ≤ z

lemma cover_index {a b : Nat} {H : Board a b} (hH : H.Nonempty) :
    ∃ site : Fin (matchSize H) → Site a b, ∀ i j, (i,j) ∈ H →
      (∃ k, site k = Sum.inl i) ∨ (∃ k, site k = Sum.inr j) := by
  classical
  obtain ⟨C, hc, hcard⟩ := small_cover hH
  obtain ⟨p, hp⟩ := hH
  have hb : Fintype.card C ≤ matchSize H := (Fintype.card_coe C).trans_le hcard
  let emb : C ↪ Fin (matchSize H) := (Fintype.equivFin C).toEmbedding.trans (Fin.castLEEmb hb)
  let site : Fin (matchSize H) → Site a b := fun k =>
    if h : ∃ c : C, emb c = k then h.choose.val else Sum.inl p.1
  have hsurj (v : Site a b) (hv : v ∈ C) : ∃ k, site k = v := by
    let c : C := ⟨v, hv⟩
    have he : ∃ x : C, emb x = emb c := ⟨c, rfl⟩
    have hc : he.choose = c := emb.injective he.choose_spec
    refine ⟨emb c, ?_⟩
    change (if h : ∃ x : C, emb x = emb c then h.choose.val else Sum.inl p.1) = v
    rw [dif_pos he, hc]
  exact ⟨site, fun i j hp => (hc i j hp).imp (hsurj _) (hsurj _)⟩

lemma matching_index {a b : Nat} (H : Board a b) :
    ∃ (p : Fin (matchSize H) → Fin a × Fin b),
      (∀ i, p i ∈ H) ∧ Function.Injective (fun i => (p i).1) ∧
        Function.Injective (fun i => (p i).2) := by
  classical
  obtain ⟨M, hMH, hm, hcard⟩ := matching_attains H
  let eqv : M ≃ Fin (matchSize H) := (Fintype.equivFin M).trans
    (finCongr ((Fintype.card_coe M).trans hcard))
  let p := fun i => (eqv.symm i).val
  have hp (i : Fin (matchSize H)) : p i ∈ M := (eqv.symm i).property
  have hpinj : Function.Injective p := fun _ _ h => eqv.symm.injective (Subtype.ext h)
  unfold isMatching at hm
  letI : DecidableEq (Fin a) := fun x y => Classical.propDecidable (x = y)
  letI : DecidableEq (Fin b) := fun x y => Classical.propDecidable (x = y)
  have hl := Finset.card_image_iff.mp hm.1
  have hr := Finset.card_image_iff.mp hm.2
  exact ⟨p, fun i => hMH (hp i), fun i j h => hpinj (hl (hp i) (hp j) h),
    fun i j h => hpinj (hr (hp i) (hp j) h)⟩

lemma game_board {a b : Nat} (H : Board a b) (w k n e z : Nat) :
    game answer (fun u : Pin a b => pinWidth u ≤ w) n k (initial H e z) n ↔
      H = ∅ ∨ 0 < w ∧ win k (fun _ : Fin (matchSize H) => 0) e z n := by
  classical
  constructor
  · intro hgame
    by_cases hH : H = ∅
    · exact Or.inl hH
    · right
      have hN := Finset.nonempty_iff_ne_empty.mpr hH
      have hw : 0 < w := by
        by_contra! hw
        obtain ⟨p, hp⟩ := hN
        have heq := game_indistinct (answer (a := a) (b := b)) (fun u => pinWidth u ≤ w) n
          (∅ : Board a b) {p} (fun u hu => by
            have hun := pins_of_zero_width (hu.trans hw)
            rw [answer_unpinned _ hun, answer_unpinned _ hun])
          k (initial H e z) n hgame
          ⟨Finset.empty_subset _, Nat.zero_le _, Nat.zero_le _⟩
          ⟨Finset.singleton_subset_iff.mpr hp, Nat.zero_le _, Nat.zero_le _⟩
        exact Finset.singleton_ne_empty _ heq.symm
      refine ⟨hw, ?_⟩
      obtain ⟨p, hp, hl, hr⟩ := matching_index H
      let τ (u : Pin a b) : Option (Fin (matchSize H)) :=
        if h : ∃ i, sensitive u (p i) then some h.choose else none
      have stable (u : Pin a b) (i : Fin (matchSize H)) (hi : τ u ≠ some i) :
          answer ({p i} : Board a b) u = answer ∅ u := by
        apply singleton_irrelevant u (p i).1 (p i).2
        intro hs
        have he : ∃ k, sensitive u (p k) := ⟨i, hs⟩
        have heq : he.choose = i := by
          apply hl
          have hh := sensitive_unique he.choose_spec hs
            (fun h => congrArg p (hl h)) (fun h => congrArg p (hr h))
          exact congrArg Prod.fst hh
        exact hi (by simp [τ, dif_pos he, heq])
      exact game_lower answer (fun u : Pin a b => pinWidth u ≤ w) n
        (∅ : Board a b) (fun i => {p i})
        (fun i h => Finset.singleton_ne_empty _ h.symm) τ stable k (initial H e z) n
        (fun _ => 0) e z n hgame le_rfl
        (fun p d hp hd => ⟨Finset.empty_subset _, hp, hd⟩)
        (fun i p d hpe hd => ⟨Finset.singleton_subset_iff.mpr (hp i), by simpa using hpe, hd⟩)
  · rintro (hH | ⟨hw, hwin⟩)
    · apply game_constant answer _ n ∅
      intro D p d h
      have hD := h.1
      rw [hH] at hD
      exact Finset.Subset.antisymm (Finset.empty_subset _) hD
    · by_cases hH : H = ∅
      · apply game_constant answer _ n ∅
        intro D p d h
        have hD := h.1
        rw [hH] at hD
        exact Finset.Subset.antisymm (Finset.empty_subset _) hD
      obtain ⟨site, hsite⟩ := cover_index (Finset.nonempty_iff_ne_empty.mpr hH)
      let query := fun i => onePin (site i)
      have hlegal (i : Fin (matchSize H)) : pinWidth (query i) ≤ w := by
        change pinWidth (onePin (site i)) ≤ w
        rw [onePin_width]
        exact hw
      have sep (D D' : Board a b) (hD : D ⊆ H) (hD' : D' ⊆ H)
          (he : ∀ i, answer D (query i) = answer D' (query i)) : D = D' := by
        ext ⟨i,j⟩
        by_cases hp : (i,j) ∈ H
        · rcases hsite i j hp with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hh := he t
            change answer D (onePin (site t)) = answer D' (onePin (site t)) at hh
            rw [ht] at hh
            exact onePin_left D D' i hh j
          · have hh := he t
            change answer D (onePin (site t)) = answer D' (onePin (site t)) at hh
            rw [ht] at hh
            exact onePin_right D D' j hh i
        · exact ⟨fun h => (hp (hD h)).elim, fun h => (hp (hD' h)).elim⟩
      apply game_upper answer (fun u : Pin a b => pinWidth u ≤ w) n query hlegal
        (fun D => D ⊆ H) ∅ sep k (initial H e z) n (fun _ => none) (fun _ => 0) e z hwin le_rfl
      rintro D p d ⟨hD, hp, hd⟩
      refine ⟨hD, hd, ?_⟩
      simpa [mismatch] using hp

def raw {a b : Nat} (H : Board a b) (w rounds n e z : Nat) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ (f : Fin rounds → Fin n → Transcript rounds n (Reply a b) → Option (Pin a b))
      (g : Transcript rounds n (Reply a b) → Board a b),
    (∀ i j t u, f i j t = some u → pinWidth u ≤ w) ∧
    (∀ i j (s t : Transcript rounds n (Reply a b)),
      (∀ earlier : Fin rounds, earlier < i → ∀ v, s earlier v = t earlier v) →
      f i j s = f i j t) ∧
    (∀ t, count (fun ij : Fin rounds × Fin n => (f ij.1 ij.2 t).isSome) ≤ n) ∧
    ∀ D ⊆ H, ∀ t,
      (∀ i j, f i j t = none → t i j = none) →
      count (fun ij : Fin rounds × Fin n => (t ij.1 ij.2).isSome ∧
        ∃ u, f ij.1 ij.2 t = some u ∧ t ij.1 ij.2 ≠ some (answer D u)) ≤ e →
      count (fun ij : Fin rounds × Fin n => (f ij.1 ij.2 t).isSome ∧ (t ij.1 ij.2).isNone) ≤ z →
      g t = D

lemma raw_iff_policy {a b : Nat} (H : Board a b) (w k n e z : Nat) :
    raw H w k n e z ↔
      policy answer (fun u : Pin a b => pinWidth u ≤ w) n k (initial H e z) n := by
  classical
  unfold raw policy
  constructor
  · rintro ⟨f, g, hl, ht, hb, hd⟩
    refine ⟨f, g, hl, ht, ?_, ?_⟩
    · intro t
      simpa only [count_prod, asked] using hb t
    · rintro D t ha ⟨hD, he, hz⟩
      apply hd D hD t ha
      · simpa only [count_prod, changed] using he
      · simpa only [count_prod, lost] using hz
  · rintro ⟨f, g, hl, ht, hb, hd⟩
    refine ⟨f, g, hl, ht, ?_, ?_⟩
    · intro t
      simpa only [count_prod, asked] using hb t
    · intro D hD t ha he hz
      apply hd D t ha
      refine ⟨hD, ?_, ?_⟩
      · simpa only [count_prod, changed] using he
      · simpa only [count_prod, lost] using hz

end

end PEqualNP.Outside.L_lib_2113

theorem PEqualNP.Outside.L_lib_2113 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a b w rounds n e z : Nat,
let L := Fin a
let R := Fin b
let Board := Finset (L × R)
let Site := Sum L R
let Mask := Finset Site
let Pin := Site → Option Bool
let Reply := Option (Mask × Mask)
let ans := fun (D : Board) (u : Pin) =>
  let fam := (Finset.univ : Finset Mask).filter (fun W =>
    (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
    ∀ i j, (i,j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W)
  if fam.Nonempty then some (
    (Finset.univ : Mask).filter (fun v => ∀ W ∈ fam, v ∈ W),
    (Finset.univ : Mask).filter (fun v => ∃ W ∈ fam, v ∈ W))
  else (none : Reply)
let width := fun u : Pin => ((Finset.univ : Mask).filter (fun v => (u v).isSome)).card
∀ H : Board,
let m := H.powerset.sup (fun s =>
  if (s.image Prod.fst).card = s.card ∧ (s.image Prod.snd).card = s.card then s.card else 0)
let Rnd := Fin rounds
let Slot := Fin n
let T := Rnd → Slot → Option Reply
let solve := ∃ (f : Rnd → Slot → T → Option Pin) (g : T → Board),
  (∀ i j t u, f i j t = some u → width u ≤ w) ∧
  (∀ i j (s t : T), (∀ earlier : Rnd, earlier < i → ∀ v, s earlier v = t earlier v) → f i j s = f i j t) ∧
  (∀ t : T, ((Finset.univ : Finset (Rnd × Slot)).filter
    (fun ij => (f ij.1 ij.2 t).isSome)).card ≤ n) ∧
  ∀ D ⊆ H, ∀ t : T,
    (∀ i j, f i j t = none → t i j = none) →
    ((Finset.univ : Finset (Rnd × Slot)).filter (fun ij => (t ij.1 ij.2).isSome ∧
      ∃ u, f ij.1 ij.2 t = some u ∧ t ij.1 ij.2 ≠ some (ans D u))).card ≤ e →
    ((Finset.univ : Finset (Rnd × Slot)).filter
      (fun ij => (f ij.1 ij.2 t).isSome ∧ (t ij.1 ij.2).isNone)).card ≤ z →
    g t = D
let I := Fin m
let win : Nat → (I → Nat) → Nat → Nat → Nat → Prop :=
  Nat.rec (motive := fun _ => (I → Nat) → Nat → Nat → Nat → Prop)
    (fun g E _ _ => ∀ i, E < g i)
    (fun _ prev g E Z cap => ∃ r : I → Nat, Finset.univ.sum r ≤ cap ∧
      ∀ l v : I → Nat, (∀ i, l i ≤ r i ∧ v i ≤ r i-l i ∧ 2*v i ≤ g i+(r i-l i)) →
      Finset.univ.sum l ≤ Z → Finset.univ.sum v ≤ E →
      prev (fun i => g i+(r i-l i)-2*v i) (E-Finset.univ.sum v)
        (Z-Finset.univ.sum l) (cap-Finset.univ.sum r))
solve ↔ H = ∅ ∨ 0 < w ∧ win rounds (fun _ => 0) e z n := by
  dsimp only
  intro a b w rounds n e z H
  change PEqualNP.Outside.L_lib_2113.raw H w rounds n e z ↔
    H = ∅ ∨ 0 < w ∧ PEqualNP.Outside.L_lib_2113.win rounds
      (fun _ : Fin (PEqualNP.Outside.L_lib_2113.matchSize H) => 0) e z n
  rw [PEqualNP.Outside.L_lib_2113.raw_iff_policy, ← PEqualNP.Outside.L_lib_2113.game_iff_policy]
  exact PEqualNP.Outside.L_lib_2113.game_board H w rounds n e z
