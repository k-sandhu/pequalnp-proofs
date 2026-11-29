import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1552

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) := gs.foldl step w

def good (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def back (n : Nat) (gs : List Gate) : Prop :=
  ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨.or, []⟩).inputs, i < n + j

def inv (g : Gate) : Bool := @decide (g.op = .not) (lineDegreeGateOpDecEq _ _)

@[simp] theorem inv_true (g : Gate) : inv g = true ↔ g.op = .not := by
  letI : Decidable (g.op = .not) := lineDegreeGateOpDecEq _ _
  exact ⟨of_decide_eq_true, decide_eq_true⟩

def branch (b : Bool) (g : Gate) : Bool :=
  match g.op with
  | .and => b && (g.inputs.length == 2)
  | .or => (!b) && (g.inputs.length == 2)
  | _ => false

theorem len_run (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih =>
    change ((List.foldl step w (gs ++ [g]))).length = _
    rw [List.foldl_append]
    change (step (run gs w) g).length = _
    simp [step, ih, Nat.add_assoc]

theorem run_snoc (gs : List Gate) (w : List Bool) (g : Gate) :
    run (gs ++ [g]) w = step (run gs w) g := by
  simp [run, List.foldl_append]

theorem read_old (w : List Bool) (v : Bool) {i : Nat} (hi : i < w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem read_new (w : List Bool) (v : Bool) :
    (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem back_snoc {n : Nat} {gs : List Gate} {g : Gate} :
    back n (gs ++ [g]) ↔ back n gs ∧ ∀ i ∈ g.inputs, i < n + gs.length := by
  have left (j : Nat) (hj : j < gs.length) :
      (gs ++ [g]).getD j ⟨.or, []⟩ = gs.getD j ⟨.or, []⟩ := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  have right : (gs ++ [g]).getD gs.length ⟨.or, []⟩ = g := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj i hi
      apply h j (by simp; omega) i
      simpa only [left j hj] using hi
    · intro i hi
      apply h gs.length (by simp) i
      simpa only [right] using hi
  · rintro ⟨h, hg⟩ j hj i hi
    by_cases hlt : j < gs.length
    · exact h j hlt i (by simpa only [left j hlt] using hi)
    · have he : j = gs.length := by simp at hj; omega
      subst j
      exact hg i (by simpa only [right] using hi)

def bin (op : GateOp) (i j : Nat) : Gate := ⟨op, [i,j]⟩

theorem step_and (w : List Bool) (i j : Nat) :
    step w (bin .and i j) = w ++ [w.getD i false && w.getD j false] := by
  simp [step, bin, GateOp.eval]

theorem step_or (w : List Bool) (i j : Nat) :
    step w (bin .or i j) = w ++ [w.getD i false || w.getD j false] := by
  simp [step, bin, GateOp.eval]

def aTap (n k : Nat) := if k = 0 then n else n + (3*k-1)

def oTap (n k : Nat) := n + 3*k

/- Each new pair contributes one product and one gate to each running tap. -/
def build (m : Nat) : Nat → List Gate
  | 0 => [bin .and 0 m]
  | k+1 =>
    let n := 2*m+2
    let r := n + 3*k+1
    ((build m k ++ [bin .and (k+1) (m+k+1)]) ++
      [bin .and (aTap n k) r]) ++ [bin .or (oTap n k) r]

theorem len_build (m k : Nat) : (build m k).length = 3*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [build, ih]; omega

theorem tap_bounds (n k : Nat) :
    n ≤ aTap n k ∧ aTap n k < n + (3*k+1) ∧
    n ≤ oTap n k ∧ oTap n k < n + (3*k+1) := by
  unfold aTap oTap
  split <;> omega

theorem build_props {m k : Nat} (hk : k < m) :
    (∀ g ∈ build m k, good g ∧ g.op ≠ .not) ∧ back (2*m+2) (build m k) := by
  induction k with
  | zero =>
    simp [build, good, bin, back]
    omega
  | succ k ih =>
    obtain ⟨hg, hb⟩ := ih (by omega)
    have ht := tap_bounds (2*m+2) k
    constructor
    · intro g h
      simp only [build, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((h | rfl) | rfl) | rfl
      · exact hg g h
      all_goals simp [good, bin]
    · change back (2*m+2) (((build m k ++ [_]) ++ [_]) ++ [_])
      simp only [back_snoc, len_build, List.length_append, List.length_singleton, bin,
        List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨⟨⟨hb, ?_⟩, ?_⟩, ?_⟩ <;> rintro i (rfl | rfl) <;> omega

theorem build_eval {m k : Nat} (hk : k < m) (w : List Bool)
    (hw : w.length = 2*m+2) :
    ((run (build m k) w).getD (aTap (2*m+2) k) false = true ↔
      ∀ i ≤ k, w.getD i false = true ∧ w.getD (m+i) false = true) ∧
    ((run (build m k) w).getD (oTap (2*m+2) k) false = true ↔
      ∃ i ≤ k, w.getD i false = true ∧ w.getD (m+i) false = true) := by
  induction k with
  | zero =>
    simp [build, run, aTap, oTap, step_and, ← hw, read_new]
  | succ k ih =>
    obtain ⟨ha, ho⟩ := ih (by omega)
    let v := run (build m k) w
    let r := (2*m+2) + 3*k+1
    have hv : v.length = r := by simp [v, r, len_run, len_build, hw, Nat.add_assoc]
    let a := aTap (2*m+2) k
    let o := oTap (2*m+2) k
    have hal : a < v.length := by have h := tap_bounds (2*m+2) k; dsimp [a]; omega
    have hol : o < v.length := by have h := tap_bounds (2*m+2) k; dsimp [o]; omega
    have hr : (2*m+2) + (3*(k+1)-1) = r+1 := by dsimp [r]; omega
    have hs : (2*m+2) + 3*(k+1) = r+2 := by dsimp [r]; omega
    have hread (i : Nat) (hi : i < w.length) :
        v.getD i false = w.getD i false := by
      dsimp [v]
      clear ih ha ho hv hal hol
      induction (build m k) using List.reverseRecOn with
      | nil => rfl
      | append_singleton gs g ih =>
        rw [run_snoc, step, read_old _ _ (by rw [len_run]; omega), ih]
    let t := w.getD (k+1) false && w.getD (m+k+1) false
    have hstep : step v (bin .and (k+1) (m+k+1)) = v ++ [t] := by
      rw [step_and, hread _ (by omega), hread _ (by omega)]
    have hn : (v ++ [t]).length = r+1 := by simp [hv]
    let va := v.getD a false && t
    have hva : step (v ++ [t]) (bin .and a r) = (v ++ [t]) ++ [va] := by
      rw [step_and, read_old _ _ hal, ← hv, read_new]
    have hn' : ((v ++ [t]) ++ [va]).length = r+2 := by simp [hn]; omega
    have hvo : step ((v ++ [t]) ++ [va]) (bin .or o r) =
        ((v ++ [t]) ++ [va]) ++ [v.getD o false || t] := by
      rw [step_or, read_old _ _ (by omega), read_old _ _ hol,
        read_old _ _ (by omega), ← hv, read_new]
    have he : run (build m (k+1)) w = ((v ++ [t]) ++ [va]) ++ [v.getD o false || t] := by
      change run (((build m k ++ [_]) ++ [_]) ++ [_]) w = _
      rw [run_snoc, run_snoc, run_snoc]
      change step (step (step v (bin .and (k+1) (m+k+1))) (bin .and a r)) (bin .or o r) = _
      rw [hstep, hva, hvo]
    rw [he, oTap, hs, ← hn', read_new]
    have ha' : aTap (2*m+2) (k+1) = r+1 := by simp [aTap, hr]
    rw [ha', read_old _ _ (by omega), ← hn, read_new]
    change (v.getD a false = true ↔ _) at ha
    change (v.getD o false = true ↔ _) at ho
    dsimp [va, t]
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, ha, ho]
    constructor
    · constructor
      · rintro ⟨h, hlast⟩ i hi
        by_cases hle : i ≤ k
        · exact h i hle
        · obtain rfl : i = k+1 := by omega
          exact hlast
      · intro h
        exact ⟨fun i hi => h i (by omega), h (k+1) (by omega)⟩
    · constructor
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, by omega, h⟩
        · exact ⟨k+1, by omega, h⟩
      · rintro ⟨i, hi, h⟩
        by_cases hle : i ≤ k
        · exact Or.inl ⟨i, hle, h⟩
        · obtain rfl : i = k+1 := by omega
          exact Or.inr h

def input {m : Nat} (x y : Fin m → Bool) : List Bool :=
  List.ofFn x ++ List.ofFn y ++ [false,true]

theorem len_input {m : Nat} (x y : Fin m → Bool) : (input x y).length = 2*m+2 := by
  simp [input]; omega

theorem read_x {m : Nat} (x y : Fin m → Bool) (i : Fin m) :
    (input x y).getD i.val false = x i := by
  simp [input, List.getD_eq_getElem?_getD, List.getElem?_append_left, i.isLt]

theorem read_y {m : Nat} (x y : Fin m → Bool) (i : Fin m) :
    (input x y).getD (m+i.val) false = y i := by
  have h : m + i.val < m + m := by have := i.isLt; omega
  simp [input, List.getD_eq_getElem?_getD, List.getElem?_append_left, h,
    List.getElem?_append_right, i.isLt]


def value (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

def strong (b : Bool) (g : Gate) : Bool :=
  match g.op with
  | .and => b
  | .or => !b
  | _ => false

theorem branch_strong (b : Bool) (g : Gate) :
    branch b g = (strong b g && (g.inputs.length == 2)) := by
  cases h : g.op <;> simp [branch, strong, h]

theorem value_all (b : Bool) (g : Gate) (w : List Bool) (h : strong b g = true) :
    value w g = b ↔ ∀ i ∈ g.inputs, w.getD i false = b := by
  cases b <;> cases hg : g.op <;> simp_all [strong, value, GateOp.eval]

theorem value_any (b : Bool) (g : Gate) (w : List Bool)
    (hg : g.op = .and ∨ g.op = .or) (h : strong b g = false) :
    value w g = b ↔ ∃ i ∈ g.inputs, w.getD i false = b := by
  cases b <;> rcases hg with hg | hg <;> simp_all [strong, value, GateOp.eval]

def toward (b : Bool) (w v : List Bool) : Prop :=
  ∀ i, v.getD i false = b → w.getD i false = b

theorem value_toward (b : Bool) (g : Gate) (w v : List Bool)
    (hg : g.op = .and ∨ g.op = .or) (ht : toward b w v) :
    value v g = b → value w g = b := by
  cases hs : strong b g
  · rw [value_any b g v hg hs, value_any b g w hg hs]
    rintro ⟨i, hi, hv⟩
    exact ⟨i, hi, ht i hv⟩
  · rw [value_all b g v hs, value_all b g w hs]
    exact fun h i hi => ht i (h i hi)

theorem run_toward (b : Bool) (gs : List Gate) (w v : List Bool)
    (hl : w.length = v.length) (ht : toward b w v)
    (hg : ∀ g ∈ gs, good g) (hn : (gs.filter inv).length = 0) :
    toward b (run gs w) (run gs v) := by
  induction gs using List.reverseRecOn with
  | nil => exact ht
  | append_singleton gs g ih =>
    have hn' : (gs.filter inv).length = 0 := by
      simp only [List.filter_append, List.length_append] at hn
      omega
    have hnot : g.op ≠ .not := by
      intro he
      have hh := (inv_true g).2 he
      simp [List.filter_append, hh] at hn
    have hg' := (hg g (by simp)).1
    have hop : g.op = .and ∨ g.op = .or := by tauto
    have hprev := ih (fun gg hgg => hg gg (List.mem_append_left _ hgg)) hn'
    have he : (run gs w).length = (run gs v).length := by simp [len_run, hl]
    rw [run_snoc, run_snoc]
    intro i hi
    change ((run gs v) ++ [value (run gs v) g]).getD i false = b at hi
    change ((run gs w) ++ [value (run gs w) g]).getD i false = b
    rcases lt_trichotomy i (run gs w).length with h | h | h
    · rw [read_old _ _ h]
      exact hprev i ((read_old _ _ (he ▸ h)) ▸ hi)
    · subst i
      rw [read_new]
      rw [he, read_new] at hi
      exact value_toward b g _ _ hop hprev hi
    · have h₁ : ((run gs w) ++ [value (run gs w) g]).length ≤ i := by simp; omega
      have h₂ : ((run gs v) ++ [value (run gs v) g]).length ≤ i := by simp; omega
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none h₁,
        List.getElem?_eq_none h₂] using hi

theorem value_inv (b : Bool) (g : Gate) (w v : List Bool)
    (hg : g.op = .not) (ht : toward b w v) (hb : value w g = b) :
    value v g = b := by
  rcases hi : g.inputs with _ | ⟨i, is⟩
  · simpa [value, hg, hi, GateOp.eval] using hb
  · have he : value v g = !(v.getD i false) := by simp [value, hg, hi, GateOp.eval]
    have he' : value w g = !(w.getD i false) := by simp [value, hg, hi, GateOp.eval]
    rw [he'] at hb
    rw [he]
    cases h : v.getD i false <;> cases b <;> simp_all
    all_goals have hh := ht i h; simp_all

theorem operands {α : Type} (b : Bool) (g : Gate) (w : List Bool) (f : α → List Bool)
    (hg : good g) (hw : value w g = b)
    (hn : g.op = .not → ∀ a, value (f a) g = b) :
    ∃ T : Finset Nat, (∀ i ∈ T, i ∈ g.inputs ∧ w.getD i false = b) ∧
      (∀ a, value (f a) g ≠ b → ∃ i ∈ T, (f a).getD i false ≠ b) ∧
      T.card ≤ 1 + (if branch b g then 1 else 0) := by
  classical
  have hop : (g.op = .and ∨ g.op = .or) ∨ g.op = .not := by
    have h := hg.1
    tauto
  rcases hop with hnon | hop
  · cases hs : strong b g
    · obtain ⟨i, hi, hv⟩ := (value_any b g w hnon hs).mp hw
      refine ⟨{i}, ?_, ?_, by simp [branch_strong, hs]⟩
      · simpa using And.intro hi hv
      · intro a ha
        refine ⟨i, by simp, fun h => ha ?_⟩
        exact (value_any b g _ hnon hs).mpr ⟨i, hi, h⟩
    · refine ⟨g.inputs.toFinset, ?_, ?_, ?_⟩
      · intro i hi
        have h : i ∈ g.inputs := by simpa using hi
        exact ⟨h, (value_all b g w hs).mp hw i h⟩
      · intro a ha
        by_contra! h
        apply ha
        exact (value_all b g _ hs).mpr (fun i hi => h i (by simpa using hi))
      · have hle := List.toFinset_card_le g.inputs
        rw [branch_strong, hs]
        by_cases he : g.inputs.length = 2
        · simpa [he] using hle
        · have hm := hg.2
          simp [he]
          omega
  · exact ⟨∅, by simp, fun a h => (h (hn hop a)).elim, by simp [branch, hop]⟩


/- Each test assignment differs from the baseline on some selected wire.
   All selected wires have the same baseline value. -/
def frontier {α : Type} (b : Bool) (w : List Bool) (f : α → List Bool)
    (S : Finset Nat) : Prop :=
  (∀ i ∈ S, i < w.length ∧ w.getD i false = b) ∧
  ∀ a, ∃ i ∈ S, (f a).getD i false ≠ b

theorem frontier_step {α : Type} (b : Bool) (g : Gate) (w : List Bool)
    (f : α → List Bool) (S : Finset Nat)
    (hlen : ∀ a, (f a).length = w.length)
    (hback : ∀ i ∈ g.inputs, i < w.length)
    (hg : good g) (hn : g.op = .not → value w g = b → ∀ a, value (f a) g = b)
    (hS : frontier b (step w g) (fun a => step (f a) g) S) :
    ∃ R, frontier b w f R ∧ R.card ≤ S.card + (if branch b g then 1 else 0) := by
  classical
  let j := w.length
  have old (i : Nat) (hi : i ∈ S.erase j) : i < w.length := by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
    have hp := (hS.1 i hm).1
    change i < (w ++ [value w g]).length at hp
    dsimp [j] at hne
    simp at hp
    omega
  have base (i : Nat) (hi : i ∈ S.erase j) : w.getD i false = b := by
    have hh := (hS.1 i (Finset.mem_of_mem_erase hi)).2
    change (w ++ [value w g]).getD i false = b at hh
    rwa [read_old _ _ (old i hi)] at hh
  have test (a : α) (i : Nat) (hi : i ∈ S.erase j)
      (he : (step (f a) g).getD i false ≠ b) : (f a).getD i false ≠ b := by
    change (f a ++ [value (f a) g]).getD i false ≠ b at he
    rwa [read_old _ _ (by rw [hlen a]; exact old i hi)] at he
  by_cases hj : j ∈ S
  · have hv := (hS.1 j hj).2
    change (w ++ [value w g]).getD w.length false = b at hv
    rw [read_new] at hv
    obtain ⟨T, hT, hhit, hcard⟩ := operands b g w f hg hv (fun h => hn h hv)
    refine ⟨S.erase j ∪ T, ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact ⟨old i hi, base i hi⟩
      · exact ⟨hback i (hT i hi).1, (hT i hi).2⟩
    · intro a
      obtain ⟨i, hi, he⟩ := hS.2 a
      by_cases heq : i = j
      · subst i
        change (f a ++ [value (f a) g]).getD w.length false ≠ b at he
        rw [← hlen a, read_new] at he
        obtain ⟨k, hk, hne⟩ := hhit a he
        exact ⟨k, Finset.mem_union_right _ hk, hne⟩
      · have hh := Finset.mem_erase.mpr ⟨heq, hi⟩
        exact ⟨i, Finset.mem_union_left _ hh, test a i hh he⟩
    · have hh := Finset.card_union_le (S.erase j) T
      have he := Finset.card_erase_add_one hj
      omega
  · refine ⟨S.erase j, ⟨fun i hi => ⟨old i hi, base i hi⟩, ?_⟩, ?_⟩
    · intro a
      obtain ⟨i, hi, he⟩ := hS.2 a
      have hmem : i ∈ S.erase j := Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hi), hi⟩
      exact ⟨i, hmem, test a i hmem he⟩
    · have := Finset.card_le_card (Finset.erase_subset j S)
      omega

/- Run the selection backwards. Only a binary gate in the branching direction
   can increase the number selected. A selected inverter has the same value
   on every test assignment because its preceding gates preserve the order. -/
theorem charge {α : Type} (b : Bool) (gs : List Gate) (w : List Bool)
    (f : α → List Bool) (S : Finset Nat)
    (hlen : ∀ a, (f a).length = w.length)
    (ht : ∀ a, toward b w (f a)) (hback : back w.length gs)
    (hg : ∀ g ∈ gs, good g) (hn : (gs.filter inv).length ≤ 1)
    (hS : frontier b (run gs w) (fun a => run gs (f a)) S) :
    ∃ R, frontier b w f R ∧ R.card ≤ S.card + (gs.filter (branch b)).length := by
  induction gs using List.reverseRecOn generalizing S with
  | nil => exact ⟨S, hS, by simp⟩
  | append_singleton gs g ih =>
    obtain ⟨hb, hi⟩ := back_snoc.mp hback
    have hg' : ∀ gg ∈ gs, good gg :=
      fun gg hh => hg gg (List.mem_append_left _ hh)
    have hn' : (gs.filter inv).length ≤ 1 := by
      simp only [List.filter_append, List.length_append] at hn
      omega
    have hconst (hh : g.op = .not) (hv : value (run gs w) g = b) (a : α) :
        value (run gs (f a)) g = b := by
      have hzero : (gs.filter inv).length = 0 := by
        have hh' := (inv_true g).2 hh
        simp only [List.filter_append, List.length_append] at hn
        have hglen : ([g].filter inv).length = 1 := by simp [hh']
        rw [hglen] at hn
        omega
      exact value_inv b g _ _ hh (run_toward b gs w (f a) (hlen a).symm (ht a) hg' hzero) hv
    simp only [run_snoc] at hS
    obtain ⟨T, hT, hcard⟩ := frontier_step b g (run gs w) (fun a => run gs (f a)) S
      (by intro a; simp [len_run, hlen]) (by simpa only [len_run] using hi)
      (hg g (by simp)) hconst hS
    obtain ⟨R, hR, hle⟩ := ih T hb hg' hn' hT
    refine ⟨R, hR, ?_⟩
    simp only [List.filter_append, List.length_append]
    cases he : branch b g <;> simp [he] at hcard ⊢ <;> omega

theorem tap_charge {α : Type} (b : Bool) (gs : List Gate) (w : List Bool)
    (f : α → List Bool) (j : Nat)
    (hlen : ∀ a, (f a).length = w.length)
    (ht : ∀ a, toward b w (f a)) (hback : back w.length gs)
    (hg : ∀ g ∈ gs, good g) (hn : (gs.filter inv).length ≤ 1)
    (hj : j < w.length + gs.length) (hv : (run gs w).getD j false = b)
    (hf : ∀ a, (run gs (f a)).getD j false ≠ b) :
    ∃ R, frontier b w f R ∧ R.card ≤ 1 + (gs.filter (branch b)).length := by
  have hS : frontier b (run gs w) (fun a => run gs (f a)) {j} := by
    constructor
    · simpa [len_run] using And.intro hj hv
    · intro a
      exact ⟨j, by simp, hf a⟩
  simpa using charge b gs w f {j} hlen ht hback hg hn hS


theorem tail_eq {m : Nat} (x y x' y' : Fin m → Bool) {i : Nat} (hi : 2*m ≤ i) :
    (input x y).getD i false = (input x' y').getD i false := by
  have h : m+m ≤ i := by omega
  simp only [input, ← List.append_assoc, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simpa using h), List.getElem?_append_right (by simpa using h)]
  simp

theorem input_diff {m : Nat} (x y x' y' : Fin m → Bool) (i : Nat)
    (h : (input x y).getD i false ≠ (input x' y').getD i false) :
    (∃ j : Fin m, i = j.val ∧ x j ≠ x' j) ∨
    (∃ j : Fin m, i = m+j.val ∧ y j ≠ y' j) := by
  by_cases hi : i < m
  · let j : Fin m := ⟨i,hi⟩
    exact Or.inl ⟨j, rfl, by simpa only [← read_x x y j, ← read_x x' y' j] using h⟩
  · by_cases hj : i < 2*m
    · let j : Fin m := ⟨i-m, by omega⟩
      have he : i = m+j.val := by dsimp [j]; omega
      refine Or.inr ⟨j, he, ?_⟩
      rw [he, read_y, read_y] at h
      exact h
    · exact (h (tail_eq x y x' y' (by omega))).elim

theorem toward_input {m : Nat} (b : Bool) (x y : Fin m → Bool) :
    toward b (input (fun _ : Fin m => b) (fun _ => b)) (input x y) := by
  intro i h
  by_contra hne
  obtain h'' | h'' := input_diff _ _ _ _ i (fun he => hne (he.trans h))
  · obtain ⟨j, rfl, _⟩ := h''
    exact hne (read_x _ _ j)
  · obtain ⟨j, rfl, _⟩ := h''
    exact hne (read_y _ _ j)

def flipAt {m : Nat} (b : Bool) (i j : Fin m) := if j = i then !b else b

def aInput {m : Nat} : Fin m ⊕ Fin m → List Bool
  | .inl i => input (flipAt true i) (fun _ => true)
  | .inr i => input (fun _ => true) (flipAt true i)

def oInput {m : Nat} (i : Fin m) := input (flipAt false i) (flipAt false i)

theorem and_leaves {m : Nat} (R : Finset Nat)
    (hR : frontier true (input (fun _ : Fin m => true) (fun _ => true)) (aInput (m := m)) R) :
    2*m ≤ R.card := by
  have hx (j : Fin m) : j.val ∈ R := by
    obtain ⟨i, hi, hd⟩ := hR.2 (Sum.inl j)
    have hd' : (aInput (Sum.inl j)).getD i false ≠
        (input (fun _ : Fin m => true) (fun _ => true)).getD i false := by
      rw [(hR.1 i hi).2]
      exact hd
    obtain ⟨k, he, hn⟩ | ⟨k, he, hn⟩ := input_diff (flipAt true j) (fun _ => true) _ _ i hd'
    · have hk : k = j := by
        by_contra hh
        exact hn (by simp [flipAt, hh])
      simpa [he, hk] using hi
    · exact (hn rfl).elim
  have hy (j : Fin m) : m+j.val ∈ R := by
    obtain ⟨i, hi, hd⟩ := hR.2 (Sum.inr j)
    have hd' : (aInput (Sum.inr j)).getD i false ≠
        (input (fun _ : Fin m => true) (fun _ => true)).getD i false := by
      rw [(hR.1 i hi).2]
      exact hd
    obtain ⟨k, he, hn⟩ | ⟨k, he, hn⟩ := input_diff (fun _ => true) (flipAt true j) _ _ i hd'
    · exact (hn rfl).elim
    · have hk : k = j := by
        by_contra hh
        exact hn (by simp [flipAt, hh])
      simpa [he, hk] using hi
  rw [← Finset.card_range (2*m)]
  apply Finset.card_le_card
  intro i hi
  have hh := Finset.mem_range.mp hi
  by_cases h : i < m
  · exact hx ⟨i,h⟩
  · have h' := hy ⟨i-m, by omega⟩
    dsimp at h'
    rwa [show m+(i-m)=i by omega] at h'

theorem or_leaves {m : Nat} (R : Finset Nat)
    (hR : frontier false (input (fun _ : Fin m => false) (fun _ => false)) (oInput (m := m)) R) :
    m ≤ R.card := by
  calc
    m = (Finset.range m).card := by simp
    _ ≤ (R.image (fun i => i % m)).card := by
      apply Finset.card_le_card
      intro j hj
      let k : Fin m := ⟨j, Finset.mem_range.mp hj⟩
      obtain ⟨i, hi, hd⟩ := hR.2 k
      have hd' : (oInput k).getD i false ≠
          (input (fun _ : Fin m => false) (fun _ => false)).getD i false := by
        rw [(hR.1 i hi).2]
        exact hd
      refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
      obtain ⟨l, he, hn⟩ | ⟨l, he, hn⟩ := input_diff (flipAt false k) (flipAt false k) _ _ i hd'
      · have hl : l = k := by
          by_contra hh
          exact hn (by simp [flipAt, hh])
        rw [he, hl, Nat.mod_eq_of_lt k.isLt]
      · have hl : l = k := by
          by_contra hh
          exact hn (by simp [flipAt, hh])
        rw [he, hl, Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]
    _ ≤ R.card := Finset.card_image_le

theorem counts (gs : List Gate) :
    (gs.filter (branch true)).length + (gs.filter (branch false)).length +
      (gs.filter inv).length ≤ gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    cases hg : g.op <;> simp [List.filter_cons, branch, inv, hg] <;>
      (try split) <;> (try simp_all) <;> omega

theorem good_iff (g : Gate) :
    good g ↔ g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2 := by simp [good]

end PEqualNP.Outside.L_lib_1552

open PEqualNP.Outside.L_lib_1552
open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_lib_1552 : ∀ m : Nat, 2 ≤ m →
  let realizes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*m+2) C ∧
    ∃ p q : Fin (2*m+2+C.size), ∀ x y : Fin m → Bool,
      let z := C.wires (List.ofFn x ++ List.ofFn y ++ [false,true])
      z.getD p.val false = decide (∀ i, x i = true ∧ y i = true) ∧
      z.getD q.val false = decide (∃ i, x i = true ∧ y i = true)
  let nAnd := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => match g.op with
      | .and => g.inputs.length == 2
      | _ => false)).length
  let nOr := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => match g.op with
      | .or => g.inputs.length == 2
      | _ => false)).length
  (∃ C, realizes C ∧ PEqualNP.NotBracket.notCount C = 0 ∧ C.size = 3*m-2) ∧
  ∀ C, realizes C → PEqualNP.NotBracket.notCount C ≤ 1 →
    2*m-1 ≤ nAnd C ∧ m-1 ≤ nOr C ∧
    3*m-2 + PEqualNP.NotBracket.notCount C ≤ C.size := by
  classical
  intro m hm
  dsimp only
  have hgconv (C : Circuit) : PEqualNP.MetaComplexity.FanInTwo C ↔ ∀ g ∈ C.gates, good g := by
    simp only [PEqualNP.MetaComplexity.FanInTwo, good_iff]
  have hrun (C : Circuit) (w : List Bool) : C.wires w = run C.gates w := rfl
  constructor
  · let k := m-1
    have hk : k < m := by dsimp [k]; omega
    let n := 2*m+2
    let C : Circuit := ⟨build m k, aTap n k⟩
    have hsize : C.size = 3*k+1 := len_build m k
    obtain ⟨hg, hb⟩ := build_props hk
    have ht := tap_bounds n k
    refine ⟨C, ⟨(hgconv C).2 (fun g h => (hg g h).1), hb, ?_⟩, ?_, by dsimp [k] at hsize; omega⟩
    · refine ⟨⟨aTap n k, by change aTap n k < n + C.size; rw [hsize]; exact ht.2.1⟩,
        ⟨oTap n k, by change oTap n k < n + C.size; rw [hsize]; exact ht.2.2.2⟩, ?_⟩
      intro x y
      let w := input x y
      change (C.wires w).getD (aTap n k) false = _ ∧ (C.wires w).getD (oTap n k) false = _
      rw [hrun]
      obtain ⟨ha, ho⟩ := build_eval hk w (len_input x y)
      have hpair (i : Nat) (hi : i ≤ k) :
          (w.getD i false = true ∧ w.getD (m+i) false = true) ↔
            x ⟨i, by omega⟩ = true ∧ y ⟨i, by omega⟩ = true := by
        rw [show w.getD i false = x ⟨i, by omega⟩ from read_x x y ⟨i, by omega⟩,
          show w.getD (m+i) false = y ⟨i, by omega⟩ from read_y x y ⟨i, by omega⟩]
      have hall : (∀ i ≤ k, w.getD i false = true ∧ w.getD (m+i) false = true) ↔
          ∀ i, x i = true ∧ y i = true := by
        constructor
        · intro h i
          exact (hpair i.val (by have := i.isLt; dsimp [k]; omega)).mp (h i.val (by have := i.isLt; dsimp [k]; omega))
        · intro h i hi
          exact (hpair i hi).mpr (h ⟨i, by omega⟩)
      have hany : (∃ i ≤ k, w.getD i false = true ∧ w.getD (m+i) false = true) ↔
          ∃ i, x i = true ∧ y i = true := by
        constructor
        · rintro ⟨i, hi, h⟩
          exact ⟨⟨i, by omega⟩, (hpair i hi).mp h⟩
        · rintro ⟨i, h⟩
          have hi : i.val ≤ k := by have := i.isLt; dsimp [k]; omega
          exact ⟨i.val, hi, (hpair i.val hi).mpr h⟩
      change (run (build m k) w).getD (aTap n k) false = _ ∧
        (run (build m k) w).getD (oTap n k) false = _
      exact ⟨by cases h : (run (build m k) w).getD (aTap n k) false <;> simp_all [n],
        by cases h : (run (build m k) w).getD (oTap n k) false <;> simp_all [n]⟩
    · change ((build m k).filter inv).length = 0
      have hnil : (build m k).filter inv = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro g h
        exact (hg g h).2 ∘ (inv_true g).mp
      rw [hnil]; rfl
  · intro C hC hn
    obtain ⟨hg, hb, p, q, h⟩ := hC
    have hg' := (hgconv C).mp hg
    change (C.gates.filter inv).length ≤ 1 at hn
    have evalA (x y : Fin m → Bool) :=
      (h x y).1
    have evalO (x y : Fin m → Bool) :=
      (h x y).2
    change ∀ x y : Fin m → Bool, (C.wires (input x y)).getD p.val false = _ at evalA
    change ∀ x y : Fin m → Bool, (C.wires (input x y)).getD q.val false = _ at evalO
    simp only [hrun] at evalA evalO
    have ha0 : (run C.gates (input (fun _ : Fin m => true) (fun _ => true))).getD p.val false = true := by
      rw [evalA]; simp
    have ho0 : (run C.gates (input (fun _ : Fin m => false) (fun _ => false))).getD q.val false = false := by
      rw [evalO]; simp
    have ha1 (j : Fin m ⊕ Fin m) : (run C.gates (aInput j)).getD p.val false ≠ true := by
      cases j with
      | inl i =>
        rw [aInput, evalA]
        intro hh
        have hfalse := ((of_decide_eq_true hh) i).1
        simp [flipAt] at hfalse
      | inr i =>
        rw [aInput, evalA]
        intro hh
        have hfalse := ((of_decide_eq_true hh) i).2
        simp [flipAt] at hfalse
    have ho1 (i : Fin m) : (run C.gates (oInput i)).getD q.val false ≠ false := by
      rw [oInput, evalO]
      have htrue : decide (∃ j, flipAt false i j = true ∧ flipAt false i j = true) = true :=
        decide_eq_true ⟨i, by simp [flipAt]⟩
      intro he
      exact Bool.noConfusion (htrue.symm.trans he)
    obtain ⟨A, hA, hAc⟩ := tap_charge true C.gates _ aInput p.val
      (by intro j; cases j <;> simp [aInput, len_input])
      (by intro j; cases j <;> exact toward_input true _ _)
      (by rw [len_input]; exact hb) hg' hn (by rw [len_input]; exact p.isLt) ha0 ha1
    obtain ⟨O, hO, hOc⟩ := tap_charge false C.gates _ oInput q.val
      (by intro j; simp [oInput, len_input])
      (fun j => toward_input false _ _)
      (by rw [len_input]; exact hb) hg' hn (by rw [len_input]; exact q.isLt) ho0 ho1
    have hAl := and_leaves A hA
    have hOl := or_leaves O hO
    have htotal := counts C.gates
    have hba : branch true = (fun g : Gate => match g.op with
      | .and => g.inputs.length == 2
      | _ => false) := by
      funext g
      cases he : g.op <;> simp [branch, he]
    have hbo : branch false = (fun g : Gate => match g.op with
      | .or => g.inputs.length == 2
      | _ => false) := by
      funext g
      cases he : g.op <;> simp [branch, he]
    rw [← hba, ← hbo]
    change 2*m-1 ≤ (C.gates.filter (branch true)).length ∧
      m-1 ≤ (C.gates.filter (branch false)).length ∧
      3*m-2 + (C.gates.filter inv).length ≤ C.gates.length
    omega

