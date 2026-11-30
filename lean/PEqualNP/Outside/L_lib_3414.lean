import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3414

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl step w

private lemma run_append (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by
  simp only [run, List.foldl_append]

private lemma run_length (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (step w g)).length = w.length + (g :: gs).length
    rw [ih]
    simp only [step, List.length_append, List.length_nil, List.length_cons]
    omega

private lemma read_before {α : Type} (xs ys : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hi]

private lemma read_past {α : Type} (xs : List α) (d : α) {i : Nat}
    (hi : xs.length ≤ i) : xs.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

private lemma read_last {α : Type} (xs : List α) (a d : α) :
    (xs ++ [a]).getD xs.length d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self]
  rfl

private lemma run_before (gs : List Gate) (w : List Bool) {i : Nat}
    (hi : i < w.length) : (run gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (step w g)).getD i false = w.getD i false
    rw [ih (step w g) (by simp [step]; omega)]
    exact read_before w _ _ hi

-- A gate sees only the wires already present when it runs.
private def cut (w : List Bool) (m i : Nat) : Bool :=
  if i < m then w.getD i false else false

private lemma take_read (gs : List Gate) (w : List Bool) {j : Nat}
    (hj : j ≤ gs.length) (i : Nat) :
    (run (gs.take j) w).getD i false = cut (run gs w) (w.length + j) i := by
  have hlen : (run (gs.take j) w).length = w.length + j := by
    rw [run_length, List.length_take, Nat.min_eq_left hj]
  unfold cut
  split
  · rename_i hi
    conv_rhs => rw [← List.take_append_drop j gs, run_append]
    exact (run_before _ _ (hlen ▸ hi)).symm
  · rename_i hi
    exact read_past _ _ (by omega)

private lemma full_gate (gs : List Gate) (w : List Bool) (j : Fin gs.length) :
    (run gs w).getD (w.length + j.val) false =
      (gs.get j).op.eval ((gs.get j).inputs.map (cut (run gs w) (w.length + j.val))) := by
  have ht : gs.take (j.val + 1) = gs.take j.val ++ [gs.get j] := by
    simpa using (List.take_succ_eq_append_getElem (l := gs) j.isLt)
  have hlen : (run (gs.take j.val) w).length = w.length + j.val := by
    rw [run_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt j.isLt)]
  have hh : w.length + j.val < w.length + (j.val + 1) := by omega
  have hr := take_read gs w (Nat.succ_le_of_lt j.isLt) (w.length + j.val)
  simp only [cut, if_pos hh, ht, run_append] at hr
  rw [← hr]
  change (step (run (gs.take j.val) w) (gs.get j)).getD (w.length + j.val) false = _
  rw [← hlen, step, read_last, hlen]
  congr 1
  apply List.map_congr_left
  intro i _
  exact take_read gs w (Nat.le_of_lt j.isLt) i

private def GateOK (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

-- Constants stay in the wire map until an operation can simplify them.
private inductive Ref where
  | bit (b : Bool)
  | wire (index : Nat)

private def Ref.read (w : List Bool) : Ref → Bool
  | .bit b => b
  | .wire i => w.getD i false

private def Ref.good (m : Nat) : Ref → Prop
  | .bit _ => True
  | .wire i => i < m

private lemma Ref.good_mono {m k : Nat} {r : Ref} (h : r.good m) (hm : m ≤ k) :
    r.good k := by
  cases r with
  | bit => trivial
  | wire => exact Nat.lt_of_lt_of_le h hm

private lemma Ref.read_run (w : List Bool) (gs : List Gate) (r : Ref)
    (hr : r.good w.length) : r.read (run gs w) = r.read w := by
  cases r with
  | bit => rfl
  | wire i => exact run_before gs w hr

private inductive Plan where
  | value (r : Ref)
  | gate (g : Gate)

private def Plan.read (w : List Bool) : Plan → Bool
  | .value r => r.read w
  | .gate g => g.op.eval (g.inputs.map fun i => w.getD i false)

private def Plan.good (m : Nat) : Plan → Prop
  | .value r => r.good m
  | .gate g => GateOK g

private def Plan.cost : Plan → Nat
  | .value _ => 0
  | .gate _ => 1

private def Plan.added : Plan → List Gate
  | .value _ => []
  | .gate g => [g]

private def Plan.result (m : Nat) : Plan → Ref
  | .value r => r
  | .gate _ => .wire m

private def binary (unit : Bool) (a b : Ref) : Plan :=
  match a, b with
  | .bit c, r => .value (if c = unit then r else .bit c)
  | .wire i, .bit c => .value (if c = unit then .wire i else .bit c)
  | .wire i, .wire j => .gate ⟨if unit then .and else .or, [i, j]⟩

private def negate : Ref → Plan
  | .bit c => .value (.bit (!c))
  | .wire i => .gate ⟨.not, [i]⟩

private def optimize (op : GateOp) (rs : List Ref) : Plan :=
  match op, rs with
  | .and, [] => .value (.bit true)
  | .or, [] => .value (.bit false)
  | .and, [a] | .or, [a] => .value a
  | .and, [a,b] => binary true a b
  | .or, [a,b] => binary false a b
  | .not, [a] => negate a
  | _, _ => .value (.bit false)

private lemma binary_sound (w : List Bool) (u : Bool) (a b : Ref) :
    (binary u a b).read w =
      (if u then GateOp.and else GateOp.or).eval [a.read w, b.read w] := by
  cases a with
  | bit c =>
    cases u <;> cases c <;> cases b <;> simp [binary, Plan.read, Ref.read, GateOp.eval]
  | wire i =>
    cases b with
    | bit c => cases u <;> cases c <;> simp [binary, Plan.read, Ref.read, GateOp.eval]
    | wire j => cases u <;> rfl

private lemma binary_good (m : Nat) (u : Bool) (a b : Ref)
    (ha : a.good m) (hb : b.good m) : (binary u a b).good m := by
  cases a with
  | bit c =>
    cases u <;> cases c <;> cases b <;> simp [binary, Plan.good, Ref.good] at * <;> assumption
  | wire i =>
    cases b with
    | bit c => cases u <;> cases c <;> simp [binary, Plan.good, Ref.good] at * <;> assumption
    | wire j => cases u <;> simp [binary, Plan.good, GateOK]

private lemma binary_cost (u : Bool) (a b : Ref) (c : Bool)
    (hc : Ref.bit c ∈ [a,b]) : (binary u a b).cost = 0 := by
  cases a <;> cases b <;> simp [binary, Plan.cost] at *

private lemma negate_sound (w : List Bool) (a : Ref) :
    (negate a).read w = GateOp.not.eval [a.read w] := by
  cases a <;> rfl

private lemma negate_good (m : Nat) (a : Ref) : (negate a).good m := by
  cases a <;> simp [negate, Plan.good, Ref.good, GateOK]

private lemma optimize_sound (w : List Bool) (op : GateOp) (rs : List Ref)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hsize : rs.length ≤ 2) (hn : op = .not → rs.length = 1) :
    (optimize op rs).read w = op.eval (rs.map (Ref.read w)) := by
  cases op <;> simp [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  all_goals
    rcases rs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rs⟩⟩⟩
    all_goals
      first
      | exact binary_sound w _ a b
      | exact negate_sound w a
      | (simp only [List.length_cons] at hsize; omega)
      | have h := hn rfl; simp at h
      | simp [optimize, Plan.read, Ref.read, GateOp.eval]

private lemma optimize_good (m : Nat) (op : GateOp) (rs : List Ref)
    (h : ∀ r ∈ rs, r.good m) : (optimize op rs).good m := by
  cases op <;> rcases rs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rs⟩⟩⟩ <;>
    simp only [optimize, Plan.good, Ref.good, List.mem_cons, List.not_mem_nil,
      or_false] at * <;>
    first
    | trivial
    | exact h a rfl
    | exact binary_good _ _ _ _ (h a (Or.inl rfl)) (h b (Or.inr rfl))
    | exact negate_good _ _

private lemma optimize_cost (op : GateOp) (rs : List Ref) (b : Bool)
    (h : Ref.bit b ∈ rs) : (optimize op rs).cost = 0 := by
  cases op <;> rcases rs with _ | ⟨a, _ | ⟨c, _ | ⟨d, rs⟩⟩⟩ <;>
    simp only [optimize, Plan.cost, List.mem_cons, List.not_mem_nil, or_false] at * <;>
    first
    | trivial
    | exact binary_cost _ _ _ _ (by simpa using h)
    | rw [← h]; rfl

private structure Task where
  n : Nat
  C : Circuit
  v : Fin n
  b : Bool
  K : Finset (Fin C.gates.length)
  P : Finset (Fin C.gates.length)

private def Task.source (T : Task) (x : Fin T.n → Bool) : List Bool :=
  T.C.wires (List.ofFn (Function.update x T.v T.b))

private def Task.free (T : Task) (w : Nat) : Prop :=
  ∀ p ∈ T.P, w ≠ T.n + p.val

private def Task.fixed (T : Task) (w : Nat) (c : Bool) : Prop :=
  ∀ x : Fin T.n → Bool, (T.source x).getD w false = c

private def Task.same (T : Task) (u w : Nat) : Prop :=
  ∀ x : Fin T.n → Bool, (T.source x).getD u false = (T.source x).getD w false

private def Task.savable (T : Task) (j : Fin T.C.gates.length) : Prop :=
  (∃ c, T.fixed (T.n + j.val) c) ∨
  (∃ w ∈ (T.C.gates.get j).inputs, ∃ c, T.fixed w c) ∨
  ∃ w ∈ (T.C.gates.get j).inputs, w < T.n + j.val ∧ T.same (T.n + j.val) w

private def Task.protected (T : Task) (p : Fin T.C.gates.length) : Prop :=
  T.n + p.val ≠ T.C.output ∧
  ∀ k : Fin T.C.gates.length, T.n + p.val ∈ (T.C.gates.get k).inputs →
    k ∈ T.P ∨ (k ∈ T.K ∧
      ((∃ c, T.fixed (T.n + k.val) c) ∨
        ∃ w ∈ (T.C.gates.get k).inputs, w < T.n + k.val ∧ w ≠ T.n + p.val ∧
          (w < T.n ∨ T.free w) ∧ T.same (T.n + k.val) w))

private lemma Task.free_input (T : Task) {w : Nat} (hw : w < T.n) : T.free w := by
  intro p _ hp
  omega

private lemma Task.source_length (T : Task) (x : Fin T.n → Bool) :
    (T.source x).length = T.n + T.C.gates.length := by
  change (run T.C.gates (List.ofFn (Function.update x T.v T.b))).length = _
  rw [run_length, List.length_ofFn]

private lemma Task.source_input (T : Task) (x : Fin T.n → Bool) (i : Fin T.n) :
    (T.source x).getD i.val false = Function.update x T.v T.b i := by
  change (run T.C.gates (List.ofFn (Function.update x T.v T.b))).getD i.val false = _
  rw [run_before _ _ (by simpa using i.isLt), List.getD_eq_getElem?_getD]
  simp

private lemma Task.source_gate (T : Task) (x : Fin T.n → Bool) (j : Fin T.C.gates.length) :
    (T.source x).getD (T.n + j.val) false =
      (T.C.gates.get j).op.eval ((T.C.gates.get j).inputs.map
        (cut (T.source x) (T.n + j.val))) := by
  let w := List.ofFn (Function.update x T.v T.b)
  change (run T.C.gates w).getD (T.n + j.val) false =
    (T.C.gates.get j).op.eval ((T.C.gates.get j).inputs.map
      (cut (run T.C.gates w) (T.n + j.val)))
  have hw : w.length = T.n := List.length_ofFn
  simpa only [hw] using (full_gate T.C.gates w j)

private inductive Choice where
  | drop
  | fixed (b : Bool)
  | copy (w : Nat)
  | force (w : Nat) (b : Bool)
  | keep

private def Task.inputsFree (T : Task) (j : Fin T.C.gates.length) : Prop :=
  ∀ w ∈ (T.C.gates.get j).inputs, T.free w

private def Task.approves (T : Task) (j : Fin T.C.gates.length) : Choice → Prop
  | .drop => j ∈ T.P
  | .fixed c => T.fixed (T.n + j.val) c
  | .copy w => w < T.n + j.val ∧ T.free w ∧ T.same (T.n + j.val) w
  | .force w c => T.inputsFree j ∧ w ∈ (T.C.gates.get j).inputs ∧
      ∀ x : Fin T.n → Bool, cut (T.source x) (T.n + j.val) w = c
  | .keep => T.inputsFree j ∧ j ∉ T.K ∧ j ∉ T.P

private lemma Task.choice_exists (T : Task)
    (hK : ∀ j ∈ T.K, T.savable j) (hP : ∀ p ∈ T.P, T.protected p)
    (j : Fin T.C.gates.length) : ∃ a, T.approves j a := by
  classical
  by_cases hp : j ∈ T.P
  · exact ⟨.drop, hp⟩
  by_cases hread : ∃ p ∈ T.P, T.n + p.val ∈ (T.C.gates.get j).inputs
  · obtain ⟨p, hp', huse⟩ := hread
    rcases (hP p hp').2 j huse with h | ⟨_, h | h⟩
    · exact (hp h).elim
    · obtain ⟨c, hc⟩ := h
      exact ⟨.fixed c, hc⟩
    · obtain ⟨w, _, hlt, _, hfree, hw⟩ := h
      exact ⟨.copy w, hlt, hfree.elim T.free_input id, hw⟩
  have hf : T.inputsFree j := by
    intro w hw p hp' heq
    exact hread ⟨p, hp', heq ▸ hw⟩
  by_cases hk : j ∈ T.K
  · rcases hK j hk with ⟨c, hc⟩ | ⟨w, hw, c, hc⟩ | ⟨w, hw, hlt, he⟩
    · exact ⟨.fixed c, hc⟩
    · refine ⟨.force w (if w < T.n + j.val then c else false), hf, hw, ?_⟩
      intro x
      by_cases hh : w < T.n + j.val
      · simpa only [cut, if_pos hh] using hc x
      · simp only [cut, if_neg hh]
    · exact ⟨.copy w, hlt, hf w hw, he⟩
  · exact ⟨.keep, hf, hk, hp⟩

private structure State where
  gates : List Gate
  refs : List Ref

private def State.lookup (s : State) (i : Nat) : Ref :=
  s.refs.getD i (.bit false)

private def State.context (T : Task) (s : State) (x : Fin T.n → Bool) : List Bool :=
  run s.gates (List.ofFn x)

private lemma State.context_length (T : Task) (s : State) (x : Fin T.n → Bool) :
    (s.context T x).length = T.n + s.gates.length := by
  simp only [State.context, run_length, List.length_ofFn]

private def State.initial (T : Task) : State :=
  ⟨[], List.ofFn (fun i : Fin T.n => if i = T.v then .bit T.b else .wire i.val)⟩

private def State.extend (s : State) (n : Nat) (p : Plan) : State :=
  ⟨s.gates ++ p.added, s.refs ++ [p.result (n + s.gates.length)]⟩

private def State.plan (s : State) (g : Gate) : Choice → Plan
  | .drop => .value (.bit false)
  | .fixed c => .value (.bit c)
  | .copy w => .value (s.lookup w)
  | .force w c => optimize g.op (g.inputs.map fun i => if i = w then .bit c else s.lookup i)
  | .keep => optimize g.op (g.inputs.map s.lookup)

private lemma State.lookup_good (s : State) (m : Nat)
    (h : ∀ r ∈ s.refs, r.good m) (i : Nat) : (s.lookup i).good m := by
  by_cases hi : i < s.refs.length
  · apply h
    simpa only [State.lookup, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] using (List.getElem_mem (l := s.refs) (n := i) hi)
  · rw [State.lookup, read_past _ _ (by omega)]
    trivial

private lemma State.plan_good (s : State) (g : Gate) (a : Choice) (m : Nat)
    (h : ∀ r ∈ s.refs, r.good m) : (s.plan g a).good m := by
  cases a with
  | drop | fixed => trivial
  | copy w => exact s.lookup_good m h w
  | keep =>
    apply optimize_good
    intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact s.lookup_good m h i
  | force w c =>
    apply optimize_good
    intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    split
    · trivial
    · exact s.lookup_good m h i

private lemma plan_length (p : Plan) : p.added.length = p.cost := by
  cases p <;> rfl

private lemma plan_at_most (p : Plan) : p.cost ≤ 1 := by
  cases p <;> simp [Plan.cost]

private lemma State.plan_saved (s : State) (T : Task) (j : Fin T.C.gates.length)
    (a : Choice) (h : T.approves j a) (hj : j ∈ T.K ∪ T.P) :
    (s.plan (T.C.gates.get j) a).cost = 0 := by
  classical
  cases a with
  | drop | fixed | copy => rfl
  | keep =>
    rcases Finset.mem_union.mp hj with hk | hp
    · exact (h.2.1 hk).elim
    · exact (h.2.2 hp).elim
  | force w c =>
    apply optimize_cost _ _ c
    exact List.mem_map.mpr ⟨w, h.2.1, by simp⟩

private lemma read_fn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i.val d = f i := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

private lemma State.extend_context (s : State) (T : Task) (p : Plan) (x : Fin T.n → Bool) :
    (s.extend T.n p).context T x = run p.added (s.context T x) := by
  exact run_append s.gates p.added (List.ofFn x)

private lemma State.extend_result (s : State) (T : Task) (p : Plan) (x : Fin T.n → Bool) :
    (p.result (T.n + s.gates.length)).read ((s.extend T.n p).context T x) =
      p.read (s.context T x) := by
  rw [State.extend_context]
  cases p with
  | value r => rfl
  | gate g =>
    change (step (s.context T x) g).getD (T.n + s.gates.length) false = _
    rw [← s.context_length T x, step, read_last]
    rfl

private lemma State.optimize_reads (s : State) (T : Task) (j : Fin T.C.gates.length)
    (x : Fin T.n → Bool) (f : Nat → Ref)
    (hfan : GateOK (T.C.gates.get j))
    (hn : (T.C.gates.get j).op = .not → (T.C.gates.get j).inputs.length = 1)
    (h : ∀ i ∈ (T.C.gates.get j).inputs,
      (f i).read (s.context T x) = cut (T.source x) (T.n + j.val) i) :
    (optimize (T.C.gates.get j).op ((T.C.gates.get j).inputs.map f)).read
        (s.context T x) = (T.source x).getD (T.n + j.val) false := by
  rw [optimize_sound _ _ _ hfan.1 (by simpa only [List.length_map] using hfan.2)
    (fun hop => by simpa only [List.length_map] using hn hop), T.source_gate x j,
    List.map_map]
  congr 1
  exact List.map_congr_left h

private lemma State.plan_reads (s : State) (T : Task) (j : Fin T.C.gates.length)
    (x : Fin T.n → Bool) (a : Choice) (ha : T.approves j a)
    (hfan : GateOK (T.C.gates.get j))
    (hn : (T.C.gates.get j).op = .not → (T.C.gates.get j).inputs.length = 1)
    (hfree : T.free (T.n + j.val))
    (h : ∀ i, T.free i → (s.lookup i).read (s.context T x) =
      cut (T.source x) (T.n + j.val) i) :
    (s.plan (T.C.gates.get j) a).read (s.context T x) =
      (T.source x).getD (T.n + j.val) false := by
  cases a with
  | drop => exact (hfree j ha rfl).elim
  | fixed c => exact (ha x).symm
  | copy w =>
    obtain ⟨hlt, hw, he⟩ := ha
    have hw' := h w hw
    rw [cut, if_pos hlt] at hw'
    exact hw'.trans (he x).symm
  | keep =>
    exact s.optimize_reads T j x s.lookup hfan hn (fun i hi => h i (ha.1 i hi))
  | force w c =>
    apply s.optimize_reads T j x _ hfan hn
    intro i hi
    by_cases he : i = w
    · subst i
      simpa [Ref.read] using (ha.2.2 x).symm
    · simpa only [if_neg he] using h i (ha.1 i hi)

private def Task.saved (T : Task) (j : Nat) : Finset (Fin T.C.gates.length) :=
  (T.K ∪ T.P).filter (fun k => k.val < j)

private lemma Task.saved_succ (T : Task) (j : Fin T.C.gates.length) :
    T.saved (j.val + 1) =
      if j ∈ T.K ∪ T.P then insert j (T.saved j.val) else T.saved j.val := by
  classical
  split
  · rename_i hj
    ext k
    simp only [Task.saved, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hk, hlt⟩
      by_cases he : k = j
      · exact Or.inl he
      · refine Or.inr ⟨hk, ?_⟩
        have hne : k.val ≠ j.val := fun h => he (Fin.ext h)
        omega
    · rintro (rfl | ⟨hk, hlt⟩)
      · exact ⟨hj, Nat.lt_succ_self _⟩
      · exact ⟨hk, by omega⟩
  · rename_i hj
    ext k
    simp only [Task.saved, Finset.mem_filter]
    constructor
    · rintro ⟨hk, hlt⟩
      have hne : k.val ≠ j.val := by
        intro he
        exact hj (Fin.ext he ▸ hk)
      exact ⟨hk, by omega⟩
    · rintro ⟨hk, hlt⟩
      exact ⟨hk, by omega⟩

-- The first j gates have been processed, with a map for each available old wire.
private structure Valid (T : Task) (j : Nat) (s : State) : Prop where
  refs_length : s.refs.length = T.n + j
  refs_good : ∀ r ∈ s.refs, r.good (T.n + s.gates.length)
  gates_good : ∀ g ∈ s.gates, GateOK g
  count : s.gates.length + (T.saved j).card ≤ j
  reads : ∀ (x : Fin T.n → Bool) i, T.free i →
    (s.lookup i).read (s.context T x) = cut (T.source x) (T.n + j) i

private lemma initial_valid (T : Task) : Valid T 0 (State.initial T) := by
  constructor
  · simp [State.initial]
  · intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    split
    · trivial
    · simpa only [State.initial, Ref.good, List.length_nil, Nat.add_zero] using i.isLt
  · simp [State.initial]
  · simp [State.initial, Task.saved]
  · intro x i _
    by_cases hi : i < T.n
    · let k : Fin T.n := ⟨i, hi⟩
      let inputs := fun q : Fin T.n => if q = T.v then Ref.bit T.b else Ref.wire q.val
      change ((List.ofFn inputs).getD k.val (Ref.bit false)).read (List.ofFn x) =
        cut (T.source x) (T.n + 0) k.val
      rw [read_fn, Nat.add_zero, cut, if_pos hi, T.source_input x k]
      dsimp only [inputs]
      by_cases h : k = T.v
      · rw [h]
        simp [Ref.read]
      · simp only [if_neg h, Ref.read, Function.update_of_ne h, read_fn]
    · have hlen : (State.initial T).refs.length ≤ i := by
        simpa only [State.initial, List.length_ofFn] using Nat.le_of_not_gt hi
      simp only [State.lookup, read_past _ _ hlen, Ref.read, cut, Nat.add_zero, if_neg hi]

private lemma extended_refs_good (s : State) (n : Nat) (p : Plan)
    (h : ∀ r ∈ s.refs, r.good (n + s.gates.length))
    (hp : p.good (n + s.gates.length)) :
    ∀ r ∈ (s.extend n p).refs, r.good (n + (s.extend n p).gates.length) := by
  intro r hr
  rw [State.extend, List.mem_append, List.mem_singleton] at hr
  have hlen : s.gates.length ≤ (s.extend n p).gates.length := by
    simp [State.extend]
  rcases hr with hr | rfl
  · exact Ref.good_mono (h r hr) (Nat.add_le_add_left hlen n)
  · cases p with
    | value r => exact Ref.good_mono (r := r) hp (Nat.add_le_add_left hlen n)
    | gate g =>
      change n + s.gates.length < n + (s.gates ++ [g]).length
      simp

private lemma extended_gates_good (s : State) (n : Nat) (p : Plan)
    (h : ∀ g ∈ s.gates, GateOK g) (hp : p.good (n + s.gates.length)) :
    ∀ g ∈ (s.extend n p).gates, GateOK g := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact h g hg
  · cases p with
    | value r => exact (List.not_mem_nil hg).elim
    | gate g' =>
      have he : g = g' := List.mem_singleton.mp hg
      exact he ▸ hp

private lemma extended_count (s : State) (T : Task) (j : Fin T.C.gates.length)
    (a : Choice) (ha : T.approves j a) (hv : Valid T j.val s) :
    (s.extend T.n (s.plan (T.C.gates.get j) a)).gates.length +
        (T.saved (j.val + 1)).card ≤ j.val + 1 := by
  classical
  have hc := hv.count
  simp only [State.extend, List.length_append, plan_length, T.saved_succ j]
  by_cases hj : j ∈ T.K ∪ T.P
  · have hnot : j ∉ T.saved j.val := by simp [Task.saved]
    rw [if_pos hj, Finset.card_insert_of_notMem hnot, s.plan_saved T j a ha hj]
    omega
  · rw [if_neg hj]
    have hb := plan_at_most (s.plan (T.C.gates.get j) a)
    omega

private lemma extended_reads (s : State) (T : Task) (j : Fin T.C.gates.length)
    (a : Choice) (ha : T.approves j a) (hv : Valid T j.val s)
    (hfan : GateOK (T.C.gates.get j))
    (hn : (T.C.gates.get j).op = .not → (T.C.gates.get j).inputs.length = 1)
    (x : Fin T.n → Bool) (i : Nat) (hi : T.free i) :
    ((s.extend T.n (s.plan (T.C.gates.get j) a)).lookup i).read
        ((s.extend T.n (s.plan (T.C.gates.get j) a)).context T x) =
      cut (T.source x) (T.n + (j.val + 1)) i := by
  let p := s.plan (T.C.gates.get j) a
  by_cases hlt : i < T.n + j.val
  · have hpast : i < s.refs.length := hv.refs_length ▸ hlt
    have hgood := s.lookup_good _ hv.refs_good i
    rw [← s.context_length T x] at hgood
    change ((s.refs ++ [p.result (T.n + s.gates.length)]).getD i (.bit false)).read
      ((s.extend T.n p).context T x) = _
    rw [read_before _ _ _ hpast, State.extend_context]
    change (s.lookup i).read (run p.added (s.context T x)) = _
    rw [Ref.read_run _ _ _ hgood]
    have hnxt : i < T.n + (j.val + 1) := by omega
    simpa only [cut, if_pos hlt, if_pos hnxt] using hv.reads x i hi
  · by_cases he : i = T.n + j.val
    · subst i
      change ((s.refs ++ [p.result (T.n + s.gates.length)]).getD (T.n + j.val)
        (.bit false)).read ((s.extend T.n p).context T x) = _
      have hnxt : T.n + j.val < T.n + (j.val + 1) := by omega
      rw [cut, if_pos hnxt, ← hv.refs_length, read_last, State.extend_result, hv.refs_length]
      exact s.plan_reads T j x a ha hfan hn hi (hv.reads x)
    · have hnxt : ¬ i < T.n + (j.val + 1) := by omega
      have hlen : (s.refs ++ [p.result (T.n + s.gates.length)]).length ≤ i := by
        simp only [List.length_append, List.length_singleton, hv.refs_length]
        omega
      exact (by
        change ((s.refs ++ [p.result (T.n + s.gates.length)]).getD i (.bit false)).read
          ((s.extend T.n p).context T x) = _
        rw [read_past _ _ hlen, cut, if_neg hnxt]
        rfl)

private lemma extend_valid (s : State) (T : Task) (j : Fin T.C.gates.length)
    (a : Choice) (ha : T.approves j a) (hv : Valid T j.val s)
    (hfan : GateOK (T.C.gates.get j))
    (hn : (T.C.gates.get j).op = .not → (T.C.gates.get j).inputs.length = 1) :
    Valid T (j.val + 1) (s.extend T.n (s.plan (T.C.gates.get j) a)) := by
  have hp := s.plan_good (T.C.gates.get j) a _ hv.refs_good
  refine ⟨?_, extended_refs_good _ _ _ hv.refs_good hp,
    extended_gates_good _ _ _ hv.gates_good hp, extended_count s T j a ha hv, ?_⟩
  · simp only [State.extend, List.length_append, List.length_singleton, hv.refs_length]
    omega
  · exact extended_reads s T j a ha hv hfan hn

private def build (T : Task) (choose : Fin T.C.gates.length → Choice) : Nat → State
  | 0 => State.initial T
  | j + 1 =>
    let s := build T choose j
    if h : j < T.C.gates.length then
      s.extend T.n (s.plan (T.C.gates.get ⟨j, h⟩) (choose ⟨j, h⟩))
    else s

private lemma build_valid (T : Task) (choose : Fin T.C.gates.length → Choice)
    (ha : ∀ j, T.approves j (choose j))
    (hfan : FanInTwo T.C)
    (hn : ∀ g ∈ T.C.gates, g.op = .not → g.inputs.length = 1)
    (j : Nat) (hj : j ≤ T.C.gates.length) : Valid T j (build T choose j) := by
  induction j with
  | zero => exact initial_valid T
  | succ j ih =>
    have hlt : j < T.C.gates.length := hj
    let k : Fin T.C.gates.length := ⟨j, hlt⟩
    simp only [build, dif_pos hlt]
    exact extend_valid _ T k (choose k) (ha k) (ih (Nat.le_of_lt hlt))
      (hfan _ (List.get_mem _ k)) (hn _ (List.get_mem _ k))

private def Ref.output (fallback : Nat) : Ref → Nat
  | .bit _ => fallback
  | .wire i => i

private lemma Ref.read_output (w : List Bool) (r : Ref) (h : r ≠ .bit true) :
    w.getD (r.output w.length) false = r.read w := by
  cases r with
  | wire i => rfl
  | bit c =>
    cases c with
    | false => exact read_past w false (Nat.le_refl _)
    | true => exact (h rfl).elim

private lemma solve (T : Task) (hfan : FanInTwo T.C)
    (hn : ∀ g ∈ T.C.gates, g.op = .not → g.inputs.length = 1)
    (hy : ∃ y : Fin T.n → Bool, T.C.eval (List.ofFn (Function.update y T.v T.b)) = false)
    (hd : Disjoint T.K T.P)
    (hK : ∀ j ∈ T.K, T.savable j) (hP : ∀ p ∈ T.P, T.protected p) :
    ∃ D : Circuit, FanInTwo D ∧ D.size + T.K.card + T.P.card ≤ T.C.size ∧
      ∀ x : Fin T.n → Bool, D.eval (List.ofFn x) =
        T.C.eval (List.ofFn (Function.update x T.v T.b)) := by
  classical
  let choose := fun j => Classical.choose (T.choice_exists hK hP j)
  let s := build T choose T.C.gates.length
  have hv : Valid T T.C.gates.length s :=
    build_valid T choose (fun j => Classical.choose_spec (T.choice_exists hK hP j))
      hfan hn _ (Nat.le_refl _)
  have hf : T.free T.C.output := fun p hp h => (hP p hp).1 h.symm
  let r := s.lookup T.C.output
  have heval (x : Fin T.n → Bool) : r.read (s.context T x) =
      T.C.eval (List.ofFn (Function.update x T.v T.b)) := by
    have he := hv.reads x _ hf
    change _ = (T.source x).getD T.C.output false
    unfold cut at he
    split at he
    · exact he
    · rename_i h
      exact he.trans (read_past _ _ (by rw [T.source_length]; omega)).symm
  have hr : r ≠ .bit true := by
    obtain ⟨y, hy⟩ := hy
    intro h
    have he := heval y
    rw [h, hy] at he
    contradiction
  have hs : T.saved T.C.gates.length = T.K ∪ T.P := by
    ext j
    simp only [Task.saved, Finset.mem_filter, j.isLt, and_true]
  refine ⟨⟨s.gates, r.output (T.n + s.gates.length)⟩, hv.gates_good, ?_, ?_⟩
  · have hc := hv.count
    rw [hs, Finset.card_union_of_disjoint hd] at hc
    change s.gates.length + T.K.card + T.P.card ≤ T.C.gates.length
    omega
  · intro x
    change (s.context T x).getD (r.output (T.n + s.gates.length)) false = _
    rw [← s.context_length T x, Ref.read_output _ r hr]
    exact heval x

end PEqualNP.Outside.L_lib_3414

theorem PEqualNP.Outside.L_lib_3414 : ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (v : Fin n) (b : Bool) (K P : Finset (Fin C.gates.length)), PEqualNP.MetaComplexity.FanInTwo C → (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not → g.inputs.length = 1) → (∃ y : Fin n → Bool, C.eval (List.ofFn (Function.update y v b)) = false) → Disjoint K P → (∀ j ∈ K, (∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = c) ∨ (∃ w ∈ (C.gates.get j).inputs, ∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD w false = c) ∨ ∃ w ∈ (C.gates.get j).inputs, w < n + j.val ∧ ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = (C.wires (List.ofFn (Function.update x v b))).getD w false) → (∀ p ∈ P, n + p.val ≠ C.output ∧ ∀ k : Fin C.gates.length, n + p.val ∈ (C.gates.get k).inputs → k ∈ P ∨ (k ∈ K ∧ ((∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = c) ∨ ∃ w ∈ (C.gates.get k).inputs, w < n + k.val ∧ w ≠ n + p.val ∧ (w < n ∨ ∀ q ∈ P, w ≠ n + q.val) ∧ ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = (C.wires (List.ofFn (Function.update x v b))).getD w false))) → ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ D.size + K.card + P.card ≤ C.size ∧ ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x v b)) := by
  intro n C v b K P hfan hn hy hd hK hP
  exact PEqualNP.Outside.L_lib_3414.solve ⟨n, C, v, b, K, P⟩ hfan hn hy hd hK hP
