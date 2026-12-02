import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Outside.L_lib_7503

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem getD_app_lt {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    (l ++ l2).getD i d = l2.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_ge {α : Type*} (l : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem lt_of_getElem_some {α : Type*} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) :
    k < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

def cstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl cstep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [cstep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem foldl_stable (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl cstep w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlen : i < (cstep w g).length := by
      simp only [cstep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [List.foldl_cons, ih (cstep w g) hlen]
    exact getD_app_lt _ _ _ _ hi

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl cstep x := rfl

theorem wires_len (C : Circuit) (x : List Bool) : (C.wires x).length = x.length + C.size := by
  rw [wires_eq, foldl_len]; rfl

theorem wires_input (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < x.length) :
    (C.wires x).getD j false = x.getD j false := by
  rw [wires_eq]; exact foldl_stable _ _ _ hj

theorem wires_gate (C : Circuit) (x : List Bool) (k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun j => if j < x.length + k then (C.wires x).getD j false
        else false) := by
  obtain ⟨l1, l2, hl, hl1⟩ : ∃ l1 l2 : List Gate, C.gates = l1 ++ g :: l2 ∧ l1.length = k := by
    have hk : k < C.gates.length := lt_of_getElem_some hg
    refine ⟨C.gates.take k, C.gates.drop (k + 1), ?_, by simp only [List.length_take]; omega⟩
    have h1 : C.gates[k] = g := by
      rw [List.getElem?_eq_getElem hk] at hg; exact Option.some.inj hg
    conv_lhs => rw [← List.take_append_drop k C.gates]
    rw [List.drop_eq_getElem_cons hk, h1]
  have hw : C.wires x = l2.foldl cstep (cstep (l1.foldl cstep x) g) := by
    rw [wires_eq, hl, List.foldl_append, List.foldl_cons]
  have hW : (l1.foldl cstep x).length = x.length + k := by rw [foldl_len, hl1]
  have key : ∀ j, j < x.length + k → (C.wires x).getD j false = (l1.foldl cstep x).getD j false := by
    intro j hj
    rw [hw, foldl_stable _ _ _ (by simp only [cstep, List.length_append, List.length_singleton, hW]; omega)]
    exact getD_app_lt _ _ _ _ (by omega)
  have hL : (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun i => (l1.foldl cstep x).getD i false) := by
    rw [hw, foldl_stable _ _ _ (by simp only [cstep, List.length_append, List.length_singleton, hW]; omega)]
    simp only [cstep]
    rw [getD_app_right _ _ _ _ (by omega), hW, Nat.sub_self, List.getD_cons_zero]
  rw [hL]
  congr 1
  apply List.map_congr_left
  intro j _
  split_ifs with h
  · exact (key j h).symm
  · exact getD_ge _ _ _ (by omega)

def W (C : Circuit) {n : ℕ} (x : Fin n → Bool) (v : ℕ) : Bool := (C.wires (List.ofFn x)).getD v false

theorem W_input (C : Circuit) {n : ℕ} (x : Fin n → Bool) (l : Fin n) : W C x l.val = x l := by
  unfold W
  rw [wires_input _ _ _ (by simp), getD_ofFn]
  simp

theorem W_gate (C : Circuit) {n : ℕ} (x : Fin n → Bool) (k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    W C x (n + k) = g.op.eval (g.inputs.map fun j => if j < n + k then W C x j else false) := by
  have h := wires_gate C (List.ofFn x) k g hg
  simp only [List.length_ofFn] at h
  exact h

theorem W_ge (C : Circuit) {n : ℕ} (x : Fin n → Bool) (v : ℕ) (h : n + C.size ≤ v) : W C x v = false := by
  unfold W
  exact getD_ge _ _ _ (by rw [wires_len]; simpa using h)

def Reads (g : Gate) (r : ℕ) : Prop :=
  (g.op = GateOp.not ∧ g.inputs.head? = some r) ∨ (g.op ≠ GateOp.not ∧ r ∈ g.inputs)

def Rd (C : Circuit) (n v r : ℕ) : Prop :=
  ∃ k g, v = n + k ∧ C.gates[k]? = some g ∧ Reads g r ∧ r < v

def U (C : Circuit) (n p : ℕ) : Prop := p ≠ C.output ∧ ∀ v, ¬ Rd C n v p

def Triv {n : ℕ} (h : (Fin n → Bool) → Bool) : Prop := (∃ c : Bool, h = fun _ => c) ∨ ∃ l : Fin n, h = fun x => x l

def F (C : Circuit) {n : ℕ} (σ : (Fin n → Bool) → (Fin n → Bool)) (v : ℕ) : (Fin n → Bool) → Bool :=
  fun x => W C (σ x) v

def Skip (C : Circuit) (n : ℕ) (σ : (Fin n → Bool) → (Fin n → Bool)) (v : ℕ) : Prop :=
  U C n v ∨ Triv (F C σ v) ∨ ∃ u, n ≤ u ∧ u < v ∧ ¬ U C n u ∧ F C σ u = F C σ v

def SOK {n : ℕ} (σ : (Fin n → Bool) → (Fin n → Bool)) : Prop :=
  ∀ l : Fin n, (∃ c : Bool, ∀ x, σ x l = c) ∨ ∀ x, σ x l = x l

theorem triv_input (C : Circuit) {n : ℕ} (σ : (Fin n → Bool) → (Fin n → Bool)) (hσ : SOK σ) (l : Fin n) :
    Triv (F C σ l.val) := by
  rcases hσ l with ⟨c, hc⟩ | hid
  · exact Or.inl ⟨c, by funext x; simp only [F, W_input]; exact hc x⟩
  · exact Or.inr ⟨l, by funext x; simp only [F, W_input]; exact hid x⟩

def dval (WL : ℕ → Bool) : Bool ⊕ ℕ → Bool
  | Sum.inl c => c
  | Sum.inr w => WL w

def toW : Bool ⊕ ℕ → Option ℕ
  | Sum.inl _ => none
  | Sum.inr w => some w

theorem all_filterMap (WL : ℕ → Bool) (ds : List (Bool ⊕ ℕ)) (h : Sum.inl false ∉ ds) :
    ((ds.filterMap toW).map WL).all id = (ds.map (dval WL)).all id := by
  induction ds with
  | nil => rfl
  | cons a t ih =>
    have ht : Sum.inl false ∉ t := fun h' => h (List.mem_cons_of_mem _ h')
    rcases a with c | w
    · cases c
      · exact absurd List.mem_cons_self h
      · show ((t.filterMap toW).map WL).all id = (true && (t.map (dval WL)).all id)
        rw [ih ht]; rfl
    · show (WL w && ((t.filterMap toW).map WL).all id) = (WL w && (t.map (dval WL)).all id)
      rw [ih ht]

theorem any_filterMap (WL : ℕ → Bool) (ds : List (Bool ⊕ ℕ)) (h : Sum.inl true ∉ ds) :
    ((ds.filterMap toW).map WL).any id = (ds.map (dval WL)).any id := by
  induction ds with
  | nil => rfl
  | cons a t ih =>
    have ht : Sum.inl true ∉ t := fun h' => h (List.mem_cons_of_mem _ h')
    rcases a with c | w
    · cases c
      · show ((t.filterMap toW).map WL).any id = (false || (t.map (dval WL)).any id)
        rw [ih ht]; rfl
      · exact absurd List.mem_cons_self h
    · show (WL w || ((t.filterMap toW).map WL).any id) = (WL w || (t.map (dval WL)).any id)
      rw [ih ht]

theorem mkgate (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (ds : List (Bool ⊕ ℕ)) (hlen : ds.length ≤ 2) :
    ∃ g' : Gate, (g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not) ∧ g'.inputs.length ≤ 2 ∧
      ∀ WL : ℕ → Bool, g'.op.eval (g'.inputs.map WL) = op.eval (ds.map (dval WL)) := by
  classical
  rcases hop with rfl | rfl | rfl
  · by_cases h : Sum.inl false ∈ ds
    · refine ⟨⟨GateOp.or, []⟩, Or.inr (Or.inl rfl), by simp, fun WL => ?_⟩
      have h2 : (ds.map (dval WL)).all id = false := by
        rw [List.all_eq_false]
        exact ⟨false, List.mem_map.mpr ⟨_, h, rfl⟩, by simp⟩
      simp only [GateOp.eval, List.map_nil, List.any_nil, h2]
    · refine ⟨⟨GateOp.and, ds.filterMap toW⟩, Or.inl rfl,
        le_trans (List.length_filterMap_le _ _) hlen, fun WL => ?_⟩
      simp only [GateOp.eval]
      exact all_filterMap WL ds h
  · by_cases h : Sum.inl true ∈ ds
    · refine ⟨⟨GateOp.and, []⟩, Or.inl rfl, by simp, fun WL => ?_⟩
      have h2 : (ds.map (dval WL)).any id = true := by
        rw [List.any_eq_true]
        exact ⟨true, List.mem_map.mpr ⟨_, h, rfl⟩, rfl⟩
      simp only [GateOp.eval, List.map_nil, List.all_nil, h2]
    · refine ⟨⟨GateOp.or, ds.filterMap toW⟩, Or.inr (Or.inl rfl),
        le_trans (List.length_filterMap_le _ _) hlen, fun WL => ?_⟩
      simp only [GateOp.eval]
      exact any_filterMap WL ds h
  · match ds with
    | [] => exact ⟨⟨GateOp.not, []⟩, Or.inr (Or.inr rfl), by simp, fun WL => rfl⟩
    | Sum.inl true :: t =>
      exact ⟨⟨GateOp.or, []⟩, Or.inr (Or.inl rfl), by simp, fun WL => by simp [GateOp.eval, dval]⟩
    | Sum.inl false :: t =>
      exact ⟨⟨GateOp.and, []⟩, Or.inl rfl, by simp, fun WL => by simp [GateOp.eval, dval]⟩
    | Sum.inr w :: t =>
      exact ⟨⟨GateOp.not, [w]⟩, Or.inr (Or.inr rfl), by simp, fun WL => by simp [GateOp.eval, dval]⟩

def Wl {n : ℕ} (L : List Gate) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (L.foldl cstep (List.ofFn x)).getD w false

theorem Wl_snoc_lt {n : ℕ} (L : List Gate) (g : Gate) (x : Fin n → Bool) (w : ℕ) (h : w < n + L.length) :
    Wl (L ++ [g]) x w = Wl L x w := by
  unfold Wl
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, cstep]
  exact getD_app_lt _ _ _ _ (by rw [foldl_len]; simpa using h)

theorem Wl_snoc_new {n : ℕ} (L : List Gate) (g : Gate) (x : Fin n → Bool) :
    Wl (L ++ [g]) x (n + L.length) = g.op.eval (g.inputs.map fun i => Wl L x i) := by
  unfold Wl
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, cstep]
  rw [getD_app_right _ _ _ _ (by rw [foldl_len]; simp)]
  simp [foldl_len]

theorem Wl_ge {n : ℕ} (L : List Gate) (x : Fin n → Bool) (w : ℕ) (h : n + L.length ≤ w) : Wl L x w = false := by
  unfold Wl
  exact getD_ge _ _ _ (by rw [foldl_len]; simpa using h)

theorem Wl_input {n : ℕ} (L : List Gate) (x : Fin n → Bool) (l : Fin n) : Wl L x l.val = x l := by
  unfold Wl
  rw [foldl_stable _ _ _ (by simp), getD_ofFn]
  simp

open Classical in
theorem prune_aux (C : Circuit) (hC : FanInTwo C) (n : ℕ) (σ : (Fin n → Bool) → (Fin n → Bool)) (hσ : SOK σ) :
    ∀ t, t ≤ C.size → ∃ L : List Gate,
      (∀ g ∈ L, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) ∧
      L.length + ((Finset.range t).filter (fun k => Skip C n σ (n + k))).card = t ∧
      ∀ p, p < n + t → ¬ U C n p → (¬ ∃ c : Bool, F C σ p = fun _ => c) →
        ∃ w, w < n + L.length ∧ ∀ x, Wl L x w = F C σ p x := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨[], by simp, by simp, ?_⟩
    intro p hp _ hnc
    have hp' : p < n := by simpa using hp
    rcases hσ ⟨p, hp'⟩ with ⟨c, hc⟩ | hid
    · exact absurd ⟨c, by funext x; exact (W_input C (σ x) ⟨p, hp'⟩).trans (hc x)⟩ hnc
    · exact ⟨p, by simpa using hp', fun x =>
        (Wl_input [] x ⟨p, hp'⟩).trans ((hid x).symm.trans (W_input C (σ x) ⟨p, hp'⟩).symm)⟩
  | succ t ih =>
    intro ht
    obtain ⟨L, hL, hcnt, hsrc⟩ := ih (by omega)
    have htl : t < C.gates.length := ht
    obtain ⟨g, hgdef⟩ : ∃ g, g = C.gates[t] := ⟨_, rfl⟩
    have hg : C.gates[t]? = some g := by rw [hgdef]; exact List.getElem?_eq_getElem htl
    have hgm : g ∈ C.gates := by rw [hgdef]; exact List.getElem_mem htl
    have hFv : ∀ x, F C σ (n + t) x =
        g.op.eval (g.inputs.map fun j => if j < n + t then F C σ j x else false) :=
      fun x => W_gate C (σ x) t g hg
    by_cases hsk : Skip C n σ (n + t)
    · refine ⟨L, hL, ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.filter_insert, if_pos hsk,
          Finset.card_insert_of_notMem (by simp)]
        omega
      · intro p hp hU hnc
        by_cases hlt : p < n + t
        · exact hsrc p hlt hU hnc
        · have heq : p = n + t := by omega
          subst heq
          rcases hsk with hu | htriv | ⟨u, hu1, hu2, hu3, hu4⟩
          · exact absurd hu hU
          · rcases htriv with hc | ⟨l, hl⟩
            · exact absurd hc hnc
            · exact ⟨l.val, by have := l.isLt; omega, fun x => by rw [Wl_input, hl]⟩
          · obtain ⟨w, hw, hwx⟩ := hsrc u hu2 hu3 (by rw [hu4]; exact hnc)
            exact ⟨w, hw, fun x => by rw [hwx, hu4]⟩
    · have hLlen : L.length ≤ t := by omega
      let desc : ℕ → Bool ⊕ ℕ := fun j =>
        if j < n + t then
          (if h : ∃ c : Bool, F C σ j = fun _ => c then Sum.inl (Classical.choose h)
           else if h2 : ∃ w, w < n + L.length ∧ ∀ x, Wl L x w = F C σ j x then Sum.inr (Classical.choose h2)
           else Sum.inl false)
        else Sum.inl false
      have hdesc : ∀ j, (j < n + t → ¬ U C n j) → ∀ x,
          dval (Wl L x) (desc j) = if j < n + t then F C σ j x else false := by
        intro j hj x
        by_cases h1 : j < n + t
        · simp only [desc, if_pos h1]
          by_cases h : ∃ c : Bool, F C σ j = fun _ => c
          · rw [dif_pos h]
            simp only [dval]
            exact (congrFun (Classical.choose_spec h) x).symm
          · rw [dif_neg h]
            have h2 := hsrc j h1 (hj h1) h
            rw [dif_pos h2]
            simp only [dval]
            exact (Classical.choose_spec h2).2 x
        · simp only [desc, if_neg h1, dval]
      have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
        have := (hC g hgm).1
        simpa using this
      have hlen := (hC g hgm).2
      obtain ⟨g', hg'op, hg'len, hg'ev⟩ := mkgate g.op hop (g.inputs.map desc) (by simpa using hlen)
      have hrd : ∀ j, Reads g j → j < n + t → ¬ U C n j :=
        fun j hr hj hu => hu.2 (n + t) ⟨t, g, rfl, hg, hr, hj⟩
      have hval : ∀ x, g'.op.eval (g'.inputs.map (Wl L x)) = F C σ (n + t) x := by
        intro x
        rw [hg'ev, hFv x]
        rcases hop with ho | ho | ho
        · rw [List.map_map]
          congr 1
          apply List.map_congr_left
          intro j hj
          exact hdesc j (hrd j (Or.inr ⟨by rw [ho]; simp, hj⟩)) x
        · rw [List.map_map]
          congr 1
          apply List.map_congr_left
          intro j hj
          exact hdesc j (hrd j (Or.inr ⟨by rw [ho]; simp, hj⟩)) x
        · rw [ho]
          cases hin : g.inputs with
          | nil => rfl
          | cons j tl =>
            simp only [List.map_cons, GateOp.eval, List.headD_cons]
            rw [hdesc j (hrd j (Or.inl ⟨ho, by rw [hin]; rfl⟩)) x]
      refine ⟨L ++ [g'], ?_, ?_, ?_⟩
      · intro g0 hg0
        rcases List.mem_append.mp hg0 with h | h
        · exact hL g0 h
        · rw [List.mem_singleton.mp h]; exact ⟨hg'op, hg'len⟩
      · rw [Finset.range_add_one, Finset.filter_insert, if_neg hsk]
        simp only [List.length_append, List.length_singleton]
        omega
      · intro p hp hU hnc
        by_cases hlt : p < n + t
        · obtain ⟨w, hw, hwx⟩ := hsrc p hlt hU hnc
          exact ⟨w, by simp only [List.length_append, List.length_singleton]; omega,
            fun x => by rw [Wl_snoc_lt L g' x w hw]; exact hwx x⟩
        · have heq : p = n + t := by omega
          subst heq
          exact ⟨n + L.length, by simp only [List.length_append, List.length_singleton]; omega,
            fun x => by rw [Wl_snoc_new, hval]⟩

open Classical in
theorem prune (C : Circuit) (hC : FanInTwo C) (n : ℕ) (σ : (Fin n → Bool) → (Fin n → Bool)) (hσ : SOK σ)
    (D : Finset ℕ) (hD : ∀ v ∈ D, n ≤ v ∧ v < n + C.size ∧ Skip C n σ v)
    (hnt : ¬ (F C σ C.output = fun _ => true)) :
    HasCircuitSize n (F C σ C.output) (C.size - D.card) := by
  obtain ⟨L, hL, hcnt, hsrc⟩ := prune_aux C hC n σ hσ C.size le_rfl
  have hcard : D.card ≤ ((Finset.range C.size).filter (fun k => Skip C n σ (n + k))).card := by
    apply Finset.card_le_card_of_injOn (fun v => v - n)
    · intro v hv
      obtain ⟨h1, h2, h3⟩ := hD v hv
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨by omega, ?_⟩
      rw [show n + (v - n) = v by omega]; exact h3
    · intro v hv v' hv' h
      have h1 := (hD v hv).1
      have h2 := (hD v' hv').1
      simp only at h
      omega
  have hLs : L.length ≤ C.size - D.card := by omega
  have hfan : ∀ o : ℕ, FanInTwo ⟨L, o⟩ := by
    intro o g hg
    obtain ⟨h1, h2⟩ := hL g hg
    refine ⟨?_, h2⟩
    rcases h1 with h | h | h <;> simp [h]
  by_cases hc : ∃ c : Bool, F C σ C.output = fun _ => c
  · obtain ⟨c, hc⟩ := hc
    cases c
    · refine ⟨⟨L, n + C.size⟩, hfan _, hLs, fun x => ?_⟩
      rw [hc]
      exact Wl_ge L x (n + C.size) (by omega)
    · exact absurd hc hnt
  · have hout : C.output < n + C.size := by
      by_contra h
      exact hc ⟨false, by funext x; exact W_ge C (σ x) C.output (by omega)⟩
    obtain ⟨w, hw, hwx⟩ := hsrc C.output hout (fun hu => hu.1 rfl) hc
    exact ⟨⟨L, w⟩, hfan _, hLs, fun x => hwx x⟩

theorem skip_of_const (C : Circuit) (n : ℕ) (σ : (Fin n → Bool) → (Fin n → Bool)) (v : ℕ) (c : Bool)
    (h : ∀ x, F C σ v x = c) : Skip C n σ v :=
  Or.inr (Or.inl (Or.inl ⟨c, funext h⟩))

theorem skip_of_val (C : Circuit) (n : ℕ) (σ : (Fin n → Bool) → (Fin n → Bool)) (hσ : SOK σ) (v q : ℕ)
    (hq : q < v → Rd C n v q)
    (h : ∀ x, F C σ v x = if q < v then F C σ q x else false) : Skip C n σ v := by
  by_cases hqv : q < v
  · have h' : F C σ v = F C σ q := by funext x; rw [h x, if_pos hqv]
    by_cases hqn : q < n
    · refine Or.inr (Or.inl ?_)
      rw [h']
      exact triv_input C σ hσ ⟨q, hqn⟩
    · exact Or.inr (Or.inr ⟨q, by omega, hqv, fun hu => hu.2 v (hq hqv), h'.symm⟩)
  · exact skip_of_const C n σ v false (fun x => by rw [h x, if_neg hqv])

theorem touched_skip (C : Circuit) (hC : FanInTwo C) (n : ℕ) (σ : (Fin n → Bool) → (Fin n → Bool)) (hσ : SOK σ)
    (v r : ℕ) (hrd : Rd C n v r) (c : Bool) (hc : F C σ r = fun _ => c) : Skip C n σ v := by
  obtain ⟨k, g, rfl, hg, hreads, hlt⟩ := hrd
  have hgm : g ∈ C.gates := List.mem_of_getElem? hg
  have hFv : ∀ x, F C σ (n + k) x =
      g.op.eval (g.inputs.map fun j => if j < n + k then F C σ j x else false) :=
    fun x => W_gate C (σ x) k g hg
  have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    have := (hC g hgm).1
    simpa using this
  have hlen := (hC g hgm).2
  have hr : ∀ x, (if r < n + k then F C σ r x else false) = c := by
    intro x; rw [if_pos hlt, hc]
  rcases hreads with ⟨ho, hh⟩ | ⟨ho, hmem⟩
  · refine skip_of_const C n σ _ (!c) (fun x => ?_)
    rw [hFv x, ho]
    cases hin : g.inputs with
    | nil => rw [hin] at hh; cases hh
    | cons j tl =>
      rw [hin] at hh
      have hj : j = r := by simpa using hh
      subst hj
      simp only [List.map_cons, GateOp.eval, List.headD_cons]
      rw [hr x]
  · have hrdq : ∀ q, q ∈ g.inputs → q < n + k → Rd C n (n + k) q :=
      fun q hq hqv => ⟨k, g, rfl, hg, Or.inr ⟨ho, hq⟩, hqv⟩
    have key : ∀ (q : ℕ) (b : Bool), q ∈ g.inputs →
        (∀ x, F C σ (n + k) x = b) ∨ (∀ x, F C σ (n + k) x = if q < n + k then F C σ q x else false) →
        Skip C n σ (n + k) := by
      intro q b hq h
      rcases h with h | h
      · exact skip_of_const C n σ _ b h
      · exact skip_of_val C n σ hσ _ q (hrdq q hq) h
    rcases hop with ho' | ho' | ho'
    · match hin : g.inputs, hlen, hmem with
      | [], _, hm => rw [hin] at hmem; cases hmem
      | [a], _, hm =>
        rw [hin] at hmem
        have ha : r = a := List.mem_singleton.mp hmem
        subst ha
        exact skip_of_const C n σ _ c (fun x => by rw [hFv x, ho', hin]; simp only [List.map_cons, List.map_nil, hr x]; simp [GateOp.eval])
      | [a, b], _, hm =>
        rw [hin] at hmem
        rcases List.mem_cons.mp hmem with h1 | h1
        · subst h1
          cases c
          · exact skip_of_const C n σ _ false (fun x => by rw [hFv x, ho', hin]; simp only [List.map_cons, List.map_nil, hr x]; simp [GateOp.eval])
          · exact key b true (by rw [hin]; simp) (Or.inr (fun x => by rw [hFv x, ho', hin]; simp only [List.map_cons, List.map_nil, hr x]; simp [GateOp.eval]))
        · have h2 : r = b := by simpa using h1
          subst h2
          cases c
          · exact skip_of_const C n σ _ false (fun x => by rw [hFv x, ho', hin]; simp only [List.map_cons, List.map_nil, hr x]; simp [GateOp.eval])
          · exact key a true (by rw [hin]; simp) (Or.inr (fun x => by rw [hFv x, ho', hin]; simp only [List.map_cons, List.map_nil, hr x]; simp [GateOp.eval]))
      | _ :: _ :: _ :: _, hl, _ => rw [hin] at hlen; simp at hlen
    · match hin : g.inputs, hlen, hmem with
      | [], _, hm => rw [hin] at hmem; cases hmem
      | [a], _, hm =>
        rw [hin] at hmem
        have ha : r = a := List.mem_singleton.mp hmem
        subst ha
        exact skip_of_const C n σ _ c (fun x => by rw [hFv x, ho', hin]; simp only [List.map_cons, List.map_nil, hr x]; simp [GateOp.eval])
      | [a, b], _, hm =>
        rw [hin] at hmem
        rcases List.mem_cons.mp hmem with h1 | h1
        · subst h1
          cases c
          · exact key b true (by rw [hin]; simp) (Or.inr (fun x => by rw [hFv x, ho', hin]; simp only [List.map_cons, List.map_nil, hr x]; simp [GateOp.eval]))
          · exact skip_of_const C n σ _ true (fun x => by rw [hFv x, ho', hin]; simp only [List.map_cons, List.map_nil, hr x]; simp [GateOp.eval])
        · have h2 : r = b := by simpa using h1
          subst h2
          cases c
          · exact key a true (by rw [hin]; simp) (Or.inr (fun x => by rw [hFv x, ho', hin]; simp only [List.map_cons, List.map_nil, hr x]; simp [GateOp.eval]))
          · exact skip_of_const C n σ _ true (fun x => by rw [hFv x, ho', hin]; simp only [List.map_cons, List.map_nil, hr x]; simp [GateOp.eval])
      | _ :: _ :: _ :: _, hl, _ => rw [hin] at hlen; simp at hlen
    · exact absurd ho' ho

def bop (o : Bool) (a b : Bool) : Bool := if o then a || b else a && b

theorem bop_comm (o a b : Bool) : bop o a b = bop o b a := by
  cases o <;> cases a <;> cases b <;> rfl

def NotG (C : Circuit) (n v p : ℕ) : Prop :=
  n ≤ v ∧ v < n + C.size ∧ p < v ∧ (∀ x : Fin n → Bool, W C x v = !W C x p) ∧ ∀ r, Rd C n v r ↔ r = p

def BinG (C : Circuit) (n v p q : ℕ) (o : Bool) : Prop :=
  n ≤ v ∧ v < n + C.size ∧ p < v ∧ q < v ∧ p ≠ q ∧
    (∀ x : Fin n → Bool, W C x v = bop o (W C x p) (W C x q)) ∧ ∀ r, Rd C n v r ↔ (r = p ∨ r = q)

def Min (C : Circuit) (n : ℕ) : Prop :=
  ∀ v, n ≤ v → v < n + C.size → ¬ Skip C n (id : (Fin n → Bool) → (Fin n → Bool)) v

theorem sok_id (n : ℕ) : SOK (id : (Fin n → Bool) → (Fin n → Bool)) := fun _ => Or.inr (fun _ => rfl)

theorem view (C : Circuit) (hC : FanInTwo C) (n : ℕ) (hmin : Min C n) (v : ℕ) (hv1 : n ≤ v)
    (hv2 : v < n + C.size) : (∃ p, NotG C n v p) ∨ ∃ p q o, BinG C n v p q o := by
  obtain ⟨k, rfl⟩ : ∃ k, v = n + k := ⟨v - n, by omega⟩
  have hk : k < C.gates.length := by
    have : C.size = C.gates.length := rfl
    omega
  obtain ⟨g, hgdef⟩ : ∃ g, g = C.gates[k] := ⟨_, rfl⟩
  have hg : C.gates[k]? = some g := by rw [hgdef]; exact List.getElem?_eq_getElem hk
  have hgm : g ∈ C.gates := by rw [hgdef]; exact List.getElem_mem hk
  have hFv : ∀ x : Fin n → Bool, W C x (n + k) =
      g.op.eval (g.inputs.map fun j => if j < n + k then W C x j else false) := fun x => W_gate C x k g hg
  have hsk := hmin (n + k) hv1 hv2
  have hconst : ∀ c : Bool, (∀ x : Fin n → Bool, W C x (n + k) = c) → False :=
    fun c h => hsk (skip_of_const C n id _ c h)
  have hval : ∀ q, (q < n + k → Rd C n (n + k) q) →
      (∀ x : Fin n → Bool, W C x (n + k) = if q < n + k then W C x q else false) → False :=
    fun q hq h => hsk (skip_of_val C n id (sok_id n) _ q hq h)
  have hrd : ∀ r, Rd C n (n + k) r ↔ Reads g r ∧ r < n + k := by
    intro r
    constructor
    · rintro ⟨k', g', hkk, hg', hr, hlt⟩
      have hk' : k' = k := by omega
      subst hk'
      rw [hg] at hg'
      cases hg'
      exact ⟨hr, hlt⟩
    · rintro ⟨hr, hlt⟩
      exact ⟨k, g, rfl, hg, hr, hlt⟩
  have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    have := (hC g hgm).1
    simpa using this
  have hlen := (hC g hgm).2
  rcases hop with ho | ho | ho
  · have hne : g.op ≠ GateOp.not := by rw [ho]; simp
    match hin : g.inputs, hlen with
    | [], _ => exact (hconst true (fun x => by rw [hFv x, ho, hin]; rfl)).elim
    | [a], _ =>
      exact (hval a (fun h => (hrd a).mpr ⟨Or.inr ⟨hne, by rw [hin]; simp⟩, h⟩)
        (fun x => by rw [hFv x, ho, hin]; simp [GateOp.eval])).elim
    | [a, b], _ =>
      by_cases ha : a < n + k
      · by_cases hb : b < n + k
        · by_cases hab : a = b
          · subst hab
            exact (hval a (fun h => (hrd a).mpr ⟨Or.inr ⟨hne, by rw [hin]; simp⟩, h⟩)
              (fun x => by rw [hFv x, ho, hin]; simp [GateOp.eval, ha])).elim
          · right
            refine ⟨a, b, false, hv1, hv2, ha, hb, hab,
              fun x => by rw [hFv x, ho, hin]; simp [GateOp.eval, ha, hb, bop], fun r => ?_⟩
            rw [hrd]
            constructor
            · rintro ⟨hr | hr, _⟩
              · exact absurd hr.1 hne
              · have := hr.2
                rw [hin] at this
                simpa using this
            · rintro (rfl | rfl)
              · exact ⟨Or.inr ⟨hne, by rw [hin]; simp⟩, ha⟩
              · exact ⟨Or.inr ⟨hne, by rw [hin]; simp⟩, hb⟩
        · exact (hconst false (fun x => by rw [hFv x, ho, hin]; simp [GateOp.eval, hb])).elim
      · exact (hconst false (fun x => by rw [hFv x, ho, hin]; simp [GateOp.eval, ha])).elim
    | _ :: _ :: _ :: _, hl => rw [hin] at hlen; simp at hlen
  · have hne : g.op ≠ GateOp.not := by rw [ho]; simp
    match hin : g.inputs, hlen with
    | [], _ => exact (hconst false (fun x => by rw [hFv x, ho, hin]; rfl)).elim
    | [a], _ =>
      exact (hval a (fun h => (hrd a).mpr ⟨Or.inr ⟨hne, by rw [hin]; simp⟩, h⟩)
        (fun x => by rw [hFv x, ho, hin]; simp [GateOp.eval])).elim
    | [a, b], _ =>
      by_cases ha : a < n + k
      · by_cases hb : b < n + k
        · by_cases hab : a = b
          · subst hab
            exact (hval a (fun h => (hrd a).mpr ⟨Or.inr ⟨hne, by rw [hin]; simp⟩, h⟩)
              (fun x => by rw [hFv x, ho, hin]; simp [GateOp.eval, ha])).elim
          · right
            refine ⟨a, b, true, hv1, hv2, ha, hb, hab,
              fun x => by rw [hFv x, ho, hin]; simp [GateOp.eval, ha, hb, bop], fun r => ?_⟩
            rw [hrd]
            constructor
            · rintro ⟨hr | hr, _⟩
              · exact absurd hr.1 hne
              · have := hr.2
                rw [hin] at this
                simpa using this
            · rintro (rfl | rfl)
              · exact ⟨Or.inr ⟨hne, by rw [hin]; simp⟩, ha⟩
              · exact ⟨Or.inr ⟨hne, by rw [hin]; simp⟩, hb⟩
        · exact (hval a (fun h => (hrd a).mpr ⟨Or.inr ⟨hne, by rw [hin]; simp⟩, h⟩)
            (fun x => by rw [hFv x, ho, hin]; simp [GateOp.eval, ha, hb])).elim
      · exact (hval b (fun h => (hrd b).mpr ⟨Or.inr ⟨hne, by rw [hin]; simp⟩, h⟩)
          (fun x => by rw [hFv x, ho, hin]; simp [GateOp.eval, ha])).elim
    | _ :: _ :: _ :: _, hl => rw [hin] at hlen; simp at hlen
  · cases hin : g.inputs with
    | nil => exact (hconst true (fun x => by rw [hFv x, ho, hin]; rfl)).elim
    | cons a tl =>
      by_cases ha : a < n + k
      · left
        refine ⟨a, hv1, hv2, ha, fun x => by rw [hFv x, ho, hin]; simp [GateOp.eval, ha], fun r => ?_⟩
        rw [hrd]
        constructor
        · rintro ⟨hr | hr, _⟩
          · have := hr.2
            rw [hin] at this
            simpa using this.symm
          · exact absurd ho hr.1
        · rintro rfl
          exact ⟨Or.inl ⟨ho, by rw [hin]; rfl⟩, ha⟩
      · exact (hconst true (fun x => by rw [hFv x, ho, hin]; simp [GateOp.eval, ha])).elim

def sg {n : ℕ} (i j : Fin n) (a b : Bool) : (Fin n → Bool) → (Fin n → Bool) :=
  fun x => Function.update (Function.update x i a) j b

theorem sg_j {n : ℕ} (i j : Fin n) (a b : Bool) (x : Fin n → Bool) : sg i j a b x j = b := by
  simp [sg]

theorem sg_i {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : Bool) (x : Fin n → Bool) : sg i j a b x i = a := by
  simp [sg, Function.update_of_ne hij]

theorem sg_o {n : ℕ} (i j : Fin n) (a b : Bool) (x : Fin n → Bool) (l : Fin n) (h1 : l ≠ i) (h2 : l ≠ j) :
    sg i j a b x l = x l := by
  simp [sg, Function.update_of_ne h2, Function.update_of_ne h1]

theorem sg_sok {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : Bool) : SOK (sg i j a b) := by
  intro l
  by_cases h2 : l = j
  · subst h2
    exact Or.inl ⟨b, fun x => sg_j i l a b x⟩
  · by_cases h1 : l = i
    · subst h1
      exact Or.inl ⟨a, fun x => sg_i l j hij a b x⟩
    · exact Or.inr (fun x => sg_o i j a b x l h1 h2)

theorem F_input (C : Circuit) {n : ℕ} (σ : (Fin n → Bool) → (Fin n → Bool)) (l : Fin n) (x : Fin n → Bool) :
    F C σ l.val x = σ x l := W_input C (σ x) l

theorem F_not {C : Circuit} {n v p : ℕ} (h : NotG C n v p) (σ : (Fin n → Bool) → (Fin n → Bool))
    (x : Fin n → Bool) : F C σ v x = !F C σ p x := h.2.2.2.1 (σ x)

theorem F_bin {C : Circuit} {n v p q : ℕ} {o : Bool} (h : BinG C n v p q o)
    (σ : (Fin n → Bool) → (Fin n → Bool)) (x : Fin n → Bool) :
    F C σ v x = bop o (F C σ p x) (F C σ q x) := h.2.2.2.2.2.1 (σ x)

def Lit (C : Circuit) (n l p : ℕ) : Prop := p = l ∨ NotG C n p l

theorem lit_i {C : Circuit} {n : ℕ} (i j : Fin n) (hij : i ≠ j) {p : ℕ} (h : Lit C n i.val p) :
    ∃ e : Bool, ∀ (a b : Bool) (x : Fin n → Bool), F C (sg i j a b) p x = xor a e := by
  rcases h with rfl | h
  · exact ⟨false, fun a b x => by rw [F_input, sg_i i j hij]; simp⟩
  · exact ⟨true, fun a b x => by rw [F_not h, F_input, sg_i i j hij]; simp⟩

theorem lit_j {C : Circuit} {n : ℕ} (i j : Fin n) {p : ℕ} (h : Lit C n j.val p) :
    ∃ e : Bool, ∀ (a b : Bool) (x : Fin n → Bool), F C (sg i j a b) p x = xor b e := by
  rcases h with rfl | h
  · exact ⟨false, fun a b x => by rw [F_input, sg_j]; simp⟩
  · exact ⟨true, fun a b x => by rw [F_not h, F_input, sg_j]; simp⟩

theorem notnot {C : Circuit} {n : ℕ} (hmin : Min C n) {v p p' : ℕ} (h1 : NotG C n v p) (h2 : NotG C n p p') :
    False := by
  apply hmin v h1.1 h1.2.1
  have he : ∀ x : Fin n → Bool, W C x v = W C x p' := fun x => by
    rw [h1.2.2.2.1 x, h2.2.2.2.1 x, Bool.not_not]
  by_cases hp : p' < n
  · exact Or.inr (Or.inl (Or.inr ⟨⟨p', hp⟩, funext fun x => (he x).trans (W_input C x ⟨p', hp⟩)⟩))
  · exact Or.inr (Or.inr ⟨p', by omega, by have := h2.2.2.1; have := h1.2.2.1; omega,
      fun hu => hu.2 p ((h2.2.2.2.2 p').mpr rfl), funext fun x => (he x).symm⟩)

theorem lit_not_bin {C : Circuit} {n l v p q : ℕ} {o : Bool} (h : Lit C n l v) (hb : BinG C n v p q o)
    (hl : l < n) : False := by
  rcases h with h | h
  · have := hb.1
    omega
  · have e1 := (h.2.2.2.2 p).mp ((hb.2.2.2.2.2.2 p).mpr (Or.inl rfl))
    have e2 := (h.2.2.2.2 q).mp ((hb.2.2.2.2.2.2 q).mpr (Or.inr rfl))
    exact hb.2.2.2.2.1 (e1.trans e2.symm)

theorem lit_unique {C : Circuit} {n : ℕ} {i j : Fin n} {r : ℕ} (h1 : Lit C n i.val r) (h2 : Lit C n j.val r)
    (hij : i ≠ j) : False := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hij (Fin.ext (h1.symm.trans h2))
  · have := h2.1
    have := i.isLt
    omega
  · have := h1.1
    have := j.isLt
    omega
  · exact hij (Fin.ext ((h1.2.2.2.2 j.val).mp ((h2.2.2.2.2 j.val).mpr rfl)).symm)

theorem noconst {n : ℕ} (G : Bool → Bool → (Fin n → Bool) → Bool)
    (hP : ∀ a1 b1 a2 b2 : Bool, G a1 b1 = G a2 b2 → a1 = a2 ∧ b1 = b2)
    (h : ∀ a b : Bool, ∃ c : Bool, G a b = fun _ => c) : False := by
  obtain ⟨c00, h00⟩ := h false false
  obtain ⟨c01, h01⟩ := h false true
  obtain ⟨c10, h10⟩ := h true false
  by_cases e1 : c00 = c01
  · have := (hP false false false true (by rw [h00, h01, e1])).2
    cases this
  · by_cases e2 : c00 = c10
    · have := (hP false false true false (by rw [h00, h10, e2])).1
      cases this
    · have e3 : c01 = c10 := by
        cases c00 <;> cases c01 <;> cases c10 <;> simp_all
      have := (hP false true true false (by rw [h01, h10, e3])).1
      cases this

theorem pig (o e1 e2 o' e1' e2' : Bool) : ∃ a1 b1 a2 b2 : Bool, ¬(a1 = a2 ∧ b1 = b2) ∧
    bop o (xor a1 e1) (xor b1 e2) = bop o (xor a2 e1) (xor b2 e2) ∧
    bop o' (xor a1 e1') (xor b1 e2') = bop o' (xor a2 e1') (xor b2 e2') := by
  revert o e1 e2 o' e1' e2'
  decide

theorem cga (o e1 e2 b b' : Bool) :
    bop o (xor (xor e1 o) e1) (xor b e2) = bop o (xor (xor e1 o) e1) (xor b' e2) := by
  revert o e1 e2 b b'
  decide

theorem cgb (o e1 e2 a a' : Bool) :
    bop o (xor a e1) (xor (xor e2 o) e2) = bop o (xor a' e1) (xor (xor e2 o) e2) := by
  revert o e1 e2 a a'
  decide

theorem binstep {n : ℕ} {F1z F2z F1r F2r F1q F2q : (Fin n → Bool) → Bool} {o c1 c2 : Bool}
    (hq : (∃ c : Bool, F1q = fun _ => c) ∨ (∃ c : Bool, F2q = fun _ => c) ∨ F1q = F2q)
    (h1 : F1r = fun _ => c1) (h2 : F2r = fun _ => c2)
    (hz1 : ∀ x, F1z x = bop o (F1r x) (F1q x)) (hz2 : ∀ x, F2z x = bop o (F2r x) (F2q x)) :
    (∃ c : Bool, F1z = fun _ => c) ∨ (∃ c : Bool, F2z = fun _ => c) ∨ F1z = F2z := by
  have e1 : (∃ c : Bool, F1z = fun _ => c) ∨ F1z = F1q := by
    cases o <;> cases c1
    · left; exact ⟨false, funext fun x => by rw [hz1, h1]; rfl⟩
    · right; funext x; rw [hz1, h1]; rfl
    · right; funext x; rw [hz1, h1]; rfl
    · left; exact ⟨true, funext fun x => by rw [hz1, h1]; rfl⟩
  have e2 : (∃ c : Bool, F2z = fun _ => c) ∨ F2z = F2q := by
    cases o <;> cases c2
    · left; exact ⟨false, funext fun x => by rw [hz2, h2]; rfl⟩
    · right; funext x; rw [hz2, h2]; rfl
    · right; funext x; rw [hz2, h2]; rfl
    · left; exact ⟨true, funext fun x => by rw [hz2, h2]; rfl⟩
  rcases e1 with h | h
  · exact Or.inl h
  · rcases e2 with h' | h'
    · exact Or.inr (Or.inl h')
    · rcases hq with ⟨c, hc⟩ | ⟨c, hc⟩ | he
      · left; exact ⟨c, h.trans hc⟩
      · right; left; exact ⟨c, h'.trans hc⟩
      · right; right; rw [h, h', he]

theorem eqprop (C : Circuit) (hC : FanInTwo C) (n : ℕ) (hmin : Min C n)
    (σ1 σ2 : (Fin n → Bool) → (Fin n → Bool)) (X : ℕ → Prop)
    (hin : ∀ l : Fin n, ¬ X l.val → ∀ x, σ1 x l = σ2 x l)
    (hloc : ∀ v, n ≤ v → v < n + C.size → ¬ X v → (∃ r, X r ∧ Rd C n v r) →
      (∀ r, Rd C n v r → ¬ X r → F C σ1 r = F C σ2 r) → F C σ1 v = F C σ2 v) :
    ∀ z, ¬ X z → F C σ1 z = F C σ2 z := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    intro hXz
    by_cases hz1 : z < n
    · funext x
      exact (F_input C σ1 ⟨z, hz1⟩ x).trans ((hin ⟨z, hz1⟩ hXz x).trans (F_input C σ2 ⟨z, hz1⟩ x).symm)
    · by_cases hz2 : z < n + C.size
      · have hrlt : ∀ r, Rd C n z r → r < z := fun r ⟨_, _, _, _, _, h⟩ => h
        by_cases hr : ∃ r, X r ∧ Rd C n z r
        · exact hloc z (by omega) hz2 hXz hr (fun r hrd hXr => ih r (hrlt r hrd) hXr)
        · rcases view C hC n hmin z (by omega) hz2 with ⟨p, hn'⟩ | ⟨p, q, o, hb'⟩
          · have rdp : Rd C n z p := (hn'.2.2.2.2 p).mpr rfl
            have e := ih p hn'.2.2.1 (fun hx => hr ⟨p, hx, rdp⟩)
            funext x
            rw [F_not hn', F_not hn', e]
          · have rdp : Rd C n z p := (hb'.2.2.2.2.2.2 p).mpr (Or.inl rfl)
            have rdq : Rd C n z q := (hb'.2.2.2.2.2.2 q).mpr (Or.inr rfl)
            have e1 := ih p hb'.2.2.1 (fun hx => hr ⟨p, hx, rdp⟩)
            have e2 := ih q hb'.2.2.2.1 (fun hx => hr ⟨q, hx, rdq⟩)
            funext x
            rw [F_bin hb', F_bin hb', e1, e2]
      · funext x
        exact (W_ge C (σ1 x) z (by omega)).trans (W_ge C (σ2 x) z (by omega)).symm

theorem const_false (n : ℕ) : HasCircuitSize n (fun _ : Fin n → Bool => false) 0 :=
  ⟨⟨[], n⟩, fun g hg => by simp at hg, le_rfl, fun x => Wl_ge [] x n (by simp)⟩

theorem const_true (n : ℕ) : HasCircuitSize n (fun _ : Fin n → Bool => true) 1 :=
  ⟨⟨[⟨GateOp.and, []⟩], n⟩, fun g hg => by simp at hg; subst hg; simp, by simp [Circuit.size], fun x => by
    show Wl ([] ++ [⟨GateOp.and, []⟩]) x (n + ([] : List Gate).length) = true
    rw [Wl_snoc_new]
    rfl⟩

theorem find_g (C : Circuit) (hC : FanInTwo C) (n : ℕ) (hn : 4 ≤ n) (hmin : Min C n)
    (f : (Fin n → Bool) → Bool) (hf : ∀ x : Fin n → Bool, W C x C.output = f x)
    (hpf : ∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool),
      (fun x : Fin n → Bool => f (sg i j a₁ b₁ x)) = (fun x : Fin n → Bool => f (sg i j a₂ b₂ x)) →
      a₁ = a₂ ∧ b₁ = b₂) :
    ∃ (g p q : ℕ) (o : Bool) (i j : Fin n), i < j ∧ BinG C n g p q o ∧
      ((Lit C n i.val p ∧ Lit C n j.val q) ∨ (Lit C n j.val p ∧ Lit C n i.val q)) := by
  classical
  have hex : ∃ v, ∃ p q o, BinG C n v p q o := by
    by_contra hno
    have hallnot : ∀ v, n ≤ v → v < n + C.size → ∃ p, NotG C n v p := fun v h1 h2 =>
      (view C hC n hmin v h1 h2).resolve_right (fun ⟨p, q, o, h⟩ => hno ⟨v, p, q, o, h⟩)
    have hl : ∃ l : Fin n, ∀ x y : Fin n → Bool, x l = y l → f x = f y := by
      by_cases h1 : C.output < n
      · exact ⟨⟨C.output, h1⟩, fun x y h => (hf x).symm.trans ((W_input C x ⟨C.output, h1⟩).trans
          (h.trans ((W_input C y ⟨C.output, h1⟩).symm.trans (hf y))))⟩
      · by_cases h2 : C.output < n + C.size
        · obtain ⟨p, hp⟩ := hallnot C.output (by omega) h2
          by_cases h3 : p < n
          · have ex : ∀ z : Fin n → Bool, f z = !z ⟨p, h3⟩ := fun z =>
              (hf z).symm.trans ((hp.2.2.2.1 z).trans (congrArg (fun t => !t) (W_input C z ⟨p, h3⟩)))
            exact ⟨⟨p, h3⟩, fun x y h => by rw [ex x, ex y, h]⟩
          · obtain ⟨p', hp'⟩ := hallnot p (by omega) (by have := hp.2.2.1; omega)
            exact (notnot hmin hp hp').elim
        · exact ⟨⟨0, by omega⟩, fun x y _ => by
            rw [← hf x, ← hf y, W_ge C x _ (by omega), W_ge C y _ (by omega)]⟩
    obtain ⟨l, hl⟩ := hl
    obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j : Fin n, i < j ∧ i ≠ l ∧ j ≠ l := by
      rcases (by omega : l.val = 0 ∨ l.val = 1 ∨ 2 ≤ l.val) with h0 | h0 | h0
      · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, Fin.mk_lt_mk.mpr (by omega),
          fun h => by have := congrArg Fin.val h; simp at this; omega,
          fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, Fin.mk_lt_mk.mpr (by omega),
          fun h => by have := congrArg Fin.val h; simp at this; omega,
          fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.mpr (by omega),
          fun h => by have := congrArg Fin.val h; simp at this; omega,
          fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    have := (hpf i j hij false false true true (funext fun x => hl _ _ (by
      rw [sg_o i j false false x l (Ne.symm hi) (Ne.symm hj), sg_o i j true true x l (Ne.symm hi) (Ne.symm hj)]))).1
    cases this
  obtain ⟨v0, ⟨p, q, o, hb⟩, hv0min⟩ : ∃ v0, (∃ p q o, BinG C n v0 p q o) ∧
      ∀ w < v0, ¬ ∃ p q o, BinG C n w p q o :=
    ⟨Nat.find hex, Nat.find_spec hex, fun w hw => Nat.find_min hex hw⟩
  have hnotlt : ∀ w, n ≤ w → w < v0 → ∃ p, NotG C n w p := fun w h1 h2 =>
    (view C hC n hmin w h1 (by have := hb.2.1; omega)).resolve_right (hv0min w h2)
  have hlit : ∀ r, r < v0 → ∃ l : Fin n, Lit C n l.val r := by
    intro r hr
    by_cases h1 : r < n
    · exact ⟨⟨r, h1⟩, Or.inl rfl⟩
    · obtain ⟨r', hr'⟩ := hnotlt r (by omega) hr
      by_cases h2 : r' < n
      · exact ⟨⟨r', h2⟩, Or.inr hr'⟩
      · obtain ⟨r'', hr''⟩ := hnotlt r' (by omega) (by have := hr'.2.2.1; omega)
        exact (notnot hmin hr' hr'').elim
  obtain ⟨la, hla⟩ := hlit p hb.2.2.1
  obtain ⟨lb, hlb⟩ := hlit q hb.2.2.2.1
  have hne : la ≠ lb := by
    intro h
    subst h
    rcases hla with hpa | hpa <;> rcases hlb with hqb | hqb
    · exact hb.2.2.2.2.1 (hpa.trans hqb.symm)
    · exact hmin v0 hb.1 hb.2.1 (skip_of_const C n id v0 o (fun x => by
        show W C x v0 = o
        rw [hb.2.2.2.2.2.1 x, hqb.2.2.2.1 x, hpa]
        generalize W C x la.val = y
        cases o <;> cases y <;> rfl))
    · exact hmin v0 hb.1 hb.2.1 (skip_of_const C n id v0 o (fun x => by
        show W C x v0 = o
        rw [hb.2.2.2.2.2.1 x, hpa.2.2.2.1 x, hqb]
        generalize W C x la.val = y
        cases o <;> cases y <;> rfl))
    · rcases Nat.lt_or_gt_of_ne hb.2.2.2.2.1 with hlt | hlt
      · exact hmin q hqb.1 hqb.2.1 (Or.inr (Or.inr ⟨p, hpa.1, hlt,
          fun hu => hu.2 v0 ((hb.2.2.2.2.2.2 p).mpr (Or.inl rfl)), funext fun x => by
            show W C x p = W C x q
            rw [hpa.2.2.2.1 x, hqb.2.2.2.1 x]⟩))
      · exact hmin p hpa.1 hpa.2.1 (Or.inr (Or.inr ⟨q, hqb.1, hlt,
          fun hu => hu.2 v0 ((hb.2.2.2.2.2.2 q).mpr (Or.inr rfl)), funext fun x => by
            show W C x q = W C x p
            rw [hpa.2.2.2.1 x, hqb.2.2.2.1 x]⟩))
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨v0, p, q, o, la, lb, h, hb, Or.inl ⟨hla, hlb⟩⟩
  · exact ⟨v0, p, q, o, lb, la, h, hb, Or.inr ⟨hla, hlb⟩⟩

def XX (C : Circuit) (n i j r : ℕ) : Prop := Lit C n i r ∨ Lit C n j r

def PCC (C : Circuit) (n i j g r : ℕ) : Prop := XX C n i j r ∨ r = g

theorem core (C : Circuit) (hC : FanInTwo C) (n : ℕ) (hmin : Min C n)
    (g p q : ℕ) (o : Bool) (i j : Fin n) (hij : i ≠ j) (hb : BinG C n g p q o)
    (hlit : (Lit C n i.val p ∧ Lit C n j.val q) ∨ (Lit C n j.val p ∧ Lit C n i.val q))
    (hP : ∀ a1 b1 a2 b2 : Bool, F C (sg i j a1 b1) C.output = F C (sg i j a2 b2) C.output →
      a1 = a2 ∧ b1 = b2) :
    (∀ a b : Bool, F C (sg i j a b) C.output = (fun _ => true) ∨
      HasCircuitSize n (F C (sg i j a b) C.output) (C.size - 4)) ∧
    (∀ a1 b1 a2 b2 : Bool, ¬ (a1 = a2 ∧ b1 = b2) →
      ((∃ c : Bool, F C (sg i j a1 b1) C.output = fun _ => c) ∨
        HasCircuitSize n (F C (sg i j a1 b1) C.output) (C.size - 5)) ∨
      ((∃ c : Bool, F C (sg i j a2 b2) C.output = fun _ => c) ∨
        HasCircuitSize n (F C (sg i j a2 b2) C.output) (C.size - 5))) := by
  have hg1 := hb.1
  have hg2 := hb.2.1
  have hσ : ∀ a b, SOK (sg i j a b) := fun a b => sg_sok i j hij a b
  have hgform : ∃ e1 e2 : Bool, ∀ (a b : Bool) (x : Fin n → Bool),
      F C (sg i j a b) g x = bop o (xor a e1) (xor b e2) := by
    rcases hlit with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨e1, he1⟩ := lit_i i j hij h1
      obtain ⟨e2, he2⟩ := lit_j i j h2
      exact ⟨e1, e2, fun a b x => by rw [F_bin hb, he1, he2]⟩
    · obtain ⟨e2, he2⟩ := lit_j i j h1
      obtain ⟨e1, he1⟩ := lit_i i j hij h2
      exact ⟨e1, e2, fun a b x => by rw [F_bin hb, he2, he1, bop_comm]⟩
  have hXc : ∀ r, XX C n i.val j.val r → ∀ a b : Bool, ∃ c : Bool, F C (sg i j a b) r = fun _ => c := by
    intro r hr a b
    rcases hr with h | h
    · obtain ⟨e, he⟩ := lit_i i j hij h
      exact ⟨xor a e, funext (he a b)⟩
    · obtain ⟨e, he⟩ := lit_j i j h
      exact ⟨xor b e, funext (he a b)⟩
  have hPCc : ∀ r, PCC C n i.val j.val g r → ∀ a b : Bool, ∃ c : Bool, F C (sg i j a b) r = fun _ => c := by
    intro r hr a b
    rcases hr with h | h
    · exact hXc r h a b
    · obtain ⟨e1, e2, he⟩ := hgform
      rw [h]
      exact ⟨_, funext (he a b)⟩
  have hPCout : ¬ PCC C n i.val j.val g C.output := fun h =>
    noconst (fun a b => F C (sg i j a b) C.output) hP (fun a b => hPCc _ h a b)
  have hXg : ¬ XX C n i.val j.val g := by
    intro h
    rcases h with h | h
    · exact lit_not_bin h hb i.isLt
    · exact lit_not_bin h hb j.isLt
  have hXp : XX C n i.val j.val p := by
    rcases hlit with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hrdp : Rd C n g p := (hb.2.2.2.2.2.2 p).mpr (Or.inl rfl)
  have hA : ∃ t u, t ≠ u ∧ t ≠ g ∧ u ≠ g ∧ n ≤ t ∧ t < n + C.size ∧ n ≤ u ∧ u < n + C.size ∧
      ¬ XX C n i.val j.val t ∧ ¬ XX C n i.val j.val u ∧
      (∃ r, XX C n i.val j.val r ∧ Rd C n t r) ∧ (∃ r, XX C n i.val j.val r ∧ Rd C n u r) := by
    by_contra hno
    have hAg : n ≤ g ∧ g < n + C.size ∧ ¬ XX C n i.val j.val g ∧ ∃ r, XX C n i.val j.val r ∧ Rd C n g r :=
      ⟨hg1, hg2, hXg, p, hXp, hrdp⟩
    obtain ⟨h, hAh, hall⟩ : ∃ h, (n ≤ h ∧ h < n + C.size ∧ ¬ XX C n i.val j.val h ∧
        ∃ r, XX C n i.val j.val r ∧ Rd C n h r) ∧
        ∀ v, (n ≤ v ∧ v < n + C.size ∧ ¬ XX C n i.val j.val v ∧ ∃ r, XX C n i.val j.val r ∧ Rd C n v r) →
          v = g ∨ v = h := by
      by_cases hex : ∃ h, (n ≤ h ∧ h < n + C.size ∧ ¬ XX C n i.val j.val h ∧
          ∃ r, XX C n i.val j.val r ∧ Rd C n h r) ∧ h ≠ g
      · obtain ⟨h, hAh, hhg⟩ := hex
        refine ⟨h, hAh, fun v hv => ?_⟩
        by_contra hc
        obtain ⟨hc1, hc2⟩ := not_or.mp hc
        exact hno ⟨h, v, fun e => hc2 e.symm, hhg, hc1, hAh.1, hAh.2.1, hv.1, hv.2.1, hAh.2.2.1,
          hv.2.2.1, hAh.2.2.2, hv.2.2.2⟩
      · exact ⟨g, hAg, fun v hv => Or.inl (by
          by_contra hc
          exact hex ⟨v, hv, hc⟩)⟩
    obtain ⟨e1, e2, hge⟩ := hgform
    obtain ⟨a1, b1, a2, b2, hne, hgeq, hhloc⟩ : ∃ a1 b1 a2 b2 : Bool, ¬(a1 = a2 ∧ b1 = b2) ∧
        F C (sg i j a1 b1) g = F C (sg i j a2 b2) g ∧
        ((∀ r, Rd C n h r → ¬ XX C n i.val j.val r → F C (sg i j a1 b1) r = F C (sg i j a2 b2) r) →
          F C (sg i j a1 b1) h = F C (sg i j a2 b2) h) := by
      rcases view C hC n hmin h hAh.1 hAh.2.1 with ⟨p', hn'⟩ | ⟨p', q', o', hb'⟩
      · exfalso
        obtain ⟨r, hXr, hrd⟩ := hAh.2.2.2
        have hrp : r = p' := (hn'.2.2.2.2 r).mp hrd
        rw [hrp] at hXr
        rcases hXr with hl | hl
        · rcases hl with hl' | hl'
          · rw [hl'] at hn'
            exact hAh.2.2.1 (Or.inl (Or.inr hn'))
          · exact notnot hmin hn' hl'
        · rcases hl with hl' | hl'
          · rw [hl'] at hn'
            exact hAh.2.2.1 (Or.inr (Or.inr hn'))
          · exact notnot hmin hn' hl'
      · have opeq : ∀ (a1 b1 a2 b2 : Bool) (r : ℕ), Rd C n h r → (Lit C n i.val r → a1 = a2) →
            (Lit C n j.val r → b1 = b2) →
            (∀ r, Rd C n h r → ¬ XX C n i.val j.val r → F C (sg i j a1 b1) r = F C (sg i j a2 b2) r) →
            F C (sg i j a1 b1) r = F C (sg i j a2 b2) r := by
          intro a1 b1 a2 b2 r hrd hi hj hyp
          by_cases h1 : Lit C n i.val r
          · obtain ⟨e, he⟩ := lit_i i j hij h1
            funext x
            rw [he, he, hi h1]
          · by_cases h2 : Lit C n j.val r
            · obtain ⟨e, he⟩ := lit_j i j h2
              funext x
              rw [he, he, hj h2]
            · exact hyp r hrd (fun hx => hx.elim h1 h2)
        have rdp' : Rd C n h p' := (hb'.2.2.2.2.2.2 p').mpr (Or.inl rfl)
        have rdq' : Rd C n h q' := (hb'.2.2.2.2.2.2 q').mpr (Or.inr rfl)
        by_cases hB : Lit C n j.val p' ∨ Lit C n j.val q'
        · by_cases hAA : Lit C n i.val p' ∨ Lit C n i.val q'
          · have hform : ∃ e1' e2' : Bool, ∀ (a b : Bool) (x : Fin n → Bool),
                F C (sg i j a b) h x = bop o' (xor a e1') (xor b e2') := by
              rcases hB with hBp | hBq
              · rcases hAA with hAp | hAq
                · exact (lit_unique hAp hBp hij).elim
                · obtain ⟨e2', he2'⟩ := lit_j i j hBp
                  obtain ⟨e1', he1'⟩ := lit_i i j hij hAq
                  exact ⟨e1', e2', fun a b x => by rw [F_bin hb', he2', he1', bop_comm]⟩
              · rcases hAA with hAp | hAq
                · obtain ⟨e1', he1'⟩ := lit_i i j hij hAp
                  obtain ⟨e2', he2'⟩ := lit_j i j hBq
                  exact ⟨e1', e2', fun a b x => by rw [F_bin hb', he1', he2']⟩
                · exact (lit_unique hAq hBq hij).elim
            obtain ⟨e1', e2', hhe⟩ := hform
            obtain ⟨a1, b1, a2, b2, hne, h1, h2⟩ := pig o e1 e2 o' e1' e2'
            exact ⟨a1, b1, a2, b2, hne, funext fun x => by rw [hge, hge, h1],
              fun _ => funext fun x => by rw [hhe, hhe, h2]⟩
          · refine ⟨false, xor e2 o, true, xor e2 o, by simp,
              funext fun x => by rw [hge, hge]; exact cgb o e1 e2 false true, fun hyp => ?_⟩
            funext x
            rw [F_bin hb', F_bin hb',
              opeq false (xor e2 o) true (xor e2 o) p' rdp' (fun hl => (hAA (Or.inl hl)).elim) (fun _ => rfl) hyp,
              opeq false (xor e2 o) true (xor e2 o) q' rdq' (fun hl => (hAA (Or.inr hl)).elim) (fun _ => rfl) hyp]
        · refine ⟨xor e1 o, false, xor e1 o, true, by simp,
            funext fun x => by rw [hge, hge]; exact cga o e1 e2 false true, fun hyp => ?_⟩
          funext x
          rw [F_bin hb', F_bin hb',
            opeq (xor e1 o) false (xor e1 o) true p' rdp' (fun _ => rfl) (fun hl => (hB (Or.inl hl)).elim) hyp,
            opeq (xor e1 o) false (xor e1 o) true q' rdq' (fun _ => rfl) (fun hl => (hB (Or.inr hl)).elim) hyp]
    have heq := eqprop C hC n hmin (sg i j a1 b1) (sg i j a2 b2) (XX C n i.val j.val)
      (fun l hl x => by
        have h1 : l ≠ i := fun e => hl (Or.inl (Or.inl (congrArg Fin.val e)))
        have h2 : l ≠ j := fun e => hl (Or.inr (Or.inl (congrArg Fin.val e)))
        rw [sg_o i j a1 b1 x l h1 h2, sg_o i j a2 b2 x l h1 h2])
      (fun v hv1 hv2 hXv hr hyp => by
        rcases hall v ⟨hv1, hv2, hXv, hr⟩ with hv | hv
        · rw [hv]; exact hgeq
        · rw [hv] at hyp ⊢; exact hhloc hyp)
      C.output (fun hx => hPCout (Or.inl hx))
    exact hne (hP a1 b1 a2 b2 heq)
  obtain ⟨t, u, htu, htg, hug, ht1, ht2, hu1, hu2, hXt, hXu, hrt, hru⟩ := hA
  have h4 : ∃ w, n ≤ w ∧ w < n + C.size ∧ (∃ r, PCC C n i.val j.val g r ∧ Rd C n w r) ∧
      w ≠ g ∧ w ≠ t ∧ w ≠ u := by
    by_cases hN : ∃ N, n ≤ N ∧ XX C n i.val j.val N
    · obtain ⟨N, hN1, hXN⟩ := hN
      have hNl : ∃ l, (l = i.val ∨ l = j.val) ∧ NotG C n N l := by
        rcases hXN with h | h
        · rcases h with h | h
          · exact absurd h (by have := i.isLt; omega)
          · exact ⟨i.val, Or.inl rfl, h⟩
        · rcases h with h | h
          · exact absurd h (by have := j.isLt; omega)
          · exact ⟨j.val, Or.inr rfl, h⟩
      obtain ⟨l, hl, hNn⟩ := hNl
      refine ⟨N, hN1, hNn.2.1, ⟨l, ?_, (hNn.2.2.2.2 l).mpr rfl⟩, ?_, ?_, ?_⟩
      · rcases hl with hl | hl
        · exact Or.inl (Or.inl (Or.inl hl))
        · exact Or.inl (Or.inr (Or.inl hl))
      · intro e; rw [e] at hXN; exact hXg hXN
      · intro e; rw [e] at hXN; exact hXt hXN
      · intro e; rw [e] at hXN; exact hXu hXN
    · have hXin : ∀ r, XX C n i.val j.val r → r = i.val ∨ r = j.val := by
        intro r hr
        rcases hr with h | h
        · rcases h with h | h
          · exact Or.inl h
          · exact (hN ⟨r, h.1, Or.inl (Or.inr h)⟩).elim
        · rcases h with h | h
          · exact Or.inr h
          · exact (hN ⟨r, h.1, Or.inr (Or.inr h)⟩).elim
      have hgrd : ∃ w, Rd C n w g := by
        by_contra hc
        exact hmin g hg1 hg2 (Or.inl ⟨fun e => hPCout (Or.inr e.symm), fun v hv => hc ⟨v, hv⟩⟩)
      obtain ⟨w, hw⟩ := hgrd
      have hwgate : n ≤ w ∧ w < n + C.size := by
        obtain ⟨k, g', hk, hg', _, _⟩ := hw
        have := lt_of_getElem_some hg'
        have hsz : C.size = C.gates.length := rfl
        exact ⟨by omega, by omega⟩
      have hwg : g < w := by
        obtain ⟨k, g', _, _, _, hlt⟩ := hw
        exact hlt
      have hgW : ∀ x : Fin n → Bool, W C x g = bop o (x i) (x j) := by
        intro x
        have hpq : (p = i.val ∧ q = j.val) ∨ (p = j.val ∧ q = i.val) := by
          rcases hlit with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            exact ⟨h1.resolve_right (fun hh => hN ⟨p, hh.1, Or.inl (Or.inr hh)⟩),
              h2.resolve_right (fun hh => hN ⟨q, hh.1, Or.inr (Or.inr hh)⟩)⟩
          · right
            exact ⟨h1.resolve_right (fun hh => hN ⟨p, hh.1, Or.inr (Or.inr hh)⟩),
              h2.resolve_right (fun hh => hN ⟨q, hh.1, Or.inl (Or.inr hh)⟩)⟩
        rcases hpq with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [hb.2.2.2.2.2.1 x, e1, e2, W_input, W_input]
        · rw [hb.2.2.2.2.2.1 x, e1, e2, W_input, W_input, bop_comm]
      have hwX : ¬ ∃ r, XX C n i.val j.val r ∧ Rd C n w r := by
        rintro ⟨r, hXr, hrd⟩
        have hr := hXin r hXr
        have hrn : r < n := by
          rcases hr with e | e
          · rw [e]; exact i.isLt
          · rw [e]; exact j.isLt
        have hrg : r ≠ g := by omega
        rcases view C hC n hmin w hwgate.1 hwgate.2 with ⟨p', hn'⟩ | ⟨p', q', o', hb'⟩
        · have e1 := (hn'.2.2.2.2 g).mp hw
          have e2 := (hn'.2.2.2.2 r).mp hrd
          exact hrg (e2.trans e1.symm)
        · have e1 := (hb'.2.2.2.2.2.2 g).mp hw
          have e2 := (hb'.2.2.2.2.2.2 r).mp hrd
          have hWw : ∀ x : Fin n → Bool, W C x w = bop o' (W C x r) (W C x g) := by
            intro x
            rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
            · exact absurd (e2.trans e1.symm) hrg
            · rw [hb'.2.2.2.2.2.1 x, ← e1, ← e2, bop_comm]
            · rw [hb'.2.2.2.2.2.1 x, ← e1, ← e2]
            · exact absurd (e2.trans e1.symm) hrg
          have hWr : ∀ x : Fin n → Bool, W C x r = x i ∨ W C x r = x j := by
            intro x
            rcases hr with e | e
            · left; rw [e, W_input]
            · right; rw [e, W_input]
          by_cases hoo : o = o'
          · apply hmin w hwgate.1 hwgate.2
            refine Or.inr (Or.inr ⟨g, hg1, hwg, fun hu => hu.2 w hw, funext fun x => ?_⟩)
            show W C x g = W C x w
            rw [hWw x, hgW x, ← hoo]
            rcases hWr x with e | e <;> rw [e] <;> generalize x i = A <;> generalize x j = B <;>
              cases o <;> cases A <;> cases B <;> rfl
          · apply hmin w hwgate.1 hwgate.2
            refine Or.inr (Or.inl (Or.inr ⟨⟨r, hrn⟩, funext fun x => ?_⟩))
            show W C x w = x ⟨r, hrn⟩
            have hxr : x ⟨r, hrn⟩ = W C x r := (W_input C x ⟨r, hrn⟩).symm
            rw [hxr, hWw x, hgW x]
            rcases hWr x with e | e <;> rw [e] <;> generalize x i = A <;> generalize x j = B <;>
              cases o <;> cases o' <;> cases A <;> cases B <;> first | rfl | exact absurd rfl hoo
      refine ⟨w, hwgate.1, hwgate.2, ⟨g, Or.inr rfl, hw⟩, by omega, ?_, ?_⟩
      · intro e; rw [e] at hwX; exact hwX hrt
      · intro e; rw [e] at hwX; exact hwX hru
  obtain ⟨w4, hw1, hw2, hw4r, hw4g, hw4t, hw4u⟩ := h4
  have hskip : ∀ v, (∃ r, PCC C n i.val j.val g r ∧ Rd C n v r) → ∀ a b : Bool, Skip C n (sg i j a b) v := by
    rintro v ⟨r, hr, hrd⟩ a b
    obtain ⟨c, hc⟩ := hPCc r hr a b
    exact touched_skip C hC n _ (hσ a b) v r hrd c hc
  have hT : ∀ v ∈ ({g, t, u, w4} : Finset ℕ), n ≤ v ∧ v < n + C.size ∧
      ∃ r, PCC C n i.val j.val g r ∧ Rd C n v r := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with e | e | e | e
    · rw [e]; exact ⟨hg1, hg2, p, Or.inl hXp, hrdp⟩
    · rw [e]; obtain ⟨r, h1, h2⟩ := hrt; exact ⟨ht1, ht2, r, Or.inl h1, h2⟩
    · rw [e]; obtain ⟨r, h1, h2⟩ := hru; exact ⟨hu1, hu2, r, Or.inl h1, h2⟩
    · rw [e]; exact ⟨hw1, hw2, hw4r⟩
  have hcard4 : ({g, t, u, w4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm htg, Ne.symm hug, Ne.symm hw4g]),
      Finset.card_insert_of_notMem (by simp [htu, Ne.symm hw4t]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hw4u]), Finset.card_singleton]
  constructor
  · intro a b
    by_cases hnt : F C (sg i j a b) C.output = fun _ => true
    · exact Or.inl hnt
    · right
      have := prune C hC n (sg i j a b) (hσ a b) {g, t, u, w4}
        (fun v hv => ⟨(hT v hv).1, (hT v hv).2.1, hskip v (hT v hv).2.2 a b⟩) hnt
      rwa [hcard4] at this
  · intro a1 b1 a2 b2 hne
    have hL : (∃ c : Bool, F C (sg i j a1 b1) C.output = fun _ => c) ∨
        (∃ c : Bool, F C (sg i j a2 b2) C.output = fun _ => c) ∨
        ∃ v, n ≤ v ∧ v < n + C.size ∧ ¬ (∃ r, PCC C n i.val j.val g r ∧ Rd C n v r) ∧
          ((∃ r, ∃ c : Bool, Rd C n v r ∧ F C (sg i j a1 b1) r = fun _ => c) ∨
            (∃ r, ∃ c : Bool, Rd C n v r ∧ F C (sg i j a2 b2) r = fun _ => c)) := by
      by_contra hcon
      have hc1 : ¬ ∃ c : Bool, F C (sg i j a1 b1) C.output = fun _ => c := fun h => hcon (Or.inl h)
      have hc2 : ¬ ∃ c : Bool, F C (sg i j a2 b2) C.output = fun _ => c := fun h => hcon (Or.inr (Or.inl h))
      have hT' : ∀ v, n ≤ v → v < n + C.size →
          ((∃ r, ∃ c : Bool, Rd C n v r ∧ F C (sg i j a1 b1) r = fun _ => c) ∨
            (∃ r, ∃ c : Bool, Rd C n v r ∧ F C (sg i j a2 b2) r = fun _ => c)) →
          ∃ r, PCC C n i.val j.val g r ∧ Rd C n v r := by
        intro v h1 h2 h3
        by_contra h4
        exact hcon (Or.inr (Or.inr ⟨v, h1, h2, h4, h3⟩))
      have hPz : ∀ z, (∃ c : Bool, F C (sg i j a1 b1) z = fun _ => c) ∨
          (∃ c : Bool, F C (sg i j a2 b2) z = fun _ => c) ∨ F C (sg i j a1 b1) z = F C (sg i j a2 b2) z := by
        intro z
        induction z using Nat.strong_induction_on with
        | _ z ih =>
          by_cases hz1 : z < n
          · by_cases hzi : (⟨z, hz1⟩ : Fin n) = i
            · left
              exact ⟨a1, funext fun x => (F_input C _ ⟨z, hz1⟩ x).trans (by rw [hzi, sg_i i j hij])⟩
            · by_cases hzj : (⟨z, hz1⟩ : Fin n) = j
              · left
                exact ⟨b1, funext fun x => (F_input C _ ⟨z, hz1⟩ x).trans (by rw [hzj, sg_j])⟩
              · right; right
                funext x
                exact (F_input C _ ⟨z, hz1⟩ x).trans ((sg_o i j a1 b1 x _ hzi hzj).trans
                  ((sg_o i j a2 b2 x _ hzi hzj).symm.trans (F_input C _ ⟨z, hz1⟩ x).symm))
          · by_cases hz2 : z < n + C.size
            · rcases view C hC n hmin z (by omega) hz2 with ⟨p', hn'⟩ | ⟨p', q', o', hb'⟩
              · rcases ih p' hn'.2.2.1 with ⟨c, hc⟩ | ⟨c, hc⟩ | he
                · left; exact ⟨!c, funext fun x => by rw [F_not hn', hc]⟩
                · right; left; exact ⟨!c, funext fun x => by rw [F_not hn', hc]⟩
                · right; right; funext x; rw [F_not hn', F_not hn', he]
              · have rdp' : Rd C n z p' := (hb'.2.2.2.2.2.2 p').mpr (Or.inl rfl)
                have rdq' : Rd C n z q' := (hb'.2.2.2.2.2.2 q').mpr (Or.inr rfl)
                by_cases htouch : (∃ r, ∃ c : Bool, Rd C n z r ∧ F C (sg i j a1 b1) r = fun _ => c) ∨
                    (∃ r, ∃ c : Bool, Rd C n z r ∧ F C (sg i j a2 b2) r = fun _ => c)
                · obtain ⟨r, hPCr, hrd⟩ := hT' z (by omega) hz2 htouch
                  obtain ⟨c1, hr1⟩ := hPCc r hPCr a1 b1
                  obtain ⟨c2, hr2⟩ := hPCc r hPCr a2 b2
                  rcases (hb'.2.2.2.2.2.2 r).mp hrd with e | e
                  · rw [e] at hr1 hr2
                    exact binstep (ih q' hb'.2.2.2.1) hr1 hr2 (fun x => F_bin hb' _ x) (fun x => F_bin hb' _ x)
                  · rw [e] at hr1 hr2
                    exact binstep (ih p' hb'.2.2.1) hr1 hr2 (fun x => by rw [F_bin hb', bop_comm])
                      (fun x => by rw [F_bin hb', bop_comm])
                · have ep : F C (sg i j a1 b1) p' = F C (sg i j a2 b2) p' := by
                    rcases ih p' hb'.2.2.1 with ⟨c, hc⟩ | ⟨c, hc⟩ | he
                    · exact (htouch (Or.inl ⟨p', c, rdp', hc⟩)).elim
                    · exact (htouch (Or.inr ⟨p', c, rdp', hc⟩)).elim
                    · exact he
                  have eq' : F C (sg i j a1 b1) q' = F C (sg i j a2 b2) q' := by
                    rcases ih q' hb'.2.2.2.1 with ⟨c, hc⟩ | ⟨c, hc⟩ | he
                    · exact (htouch (Or.inl ⟨q', c, rdq', hc⟩)).elim
                    · exact (htouch (Or.inr ⟨q', c, rdq', hc⟩)).elim
                    · exact he
                  right; right
                  funext x
                  rw [F_bin hb', F_bin hb', ep, eq']
            · left
              exact ⟨false, funext fun x => W_ge C _ z (by omega)⟩
      rcases hPz C.output with h | h | h
      · exact hc1 h
      · exact hc2 h
      · exact hne (hP a1 b1 a2 b2 h)
    rcases hL with h | h | ⟨v, hv1, hv2, hvT, hvt⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · have hv_notin : v ∉ ({g, t, u, w4} : Finset ℕ) := fun hv => hvT (hT v hv).2.2
      have five : ∀ a b : Bool, (∃ r, ∃ c : Bool, Rd C n v r ∧ F C (sg i j a b) r = fun _ => c) →
          ((∃ c : Bool, F C (sg i j a b) C.output = fun _ => c) ∨
            HasCircuitSize n (F C (sg i j a b) C.output) (C.size - 5)) := by
        rintro a b ⟨r, c, hrd, hc⟩
        by_cases hnt : F C (sg i j a b) C.output = fun _ => true
        · exact Or.inl ⟨true, hnt⟩
        · right
          have := prune C hC n (sg i j a b) (hσ a b) (insert v {g, t, u, w4}) (by
            intro z hz
            rcases Finset.mem_insert.mp hz with e | hz
            · rw [e]; exact ⟨hv1, hv2, touched_skip C hC n _ (hσ a b) _ r hrd c hc⟩
            · exact ⟨(hT z hz).1, (hT z hz).2.1, hskip z (hT z hz).2.2 a b⟩) hnt
          rwa [Finset.card_insert_of_notMem hv_notin, hcard4] at this
      rcases hvt with h | h
      · exact Or.inl (five a1 b1 h)
      · exact Or.inr (five a2 b2 h)

theorem main (n : ℕ) (f : (Fin n → Bool) → Bool) (hn : 4 ≤ n)
    (hpf : ∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool),
      (fun x : Fin n → Bool => f (sg i j a₁ b₁ x)) = (fun x : Fin n → Bool => f (sg i j a₂ b₂ x)) →
      a₁ = a₂ ∧ b₁ = b₂)
    (k : ℕ) (hk : 1 ≤ k) (hsize : HasCircuitSize n f (k + 5)) :
    ∃ (i j : Fin n), i < j ∧ (∀ a b : Bool, HasCircuitSize n (fun x => f (sg i j a b x)) (k + 1)) ∧
      ∃ a₀ b₀ : Bool, ∀ a b : Bool, (a ≠ a₀ ∨ b ≠ b₀) → HasCircuitSize n (fun x => f (sg i j a b x)) k := by
  classical
  have hex : ∃ s, HasCircuitSize n f s := ⟨_, hsize⟩
  obtain ⟨C, hC, hCs, hCf⟩ := Nat.find_spec hex
  have hminsize : ∀ C' : Circuit, FanInTwo C' → (∀ x : Fin n → Bool, C'.eval (List.ofFn x) = f x) →
      Nat.find hex ≤ C'.size := fun C' h1 h2 => Nat.find_min' hex ⟨C', h1, le_rfl, h2⟩
  have hs5 : C.size ≤ k + 5 := le_trans hCs (Nat.find_min' hex hsize)
  have hf : ∀ x : Fin n → Bool, W C x C.output = f x := hCf
  have hFid : F C (id : (Fin n → Bool) → (Fin n → Bool)) C.output = f := funext hf
  have hfnt : ¬ (f = fun _ => true) := by
    intro h
    have := (hpf ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) false false true true
      (funext fun x => (congrFun h _).trans (congrFun h _).symm)).1
    cases this
  have hmin : Min C n := by
    intro v hv1 hv2 hsk
    have := prune C hC n id (sok_id n) {v} (by
      intro z hz
      rw [Finset.mem_singleton] at hz
      rw [hz]
      exact ⟨hv1, hv2, hsk⟩) (by rw [hFid]; exact hfnt)
    rw [hFid, Finset.card_singleton] at this
    obtain ⟨C', h1, h2, h3⟩ := this
    have := hminsize C' h1 h3
    omega
  obtain ⟨g, p, q, o, i, j, hij, hb, hlit⟩ := find_g C hC n hn hmin f hf hpf
  have hFf : ∀ a b : Bool, F C (sg i j a b) C.output = fun x => f (sg i j a b x) :=
    fun a b => funext fun x => hf (sg i j a b x)
  have hP : ∀ a1 b1 a2 b2 : Bool, F C (sg i j a1 b1) C.output = F C (sg i j a2 b2) C.output →
      a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 h
    rw [hFf, hFf] at h
    exact hpf i j hij a1 b1 a2 b2 h
  obtain ⟨h4, h5⟩ := core C hC n hmin g p q o i j (ne_of_lt hij) hb hlit hP
  have mono : ∀ (h : (Fin n → Bool) → Bool) (s s' : ℕ), s ≤ s' → HasCircuitSize n h s → HasCircuitSize n h s' :=
    fun h s s' hle ⟨C', h1, h2, h3⟩ => ⟨C', h1, le_trans h2 hle, h3⟩
  refine ⟨i, j, hij, ?_, ?_⟩
  · intro a b
    rw [← hFf]
    rcases h4 a b with h | h
    · rw [h]; exact mono _ 1 _ (by omega) (const_true n)
    · exact mono _ _ _ (by omega) h
  · have good : ∀ a b : Bool, ((∃ c : Bool, F C (sg i j a b) C.output = fun _ => c) ∨
        HasCircuitSize n (F C (sg i j a b) C.output) (C.size - 5)) →
        HasCircuitSize n (fun x => f (sg i j a b x)) k := by
      intro a b h
      rw [← hFf]
      rcases h with ⟨c, hc⟩ | h
      · rw [hc]
        cases c
        · exact mono _ 0 _ (by omega) (const_false n)
        · exact mono _ 1 _ hk (const_true n)
      · exact mono _ _ _ (by omega) h
    by_cases hall : ∀ a b : Bool, HasCircuitSize n (fun x => f (sg i j a b x)) k
    · exact ⟨false, false, fun a b _ => hall a b⟩
    · obtain ⟨a0, hall'⟩ := not_forall.mp hall
      obtain ⟨b0, hbad⟩ := not_forall.mp hall'
      refine ⟨a0, b0, fun a b hne => ?_⟩
      rcases h5 a b a0 b0 (fun h => hne.elim (fun h' => h' h.1) (fun h' => h' h.2)) with h | h
      · exact good a b h
      · exact (hbad (good a0 b0 h)).elim

end PEqualNP.Outside.L_lib_7503

theorem PEqualNP.Outside.L_lib_7503 : (∀ (n : ℕ) (f : (Fin n → Bool) → Bool), 4 ≤ n → (∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool), (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) = (fun x : Fin n → Bool => f (Function.update (Function.update x i a₂) j b₂)) → a₁ = a₂ ∧ b₁ = b₂) → ∀ k : ℕ, 1 ≤ k → PEqualNP.MetaComplexity.HasCircuitSize n f (k + 5) → ∃ (i j : Fin n), i < j ∧ (∀ (a b : Bool), PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) (k + 1)) ∧ ∃ (a₀ b₀ : Bool), ∀ (a b : Bool), (a ≠ a₀ ∨ b ≠ b₀) → PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) k) := by
  intro n f hn hpf k hk hsize
  exact PEqualNP.Outside.L_lib_7503.main n f hn hpf k hk hsize
