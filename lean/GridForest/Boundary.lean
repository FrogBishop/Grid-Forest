import GridForest.Networks
import GridForest.Machine

namespace GridForest

/-- The actual graph and its live geometric sites, without using any component labels. -/
structure Board where
  graph : Net
  ports : List (Option graph.V)

namespace Board
def empty (n : Nat) : Board := ⟨Net.empty, List.replicate n none⟩
def near (a : Board) (w i : Nat) := (neighborSlots w i).filterMap (fun j => a.ports[j]?.join)
def skip (a : Board) (i : Nat) : Board := ⟨a.graph, a.ports.set i none⟩
def keep (a : Board) (w i : Nat) : Board :=
  ⟨a.graph.star (a.near w i).get, (a.ports.map (Option.map some)).set i (some none)⟩
def encode (a : Board) (f : a.graph.V → Nat) : State := a.ports.map (fun o => o.elim 0 f)
def Live (a : Board) (v : a.graph.V) := some v ∈ a.ports
structure Code (a : Board) (f : a.graph.V → Nat) : Prop where
  pos : ∀ v, f v ≠ 0
  eq_conn : ∀ x, a.Live x → ∀ y, a.Live y → (f x = f y ↔ a.graph.Conn x y)

def Represents (a : Board) (s : State) := ∃ f, a.Code f ∧ s = a.encode f

lemma empty_rep (n : Nat) : (empty n).Represents (List.replicate n 0) := by
  refine ⟨Empty.elim, ⟨(fun v => nomatch v), (fun v => nomatch v)⟩, ?_⟩
  simp [encode,empty]

private lemma mem_set_cases {α : Type} {l : List α} {i : Nat} {a b : α} (h : b ∈ l.set i a) :
    b = a ∨ b ∈ l := by
  induction l generalizing i with
  | nil => simp [List.set] at h
  | cons c l ih =>
    cases i with
    | zero => simp_all [List.set]; tauto
    | succ i =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl|h
      · simp
      · rcases ih h with rfl|hl <;> simp_all

lemma near_live (a : Board) {w i : Nat} {v : a.graph.V} (h : v ∈ a.near w i) : a.Live v := by
  obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp h
  cases eq : a.ports[j]? with
  | none => simp [eq] at hj
  | some o =>
    have : o = some v := by simpa [eq] using hj
    subst o
    obtain ⟨hb,hv⟩ := List.getElem?_eq_some_iff.mp eq
    unfold Live
    rw [← hv]
    exact List.getElem_mem hb

lemma live_name {a : Board} {f : a.graph.V → Nat} {v : a.graph.V} (hv : a.Live v) :
    f v ∈ a.encode f := List.mem_map.mpr ⟨some v,hv,rfl⟩

lemma name_inj {s : State} {u v : Nat} (hu : u ∈ s) (hv : v ∈ s) (pu : u ≠ 0) (pv : v ≠ 0) :
    rename s u = rename s v ↔ u=v := by
  simp only [rename,if_neg pu,if_neg pv,Nat.add_right_cancel_iff]
  constructor
  · intro h
    have he := List.getElem?_idxOf hu
    rw [h,List.getElem?_idxOf hv] at he
    exact (Option.some.inj he).symm
  · rintro rfl; rfl

lemma recanon {a : Board} {f : a.graph.V → Nat} (hf : a.Code f) :
    a.Represents (canonical (a.encode f)) := by
  refine ⟨fun x => rename (a.encode f) (f x), ⟨fun x => ?_,fun x hx y hy => ?_⟩, ?_⟩
  · simp [rename,hf.pos]
  · rw [name_inj (live_name hx) (live_name hy) (hf.pos _) (hf.pos _)]
    exact hf.eq_conn _ hx _ hy
  · simp only [canonical,encode,List.map_map]
    apply List.map_eq_map_iff.mpr
    rintro (_|x) _
    · simp [Function.comp_def,rename]
    · rfl

lemma skip_rep {a : Board} {s : State} (h : a.Represents s) (i : Nat) :
    (a.skip i).Represents (canonical (s.set i 0)) := by
  obtain ⟨f,hf,rfl⟩ := h
  have live {v : a.graph.V} (hv : (a.skip i).Live v) : a.Live v := by
    rcases mem_set_cases hv with h|h
    · contradiction
    · exact h
  have code : (a.skip i).Code f := ⟨hf.pos, fun x hx y hy => hf.eq_conn x (live hx) y (live hy)⟩
  simpa [encode,skip,List.map_set] using recanon code

def names (s : State) (w i : Nat) :=
  ((neighborSlots w i).map (fun j => s[j]?.getD 0)).filter (· != 0)

lemma names_encode {a : Board} {f : a.graph.V → Nat} (hf : a.Code f) (w i : Nat) :
    names (a.encode f) w i = (a.near w i).map f := by
  unfold names near
  generalize neighborSlots w i = ks
  induction ks with
  | nil => rfl
  | cons j ks ih =>
    cases eq : a.ports[j]? with
    | none => simp [encode,List.getElem?_map,eq] at ih ⊢; exact ih
    | some o =>
      cases o with
      | none => simp [encode,List.getElem?_map,eq] at ih ⊢; exact ih
      | some v => simp [encode,List.getElem?_map,eq,hf.pos] at ih ⊢; exact ih

lemma unique_iff {a : Board} {f : a.graph.V → Nat} (hf : a.Code f) (w i : Nat) :
    (names (a.encode f) w i).Nodup ↔
      ∀ u v, a.graph.Conn ((a.near w i).get u) ((a.near w i).get v) → u=v := by
  rw [names_encode hf]
  let ns := a.near w i
  have H : (ns.map f).Nodup ↔ Function.Injective (fun j : Fin ns.length => f (ns.get j)) := by
    rw [List.nodup_iff_injective_get]
    constructor
    · intro h j k hj
      have h' := @h (Fin.cast (List.length_map f).symm j) (Fin.cast (List.length_map f).symm k) (by simpa using hj)
      simpa using h'
    · intro h j k hj
      have h' := @h (Fin.cast (List.length_map f) j) (Fin.cast (List.length_map f) k) (by simpa using hj)
      simpa using h'
  rw [H]
  constructor
  · intro H j k h
    exact H ((hf.eq_conn _ (near_live _ (ns.get_mem j)) _ (near_live _ (ns.get_mem k))).mpr h)
  · intro H j k h
    exact H j k ((hf.eq_conn _ (near_live _ (ns.get_mem j)) _ (near_live _ (ns.get_mem k))).mp h)

lemma legal_keep {a : Board} {s : State} (h : a.Represents s) (w i : Nat) (hg : a.graph.Forest) :
    (a.keep w i).graph.Forest ↔ (names s w i).Nodup := by
  obtain ⟨f,hf,rfl⟩ := h
  rw [unique_iff hf]
  exact Net.forest_star.trans (and_iff_right hg)

lemma keep_rep {a : Board} {s : State} (h : a.Represents s) (w i : Nat) :
    (a.keep w i).Represents (canonical ((s.map (fun j =>
      if j ∈ names s w i then s.sum+1 else j)).set i (s.sum+1))) := by
  classical
  obtain ⟨f,hf,rfl⟩ := h
  let ns := a.near w i
  let fresh := (a.encode f).sum + 1
  let nf : Option a.graph.V → Nat := (·.elim fresh (fun v =>
    if a.graph.Touch ns.get v then fresh else f v))
  have npos : fresh ≠ 0 := Nat.succ_ne_zero _
  have small {v : a.graph.V} (hv : a.Live v) : f v < fresh :=
    Nat.lt_succ_of_le (List.le_sum_of_mem (live_name hv))
  have prev {v : a.graph.V} (hv : (a.keep w i).Live (some v)) : a.Live v := by
    rcases mem_set_cases hv with he|he
    · simp at he
    · obtain ⟨o,ho,he⟩ := List.mem_map.mp he
      cases o with
      | none => contradiction
      | some u =>
        have eq : u=v := by simpa using he
        exact eq ▸ ho
  have hit {v : a.graph.V} (hv : a.Live v) :
      a.graph.Touch ns.get v ↔ f v ∈ ns.map f := by
    constructor
    · rintro ⟨j,hj⟩
      exact List.mem_map.mpr ⟨ns.get j,ns.get_mem j,
        ((hf.eq_conn _ hv _ (near_live _ (ns.get_mem j))).mpr hj).symm⟩
    · rintro hm
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp hm
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
      exact ⟨j,(hf.eq_conn _ hv _ (near_live _ (ns.get_mem j))).mp eq.symm⟩
  have code : (a.keep w i).Code nf := by
    constructor
    · rintro (_|v)
      · exact npos
      · dsimp [nf]
        split <;> first | exact npos | exact hf.pos _
    · rintro (_|x) hx (_|y) hy
      · exact ⟨fun _ => Net.conn_refl _ _, fun _ => rfl⟩
      · rw [show (a.keep w i).graph.Conn none (some y) ↔
              a.graph.Touch ns.get y from
            (show (a.graph.star ns.get).Conn none (some y) ↔ _ from
              (Iff.intro Net.conn_symm Net.conn_symm).trans Net.star_new)]
        have hfy := small (prev hy)
        change (fresh = if a.graph.Touch ns.get y then fresh else f y) ↔ _
        by_cases h : a.graph.Touch ns.get y <;> simp [h,ne_of_gt hfy]
      · change _ ↔ (a.graph.star ns.get).Conn (some x) none
        rw [Net.star_new]
        have hfx := small (prev hx)
        change ((if a.graph.Touch ns.get x then fresh else f x) = fresh) ↔ _
        by_cases h : a.graph.Touch ns.get x <;> simp [h,ne_of_lt hfx]
      · change _ ↔ (a.graph.star ns.get).Conn (some x) (some y)
        rw [Net.star_old]
        have hfx := small (prev hx)
        have hfy := small (prev hy)
        have xy := hf.eq_conn x (prev hx) y (prev hy)
        have together (hc : a.graph.Conn x y) : a.graph.Touch ns.get x ↔ a.graph.Touch ns.get y :=
          ⟨fun ⟨j,hj⟩ => ⟨j,Net.conn_trans (Net.conn_symm hc) hj⟩,
           fun ⟨j,hj⟩ => ⟨j,Net.conn_trans hc hj⟩⟩
        change ((if a.graph.Touch ns.get x then fresh else f x) =
            (if a.graph.Touch ns.get y then fresh else f y)) ↔ _
        by_cases h : a.graph.Touch ns.get x <;> by_cases k : a.graph.Touch ns.get y <;>
          simp [h,k,ne_of_lt hfx,ne_of_gt hfy] <;> first
          | exact xy
          | exact fun hc => k ((together hc).mp h)
          | exact fun hc => h ((together hc).mpr k)
  have enc : (a.keep w i).encode nf =
      (((a.encode f).map (fun j => if j ∈ names (a.encode f) w i then fresh else j)).set i fresh) := by
    simp only [encode,keep,List.map_set,List.map_map]
    congr 1
    apply List.map_eq_map_iff.mpr
    rintro (_|v) hv
    · have hz : 0 ∉ ns.map f := by
        rintro hm
        obtain ⟨v,_,he⟩ := List.mem_map.mp hm
        exact hf.pos _ he
      change 0 = if 0 ∈ names (a.encode f) w i then fresh else 0
      rw [names_encode hf]; exact (if_neg hz).symm
    · change (if a.graph.Touch ns.get v then fresh else f v) =
          (if f v ∈ names (a.encode f) w i then fresh else f v)
      rw [names_encode hf,hit hv]
      by_cases h : f v ∈ ns.map f <;> simp [← show ns = a.near w i from rfl,h]
  simpa only [enc] using recanon code

end Board
end GridForest
