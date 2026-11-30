import GridForest.Optimality
import GridForest.Grids

/-! The physical address of each retained vertex in the raster scan. -/
namespace GridForest

def Prior (w A u v : Nat) : Prop :=
  u < v ∧ v ≤ u+A ∧ u%A ∈ neighborSlots w (v%A)

namespace Board

structure Drawing (w A t : Nat) (a : Board) where
  pos : a.graph.V → Nat
  inject : Function.Injective pos
  used : Finset Nat
  member : ∀ n, n ∈ used ↔ ∃ v,pos v=n
  bound : ∀ v,pos v<t
  length : a.ports.length=A
  port : ∀ j v,a.ports[j]?.join = some v ↔ j=pos v%A ∧ t≤pos v+A
  complete : ∀ u v,Prior w A (pos u) (pos v) → ∃ e,a.graph.dst e=u ∧ a.graph.src e=v
  sound : ∀ e,Prior w A (pos (a.graph.dst e)) (pos (a.graph.src e))
  simple : Function.Injective (fun e => (a.graph.dst e,a.graph.src e))

def emptyDrawing (w A : Nat) : Drawing w A 0 (empty A) where
  pos := Empty.elim
  inject := fun v => nomatch v
  used := ∅
  member := by intro n; constructor; simp; rintro ⟨v,_⟩; exact nomatch v
  bound := fun v => nomatch v
  length := by simp [empty]
  port := fun _ v => nomatch v
  complete := fun v => nomatch v
  sound := fun e => nomatch e
  simple := fun e => nomatch e

private lemma slot_strict {n t A : Nat} (h : n<t) (same : n%A=t%A) : n+A≤t := by
  have d : A ∣ t-n := (Nat.modEq_iff_dvd' (Nat.le_of_lt h)).mp same
  have := Nat.le_of_dvd (by omega : 0<t-n) d
  omega

private lemma still {n t A : Nat} (live : t≤n+A) (ne : n%A≠t%A) :
    t+1≤n+A := by
  by_contra! bad
  have he : t=n+A := by omega
  exact ne (by rw [he,Nat.add_mod_right])

theorem Drawing.near_iff {a : Board} {w A t} (d : Drawing w A t a) (v : a.graph.V) :
    v ∈ a.near w (t%A) ↔ Prior w A (d.pos v) t := by
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := List.mem_filterMap.mp h
    obtain ⟨rfl,live⟩ := (d.port j v).mp eq
    exact ⟨d.bound v,live,hj⟩
  · rintro ⟨_,live,hj⟩
    exact List.mem_filterMap.mpr ⟨_,hj,(d.port _ v).mpr ⟨rfl,live⟩⟩

private lemma slot_list_nodup {w : Nat} (hw : 0<w) (i : Nat) : (neighborSlots w i).Nodup := by
  by_cases iz : i = 0
  · subst i
    simp [neighborSlots, Nat.not_le.mpr hw]
  by_cases h : i % w = 0
  · by_cases k : w ≤ i <;> simp [neighborSlots,h,k]
    omega
  · have wn : w ≠ 1 := by intro eq; rw [eq,Nat.mod_one] at h; exact h rfl
    by_cases k : w ≤ i <;> simp [neighborSlots,h,k] <;> omega

private lemma filter_inj {V : Type} (f : Nat→Option V)
    (inj : ∀ i j v,f i=some v → f j=some v → i=j) :
    ∀ l : List Nat, l.Nodup → (l.filterMap f).Nodup := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro h
    obtain ⟨notmem,no⟩ := List.nodup_cons.mp h
    cases eq : f i with
    | none => simpa [eq] using ih no
    | some v =>
      simp only [List.filterMap_cons,eq, List.nodup_cons]
      exact ⟨fun hv => by
        obtain ⟨j,hj,hx⟩ := List.mem_filterMap.mp hv
        exact notmem ((inj i j v eq hx) ▸ hj),ih no⟩

def Drawing.afterSkip {w A t a} (d : Drawing w A t a) (hA : 0<A) :
    Drawing w A (t+1) (a.skip (t%A)) where
  pos := d.pos
  inject := d.inject
  used := d.used
  member := d.member
  bound v := Nat.lt.step (d.bound v)
  length := by simp [skip,d.length]
  port j v := by
    change (a.ports.set (t%A) none)[j]?.join = some v ↔ _
    rw [List.getElem?_set]
    by_cases hj : t%A=j
    · subst j
      have hi : t%A<a.ports.length := by rw [d.length]; exact Nat.mod_lt _ hA
      rw [if_pos rfl,if_pos hi]
      change none = some v ↔ _
      simp only [reduceCtorEq,false_iff,not_and]
      intro eq
      have := slot_strict (d.bound v) eq.symm
      omega
    · simp only [if_neg hj]
      rw [d.port]
      constructor
      · rintro ⟨rfl,hv⟩
        exact ⟨rfl,still hv (Ne.symm hj)⟩
      · rintro ⟨eq,hv⟩; exact ⟨eq,by omega⟩
  complete := d.complete
  sound := d.sound
  simple := d.simple

def Drawing.afterKeep {w A t a} (d : Drawing w A t a) (hw : 0<w) (hA : 0<A) :
    Drawing w A (t+1) (a.keep w (t%A)) where
  pos v := v.elim t d.pos
  inject := by
    rintro (_|u) (_|v) he
    · rfl
    · exact False.elim ((Nat.ne_of_lt (d.bound v)) he.symm)
    · exact False.elim ((Nat.ne_of_lt (d.bound u)) he)
    · exact congrArg some (d.inject he)
  used := insert t d.used
  member n := by
    simp only [Finset.mem_insert,d.member]
    constructor
    · rintro (rfl|⟨v,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some v,rfl⟩
    · rintro ⟨_|v,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨v,rfl⟩
  bound := by rintro (_|v); exact Nat.lt_succ_self _; exact Nat.lt.step (d.bound v)
  length := by simp [keep,d.length]
  port j v := by
    change ((a.ports.map (Option.map some)).set (t%A) (some none))[j]?.join = some v ↔ _
    rw [List.getElem?_set]
    have hi : t%A < (a.ports.map (Option.map some)).length := by simp [d.length,Nat.mod_lt _ hA]
    by_cases hj : t%A=j
    · subst j
      rw [if_pos rfl,if_pos hi]
      cases v with
      | none => change _ ↔ t%A=t%A ∧ t+1≤t+A; simp; omega
      | some v =>
        change some none = some (some v) ↔ t%A=d.pos v%A ∧ t+1≤d.pos v+A
        simp only [Option.some.injEq,reduceCtorEq,false_iff,not_and]
        intro eq
        have := slot_strict (d.bound v) eq.symm
        omega
    · simp only [if_neg hj,List.getElem?_map]
      have mapjoin : ((a.ports[j]?).map (Option.map some)).join = (a.ports[j]?.join).map some := by
        cases a.ports[j]? with | none => rfl | some o => cases o <;> rfl
      rw [mapjoin]
      cases v with
      | none =>
        change _ ↔ j=t%A ∧ _
        cases eq : a.ports[j]?.join <;> simp [Ne.symm hj]
      | some v =>
        have he : (a.ports[j]?.join).map some = some (some v) ↔ a.ports[j]?.join=some v := by
          cases a.ports[j]?.join <;> simp
        rw [he,d.port]
        change _ ↔ j=d.pos v%A ∧ t+1≤d.pos v+A
        constructor
        · rintro ⟨rfl,hv⟩; exact ⟨rfl,still hv (Ne.symm hj)⟩
        · rintro ⟨eq,hv⟩; exact ⟨eq,by omega⟩
  complete := by
    rintro (_|u) (_|v) hp
    · exact False.elim ((Nat.lt_irrefl _) hp.1)
    · exact False.elim ((Nat.lt_asymm hp.1) (d.bound v))
    · obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((d.near_iff _).mpr hp)
      exact ⟨.inr j,congrArg some hj,rfl⟩
    · obtain ⟨e,hd,hs⟩ := d.complete u v hp
      exact ⟨.inl e,congrArg some hd,congrArg some hs⟩
  sound := by
    rintro (e|j)
    · exact d.sound e
    · exact (d.near_iff _).mp ((a.near w _).get_mem j)
  simple := by
    have nd : (a.near w (t%A)).Nodup := filter_inj _ (fun i j v hi hj =>
      ((d.port i v).mp hi).1.trans ((d.port j v).mp hj).1.symm) _ (slot_list_nodup hw _)
    rintro (e|i) (f|j) he
    · apply congrArg Sum.inl
      apply d.simple
      exact Prod.ext (Option.some.inj (congrArg Prod.fst he)) (Option.some.inj (congrArg Prod.snd he))
    · have h : some (a.graph.src e) = none := congrArg Prod.snd he
      contradiction
    · have h : none = some (a.graph.src f) := congrArg Prod.snd he
      contradiction
    · exact congrArg Sum.inr ((List.nodup_iff_injective_get.mp nd) (Option.some.inj (congrArg Prod.fst he)))

end Board
end GridForest
