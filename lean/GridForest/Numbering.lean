import GridForest.Geometry

namespace GridForest

/-- A physical box labeled in raster order. The two edge conditions certify
every unit edge in both directions of the presentation change. -/
structure Numbering (G : Net) (w A N : Nat) where
  addr : G.V ≃ Fin N
  sound : ∀ e, Prior w A (addr (G.src e)).val (addr (G.dst e)).val
  complete : ∀ u v, Prior w A (addr u).val (addr v).val → ∃ e,G.src e=u ∧ G.dst e=v
  simple : Function.Injective (fun e => (G.src e,G.dst e))

namespace Numbering
variable {G : Net} {w A N : Nat} {a : Board}

def vertex (f : Numbering G w A N) (d : a.Drawing w A N) (v : a.graph.V) : G.V :=
  f.addr.symm ⟨d.pos v,d.bound v⟩

@[simp] theorem vertex_addr (f : Numbering G w A N) (d : a.Drawing w A N) (v : a.graph.V) :
    (f.addr (f.vertex d v)).val = d.pos v := by simp [vertex]

def mask (f : Numbering G w A N) (d : a.Drawing w A N) (v : G.V) : Bool :=
  decide ((f.addr v).val ∈ d.used)

theorem vertex_inj (f : Numbering G w A N) (d : a.Drawing w A N) : Function.Injective (f.vertex d) := by
  intro u v h
  apply d.inject
  simpa using congrArg (fun x => (f.addr x).val) h

lemma mask_range (f : Numbering G w A N) (d : a.Drawing w A N) (v : G.V) :
    f.mask d v = true ↔ ∃ u, f.vertex d u=v := by
  rw [mask,decide_eq_true_eq,d.member]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,f.addr.injective (Fin.ext (by simpa using hu))⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u, (f.vertex_addr d u).symm⟩

theorem count_mask [Fintype G.V] (f : Numbering G w A N) (d : a.Drawing w A N) :
    Net.count (f.mask d) = d.used.card := by
  classical
  have e : Net.count (f.mask d) = (Finset.univ.filter (fun v => f.mask d v = true)).card := by
    rw [Finset.card_filter]
    unfold Net.count
    apply Finset.sum_congr rfl
    intro v _
    cases f.mask d v <;> rfl
  rw [e]
  apply Finset.card_bij (fun v _ => (f.addr v).val)
  · intro v hv
    exact of_decide_eq_true (Finset.mem_filter.mp hv).2
  · intro x _ y _ h
    exact f.addr.injective (Fin.ext h)
  · intro n hn
    obtain ⟨u,rfl⟩ := (d.member n).mp hn
    exact ⟨f.vertex d u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(f.mask_range d _).mpr ⟨u,rfl⟩⟩,
      f.vertex_addr d u⟩

theorem forest_iff (f : Numbering G w A N) (d : a.Drawing w A N) :
    a.graph.Forest ↔ G.On (f.mask d) := by
  classical
  have H (e : a.graph.E) := f.complete (f.vertex d (a.graph.dst e)) (f.vertex d (a.graph.src e))
    (by simpa using d.sound e)
  choose E old new_ using H
  have injE : Function.Injective E := by
    intro i j eq
    apply d.simple
    apply Prod.ext <;> apply f.vertex_inj d
    · rw [←old,←old,eq]
    · rw [←new_,←new_,eq]
  have mem (v : a.graph.V) := (f.mask_range d _).mpr ⟨v,rfl⟩
  constructor
  · intro h tag
    obtain ⟨c,hc⟩ := h (tag ∘ E)
    refine ⟨Function.extend (f.vertex d) c (fun _ => false),?_⟩
    intro e h1 h2
    obtain ⟨u,hu⟩ := (f.mask_range d _).mp h1
    obtain ⟨v,hv⟩ := (f.mask_range d _).mp h2
    have adj := f.sound e
    rw [←hu,←hv,vertex_addr,vertex_addr] at adj
    obtain ⟨j,hj,hi⟩ := d.complete _ _ adj
    have eq : E j=e := f.simple (Prod.ext ((old j).trans ((congrArg (f.vertex d) hj).trans hu)) ((new_ j).trans ((congrArg (f.vertex d) hi).trans hv)))
    rw [←hu,←hv,(f.vertex_inj d).extend_apply,(f.vertex_inj d).extend_apply,Bool.xor_comm]
    simpa only [Function.comp_apply,hj,hi,eq] using hc j
  · intro h tag
    obtain ⟨c,hc⟩ := h (Function.extend E tag (fun _ => false))
    refine ⟨c ∘ f.vertex d, fun e => ?_⟩
    have he := hc (E e) (by rw [old]; exact mem _) (by rw [new_]; exact mem _)
    rw [old,new_,injE.extend_apply,Bool.xor_comm] at he
    exact he

end Numbering

def visits (A t n : Nat) : List Nat := (List.range' t n).map (· % A)

lemma visits_succ (A t n : Nat) : visits A t (n+1) = t%A :: visits A (t+1) n := by
  simp [visits,List.range'_succ]

lemma schedule_visits (w h k : Nat) : schedule w h k = visits (w*h) 0 (k*(w*h)) := by
  let A := w*h
  change schedule w h k = visits A 0 (k*A)
  induction k with
  | zero => simp [visits,schedule]
  | succ k ih =>
    rw [schedule,ih,Nat.succ_mul]
    unfold visits
    rw [← List.range'_append (s:=0) (step:=1) (m:=k*A) (n:=A), List.map_append]
    congr 1
    apply List.ext_getElem
    · simp [A]
    · intro i hi hj
      have hb : i<A := by simpa [A] using hi
      simp [List.getElem_range',Nat.add_mod,Nat.mod_eq_of_lt hb]

namespace Board.Drawing
variable {a : Board} {w A t : Nat}
private theorem newSite (d : Drawing w A t a) : t ∉ d.used := by
  intro h
  obtain ⟨v,hv⟩ := (d.member t).mp h
  have := d.bound v
  omega

theorem attain (d : Drawing w A t a) (hw : 0<w) (hA : 0<A) (hf : a.graph.Forest) (n : Nat) :
    ∃ b, ∃ e : Drawing w A (t+n) b, b.graph.Forest ∧
      e.used.card = d.used.card + graphValue w (visits A t n) a := by
  classical
  induction n generalizing t a with
  | zero => exact ⟨a,d,hf,by simp [visits,graphValue]⟩
  | succ n ih =>
    rw [visits_succ,graphValue]
    have skipCase := ih (d.afterSkip hA) hf
    by_cases h : (a.keep w (t%A)).graph.Forest
    · rw [if_pos h]
      by_cases choose : 1+graphValue w (visits A (t+1) n) (a.keep w (t%A)) ≤
          graphValue w (visits A (t+1) n) (a.skip (t%A))
      · rw [max_eq_left choose]
        rw [show t+(n+1)=t+1+n by omega]; exact skipCase
      · rw [max_eq_right (by omega)]
        obtain ⟨b,e,hb,he⟩ := ih (d.afterKeep hw hA) h
        have he' : e.used.card = d.used.card+1+graphValue w (visits A (t+1) n) (a.keep w (t%A)) := by
          simpa only [afterKeep,Finset.card_insert_of_not_mem (newSite d)] using he
        rw [show t+(n+1)=t+1+n by omega]
        exact ⟨b,e,hb,by omega⟩
    · rw [if_neg h]
      rw [show t+(n+1)=t+1+n by omega]; exact skipCase

theorem followBits (d : Drawing w A t a) (hw : 0<w) (hA : 0<A) (pick : Nat→Bool)
    (prev : ∀ j,j∈d.used ↔ j<t ∧ pick j=true) (n : Nat) :
    ∃ b, ∃ e : Drawing w A (t+n) b, (∀ j,j∈e.used ↔ j<t+n ∧ pick j=true) ∧
      (b.graph.Forest → a.graph.Forest ∧
       e.used.card ≤ d.used.card + graphValue w (visits A t n) a) := by
  classical
  induction n generalizing t a with
  | zero => exact ⟨a,d,prev,fun h => ⟨h,by simp [visits,graphValue]⟩⟩
  | succ n ih =>
    rw [show t+(n+1)=t+1+n by omega,visits_succ]
    cases hit : pick t with
    | false =>
      have hp : ∀ j,j∈(d.afterSkip hA).used ↔ j<t+1 ∧ pick j=true := by
        intro j; change j∈d.used ↔ _; rw [prev]
        by_cases eq : j=t <;> simp_all
        omega
      obtain ⟨b,e,cover,H⟩ := ih (d.afterSkip hA) hp
      refine ⟨b,e,cover,fun he => ⟨(H he).1,?_⟩⟩
      have h := (H he).2
      change e.used.card ≤ d.used.card + graphValue _ _ _ at h
      unfold graphValue
      split <;> omega
    | true =>
      have hp : ∀ j,j∈(d.afterKeep hw hA).used ↔ j<t+1 ∧ pick j=true := by
        intro j; change j∈insert t d.used ↔ _
        rw [Finset.mem_insert,prev]
        by_cases eq : j=t <;> simp_all
        omega
      obtain ⟨b,e,cover,H⟩ := ih (d.afterKeep hw hA) hp
      refine ⟨b,e,cover,fun he => ?_⟩
      have hc := (H he).1
      have card := (H he).2
      simp only [afterKeep,Finset.card_insert_of_not_mem (newSite d)] at card
      refine ⟨(Net.forest_star.mp hc).1,?_⟩
      rw [graphValue,if_pos hc]
      omega

end Board.Drawing

theorem numbered_maximum {G : Net} [Fintype G.V] {w h k : Nat}
    (f : Numbering G w (w*h) (k*(w*h))) (hw : 0<w) (hh : 0<h) :
    G.maximum = forestNumber w h k := by
  classical
  let A := w*h
  let N := k*A
  let d := Board.emptyDrawing w A
  have ha : 0<A := Nat.mul_pos hw hh
  have f' : Numbering G w A (0+N) := by rw [Nat.zero_add]; exact f
  unfold forestNumber
  rw [schedule_visits]
  apply Nat.le_antisymm
  · apply Net.maximum_le
    intro s hs
    let pick (n : Nat) := if hn : n<0+N then s (f'.addr.symm ⟨n,hn⟩) else false
    have Hbits := d.followBits hw ha pick (by simp [d,Board.emptyDrawing]) N
    obtain ⟨b,e,used,he⟩ := Hbits
    have eq : f'.mask e = s := by
      funext v
      have h := used (f'.addr v).val
      have hlt : (f'.addr v).val < 0+N := (f'.addr v).isLt
      have hp : pick (f'.addr v).val = s v := by simp only [pick,dif_pos hlt]; simp
      have good : (f'.addr v).val ∈ e.used ↔ s v = true := by rw [h,and_iff_right hlt,hp]
      cases hh : s v <;> simp [Numbering.mask,good,hh]
    have H := (he ((f'.forest_iff e).mpr (eq ▸ hs))).2
    rw [←eq, f'.count_mask]
    simpa [d, Board.emptyDrawing] using H
  · have Hatt := d.attain hw ha Net.empty_forest N
    obtain ⟨b,e,hf,he⟩ := Hatt
    have H := Net.le_maximum ((f'.forest_iff e).mp hf)
    rw [f'.count_mask,he] at H
    simpa [d,Board.emptyDrawing] using H

end GridForest
