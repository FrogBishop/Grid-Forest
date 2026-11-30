import GridForest.Networks

namespace GridForest.Net
open Finset

def On (G : Net) (s : G.V → Bool) : Prop :=
  ∀ tag : G.E → Bool, ∃ col : G.V → Bool, ∀ e, s (G.src e) = true → s (G.dst e) = true →
    xor (col (G.src e)) (col (G.dst e)) = tag e

def count {A : Type} [Fintype A] (s : A → Bool) : Nat := ∑ x, (s x).toNat
def holes {A : Type} (s : A → Bool) (v : A) : Nat := (!s v).toNat

noncomputable def maximum (G : Net) [Fintype G.V] : Nat := by
  classical
  exact Finset.univ.sup (fun s : G.V → Bool => if G.On s then count s else 0)

noncomputable def tau (G : Net) [Fintype G.V] : Nat := Fintype.card G.V - G.maximum

theorem le_maximum {G : Net} [Fintype G.V] {s : G.V → Bool} (hs : G.On s) :
    count s ≤ G.maximum := by
  classical
  unfold maximum
  simpa [hs] using (Finset.le_sup (f := fun u : G.V→Bool => if G.On u then count u else 0)
    (Finset.mem_univ s))

theorem maximum_le {G : Net} [Fintype G.V] {n : Nat}
    (H : ∀ s, G.On s → count s ≤ n) : G.maximum ≤ n := by
  classical
  apply Finset.sup_le
  intro s _
  split_ifs with h
  · exact H _ h
  · omega

theorem max_attained (G : Net) [Fintype G.V] : ∃ s, G.On s ∧ count s = G.maximum := by
  classical
  by_cases hz : G.maximum = 0
  · exact ⟨fun _ => false,fun _ => ⟨fun _ => false,by simp⟩,by simp [count,hz]⟩
  obtain ⟨s,_,eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (G.V → Bool))
    Finset.univ_nonempty (fun u => if G.On u then count u else 0)
  change G.maximum = _ at eq
  split_ifs at eq with hs
  · exact ⟨s,hs,eq.symm⟩
  · contradiction

theorem count_add {A : Type} [Fintype A] (s : A→Bool) :
    count s + ∑ x, holes s x = Fintype.card A := by
  unfold count
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : A, 1 := Finset.sum_congr rfl (fun x _ => by cases e : s x <;> simp [holes,e])
    _ = _ := by simp

theorem tau_le_holes {G : Net} [Fintype G.V] {s : G.V→Bool} (hs : G.On s) :
    G.tau ≤ ∑ x, holes s x := by
  have h := le_maximum hs
  have c := count_add s
  unfold tau
  omega

def edgeMask (G : Net) (s : G.V → Bool) (e : G.E) := s (G.src e) && s (G.dst e)

theorem card_kept {A : Type} [Fintype A] (s : A→Bool) :
    Fintype.card {x : A // s x = true} = count s := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases h : s x <;> simp [h]

theorem forest_edge_lt {G : Net} [Fintype G.V] [Fintype G.E] {s : G.V → Bool}
    (H : G.On s) (hx : ∃ x, s x = true) : count (G.edgeMask s) < count s := by
  classical
  let V := {x : G.V // s x = true}
  let E := {e : G.E // G.edgeMask s e = true}
  let ends (e : E) : V × V :=
    (⟨G.src e.1, (Bool.and_eq_true_iff.mp e.2).1⟩, ⟨G.dst e.1,(Bool.and_eq_true_iff.mp e.2).2⟩)
  let diff (c : V→Bool) (e : E) := xor (c (ends e).1) (c (ends e).2)
  have sur : Function.Surjective diff := by
    intro tag
    let target : G.E → Bool := fun e => if h : G.edgeMask s e then tag ⟨e,h⟩ else false
    obtain ⟨col,hc⟩ := H target
    refine ⟨fun v => col v.1, funext (fun e => ?_)⟩
    simpa [diff,ends,target,e.2] using hc e.1 (ends e).1.2 (ends e).2.2
  have ni : ¬ Function.Injective diff := by
    intro hi
    obtain ⟨v,hv⟩ := hx
    have h := @hi (fun _ => false) (fun _ => true) (funext fun _ => rfl)
    exact Bool.noConfusion (congrFun h (⟨v,hv⟩ : V))
  have hc := Fintype.card_lt_of_surjective_not_injective diff sur ni
  simp only [Fintype.card_fun,Fintype.card_bool] at hc
  rw [← card_kept,← card_kept]
  change Fintype.card E < Fintype.card V
  by_contra! h
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) h)) hc

structure Emb (H G : Net) where
  vert : H.V → G.V
  edge : H.E → G.E
  vinj : Function.Injective vert
  inject : Function.Injective edge
  src : ∀ e, G.src (edge e) = vert (H.src e)
  dst : ∀ e, G.dst (edge e) = vert (H.dst e)

theorem Emb.pull {H G : Net} (f : Emb H G) {s : G.V→Bool} (hs : G.On s) :
    H.On (s ∘ f.vert) := by
  classical
  intro tag
  obtain ⟨c,hc⟩ := hs (Function.extend f.edge tag (fun _ => false))
  refine ⟨c ∘ f.vert, fun e h₁ h₂ => ?_⟩
  have h := hc (f.edge e) (by rwa [f.src]) (by rwa [f.dst])
  simpa only [f.src,f.dst,f.inject.extend_apply,Function.comp_apply] using h

abbrev path (n : Nat) : Net := ⟨Fin (n+1), Fin n, Fin.castSucc, Fin.succ⟩
abbrev prod (G H : Net) : Net where
  V := G.V × H.V
  E := (G.E × H.V) ⊕ (G.V × H.E)
  src := Sum.elim (fun p => (G.src p.1,p.2)) (fun p => (p.1,H.src p.2))
  dst := Sum.elim (fun p => (G.dst p.1,p.2)) (fun p => (p.1,H.dst p.2))

abbrev rect (a b : Nat) := (path a).prod (path b)
abbrev box (a b c : Nat) := (rect a b).prod (path c)
@[simp] lemma card_pathV (a : Nat) : Fintype.card (path a).V = a+1 := Fintype.card_fin _
@[simp] lemma card_pathE (a : Nat) : Fintype.card (path a).E = a := Fintype.card_fin _
@[simp] lemma card_prodV (G H : Net) [Fintype G.V] [Fintype H.V] :
    Fintype.card (G.prod H).V = Fintype.card G.V * Fintype.card H.V := Fintype.card_prod ..
@[simp] lemma card_prodE (G H : Net) [Fintype G.V] [Fintype H.V] [Fintype G.E] [Fintype H.E] :
    Fintype.card (G.prod H).E = Fintype.card G.E * Fintype.card H.V + Fintype.card G.V * Fintype.card H.E := by
  change Fintype.card (_ ⊕ _) = _
  simp

def leftFace (G H : Net) (v : H.V) : Emb G (G.prod H) where
  vert u := (u,v)
  edge e := .inl (e,v)
  vinj := fun _ _ h => congrArg Prod.fst h
  inject := fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)
  src _ := rfl
  dst _ := rfl

def rightFace (G H : Net) (v : G.V) : Emb H (G.prod H) where
  vert u := (v,u)
  edge e := .inr (v,e)
  vinj := fun _ _ h => congrArg Prod.snd h
  inject := fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)
  src _ := rfl
  dst _ := rfl

def Emb.prodRight {G H : Net} (f : Emb G H) (K : Net) : Emb (G.prod K) (H.prod K) where
  vert u := (f.vert u.1,u.2)
  edge := Sum.elim (fun p => .inl (f.edge p.1,p.2)) (fun p => .inr (f.vert p.1,p.2))
  vinj := fun _ _ he => Prod.ext (f.vinj (congrArg Prod.fst he)) (congrArg (@Prod.snd H.V K.V) he)
  inject := by
    rintro (⟨x,y⟩|⟨x,y⟩) (⟨x',y'⟩|⟨x',y'⟩) he <;> try contradiction
    · exact congrArg Sum.inl (Prod.ext (f.inject (congrArg Prod.fst (Sum.inl.inj he))) (congrArg (@Prod.snd H.E K.V) (Sum.inl.inj he)))
    · exact congrArg Sum.inr (Prod.ext (f.vinj (congrArg Prod.fst (Sum.inr.inj he))) (congrArg (@Prod.snd H.V K.E) (Sum.inr.inj he)))
  src := by rintro (e|e) <;> simp [prod,f.src]
  dst := by rintro (e|e) <;> simp [prod,f.dst]

end GridForest.Net
