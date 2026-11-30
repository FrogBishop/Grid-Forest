import GridForest.RectBound

namespace GridForest.Net
open Finset

abbrev base4 := rect 3 3
def rod (v : base4.V) : Bool := decide ((v.1.val + 2*v.2.val)%5=2)
def phase4 (odd : Bool) (v : base4.V) :=
  rod v || (decide ((v.1.val+v.2.val)%2=1) == odd)

private def horizontal : List base4.E :=
  ((List.finRange 3).flatMap fun x => (List.finRange 4).map fun y => Sum.inl (x,y)) ++
  ((List.finRange 4).flatMap fun x => (List.finRange 3).map fun y => Sum.inr (x,y))

def hook (p : base4.V) : Option (base4.V × base4.E) :=
  horizontal.findSome? fun e =>
    if base4.src e = p ∧ rod (base4.dst e) then some (base4.dst e,e)
    else if base4.dst e = p ∧ rod (base4.src e) then some (base4.src e,e)
    else none

private theorem hooks : ∀ (b : Bool) (e : base4.E),
    phase4 b (base4.src e) = true → phase4 b (base4.dst e) = true →
    (rod (base4.src e) = true ∧ rod (base4.dst e) = false ∧ hook (base4.dst e) = some (base4.src e,e)) ∨
    (rod (base4.dst e) = true ∧ rod (base4.src e) = false ∧ hook (base4.src e) = some (base4.dst e,e)) := by
  intro b e
  cases b <;> rcases e with ⟨x,y⟩|⟨x,y⟩ <;> fin_cases x <;> fin_cases y <;> decide

private theorem overlap : ∀ (b : Bool) (v : base4.V),
    phase4 b v = true → phase4 (!b) v = true → rod v = true := by decide

private theorem layer_size : ∀ b, count (phase4 b) = 10 := by decide

def pathColor (f : Nat→Bool) : Nat→Bool
  | 0 => false
  | n+1 => xor (pathColor f n) (f n)

theorem pathColor_step (f : Nat→Bool) (n : Nat) :
    xor (pathColor f n) (pathColor f (n+1)) = f n := by
  rw [pathColor]
  cases pathColor f n <;> cases f n <;> rfl

def columnMask (c : Nat) (v : (box 3 3 c).V) := phase4 (decide (v.2.val%2=1)) v.1

theorem column_forest (c : Nat) : (box 3 3 c).On (columnMask c) := by
  intro tag
  let edgeTag (p : base4.V) (n : Nat) := if h : n<c then tag (.inr (p,⟨n,h⟩)) else false
  let center (p : base4.V) (z : Fin (c+1)) := pathColor (edgeTag p) z.val
  let color : (box 3 3 c).V → Bool := fun (p,z) =>
    if rod p then center p z else (hook p).elim false (fun (q,e) => xor (center q z) (tag (.inl (e,z))))
  refine ⟨color, ?_⟩
  rintro (⟨e,z⟩|⟨p,j⟩) h k
  · obtain ⟨hr,hn,hh⟩|⟨hr,hn,hh⟩ := hooks _ e h k
    · change xor (color (base4.src e,z)) (color (base4.dst e,z)) = _
      simp only [color,hr,hn,hh,Option.elim_some,if_true,Bool.false_eq_true,if_false]
      cases center (base4.src e) z <;> cases tag (.inl (e,z)) <;> rfl
    · change xor (color (base4.src e,z)) (color (base4.dst e,z)) = _
      simp only [color,hr,hn,hh,Option.elim_some,if_true,Bool.false_eq_true,if_false]
      cases center (base4.dst e) z <;> cases tag (.inl (e,z)) <;> rfl
  · change phase4 (decide (j.val % 2=1)) p = true at h
    change phase4 (decide ((j.val+1) % 2=1)) p = true at k
    have par : decide ((j.val+1)%2=1) = !(decide (j.val%2=1)) := by
      by_cases hj : j.val%2=1
      · simp [hj,show (j.val+1)%2≠1 by omega]
      · simp [hj,show (j.val+1)%2=1 by omega]
    rw [par] at k
    have hr := overlap _ _ h k
    change xor (color (p,j.castSucc)) (color (p,j.succ)) = _
    simp only [color,hr,if_true,center,Fin.coe_castSucc,Fin.val_succ]
    rw [pathColor_step]
    simp [edgeTag,j.isLt]

theorem column_count (c : Nat) : count (columnMask c) = 10*(c+1) := by
  unfold count
  change (∑ p : base4.V × Fin (c+1), _) = _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  change (∑ z : Fin (c+1), count (phase4 (decide (z.val%2=1)))) = _
  calc
    _ = ∑ _ : Fin (c+1), 10 := Finset.sum_congr rfl (fun _ _ => layer_size _)
    _ = _ := by simp [Nat.mul_comm]

def blockV {k : Nat} (i : Fin (k+1)) (u : Fin 2) : Fin (2*k+1+1) :=
  ⟨2*i.val+u.val, by have := i.isLt; have := u.isLt; omega⟩

def pairBlock (k : Nat) (i : Fin (k+1)) : Emb (path 1) (path (2*k+1)) where
  vert := blockV i
  edge e := ⟨2*i.val+e.val,by have := i.isLt; have := e.isLt; omega⟩
  vinj := by intro u v h; apply Fin.ext; have := congrArg Fin.val h; simp [blockV] at this; omega
  inject := fun _ _ _ => Subsingleton.elim _ _
  src _ := rfl
  dst _ := by apply Fin.ext; simp [path,blockV]

def Emb.both {G H K L : Net} (f : Emb G H) (g : Emb K L) : Emb (G.prod K) (H.prod L) where
  vert u := (f.vert u.1,g.vert u.2)
  edge := Sum.elim (fun p => .inl (f.edge p.1,g.vert p.2)) (fun p => .inr (f.vert p.1,g.edge p.2))
  vinj := fun _ _ h => Prod.ext (f.vinj (congrArg (@Prod.fst H.V L.V) h))
    (g.vinj (congrArg (@Prod.snd H.V L.V) h))
  inject := by
    rintro (⟨x,y⟩|⟨x',y'⟩) (⟨u,v⟩|⟨u',v'⟩) he <;> try contradiction
    · have h := Sum.inl.inj he
      exact congrArg Sum.inl (Prod.ext (f.inject (congrArg (@Prod.fst H.E L.V) h))
        (g.vinj (congrArg (@Prod.snd H.E L.V) h)))
    · have h := Sum.inr.inj he
      exact congrArg Sum.inr (Prod.ext (f.vinj (congrArg (@Prod.fst H.V L.E) h))
        (g.inject (congrArg (@Prod.snd H.V L.E) h)))
  src := by rintro (e|e) <;> simp [prod,f.src,g.src]
  dst := by rintro (e|e) <;> simp [prod,f.dst,g.dst]

private theorem unitDegrees (d : (box 1 1 1).V→Nat) :
    (box 1 1 1).charge d = 3*∑ v,d v := by
  simp [charge,box,rect,prod,path,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fin.sum_univ_two,Fin.sum_univ_one]
  ring

lemma unit_cap {s : (box 1 1 1).V→Bool} (h : (box 1 1 1).On s) : count s ≤ 5 := by
  by_contra! big
  have f := forest_edge_lt h (mask_nonempty (by omega))
  have d := count_add s
  have e := edge_cover (box 1 1 1) s
  rw [unitDegrees] at e
  have hv : Fintype.card (box 1 1 1).V = 8 := by decide
  have he : Fintype.card (box 1 1 1).E = 12 := by decide
  omega

def pairEquiv (n : Nat) : Fin (n+1) × Fin 2 ≃ Fin (2*n+1+1) where
  toFun p := blockV p.1 p.2
  invFun p := (⟨p.val/2,by have := p.isLt; omega⟩,⟨p.val%2,by omega⟩)
  left_inv := by
    rintro ⟨x,y⟩
    ext <;> simp [blockV]
    all_goals omega
  right_inv := by intro x; apply Fin.ext; simp [blockV]; omega

abbrev Blocks (t : Nat) := (Fin 2 × Fin 2) × Fin (t+1)
def tile (t : Nat) (p : Blocks t) : Emb (box 1 1 1) (box 3 3 (2*t+1)) :=
  ((pairBlock 1 p.1.1).both (pairBlock 1 p.1.2)).both (pairBlock t p.2)

def tileEquiv (t : Nat) : Blocks t × (box 1 1 1).V ≃ (box 3 3 (2*t+1)).V where
  toFun p := (tile t p.1).vert p.2
  invFun p :=
    let x := (pairEquiv 1).symm p.1.1
    let y := (pairEquiv 1).symm p.1.2
    let z := (pairEquiv t).symm p.2
    (((x.1,y.1),z.1),((x.2,y.2),z.2))
  left_inv := by
    rintro ⟨⟨⟨i,j⟩,k⟩,⟨⟨x,y⟩,z⟩⟩
    change (_,_) = _
    dsimp only [tile,Emb.both,pairBlock]
    change (((((pairEquiv 1).symm ((pairEquiv 1) (i,x))).1,
      ((pairEquiv 1).symm ((pairEquiv 1) (j,y))).1),
      ((pairEquiv t).symm ((pairEquiv t) (k,z))).1),_) = _
    have := x.isLt; have := y.isLt; have := z.isLt
    simp [pairEquiv,blockV,Fin.ext_iff,Prod.ext_iff]
    omega
  right_inv := by
    rintro ⟨⟨x,y⟩,z⟩
    change (( ((pairEquiv 1) ((pairEquiv 1).symm x)),(pairEquiv 1) ((pairEquiv 1).symm y)),
      (pairEquiv t) ((pairEquiv t).symm z)) = _
    simp

/-- Proposition 4.1, for positive half-length t+1. -/
theorem four_columns (t : Nat) : (box 3 3 (2*t+1)).maximum = 20*(t+1) := by
  apply Nat.le_antisymm
  · apply maximum_le
    intro s hs
    have h (i : Blocks t) := unit_cap ((tile t i).pull hs)
    calc
      count s = ∑ i : Blocks t, count (s ∘ (tile t i).vert) := by
        unfold count
        rw [← (tileEquiv t).sum_comp (fun q => (s q).toNat),Fintype.sum_prod_type]
        rfl
      _ ≤ ∑ _ : Blocks t, 5 := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp [Blocks]; ring
  · have l := le_maximum (column_forest (2*t+1))
    rw [column_count] at l
    omega

end GridForest.Net
