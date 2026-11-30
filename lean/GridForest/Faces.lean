import GridForest.Grids

namespace GridForest.Net
open Finset

private theorem _root_.Fintype.sum_comm_bridge {A B : Type} [Fintype A] [Fintype B] (f : A→B→Nat) :
    (∑ x, ∑ y, f x y) = ∑ y, ∑ x, f x y := Finset.sum_comm

def charge (G : Net) [Fintype G.E] (d : G.V → Nat) := ∑ e, (d (G.src e) + d (G.dst e))

theorem edge_cover (G : Net) [Fintype G.E] (s : G.V→Bool) :
    Fintype.card G.E ≤ count (G.edgeMask s) + G.charge (holes s) := by
  unfold count charge
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : G.E, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun e _ => by
      cases h : s (G.src e) <;> cases j : s (G.dst e) <;> simp [holes,edgeMask,h,j])

theorem charge_path (a : Nat) (d : (path a).V→Nat) :
    (path a).charge d + (d 0 + d (Fin.last a)) = 2*∑ x,d x := by
  change (∑ e : Fin a, (d e.castSucc + d e.succ)) + _ = _
  rw [Finset.sum_add_distrib]
  change (∑ i : Fin a,d i.castSucc) + (∑ i : Fin a,d i.succ) + (d 0+d (Fin.last a)) = 2*∑ i : Fin (a+1),d i
  have lo := Fin.sum_univ_succ d
  have hi := Fin.sum_univ_castSucc d
  omega

theorem charge_prod (G H : Net) [Fintype G.E] [Fintype H.E] [Fintype G.V] [Fintype H.V]
    (d : (G.prod H).V→Nat) :
    (G.prod H).charge d = (∑ y:H.V, G.charge (fun x => d (x,y))) +
                          (∑ x:G.V, H.charge (fun y => d (x,y))) := by
  unfold charge
  change (∑ e : (G.E × H.V) ⊕ (G.V × H.E), _) = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_comm

theorem balance_product (G H : Net) [Fintype G.V] [Fintype H.V] [Fintype G.E] [Fintype H.E]
    (fg : (G.V→Nat)→Nat) (fh : (H.V→Nat)→Nat) (a b : Nat)
    (hg : ∀ d,G.charge d + fg d = a*∑ x,d x)
    (hh : ∀ d,H.charge d + fh d = b*∑ x,d x) (d : (G.prod H).V→Nat) :
    (G.prod H).charge d + ((∑ y,fg (fun x => d (x,y))) + ∑ x,fh (fun y => d (x,y))) =
    (a+b)*∑ v,d v := by
  calc
    _ = (∑ y, (G.charge (fun x => d (x,y)) + fg (fun x => d (x,y)))) +
        (∑ x, (H.charge (fun y => d (x,y)) + fh (fun y => d (x,y)))) := by
          rw [charge_prod, Finset.sum_add_distrib,Finset.sum_add_distrib]; ac_rfl
    _ = (∑ y, a*∑ x,d (x,y)) + (∑ x,b*∑ y,d (x,y)) := by simp_rw [hg,hh]
    _ = _ := by
      rw [← Finset.mul_sum,← Finset.mul_sum,Fintype.sum_comm_bridge (fun y x => d (x,y))]
      change _ = (a+b)*∑ v : G.V × H.V,d v
      rw [Fintype.sum_prod_type d,Nat.add_mul]

def border2 (a b : Nat) (d : (rect a b).V→Nat) :=
  (∑ y : Fin (b+1), (d (0,y) + d (Fin.last a,y))) +
  (∑ x : Fin (a+1), (d (x,0) + d (x,Fin.last b)))

theorem rect_charge (a b : Nat) (d : (rect a b).V→Nat) :
    (rect a b).charge d + border2 a b d = 4*∑ v,d v := by
  exact balance_product (path a) (path b) (fun f => f 0 + f (Fin.last a))
    (fun f => f 0 + f (Fin.last b)) 2 2 (charge_path a) (charge_path b) d

def border3 (a b c : Nat) (d : (box a b c).V→Nat) :=
  (∑ z : Fin (c+1), border2 a b (fun p => d (p,z))) +
  (∑ p : (rect a b).V, (d (p,0) + d (p,Fin.last c)))

theorem box_charge (a b c : Nat) (d : (box a b c).V→Nat) :
    (box a b c).charge d + border3 a b c d = 6*∑ v,d v := by
  exact balance_product (rect a b) (path c) (border2 a b)
    (fun f => f 0 + f (Fin.last c)) 4 2 (rect_charge a b) (charge_path c) d

theorem face_lower (a b c : Nat) {s : (box a b c).V→Bool} (H : (box a b c).On s) :
    2*((rect a b).tau + (rect b c).tau + (rect a c).tau) ≤ border3 a b c (holes s) := by
  let d := holes s
  have X (i : (path a).V) := tau_le_holes (((rightFace (path a) (path b) i).prodRight (path c)).pull H)
  have Y (i : (path b).V) := tau_le_holes (((leftFace (path a) (path b) i).prodRight (path c)).pull H)
  have Z (i : (path c).V) := tau_le_holes ((leftFace (rect a b) (path c) i).pull H)
  have hx (i : Fin (a+1)) : (rect b c).tau ≤ ∑ y : Fin (b+1), ∑ z : Fin (c+1), d ((i,y),z) := by
    change _ ≤ ∑ y : (path b).V, ∑ z : (path c).V, _
    rw [← Fintype.sum_prod_type (fun p : (path b).V × (path c).V => d ((i,p.1),p.2))]
    exact X i
  have hy (i : Fin (b+1)) : (rect a c).tau ≤ ∑ x : Fin (a+1), ∑ z : Fin (c+1), d ((x,i),z) := by
    change _ ≤ ∑ x : (path a).V, ∑ z : (path c).V, _
    rw [← Fintype.sum_prod_type (fun p : (path a).V × (path c).V => d ((p.1,i),p.2))]
    exact Y i
  have hz (i : Fin (c+1)) : (rect a b).tau ≤ ∑ p : (rect a b).V, d (p,i) := Z i
  have B : border3 a b c d =
      (∑ y, ∑ z, d ((0,y),z)) + (∑ y, ∑ z, d ((Fin.last a,y),z)) +
      (∑ x, ∑ z, d ((x,0),z)) + (∑ x, ∑ z, d ((x,Fin.last b),z)) +
      (∑ p, d (p,0)) + (∑ p, d (p,Fin.last c)) := by
    simp only [border3,border2,Finset.sum_add_distrib]
    rw [Fintype.sum_comm_bridge (fun z y => d ((0,y),z)),
        Fintype.sum_comm_bridge (fun z y => d ((Fin.last a,y),z)),
        Fintype.sum_comm_bridge (fun z x => d ((x,0),z)),
        Fintype.sum_comm_bridge (fun z x => d ((x,Fin.last b),z))]
    dsimp only [path,prod,rect,box] at *
    omega
  change _ ≤ border3 a b c d
  rw [B]
  have := hx 0; have := hx (Fin.last a); have := hy 0; have := hy (Fin.last b)
  have h0 := hz 0; have h1 := hz (Fin.last c)
  dsimp only [path,prod,rect,box] at * 
  omega

def vol (a b c : Nat) := (a+1)*(b+1)*(c+1)
def area (a b c : Nat) := (a+1)*(b+1)+(b+1)*(c+1)+(a+1)*(c+1)

theorem positive_mask (G : Net) [Fintype G.V] (v : G.V) (loopless : ∀ e,G.src e ≠ G.dst e) :
    0 < G.maximum := by
  classical
  let s : G.V → Bool := fun u => decide (u=v)
  have hf : G.On s := by
    intro tag
    refine ⟨fun _ => false, fun e h j => ?_⟩
    simp [s] at h j
    exact (loopless e (h.trans j.symm)).elim
  have ht (x : G.V) : (s x).toNat = if x=v then 1 else 0 := by by_cases h : x=v <;> simp [s,h]
  have hs : count s = 1 := by simp [count,ht]
  have := le_maximum hf
  omega

def Loopless (G : Net) := ∀ e,G.src e ≠ G.dst e
lemma path_loopless (n : Nat) : (path n).Loopless := by
  intro e he
  have hv := congrArg Fin.val he
  change e.val = e.val+1 at hv
  omega
lemma prod_loopless {G H : Net} (g : G.Loopless) (h : H.Loopless) : (G.prod H).Loopless := by
  rintro (⟨e,v⟩|⟨u,e⟩) he
  · exact g e (congrArg Prod.fst he)
  · exact h e (congrArg Prod.snd he)

lemma mask_nonempty {A : Type} [Fintype A] {s : A→Bool} (h : 0<count s) : ∃ x,s x = true := by
  classical
  by_contra! he
  simp only [Bool.not_eq_true] at he
  simp [count,he] at h

/-- Theorem 2.1. Parameters a,b,c count unit intervals. -/
theorem six_faces (a b c : Nat) : 5*(box a b c).maximum +
    2*((rect a b).tau+(rect b c).tau+(rect a c).tau) + 1 ≤ 3*vol a b c+area a b c := by
  obtain ⟨s,H,hs⟩ := max_attained (box a b c)
  have pos := positive_mask _ ((0,0),0) (prod_loopless (prod_loopless (path_loopless a) (path_loopless b)) (path_loopless c))
  have nonempty := mask_nonempty (s:=s) (hs.symm ▸ pos)
  have bound := forest_edge_lt H nonempty
  have cover := edge_cover (box a b c) s
  have balance := box_charge a b c (holes s)
  have lower := face_lower a b c H
  have n := count_add s
  have v : Fintype.card (box a b c).V = vol a b c := by simp only [box,rect,card_prodV,card_pathV,Fintype.card_prod,Fintype.card_fin,vol]
  have e : Fintype.card (box a b c).E + area a b c = 3*vol a b c := by simp only [box,rect,card_prodE,card_prodV,card_pathV,card_pathE,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,vol,area]; ring
  omega

end GridForest.Net
